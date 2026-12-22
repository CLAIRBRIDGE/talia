#!/usr/bin/env python3
"""Index a pinned tlaplus/tlaplus snapshot without executing any model.

Evidence is deliberately literal: Java constructor exit statuses and TLC_STATS
assertions are retained with locations. A missing assertion is unknown, never 0.
The Markdown inventory includes all 511 top-level test-model entries, as well as
nested TLA modules. Companion configs inherit their model's classification;
cfg-only means a config-parser regression, not merely a file ending in .cfg.
"""

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
RESULTS = ROOT / "perf/results/tlc-tests"
MODEL_ROOT = "tlatools/org.lamport.tlatools/test-model"
JAVA_ROOT = "tlatools/org.lamport.tlatools/test"
CLASSES = ("maps-to-Talia", "TLA+-only", "cfg-only", "tool-only")


def tla_code(text):
    """Remove nested TLA comments while preserving source line numbers/strings."""
    out, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        pair = text[i:i + 2]
        if depth:
            if pair == "(*":
                depth += 1
                out.extend("  ")
                i += 2
            elif pair == "*)":
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif quoted:
            out.append(text[i])
            if text[i] == "\\" and i + 1 < len(text):
                out.append(text[i + 1])
                i += 2
            else:
                if text[i] == '"':
                    quoted = False
                i += 1
        elif pair == "(*":
            depth = 1
            out.extend("  ")
            i += 2
        elif pair == "\\*":
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            out.extend(" " * (end - i))
            i = end
        else:
            quoted = text[i] == '"'
            out.append(text[i])
            i += 1
    return "".join(out)


def java_evidence(upstream):
    evidence = defaultdict(list)
    for path in sorted((upstream / JAVA_ROOT).rglob("*.java")):
        source = path.read_text(errors="replace")
        def comment(match):
            value = match[0]
            if value.startswith(("/*", "//")):
                return "".join("\n" if char == "\n" else " " for char in value)
            return value

        code = re.sub(r'''"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|/\*[\s\S]*?\*/|//[^\n]*''', comment, source)
        if re.search(r"abstract\s+class\s+AbstractTemporalDoubleNegationTest\b", code):
            continue
        # ModelCheckerTestCase constructors pass the model as the first literal.
        suite = re.search(r"class\s+(\w+)\s+extends\s+(SuiteE?TestCase)\b", code)
        raw_super = re.search(r"\bsuper\((.*?)\);", code, re.S)
        inherited_driver = None
        constructors = [(m[1], m[2], None) for m in re.finditer(r'\bsuper\(\s*"([^"\n]+)"(.*?)\);', code, re.S)]
        if re.search(r"extends\s+AbstractTemporalDoubleNegationTest\b", code) and constructors:
            config = constructors[0][0]
            constructors = [("TemporalDoubleNegation", f', new String[] {{ "-config", "{config}" }}, ExitStatus.SUCCESS', None)]
            inherited_driver = JAVA_ROOT + "/tlc2/tool/liveness/AbstractTemporalDoubleNegationTest.java"
        if suite:
            call = re.search(r"\bsuper\((.*?)\);", code, re.S)
            constructors = [(suite[1].lower(), call[1] if call else "", "suite")]
            inherited_driver = JAVA_ROOT + "/tlc2/tool/suite/" + suite[2] + ".java"
        for module, args, suite_path in constructors:
            if module == "setBySetUp":
                continue
            if not re.fullmatch(r"[\w./-]+", module):
                continue
            status = re.search(r"(?:EC\.)?ExitStatus\.(\w+)", args)
            # The one-argument ModelCheckerTestCase constructor defaults to SUCCESS.
            default = bool(suite or re.search(r"extends\s+ModelCheckerTestCase\b", code))
            status_override = bool(re.search(r"void\s+assertExitStatus\s*\(|\bsetExitStatus\s*\(|expectedExitStatus\s*=", code))
            dynamic_status = not status and bool(re.search(r"\b(?:exitStatus|expectedExitStatus)\b", args, re.I))
            stats = []
            for match in re.finditer(r'assertTrue\s*\(\s*(?:"[^"\n]*"\s*,\s*)?recorder\.recordedWithStringValues\s*\(\s*EC\.TLC_STATS\s*,\s*"([\d,]+)"\s*,\s*"([\d,]+)"\s*,\s*"([\d,]+)"', code):
                stats.append({"generated": int(match[1].replace(",", "")),
                              "distinct": int(match[2].replace(",", "")),
                              "queue": int(match[3].replace(",", "")),
                              "line": source.count("\n", 0, match.start()) + 1})
            if suite and suite[2] == "SuiteTestCase":
                values = re.findall(r'"(\d+)"', args)
                if len(values) >= 4 or not args.strip():
                    generated, distinct, queue = map(int, values[:3]) if values else (2, 1, 0)
                    stats.append({"generated": generated, "distinct": distinct, "queue": queue,
                                  "line": source.count("\n", 0, source.find("super(")) + 1 if "super(" in source else None,
                                  "inherited_from": JAVA_ROOT + "/tlc2/tool/suite/SuiteTestCase.java"})
            config = re.search(r'"-config"\s*,\s*"([^"\n]+)"', args)
            # A literal path is the second argument in the path-taking overload.
            subdir = re.match(r'\s*,\s*("[^"\n]*"(?:\s*\+\s*(?:File(?:Util)?\.separator|"[^"\n]*"))*)', args)
            subdirectory = "/".join(re.findall(r'"([^"\n]*)"', subdir[1])).strip("/") if subdir else None
            positive = set(re.findall(r'assertTrue\s*\(\s*(?:"[^"\n]*"\s*,\s*)?recorder\.recorded(?:WithStringValues?)?\s*\(\s*EC\.(\w+)', code))
            asserted = next((verdict for event, verdict in (
                ("TLC_TEMPORAL_PROPERTY_VIOLATED", "temporal"),
                ("TLC_INVARIANT_VIOLATED_BEHAVIOR", "invariant"),
                ("TLC_INVARIANT_VIOLATED_INITIAL", "invariant"),
                ("TLC_DEADLOCK_REACHED", "deadlock"),
                ("TLC_ASSUMPTION_FALSE", "assumption"),
                ("TLC_SUCCESS", "holds"),
            ) if event in positive), None)
            evidence[Path(module).name].append({
                "java": str(path.relative_to(upstream)),
                "model": module,
                "subdirectory": suite_path or subdirectory,
                "exit_status": None if status_override or dynamic_status else status[1] if status else ("SUCCESS" if default else None),
                "constructor_exit_status": None if dynamic_status else status[1] if status else ("SUCCESS" if default else None),
                "exit_status_overridden": status_override,
                "dynamic_exit_status": dynamic_status,
                "raw_super_arguments": " ".join(raw_super[1].split()) if raw_super else None,
                "inherited_driver": inherited_driver,
                "asserted_verdict": asserted,
                "ignored": bool(re.search(r"@Ignore\b", code)),
                "distinct_states": sorted({item["distinct"] for item in stats}),
                "stats": stats,
                "config": config[1] if config else None,
                "arguments": " ".join(args.split()),
                "check_deadlock": bool(re.search(r"boolean\s+checkDeadLock\s*\(\s*\)\s*\{\s*return\s+true\s*;", code)),
            })
    return evidence


# Manual review of the historical suite. Reasons describe the semantic feature
# actually exercised, rather than excluding a whole file because of EXTENDS.
GENERAL = {
    "test1": ("maps-to-Talia", "finite sets, powersets, finite maps and domains"),
    "test2": ("TLA+-only", "tuple/function/record extensional equality across Talia types"),
    "test3": ("TLA+-only", "functions over infinite Nat and Int domains"),
    "test4": ("maps-to-Talia", "normalization of finite sets and sets of finite maps"),
    "test5": ("TLA+-only", "functions and products over infinite Nat/Int"),
    "test6": ("TLA+-only", "short-circuited comparisons between Bool and Int"),
    "test7": ("TLA+-only", "unbounded CHOOSE and quantification over Int"),
    "test8": ("TLA+-only", "infinite set algebra involving Int, Nat and Seq"),
    "test9": ("TLA+-only", "infinite-domain set comprehensions"),
    "test10": ("TLA+-only", "infinite-domain recursive functions and sequential EXCEPT writes"),
    "test11": ("TLA+-only", "infinite-domain functions and set membership"),
    "test12": ("TLA+-only", "heterogeneous records containing infinite-domain functions"),
    "test13": ("TLA+-only", "products containing infinite Int and Seq(Int)"),
    "test14": ("TLA+-only", "mixed String/Int equality in short-circuited CASE guards"),
    "test15": ("TLA+-only", "function/tuple cross-type equality and unbounded Seq membership"),
    "test16": ("maps-to-Talia", "singleton sequences, destructuring, finite quantifiers and maps"),
    "test17": ("TLA+-only", "primed operator arguments and sequential next-state constraints"),
    "test18": ("TLA+-only", "function/sequence/record equality across Talia types"),
    "test19": ("maps-to-Talia", "finite nondeterministic initialization of three integers"),
    "test20": ("TLA+-only", "ENABLED with action frames and primed operator parameters"),
    "test21": ("TLA+-only", "prime substitution through LET bindings and operator arguments"),
    "test22": ("maps-to-Talia", "nested finite function sets and finite record sets"),
    "test23": ("TLA+-only", "Bags module, unbounded bag semantics and config operator substitution"),
    "test23bis": ("TLA+-only", "Bags module and config operator substitution"),
    "test24": ("maps-to-Talia", "unchanged finite expressions, quantifiers and bounded CHOOSE"),
    "test25": ("TLA+-only", "tuple/function equality and sequential overlapping EXCEPT"),
    "test26": ("TLA+-only", "CHOOSE over a recursively specified function set"),
    "test27": ("TLA+-only", "unbounded Seq type membership in a memory model"),
    "test28": ("maps-to-Talia", "finite initialization guards and bounded sequences"),
    "test29": ("maps-to-Talia", "primed finite expression guards"),
    "test30": ("cfg-only", "config overrides standard and user-defined operators"),
    "test30-true": ("cfg-only", "config overrides standard and user-defined operators"),
    "test31": ("maps-to-Talia", "finite nondeterministic next-state assignment"),
    "test32": ("maps-to-Talia", "stuttering and nonstuttering action predicates on finite frames"),
    "test33": ("maps-to-Talia", "117649 finite function-valued initial states"),
    "test34": ("TLA+-only", "model values compared with unrelated types and infinite sets"),
    "test35": ("TLA+-only", "unbounded Seq(Nat) and Seq(Int) membership"),
    "test36": ("TLA+-only", "Bags standard module operators absent from Talia"),
    "test37": ("TLA+-only", "IsFiniteSet operator absent from Talia"),
    "test38": ("maps-to-Talia", "EXTENDS shares one enum-valued state and constant"),
    "test38a": ("maps-to-Talia", "pure model-value equality helper used by test38"),
    "test39": ("TLA+-only", "prime substitution through higher-order action parameters"),
    "test40": ("maps-to-Talia", "integer arithmetic, floor division, modulo and ranges"),
    "test41": ("maps-to-Talia", "negative integer arithmetic, floor division, modulo and ranges"),
    "test42": ("maps-to-Talia", "higher-order arithmetic operator arguments"),
    "test43": ("maps-to-Talia", "finite recursive folds and bounded sequence enumeration"),
    "test44": ("TLA+-only", "TLA-specific precedence and heterogeneous operators"),
    "test45": ("TLA+-only", "mutually recursive and function-valued recursive definitions"),
    "test46": ("TLA+-only", "unbounded Seq membership and underconstrained primed relation"),
    "test47": ("maps-to-Talia", "three negative integer states via EXTENDS"),
    "test47a": ("maps-to-Talia", "shared integer state declaration used by test47"),
    "test48": ("TLA+-only", "user redefinition of built-in infix symbols"),
    "test49": ("TLA+-only", "user redefinition of built-in infix symbols"),
    "test49a": ("TLA+-only", "user redefinition and precedence of infix symbols"),
    "test49b": ("TLA+-only", "user redefinition and precedence of infix symbols"),
    "test49c": ("TLA+-only", "user redefinition and precedence of infix symbols"),
    "test50": ("TLA+-only", "Bags module and TLA-specific operator aliases"),
    "test51": ("TLA+-only", "INSTANCE and built-in operator substitution"),
    "test53": ("TLA+-only", "user redefinition of built-in infix symbols"),
    "test54": ("TLA+-only", "user redefinition of built-in infix symbols"),
    "test58": ("TLA+-only", "TLA binary/octal/hex numeral parser regression"),
    "test60": ("TLA+-only", "string concatenation and Len on strings absent from Talia"),
    "test61": ("TLA+-only", "parameterized INSTANCE substitution"),
    "test62": ("tool-only", "TLC Print/PrintT output without a transition system"),
    "test99": ("maps-to-Talia", "integer arithmetic assertions"),
    "test999": ("cfg-only", "config overrides standard and user-defined operators"),
    "testfoo": ("maps-to-Talia", "2^32 initial subsets; next changes state from Set(Int) to Int"),
    "etest1": ("maps-to-Talia", "operator called with too many arguments: static error"),
    "etest2": ("maps-to-Talia", "operator called with too few arguments: static error"),
    "etest3": ("maps-to-Talia", "finite next-state subset constraints followed by deadlock"),
    "etest4": ("TLA+-only", "untyped model value used as a function"),
    "etest5": ("maps-to-Talia", "unresolved module/operator reference: static error"),
    "etest6": ("TLA+-only", "self-referential next-state constraints through substitution"),
    "etest7": ("cfg-only", "constant replaced by a nonconstant in config"),
    "etest8": ("maps-to-Talia", "finite String transition system with deadlock and failing assertion"),
    "etest9": ("TLA+-only", "String membership in infinite Nat"),
    "etest10": ("TLA+-only", "String membership in infinite Int"),
    "etest11": ("TLA+-only", "Int membership in infinite STRING"),
    "etest12": ("tool-only", "TLC 32-bit cardinality overflow for 2000^3 functions"),
    "etest13": ("tool-only", "TLC 32-bit cardinality overflow for 2000^3 functions"),
    "etest14": ("TLA+-only", "CHOOSE on the empty set differs from Talia pick"),
    "etest15": ("TLA+-only", "map indexed by a different type than its singleton tuple keys"),
    "etest16": ("maps-to-Talia", "duplicate record field declarations: static error"),
}
# A type-changing state has no faithful typed port.
GENERAL["testfoo"] = ("TLA+-only", "state changes from Set(Int) to Int; 2^32 initial subsets")
GENERAL.update({
    "test": ("TLA+-only", "labeled subexpression Foo!lab; module name Foo differs from filename"),
    "test204": ("TLA+-only", "user-defined builtin infix symbols and prefix-operator applications"),
    "testa": ("TLA+-only", "EXTENDS test's labeled-subexpression/parser fixture"),
    "Foo1": ("tool-only", "imported parser/module fixture, no transition system"),
    "Foo2": ("TLA+-only", "labeled subexpression in an imported parser fixture"),
    "bug": ("TLA+-only", "malformed operator definitions and nonterminating recursion; module/filename mismatch"),
    "bug1": ("tool-only", "obsolete non-standalone scratch fixture with module/filename mismatch"),
    "bug2": ("tool-only", "obsolete non-standalone Print/recursion scratch fixture"),
})

MODEL_OVERRIDES = {
    "TE": ("tool-only", "Bug156 trace-exploration generation/stack-overflow fixture"),
    "CallGotoUnlabeledTest": ("tool-only", "PlusCal translator CallGotoUnlabeledTest/PCalTest diagnostic fixture"),
    "CaseOtherXml": ("tool-only", "TestXMLExporterModule checks SANY XML output"),
    "Decimal": ("tool-only", "TestDecimalXMLExport checks numeral XML serialization"),
    "Github1417Empty": ("tool-only", "TestXMLExporterModule nested-module XML fixture"),
    "Github1417Local": ("tool-only", "local-module definition helper for SANY/XML tests"),
    "Github1417Ops": ("tool-only", "operator-definition helper for SANY/XML tests"),
    "Github358": ("tool-only", "Github358/PCalTest checks PlusCal translation"),
    "Github429": ("tool-only", "Github429Test checks nested-module SANY semantics without a model run"),
    "IllegalOperatorTest": ("tool-only", "IllegalOperatorTest checks a SANY illegal-operator diagnostic"),
    "MissingBodyInWhile": ("tool-only", "MissingBodyInWhileTest/PCalTest checks a PlusCal syntax diagnostic"),
    "MissingBodyInWith": ("tool-only", "MissingBodyInWithTest/PCalTest checks a PlusCal syntax diagnostic"),
    "NestedModuleXmlBase": ("tool-only", "TestXMLExporterModule nested-module XML helper"),
    "NestedModuleXmlExtender": ("tool-only", "TestXMLExporterModule EXTENDS XML helper"),
    "RecursiveSectionXml": ("tool-only", "TestXMLExporterModule recursive-declaration XML fixture"),
    "TLACommentStyles": ("tool-only", "TestXMLExporterModule checks TLA comment parsing/XML output"),
    "UseHideModuleDefsXml": ("tool-only", "TestXMLExporterModule checks USE/HIDE XML output"),
    "UseHideModuleDefsXmlSub": ("tool-only", "USE/HIDE XML support module"),
    "AS": ("cfg-only", "cfg selects state predicate ASInit as SPECIFICATION instead of temporal AS"),
    "AssertExpressionStack": ("tool-only", "Java checks TLC assertion evaluation-stack reporting"),
    "BidirectionalTransitions": ("TLA+-only", "fairness is itself a PROPERTY; Talia fair clauses are spec assumptions"),
    "ConstantOperatorConfiguration": ("cfg-only", "TLC config defines a finite constant operator by F(0), F(1), F(2)"),
    "CyclicRedefine": ("TLA+-only", "cyclic operator replacement through config substitution"),
    "CyclicRedefineVars": ("TLA+-only", "config substitution extends the state frame and replaces action operators"),
    "DiffTrace": ("tool-only", "Java asserts TLC diff-trace rendering/options"),
    "DiffTraceTypeChange": ("TLA+-only", "state changes from String to Int"),
    "DistributedTrace": ("tool-only", "distributed TLC trace integration fixture"),
    "DoInitFunctorMinimalErrorStack": ("TLA+-only", "map ordered against Int; Talia rejects the incomparable types statically"),
    "FingerprintExceptionHang": ("tool-only", "TLC fingerprint/evaluation exception propagation"),
    "FingerprintExceptionInit": ("tool-only", "TLC lazy powerset fingerprint overflow during initialization"),
    "FingerprintExceptionNext": ("tool-only", "TLC lazy powerset fingerprint overflow during Next"),
    "FingerprintExceptionNextCallstack": ("TLA+-only", "SUBSET applied to an integer; Talia statically rejects it"),
    "Github1389": ("TLA+-only", "recursive operators return temporal formulas"),
    "Github179b": ("TLA+-only", "compares an Int with its Set(Int) of maxima"),
    "Github317": ("TLA+-only", "fairness/ENABLED on an underassigned action with an unbounded primed integer"),
    "Github742": ("tool-only", "TLC liveness normalization of 36 nested quantified strong-fairness clauses"),
    "Github819": ("tool-only", "Java asserts TLC failure normalizing an empty-domain temporal tautology"),
    "InitialLivenessEvaluationError": ("TLA+-only", "ENABLED x'>x has an unbounded successor domain"),
    "LivenessConstraintWarning": ("tool-only", "disabled Java test for TLC liveness/constraint warning text"),
    "NormalizationLiveness": ("TLA+-only", "heterogeneous set containing both Int and String"),
    "PossibleCountsTest": ("tool-only", "TLC _POSSIBLE counts and postcondition internals"),
    "PossibleFail": ("tool-only", "TLC _POSSIBLE configuration and assumption-violation reporting"),
    "SubsetEq": ("TLA+-only", "powersets of infinite Int and Nat"),
    "test52": ("TLA+-only", "built-in temporal/prime/UNCHANGED operators passed as function arguments"),
    "test65a": ("tool-only", "stateless constant-alias fixture; Java asserts zero states"),
    "testinvalidinvariant": ("TLA+-only", "TLC rejects primed INVARIANT; Talia gives primes step-invariant semantics"),
    "Github461": ("tool-only", "TLC Assert runtime-abort diagnostic; Talia assertions are property jobs with different abort semantics"),
    "Github971e": ("TLA+-only", "Spec stuttering frame is x alone while Next/property also read and write y; Talia spec stuttering frames all state"),
    "DiffTraceAlias": ("tool-only", "Java asserts TLC alias/diff-trace output"),
    "InvParameterizedTest": ("tool-only", "TLC -inv/-invlevel expression/configuration options"),
    "EmptySetEqStates": ("TLA+-only", "compares empty sets/functions/tuples/records across Talia value types"),
    "EWD840MC4": ("TLA+-only", "selected AllNodesTerminateIfNoMessages nests a recurring action formula under negation/implication"),
    "SymmetryLiveness3": ("TLA+-only", "Prop1 is <>[][A]_v, outside Talia temporal step forms"),
    "test215": ("TLA+-only", "SANY action/temporal level-error fixture, including x' under eventuality"),
    "TLCExtTrace": ("tool-only", "TLCExt Trace pseudo-variable exposes TLC execution history"),
    "April20a": ("TLA+-only", "state changes between Int zero and untyped model values"),
    "April20aMC": ("TLA+-only", "imported April20a changes state between Int zero and model values"),
    "April21": ("TLA+-only", "<>[][A]_v action formula is outside Talia temporal step forms"),
    "April21MC": ("TLA+-only", "imported Live is <>[][A]_v, outside Talia temporal step forms"),
    "April25": ("TLA+-only", "<>[][A]_v action formula is outside Talia temporal step forms"),
    "April25MC": ("TLA+-only", "imported Live is <>[][A]_v, outside Talia temporal step forms"),
    "SymmetryLivenessLong": ("TLA+-only", "Prop1 is <>[][A]_v, outside Talia temporal step forms"),
    "LongMC": ("TLA+-only", "imported Prop1 is <>[][A]_v, outside Talia temporal step forms"),
    "LongMCa": ("TLA+-only", "imported Prop1 is <>[][A]_v, outside Talia temporal step forms"),
    "ErrorTraceConstruction": ("TLA+-only", "Prop is <>[][A]_v, outside Talia temporal step forms"),
    "ErrorTraceConstructionMC": ("TLA+-only", "imported Prop is <>[][A]_v, outside Talia temporal step forms"),
    "Unsymmetric": ("TLA+-only", "state changes between model values and Int"),
    "UnsymmetricMCA": ("TLA+-only", "imported state changes between model values and Int"),
    "UnsymmetricMCB": ("TLA+-only", "imported state changes between model values and Int"),
    "SymmetryLivenessTableau": ("TLA+-only", "unbounded CHOOSE sentinel and heterogeneous request/value buffers"),
    "SymmetryLivenessTableauMC": ("TLA+-only", "imports unbounded CHOOSE sentinel and heterogeneous buffers"),
    "NoSymmetryLivenessTableauMC": ("TLA+-only", "imports unbounded CHOOSE sentinel and heterogeneous buffers"),
    "AssignmentNext2": ("TLA+-only", "state changes from String to Int"),
    "CodePlexBug21": ("TLA+-only", "extensional tuple/function equality across Talia types"),
    "Empty": ("tool-only", "TLC accepts a stateless empty module and reports zero states"),
    "EmptyOrderOfSolutions": ("tool-only", "Java asserts TLC_LIVE_FORMULA_TAUTOLOGY internal diagnostic"),
    "EmptySubsetEq": ("TLA+-only", "subset comparison between Set(Set(Int)) and Set(Int)"),
    "EvaluatingValueTest": ("TLA+-only", "state changes from Int to Bool"),
    "Github1145": ("TLA+-only", "sequence/function equality across Talia types"),
    "Github1389Loops": ("TLA+-only", "nonterminating recursive temporal operator"),
    "Github1389StateGuard": ("TLA+-only", "state-dependent recursive temporal operator"),
    "Github1389Violated": ("TLA+-only", "recursive operator returns a temporal formula"),
    "Github1389ViolatedB": ("TLA+-only", "recursive operator returns nested temporal formulas"),
    "Github391": ("tool-only", "stateless ASSUME-only Java fingerprint fixture; zero states asserted"),
    "Github432": ("tool-only", "Java mutates config tokens across four tests and asserts symmetry-warning text, explicitly ignoring exit status"),
    "Github607": ("TLA+-only", "temporal consequent compares Int state with String"),
    "Github743": ("TLA+-only", "state changes from String to Bool"),
    "Github798N": ("TLA+-only", "state changes from empty sets to maps"),
    "IncompatibleTypesLive": ("TLA+-only", "incompatible value types in liveness states"),
    "IncompleteNext": ("TLA+-only", "underassigned next state errors in TLC; Talia implicitly preserves unwritten state"),
    "IncompleteNextMultipleActions": ("TLA+-only", "underassigned next state errors in TLC; Talia implicitly preserves unwritten state"),
    "LetDef1Boxed": ("TLA+-only", "temporal-valued operator arguments and general boxed action properties"),
    "LetDef2Boxed": ("TLA+-only", "higher-order temporal-valued operator arguments"),
    "UndeclaredRecursion": ("tool-only", "stateless parser/recursive-definition fixture; zero states asserted"),
}


def model_config(module, selected=None):
    config = module.parent / (selected or module.stem + ".cfg")
    if not config.exists() and config.suffix not in (".cfg", ".tla"):
        config = config.with_name(config.name + ".cfg")
    return config


def feature_class(path, code, java):
    rel = path.as_posix()
    name = path.stem
    code = re.sub(r'"(?:\\.|[^"\\])*"', '""', code)
    infrastructure = {
        "TESpecTest": "TLC trace-expression specification generator fixture",
        "EWD840": "TLC debugger/distributed/dump-load integration fixture",
        "ModuleOverwrites": "TLC Java module-override fixture",
        "MongoReplBenchmark": "performance benchmark fixture without a Java correctness verdict/state assertion",
    }
    for directory, reason in infrastructure.items():
        if directory in path.parts:
            return "tool-only", reason
    if path.parent.name == "CodePlexBug08" and name == "MC":
        return "tool-only", "DumpLoadTraceTest serializes/reloads TLC trace files"
    if java and all("Distributed" in Path(j["java"]).name or "Checkpoint" in Path(j["java"]).name
                    or "ForcedPartial" in Path(j["java"]).name for j in java):
        return "tool-only", "distributed/checkpoint/partial-liveness TLC infrastructure driver"
    if java and all(re.search(r'"-lncheck"\s*,\s*"off"', j["arguments"]) for j in java):
        return "tool-only", "Java disables TLC temporal checking with -lncheck off; Talia does not expose that mode"
    if "/test-model/suite/" in rel and any('"-simulate"' in j["arguments"] for j in java):
        return "tool-only", "Java selects simulation and asserts simulator-specific behavior"
    if "general/tests/" in rel or "/test-model/suite/" in rel:
        if name in GENERAL:
            return GENERAL[name]
        if name.startswith("MTest"):
            return "tool-only", "Toolbox model editor/parser fixture; no standalone cfg"
        if name.startswith("test") and not path.with_suffix(".cfg").exists():
            return "TLA+-only", "SANY parser/level-checking or imported helper module; no standalone cfg"
    if name in MODEL_OVERRIDES:
        return MODEL_OVERRIDES[name]
    if any(j["exit_status"] == "ERROR_CONFIG_PARSE" for j in java):
        return "cfg-only", "Java expects ERROR_CONFIG_PARSE"
    if any(part in path.parts for part in ("coverage", "debug", "simulation", "checkpoint", "pcal", "sany", "tlc2")):
        return "tool-only", "dedicated TLC/PlusCal/SANY infrastructure fixture"
    for pattern, reason in [
        (r"\bINSTANCE\b", "INSTANCE substitution/module semantics"),
        (r"\bCHOOSE\s+\w+\s*:", "unbounded CHOOSE"),
        (r"\bENABLED\s*<<", "framed enabledness has no Talia enabled equivalent"),
        (r"\[\s*\w+\s*\\in\s*(?:Nat|Int|STRING)\b", "infinite-domain function"),
        (r"\bSeq\s*\(", "unbounded Seq set semantics"),
        (r"\b(?:IsFiniteSet|IsABag|BagCup|BagUnion|BagOfAll|SetToBag|BagToSet)\s*\(", "standard module operator absent from Talia"),
    ]:
        if re.search(pattern, code):
            return "TLA+-only", reason
    for pattern, reason in [
        (r"\b(?:TLCGet|TLCSet|TLCFP|TLCModelValue|TLCEval|JavaTime|AssertError|RandomElement|RandomSubset|Randomization|PrintT|PrintTrace)\b", "TLC runtime/Java override operator"),
        (r"(?:Json|IOUtils|CSV|SVG|TLCData|BagsExt|SequencesExt|Functions|FiniteSetsExt)\b", "external module/runtime operator requires unsupported library"),
        (r"\b(?:PostCondition|POSTCONDITION|ALIAS|_POSSIBLE|_Counts)\b", "TLC reporting/postcondition/possibility configuration"),
        (r"\bToString\s*\(", "ToString operator absent from Talia"),
    ]:
        if re.search(pattern, code):
            return "tool-only", reason
    if "\\cdot" in code or re.search(r"\\(?:AA|EE)\b", code):
        return "TLA+-only", "action composition or temporal variable quantification absent from Talia"
    if re.search(r"\b(?:THEOREM|LEMMA|PROOF|BY|TLAPS)\b", code) and not re.search(r"\b(?:Init|Spec)\s*==", code):
        return "tool-only", "proof/SANY fixture without a standalone transition system"
    if any(re.search(r'"-(?:simulate|generate|dfid|recover|continue|depth|seed|dumpTrace|debugger)"', j["arguments"]) for j in java):
        return "tool-only", "Java test selects TLC execution/reporting options"
    return "maps-to-Talia", "finite typed expressions/actions/properties; candidate pending faithful port review"


def imported_limitations(path, visited=None):
    """Inspect sibling EXTENDS/INSTANCE dependencies, excluding standard modules.

    This is conservative feature classification, not dead-code elimination;
    the dependency and reason remain visible for a later port review.
    """
    visited = set() if visited is None else visited
    if path in visited or not path.is_file():
        return []
    visited.add(path)
    code = tla_code(path.read_text(errors="replace"))
    names = []
    for group in re.findall(r"\bEXTENDS\s+(\w+(?:\s*,\s*\w+)*)", code):
        names += re.findall(r"\w+", group)
    names += re.findall(r"\bINSTANCE\s+(\w+)", code)
    limitations = []
    for name in names:
        dependency = path.parent / (name + ".tla")
        if not dependency.is_file() or dependency == path:
            continue
        dep_code = tla_code(dependency.read_text(errors="replace"))
        klass, reason = feature_class(dependency, dep_code, [])
        if klass in ("TLA+-only", "tool-only") and not re.search(r"helper|fixture|stateless|without a standalone", reason):
            limitations.append((klass, dependency, reason))
        limitations += imported_limitations(dependency, visited)
    return limitations


def module_dependencies(path, visited=None):
    visited = {path} if visited is None else visited
    code = tla_code(path.read_text(errors="replace"))
    names = []
    for group in re.findall(r"\bEXTENDS\s+(\w+(?:\s*,\s*\w+)*)", code):
        names += re.findall(r"\w+", group)
    names += re.findall(r"\bINSTANCE\s+(\w+)", code)
    found = []
    for name in names:
        dependency = path.parent / (name + ".tla")
        if dependency.is_file() and dependency not in visited:
            visited.add(dependency)
            found.append(dependency)
            found += module_dependencies(dependency, visited)
    return found


def classify(path, code, java):
    klass, reason = feature_class(path, code, java)
    if klass == "maps-to-Talia" and "general/tests/" not in path.as_posix():
        limitations = imported_limitations(path)
        if limitations:
            dep_class, dependency, explanation = limitations[0]
            return dep_class, f"dependency {dependency.name}: {explanation} (conservative import review)"
    return klass, reason


def expected(path, code, java):
    if "general/tests/" in path.as_posix():
        if path.stem == "etest3":
            return {"verdict": "deadlock", "distinct_states": 2, "source": "model Init message and README error-suite contract"}
        if path.stem.startswith("etest") or path.stem == "test210":
            return {"verdict": "error", "distinct_states": None, "source": "general/tests/README (test210 explicitly excepted)"}
        if path.stem.startswith("MTest") or not path.with_suffix(".cfg").exists():
            return {"verdict": None, "distinct_states": None, "source": "helper/parser/Toolbox fixture; no standalone cfg/README verdict"}
        count = re.search(r"(?:There should be|Should find|generate)\s+(?:only\s+)?(one|two|three|3|1)\s+(?:distinct\s+)?state", code, re.I)
        counts = {"one": 1, "two": 2, "three": 3, "3": 3, "1": 1}
        return {"verdict": "holds", "distinct_states": counts[count[1].lower()] if count else None,
                "source": "general/tests/README correct-suite contract" + ("; model state-count message" if count else "; state count not asserted")}
    statuses = sorted({j["exit_status"] for j in java if j["exit_status"]})
    counts = sorted({n for j in java for n in j["distinct_states"]})
    verdicts = {"SUCCESS": "holds", "VIOLATION_DEADLOCK": "deadlock", "VIOLATION_SAFETY": "invariant",
                "VIOLATION_LIVENESS": "temporal", "VIOLATION_ASSUMPTION": "assumption", "VIOLATION_ASSERT": "assert"}
    asserted = {j["asserted_verdict"] for j in java if j.get("asserted_verdict")}
    verdict = verdicts.get(statuses[0], "error") if len(statuses) == 1 else None
    if len(asserted) == 1 and (not statuses or statuses == ["SUCCESS"]):
        verdict = next(iter(asserted))
    return {"verdict": verdict,
            "distinct_states": counts[0] if len(counts) == 1 else None,
            "exit_statuses": statuses, "asserted_distinct_states": counts,
            "asserted_verdicts": sorted(asserted), "ignored_driver": any(j.get("ignored") for j in java),
            "source": "Java constructor/TLC_STATS assertions" if java else "no matching literal Java constructor; expectation unresolved"}


def build_inventory(upstream):
    evidence = java_evidence(upstream)
    all_java = [j for items in evidence.values() for j in items]

    def java_module(item):
        return upstream / MODEL_ROOT / (item["subdirectory"] or "") / (item["model"] + ".tla")

    paths = list((upstream / "general/tests").glob("*.tla"))
    paths += list((upstream / "general/tests").glob("MTest*.toolbox"))
    model_dir = upstream / MODEL_ROOT
    paths += list(model_dir.iterdir())
    # Every nested model is individually visible, even in a mixed directory.
    paths += [p for p in model_dir.rglob("*.tla") if p.parent != model_dir]
    rows = []
    for path in sorted(set(paths)):
        rel = path.relative_to(upstream).as_posix()
        top_level = path.parent == model_dir
        if path.is_dir():
            klass, reason = "tool-only", "container; nested model rows carry semantic classifications"
            exp, java = {"verdict": None, "distinct_states": None, "source": "container, not a runnable model"}, []
            code = ""
        else:
            partner = path.with_suffix(".tla") if path.suffix == ".cfg" else path
            associated = None
            if path.suffix == ".cfg":
                associated = [j for j in all_java if model_config(java_module(j), j["config"]) == path]
                owners = {java_module(j) for j in associated}
                if len(owners) == 1:
                    partner = next(iter(owners))
            raw = partner.read_text(errors="replace") if partner.exists() else path.read_text(errors="replace")
            code = tla_code(raw)
            java = associated if associated is not None else evidence.get(partner.stem, [])
            # Resolve duplicate model names when Java supplies a literal subdirectory.
            java = [j for j in java if java_module(j) == partner or associated is not None]
            config = partner.with_suffix(".cfg")
            config_code = tla_code(config.read_text(errors="replace")) if config.exists() else ""
            klass, reason = classify(partner, code + "\n" + config_code, java)
            exp = expected(partner, code, java)
            if rel.startswith("general/tests/") and path.suffix == ".tla":
                suite_copy = upstream / MODEL_ROOT / "suite" / path.name
                if suite_copy.exists() and re.sub(r"\s+", "", tla_code(suite_copy.read_text(errors="replace"))) == re.sub(r"\s+", "", code):
                    equivalents = [j for j in evidence.get(path.stem, []) if j["subdirectory"] == "suite"
                                   and '"-simulate"' not in j["arguments"]]
                    counts = {count for j in equivalents for count in j["distinct_states"]}
                    if len(counts) == 1:
                        exp["distinct_states"] = next(iter(counts))
                        exp["source"] += "; source-identical suite copy's Java assertion: " + equivalents[0]["java"]
            if path.suffix == ".cfg":
                reason = "companion configuration; " + reason
        rows.append({"path": rel, "class": klass, "reason": reason,
                     "top_level_test_model_entry": top_level, "expected": exp, "java": java})
    return rows


def write_inventory(upstream, out):
    rows = build_inventory(upstream)
    pin = json.loads((out / "upstream.json").read_text())
    ported = {}
    for path in (ROOT / "tests/tlc-regression").glob("*/*/port.json"):
        for model in json.loads(path.read_text())["models"]:
            ported[(model["upstream_module"], model.get("java_test"))] = str(path.parent.relative_to(ROOT))
    cases = []
    for row in rows:
        if not row["path"].endswith(".tla"):
            continue
        path = upstream / row["path"]
        code = tla_code(path.read_text(errors="replace"))
        if row["java"]:
            for java in row["java"]:
                config = model_config(path, java["config"])
                config_code = tla_code(config.read_text(errors="replace")) if config.exists() else ""
                klass, reason = classify(path, code + "\n" + config_code, [java])
                cases.append({"model": row["path"], "config": str(config.relative_to(upstream)),
                              "java_test": java["java"], "class": klass, "reason": reason,
                              "expected": expected(path, code, [java]),
                              "port": ported.get((row["path"], java["java"]))})
        elif row["path"].startswith("general/tests/") and path.stem.startswith(("test", "etest")) and path.with_suffix(".cfg").exists():
            cases.append({"model": row["path"], "config": str(path.with_suffix(".cfg").relative_to(upstream)),
                          "java_test": None, "class": row["class"], "reason": row["reason"],
                          "expected": row["expected"], "port": ported.get((row["path"], None))})
    for row in rows:
        if row["class"] == "maps-to-Talia":
            row["review"] = "ported" if any(key[0] == row["path"] for key in ported) else "provisional mapping candidate"
        else:
            row["review"] = "manual exclusion" if Path(row["path"]).stem in GENERAL or Path(row["path"]).stem in MODEL_OVERRIDES else "rule-based exclusion"
    drivers = defaultdict(list)
    for case in cases:
        for dependency in module_dependencies(upstream / case["model"]):
            drivers[str(dependency.relative_to(upstream))].append(case["java_test"] or case["config"])
    importers = defaultdict(list)
    for row in rows:
        if row["path"].endswith(".tla"):
            for dependency in module_dependencies(upstream / row["path"]):
                importers[str(dependency.relative_to(upstream))].append(row["path"])
    for row in rows:
        path = upstream / row["path"]
        if path.is_dir():
            row["role"] = "container"
        elif path.suffix == ".cfg":
            row["role"] = "configuration"
        elif row["java"] or any(case["model"] == row["path"] for case in cases):
            row["role"] = "test model"
        elif row["path"] in drivers or row["path"] in importers:
            row["role"] = "support module"
            row["used_by"] = sorted(set(drivers[row["path"]] or importers[row["path"]]))
            if row["expected"]["verdict"] is None:
                row["expected"]["source"] = "not independently runnable; dependency of " + ", ".join(row["used_by"])
        else:
            row["role"] = "fixture without a recovered standalone driver"
    unresolved = [row["path"] for row in rows if row["class"] == "maps-to-Talia"
                  and row["path"].endswith(".tla") and row["role"] == "fixture without a recovered standalone driver"]
    payload = {"format": 1, "upstream_commit": pin["commit"], "entries": rows, "cases": cases,
               "unresolved_mapping_fixtures": unresolved}
    (out / "classification.json").write_text(json.dumps(payload, indent=2) + "\n")
    counts = Counter(row["class"] for row in rows)
    lines = ["# Talia TLC regression classification", "", f"Upstream: tlaplus/tlaplus `{pin['commit']}` (MIT).", "",
             "Scope: all general-suite TLA modules and MTest Toolbox entries; all 511 top-level test-model entries; each nested TLA module separately. Containers and companion configs are not additional runnable tests.", "",
             "Java exit statuses and distinct-state assertions are retained individually in classification.json. Multiple Java tests can use a model with different configs/options; their expectations are not interchangeable. Null means not asserted or unresolved, never zero. Candidate mappings await manual port review; no engine results are inferred here.", "",
             "The historical README has exceptions: test210 expects errors. The current snapshot contains 94 test*.tla files (including helpers/parser fixtures), 16 etest*.tla, six MTest modules and six MTest Toolbox directories.", "",
             "| Class | Entries |", "| --- | ---: |"]
    lines += [f"| {klass} | {counts[klass]} |" for klass in CLASSES]
    case_counts = Counter(case["class"] for case in cases)
    lines += ["", "| Class | Java/general test configurations |", "| --- | ---: |"]
    lines += [f"| {klass} | {case_counts[klass]} |" for klass in CLASSES]
    lines += ["", "| Upstream path | Class | Expected result and distinct states | Evidence / reason |", "| --- | --- | --- | --- |"]
    for row in rows:
        exp = row["expected"]
        value = exp["verdict"] or "not standalone / unresolved"
        if exp.get("exit_statuses"):
            value += "; " + ", ".join(exp["exit_statuses"])
        if exp.get("ignored_driver"):
            value += "; ignored upstream Java driver"
        value += f"; states={exp['distinct_states'] if exp['distinct_states'] is not None else 'not asserted / varies'}"
        evidence = "; ".join(f"{j['java']} ({j['exit_status'] or 'unresolved'}, states={j['distinct_states']})" for j in row["java"])
        reason = f"{row['role']}; {exp['source']}; {row['reason']}" + ("; " + evidence if evidence else "")
        lines.append(f"| `{row['path']}` | {row['class']} | {value} | {reason.replace('|', '/')} |")
    lines += ["", "## Java and historical test configurations", "",
              "One row per literal Java driver/configuration, including the SuiteTestCase inherited defaults. General-suite rows use the historical README independently of their Java copies. Helper modules without a driver have no separate verdict; their file rows remain above. Dynamic Java configuration/exit-status overrides are explicitly unresolved.", "",
              "| Model / cfg | Driver | Class | Expected verdict / distinct states | Port or remaining reason |",
              "| --- | --- | --- | --- | --- |"]
    for case in cases:
        exp = case["expected"]
        value = f"{exp['verdict'] or 'unresolved'} / {exp['distinct_states'] if exp['distinct_states'] is not None else 'not asserted'}"
        if exp.get("ignored_driver"):
            value += " (ignored upstream)"
        lines.append(f"| `{case['model']}` / `{case['config']}` | {case['java_test'] or 'general/tests/README'} | {case['class']} | {value} | {case['port'] or case['reason']} |")
    (out / "classification.md").write_text("\n".join(lines) + "\n")
    print(f"Inventory: {len(rows)} entries; top-level test-model={sum(r['top_level_test_model_entry'] for r in rows)}; configurations={len(cases)}; " + "; ".join(f"{k}={case_counts[k]}" for k in CLASSES))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, default=RESULTS / "upstream")
    parser.add_argument("--out", type=Path, default=RESULTS)
    args = parser.parse_args()
    write_inventory(args.upstream.resolve(), args.out.resolve())


if __name__ == "__main__":
    main()
