---
name: talia-import
description: "EXPERIMENTAL. Check a TLA+ spec with Talia, and report each result as a result of the imported model. Use only when the person asks to check, import or compare a TLA+ file (*.tla) with its TLC model configuration (*.cfg), or when `talia import --experimental tla-import` or `talia check --experimental tla-import Spec.tla` refuses a spec or prints a warning. TLA+ import is experimental in this release: tell the person, and ask before you use it."
---

# Talia import of a TLA+ spec

TLA+ import is experimental in this release. A result for an imported spec is not
covered by the guarantees of the release. Tell the person so, and ask before you use
it. Each command on a `.tla` file needs the flag `--experimental tla-import`; without
the flag the command exits 2 and names the flag. Compare each result with TLC
(section 4).

`talia check --experimental tla-import Spec.tla` reads `Spec.cfg` in the same folder
(`--cfg PATH` names
another), imports the pair into a `Spec.tal` in a temporary folder, and checks that
file with `native`, Talia's own engine. The importer reads a subset of TLA+, so it
can refuse a spec. Each result is a result of the imported `.tal` model, not of the
`.tla` spec. If `talia` is missing from PATH, stop and tell the person before
installing anything: give them `curl -fsSL https://talia.run/install | sh`
(macOS Apple Silicon or Linux x86-64/ARM64, glibc 2.31+) or point to the `talia`
skill's offline install guide (`references/docs/reference/install.md`).
For an explicit configuration, keep the same paths in both commands.

```sh
talia check --experimental tla-import Spec.tla --cfg Spec.cfg --json
talia check --experimental tla-import Spec.tla --cfg Spec.cfg --engine parity
```

Save stderr separately. Read `stopped` and each selected job's `actual`,
`expected`, `matched`, `trace` and `error` even on exit 0. Preserve decided
jobs on exit 130 and mark the rest interrupted. A missing report supplies
no verdict. For exit 2 inspect stderr for argument errors before diagnosing
a refusal. Section 4 covers exit 1 and the parity comparison after any verdict.

Never edit the spec or the cfg. The one exception is an annotation (section 3): a
`@talia` comment in the `.tla` file or a line in `Spec.types`. Reason: an edited spec
is a different spec, so each result would be a result of the edited spec. TLC
ignores an annotation, and Talia checks it against the spec.

`talia import --experimental tla-import Spec.tla` only writes `Spec.tal` (into
`--out DIR`, which must not exist, or into the current folder, where it refuses to replace a
`Spec.tal`). Run it only when the person wants the `.tal` file. Reason: `talia check`
imports by itself.

## 1. Copy each warning and note of the import

Copy the complete experimental warning printed on stderr by the running `talia`
binary, including its release-guarantee and TLC sentences.

The importer prints each warning on stderr as a line that starts with `warning:
Spec.tla:LINE:`, with indented lines after it, and other facts, such as a type or a
measure that it chose, as lines that start with `note:`. Copy each `warning:` and
`note:` line into your report word for word. Reason: each one states a fact that the
result depends on, and no verdict shows it. With `--json`, the top-level
experimental notice has `warnings[].kind == "experimental_tla_import"`, while
individual translator warnings have `warnings[].kind == "tla_import"`; the
`note:` lines appear only on stderr.

## 2. Exit 2: the importer refused the spec

An import refusal exits 2. It wrote no `.tal`, and no check ran. Example:

```
Refused.tla:4:15: not supported by talia import yet: x \in S in Init where S is infinite or a set of functions (census FUN4)
```

```
Does the line contain "typing class", "give the measure", "annotate the" or ".types"?
├── No  → Report the line word for word. Say that the spec was not checked.
│         Stop. Never report "holds" or "no violation" for a refused spec.
└── Yes → The importer needs a type or a measure that the spec does not state.
    Can you read it from the spec (a TypeOK conjunct, a comment, the
    parameter that a recursion shrinks)?
    ├── Yes → Write the annotation (section 3). Run the check again.
    └── No  → Report the line, and ask the person for the type or measure.
```

## 3. Write a type or a measure

Write an annotation in the file `Spec.types` in the folder of the `.tla` file, where
`Spec` is the name of the module. The file has one entry on each line, and a line
that starts with `#` is a comment.

```
Slot.tla:3:10: not supported by talia import yet: the model value NoVal is used as an integer (typing class T2, rule TY4)
```

The spec compares an integer `x` with the model value `NoVal` in `Free == x = NoVal`.
Add the line `none NoVal` to `Slot.types`. It says that `NoVal` means "no value". A
cast is a type for one value inside a formula. It cannot go into `Spec.types`, so
write it in the `.tla` file as the comment `(* @talia: TYPE *)` directly before the
name, literal or parenthesized expression that it types: `Free == (* @talia:
Option(Int) *) x = NoVal`. Both are needed, because with the `none` line alone the
importer gives the same refusal. With both, the importer accepts the spec.

```
Count.tla:5:46: not supported by talia import yet: a recursive call that does not visibly shrink a parameter (Talia needs p - k, Tail(p) or p \ {CHOOSE x \in p : ...}; census OP5); give the measure in a comment \* @talia: decreases m above the definition
```

The measure is TLA+ text: the comment `\* @talia: decreases hi - lo` above the
definition, or the line `Count: decreases hi - lo` in `Count.types` (section 5). A
measure that does not decrease stops the run with a `ToolError` (`recursive call to
'count' does not decrease`), while TLC gives a verdict on the same spec.

## 4. Exit 1: results of the imported model

The importer makes one job for each `INVARIANT` and `PROPERTY` of the cfg, and each
job expects `Holds`. Talia checks deadlock as TLC does, in the job `<structural>`
(text: `deadlock`), unless the cfg says `CHECK_DEADLOCK FALSE`. Read `actual`:

```
Counterexample → A finding about the imported model (keep it scoped to the
                 import until TLC parity confirms it on the original spec).
                 Report it with its trace and with the parity row of the job
                 (below).
Deadlock       → Each invariant with no violation then says "✗ NAME: no failure in
                 N states, but the deadlock blocks a pass". Ask the person whether
                 the spec is meant to stop in that state.
                 ├── Yes → Report each such invariant as "no violation in N states,
                 │         no verdict because of the deadlock". The cfg needs
                 │         CHECK_DEADLOCK FALSE.
                 └── No  → Report the deadlock as a finding, with its trace.
Any other      → Not a verdict. Report the job with its `error` word for word.
```

The importer gives each value name snake_case (`Next` becomes `next_`), each type and
constructor name PascalCase, and a reserved word of Talia the suffix `_`. After exit
1 the text report maps each Talia name to its place in the `.tla` file (`tla_names`
in JSON), and Talia keeps the imported `.tal` file (`note: the import stays at PATH`).

Before you report, run parity with the **exact same entry file, `--cfg PATH`
(if used), and annotations** as the native run:

```sh
talia check --experimental tla-import Spec.tla --cfg Spec.cfg --engine parity
```

Omitting `--cfg PATH` falls back to the sibling `Spec.cfg` and silently compares
a different configuration. Reason: TLC then checks the original and `native` the
import, and only an `equal` row shows that TLC gives the same verdict on the
original. The first line names the judge, `TLC 1.7.4` or `the pinned 1.8 build`
(for a construct that TLC 1.7.4 cannot run). Use local Java and a cached TLC jar or set
`TALIA_TLC_JAR` to the installed jar. Check availability with `talia doctor`. When TLC cannot run, the command prints `judge tool failure:
MESSAGE` and exits 1. Then report that TLC did not check the original.

```
Count.tla: TLC 1.7.4 on the original against native on the import
  Span                         TLC holds 7              native holds 7              equal
  Small                        TLC violated             native violated             equal
  deadlock                     TLC deadlock             native deadlock             equal
result: equal
```

`equal`: the same verdict, and for a TLC `holds` also the same state count. It does
not mean that the spec holds (`Small` is violated). `DIFFERENT`: the importer
translated the spec wrongly, or `native` evaluates a construct differently from TLC.
Report the difference, and never report the result of one engine as the right one.
`not judged`: one side stopped (a timeout, an error, the memory limit). Report the
row as not compared.

## 5. The example

`models/Count.tla` counts the steps from `lo` to `hi` with a recursive operator, and
`x` goes from 0 to 6. `models/Count.cfg` names the invariants `Span` and `Small` and
keeps the deadlock check. `models/Count.types` gives the measure; without it the
importer refuses the spec with the `Count.tla:5:46` line of section 3.
`talia check --experimental tla-import models/Count.tla` exits 1 with these results:

| TLA+ name | Job | `actual` | Text line |
| --- | --- | --- | --- |
| `Span` | `span` | `Deadlock` | `✗ span: no failure in 7 states, but the deadlock blocks a pass` |
| `Small` | `small` | `Counterexample` | `✗ small has a counterexample` |
| deadlock | `<structural>` | `Deadlock` | `✗ deadlock: no action is enabled in the last state` |

`talia check --experimental tla-import models/Count.tla --engine parity` exits 0 with
the table of section 4.

## 6. The report to the person

Name the original spec, configuration, bounds and each `INVARIANT` and
`PROPERTY`. Include the commands, annotations, complete experimental notice,
warnings and notes. Pair each imported job with its original name, actual
outcome, trace or error and parity row. Include the deadlock result when
enabled. If the judge was unavailable, say that TLC did not check the
original and limit the claim to the imported model. Keep the original
guards and configuration sizes throughout the comparison.
