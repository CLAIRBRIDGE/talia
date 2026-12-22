#!/usr/bin/env python3
"""Check the emitter rule proofs in proofs/emitter, reject their false variants, and compare the
model with TLC on the values of tests/tla-rules/*.json.

    check_lean_emitter_rules.py [--lean LEAN] [--java JAVA --jar tla2tools.jar] [--out DIR]

1. Each file builds with warnings as errors, and no file holds a proof escape.
2. `#print axioms` of each rule theorem shows only propext, Quot.sound and Classical.choice.
3. Each false variant (a weaker side condition) makes Lean reject its file.
4. With --java and --jar: the model evaluates Left(v) = Right(v) for each value of each case
   whose forms it has, and TLC evaluates the same text. A difference is a fault of the model.
"""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.build.native_tools import lean_default

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'proofs/emitter'
RULES = ROOT / 'tests/tla-rules'
ORDER = ['Semantics.lean', 'Lemmas.lean', 'Rules/Checks.lean', 'Rules/Facts.lean', 'Rules/Maps.lean',
         'Rules/Simplify.lean', 'Rules/Membership.lean', 'Rules/Examples.lean', 'Rules/Axioms.lean']
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = re.compile(r'\b(sorry|admit|axiom|native_decide|unsafe|partial)\b')

# One weaker side condition per rule: Lean must reject the file.
VARIANTS = [
    ('R12 without the failure clause', 'Rules/Checks.lean',
     '(∀ f, eval env v = .error f → eval env P = .error f)', 'True'),
    ('R13 without the old check', 'Rules/Checks.lean',
     'old : ∀ p ∈ es, ∃ y, p.2 = .ok y ∧ IntIn lo hi y', 'old : True'),
    ('TaliaTypeOK without the step check', 'Rules/Checks.lean',
     '(hnext : Asserts (rangePred (.range lo hi) (.prime x)) sp.next)', '(hnext : True)'),
    ('subset binder without the set property', 'Rules/Checks.lean',
     '(hX : ElemsIn ord X P)', '(hX : True)'),
    ('fixed key without the key proof', 'Rules/Checks.lean',
     '(hkey : ∀ kv, eval env k = .ok kv → member env.ord kv (.set (es.map Prod.fst)) = .ok true)',
     '(hkey : True)'),
    ('R10 from a fact that is not proved', 'Rules/Facts.lean',
     '(hc : c ∈ K.proved) : eval env (.assert c m)', '(hc : c ∈ K.nonempty) : eval env (.assert c m)'),
    ('R8 without 2 tags that differ', 'Rules/Facts.lean',
     '(ht : (r, t) ∈ K.tags) (hne : t ≠ t\')', '(ht : (r, t) ∈ K.tags) (hne : True)'),
    ('R11 without forced entries', 'Rules/Maps.lean',
     'PlainKeys kv es ∧ Forced es', 'PlainKeys kv es'),
    ('R11 domain test from another fact', 'Rules/Maps.lean',
     '(hm : m ∈ K.nonempty)', '(hm : m ∈ K.proved)'),
    ('R7 with the negated test', 'Rules/Simplify.lean',
     '(.other (.lit (.bool false)))) = eval env g', '(.other (.lit (.bool false)))) = eval env (.not g)'),
    ('R9 with capture', 'Rules/Simplify.lean',
     '(hcap : ∀ x ∈ e.binders, x ∉ z.fv)', '(hcap : True)'),
    ('R14 with capture', 'Rules/Simplify.lean',
     '(hcap : ∀ x ∈ B.binders, x ∉ e.fv)', '(hcap : True)'),
    ('R1 with a caller binder', 'Rules/Simplify.lean',
     '(∀ z ∈ b.fv, z ≠ p → find? z env.locals = none) ∧', 'True ∧'),
    ('R6 without reflexive equality', 'Rules/Simplify.lean',
     '(hrefl : ∀ v, eval env c = .ok v → veq v v = .ok true)', '(hrefl : True)'),
    ('R15 with a failing sequence', 'Rules/Simplify.lean',
     '(hs : eval env (.var s) = .ok sv) :', '(hs : True) :'),
    ('R3a with 1 place for 2 names', 'Rules/Membership.lean',
     '(hord : env.ord f ≠ env.ord g)', '(hord : True)'),
    ('R3b without tag first', 'Rules/Membership.lean',
     'sortByOrd ord xs = ("tag", .str t) :: xrest ∧ rc', 'True ∧ rc'),
    ('R3c without forced entries', 'Rules/Membership.lean',
     '(hforce : forceAll es = .ok gs)', '(hforce : True)'),
    ('R3d with a failing set', 'Rules/Membership.lean',
     '(tv : Value) (hT : eval env T = .ok tv)\n', '(tv : Value) (hT : True)\n'),
    ('R3e with a failing second set', 'Rules/Membership.lean',
     '(hB : eval env B = .ok bv) (hra', '(hB : True) (hra'),
    ('R3f with a set that reads the parameter', 'Rules/Membership.lean',
     '(hp : p ∉ T.fv) : eval env (.call f x)', '(hp : True) : eval env (.call f x)'),
    ('R3g with a value outside its type', 'Rules/Membership.lean',
     '(hmem : member env.ord v tv = .ok true)', '(hmem : True)'),
]


def run_lean(lean, build, args, cwd, timeout=1800):
    env = {'LEAN_PATH': str(build), 'PATH': '/usr/bin:/bin'}
    return subprocess.run([lean, *args], cwd=cwd, capture_output=True, text=True,
                          timeout=timeout, env=env, encoding='utf-8')


def build_file(lean, folder, build, name, olean=True):
    args = ['-DwarningAsError=true']
    if olean:
        args += ['-o', str(build / (Path(name).stem + '.olean'))]
    return run_lean(lean, build, args + [name], folder)


def code_only(text):
    """The text without comments, for the escape scan."""
    text = re.sub(r'/-.*?-/', '', text, flags=re.S)
    return re.sub(r'--.*', '', text)


def check_proofs(lean, temp, failed):
    work = temp / 'main'
    shutil.copytree(SOURCE, work)
    build = temp / 'build'
    build.mkdir()
    for name in ORDER:
        if FORBIDDEN.search(code_only((SOURCE / name).read_text(encoding='utf-8'))):
            failed.append(f'{name}: a forbidden proof escape')
        result = build_file(lean, work, build, name)
        ok = result.returncode == 0 and 'sorryAx' not in result.stdout
        print(f'build {name}: {"PASS" if ok else "FAIL"}')
        if not ok:
            failed.append(f'build {name}: ' + result.stdout + result.stderr)
            return build, None
        if name == 'Rules/Axioms.lean':
            axioms = result.stdout
    used = set(re.findall(r'[A-Za-z_.]+', ' '.join(re.findall(r'\[(.*?)\]', axioms))))
    count = axioms.count("depends on axioms") + axioms.count("does not depend on any axioms")
    print(f'axioms of {count} theorems: {sorted(used)}')
    if used - ALLOWED_AXIOMS or 'sorryAx' in axioms:
        failed.append(f'axioms: {axioms}')
    return build, axioms


def check_variants(lean, temp, build, failed):
    for name, file, before, after in VARIANTS:
        folder = temp / re.sub(r'\W+', '-', name)
        shutil.copytree(SOURCE, folder)
        text = (folder / file).read_text(encoding='utf-8')
        if text.count(before) != 1:
            failed.append(f'variant {name}: no longer matches uniquely')
            print(f'variant {name}: NO MATCH')
            continue
        (folder / file).write_text(text.replace(before, after), encoding='utf-8')
        result = build_file(lean, folder, build, file, olean=False)
        rejected = result.returncode != 0
        print(f'variant {name}: {"rejected" if rejected else "NOT REJECTED"}')
        if not rejected:
            failed.append(f'variant {name} was not rejected')


# ---------------------------------------------------------------------------------------------
# A TLA+ subset parser for the fixture texts, and its Lean form.

TOKEN = re.compile(r'''\s*(?:
    (?P<str>"(?:[^"\\]|\\.)*")
  | (?P<num>\d+)
  | (?P<op>/\\|\\/|\\[A-Za-z]+|=>|==|\|->|->|<=|>=|\.\.|:>|@@|<<|>>|\[\]|[\\#~=<>+\-*()\[\]{},:.!'])
  | (?P<id>[A-Za-z_][A-Za-z0-9_]*)
)''', re.X)

INFIX = {'=>': 1, '\\/': 3, '/\\': 3, '=': 5, '#': 5, '<': 5, '>': 5, '<=': 5, '>=': 5,
         '\\in': 5, '\\notin': 5, '\\subseteq': 5, '@@': 6, ':>': 7, '\\cup': 8, '\\': 8,
         '..': 9, '+': 10, '-': 10, '\\div': 13}
BINARY = {'/\\': 'and', '\\/': 'or', '=>': 'implies', '=': 'eq', '#': 'ne', '<': 'lt', '>': 'gt',
          '<=': 'le', '>=': 'ge', '\\in': 'mem', '\\notin': 'notMem', '\\subseteq': 'subseteq',
          '@@': 'override', ':>': 'single', '\\cup': 'cup', '\\': 'diff', '..': 'interval',
          '+': 'add', '-': 'sub', '\\div': 'div'}


class Unsupported(Exception):
    pass


def tokens(text):
    out, at = [], 0
    while at < len(text):
        if text[at:].strip() == '':
            break
        match = TOKEN.match(text, at)
        if not match or match.end() == at:
            raise Unsupported(f'token at {text[at:at + 10]!r}')
        kind = match.lastgroup
        out.append((kind, match.group(kind)))
        at = match.end()
    return out


class Parser:
    def __init__(self, text):
        self.toks = tokens(text)
        self.at = 0

    def peek(self, k=0):
        i = self.at + k
        return self.toks[i][1] if i < len(self.toks) else None

    def kind(self, k=0):
        i = self.at + k
        return self.toks[i][0] if i < len(self.toks) else None

    def take(self, want=None):
        tok = self.peek()
        if want is not None and tok != want:
            raise Unsupported(f'expected {want}, got {tok}')
        self.at += 1
        return tok

    def expr(self, prec=0):
        left = self.prefix()
        while True:
            op = self.peek()
            if op in INFIX and INFIX[op] >= prec:
                p = INFIX[op]
                self.take()
                right = self.expr(p if op == '=>' else p + 1)
                left = (BINARY[op], left, right)
            elif op == '*':
                raise Unsupported('*')
            else:
                return left

    def prefix(self):
        tok = self.peek()
        if tok in ('\\A', '\\E'):
            self.take()
            name = self.take()
            self.take('\\in')
            domain = self.expr(6)
            if self.peek() == ',':
                raise Unsupported('2 binders')
            self.take(':')
            body = self.expr(0)
            return ('all' if tok == '\\A' else 'ex', name, domain, body)
        if tok == 'IF':
            self.take()
            c = self.expr(0)
            self.take('THEN')
            a = self.expr(0)
            self.take('ELSE')
            return ('ite', c, a, self.expr(0))
        if tok == 'CASE':
            self.take()
            arms = []
            while True:
                if self.peek() == 'OTHER':
                    self.take()
                    self.take('->')
                    arms.append((None, self.expr(0)))
                    break
                g = self.expr(0)
                self.take('->')
                arms.append((g, self.expr(0)))
                if self.peek() != '[]':
                    break
                self.take()
            out = ('caseEnd',)
            for g, v in reversed(arms):
                out = ('other', v) if g is None else ('case', g, v, out)
            return out
        if tok == 'LET':
            self.take()
            defs = []
            while self.peek() != 'IN':
                name = self.take()
                if self.peek() == '(':
                    raise Unsupported('LET with parameters')
                self.take('==')
                defs.append((name, self.expr(0)))
            self.take('IN')
            body = self.expr(0)
            for name, value in reversed(defs):
                body = ('letIn', name, value, body)
            return body
        if tok == '~':
            self.take()
            return ('not', self.expr(4))
        if tok == '-' and self.kind(1) == 'num':
            self.take()
            return ('lit', ('int', -int(self.take())))
        if tok in ('DOMAIN', 'SUBSET'):
            self.take()
            return ('domain' if tok == 'DOMAIN' else 'powerset', self.expr(9))
        return self.postfix(self.atom())

    def postfix(self, e):
        while True:
            if self.peek() == '[' :
                self.take()
                k = self.expr(0)
                self.take(']')
                e = ('apply', e, k)
            elif self.peek() == '.' and self.kind(1) == 'id':
                self.take()
                e = ('field', e, self.take())
            else:
                return e

    def items(self, close):
        out = []
        if self.peek() == close:
            self.take()
            return out
        while True:
            out.append(self.expr(0))
            if self.peek() == ',':
                self.take()
                continue
            self.take(close)
            return out

    def atom(self):
        kind, tok = self.kind(), self.take()
        if kind == 'num':
            return ('lit', ('int', int(tok)))
        if kind == 'str':
            return ('lit', ('str', json.loads(tok)))
        if tok in ('TRUE', 'FALSE'):
            return ('lit', ('bool', tok == 'TRUE'))
        if tok == 'Int':
            return ('intSet',)
        if tok == 'STRING':
            return ('strSet',)
        if tok == 'BOOLEAN':
            return ('boolSet',)
        if tok == '(':
            e = self.expr(0)
            self.take(')')
            return e
        if tok == '<<':
            return ('tuple', self.items('>>'))
        if tok == '{':
            if self.kind() == 'id' and self.peek(1) == '\\in':
                save = self.at
                name = self.take()
                self.take()
                domain = self.expr(6)
                if self.peek() == ':':
                    self.take()
                    body = self.expr(0)
                    self.take('}')
                    return ('filter', name, domain, body)
                self.at = save
            elems = self.items('}')
            return ('set', elems)
        if tok == '[':
            if self.kind() == 'id' and self.peek(1) == '|->':
                fields = []
                while True:
                    name = self.take()
                    self.take('|->')
                    fields.append((name, self.expr(0)))
                    if self.take() == ']':
                        return ('record', fields)
            if self.kind() == 'id' and self.peek(1) == ':':
                fields = []
                while True:
                    name = self.take()
                    self.take(':')
                    fields.append((name, self.expr(0)))
                    if self.take() == ']':
                        return ('recSet', fields)
            if self.kind() == 'id' and self.peek(1) == '\\in':
                name = self.take()
                self.take()
                domain = self.expr(0)
                self.take('|->')
                body = self.expr(0)
                self.take(']')
                return ('fnCons', name, domain, body)
            e = self.expr(0)
            if self.peek() == 'EXCEPT':
                self.take()
                self.take('!')
                self.take('[')
                k = self.expr(0)
                self.take(']')
                self.take('=')
                v = self.expr(0)
                self.take(']')
                return ('except', e, k, v)
            self.take('->')
            t = self.expr(0)
            self.take(']')
            return ('fnSet', e, t)
        if kind == 'id':
            if self.peek() == '(':
                self.take()
                args = self.items(')')
                if tok == 'Assert':
                    if len(args) != 2 or args[1][0] != 'lit':
                        raise Unsupported('Assert message')
                    return ('assert', args[0], args[1][1][1])
                if tok == 'Len':
                    return ('len', args[0])
                if tok == 'SubSeq':
                    return ('subseq', *args)
                if len(args) == 1:
                    return ('call', tok, args[0])
                if len(args) == 2:
                    return ('call2', tok, args[0], args[1])
                raise Unsupported(f'{tok} with {len(args)} arguments')
            if tok in ('CHOOSE', 'Min', 'Max', 'Cardinality', 'Seq', 'Append'):
                raise Unsupported(tok)
            return ('var', tok)
        raise Unsupported(f'atom {tok}')

    def done(self):
        if self.at != len(self.toks):
            raise Unsupported(f'text after the form: {self.peek()}')


def parse(text):
    p = Parser(text)
    e = p.expr(0)
    p.done()
    return e


def lstr(s):
    return json.dumps(s)


def lean(e):
    tag = e[0]
    if tag == 'lit':
        kind, value = e[1]
        if kind == 'int':
            return f'(.lit (.int ({value})))'
        if kind == 'str':
            return f'(.lit (.str {lstr(value)}))'
        return f'(.lit (.bool {"true" if value else "false"}))'
    if tag in ('intSet', 'strSet', 'boolSet', 'caseEnd'):
        return f'.{tag}'
    if tag == 'var':
        return f'(.var {lstr(e[1])})'
    if tag in ('all', 'ex', 'filter', 'fnCons', 'letIn'):
        return f'(.{tag} {lstr(e[1])} {lean(e[2])} {lean(e[3])})'
    if tag == 'field':
        return f'(.field {lean(e[1])} {lstr(e[2])})'
    if tag == 'assert':
        return f'(.assert {lean(e[1])} {lstr(e[2])})'
    if tag in ('call', 'call2'):
        return f'(.{tag} {lstr(e[1])} ' + ' '.join(lean(a) for a in e[2:]) + ')'
    if tag == 'set':
        out = '.setNil'
        for item in reversed(e[1]):
            out = f'(.setCons {lean(item)} {out})'
        return out
    if tag == 'tuple':
        out = '.tupNil'
        for item in reversed(e[1]):
            out = f'(.tupCons {lean(item)} {out})'
        return out
    if tag == 'record':
        out = '.recNil'
        for name, item in reversed(e[1]):
            out = f'(.recCons {lstr(name)} {lean(item)} {out})'
        return out
    if tag == 'recSet':
        out = '.recSetNil'
        for name, item in reversed(e[1]):
            out = f'(.recSetCons {lstr(name)} {lean(item)} {out})'
        return out
    return f'(.{tag} ' + ' '.join(lean(a) for a in e[1:]) + ')'


def definitions(text):
    """The definitions of a case, in order: (name, parameters, body)."""
    out = []
    for line in [line for line in text.split('\n') if line.strip()]:
        match = re.match(r'\s*([A-Za-z_][A-Za-z0-9_]*)\s*(?:\(([^)]*)\))?\s*==(.*)$', line)
        if not match:
            raise Unsupported(f'definition {line!r}')
        params = [p.strip() for p in match.group(2).split(',')] if match.group(2) else []
        out.append((match.group(1), params, parse(match.group(3))))
    return out


def first_written(text):
    """The order in which the text first writes each name (as src/backend/name_order.rs)."""
    names, seen = [], set()
    for match in re.finditer(r'"((?:[^"\\]|\\.)*)"|\\[A-Za-z]+|([A-Za-z_][A-Za-z0-9_]*)|\d\w*', text):
        name = match.group(1) if match.group(1) is not None else match.group(2)
        if name is not None and name not in seen:
            seen.add(name)
            names.append(name)
    return names


def case_values(rule):
    out = [(value, 'values') for value in rule.get('values') or []]
    out += [(case['value'], 'failing') for case in rule.get('failing') or []]
    out += [(case['value'], 'refused') for case in rule.get('refused') or []]
    return out


def lean_program(cases):
    lines = ['import Semantics', '', 'open Emitter', '',
             'def st : Ctx := ⟨⟨[("unused", .int 0)]⟩, none⟩', '',
             'def place : List String → String → Nat → Nat',
             '  | [], _, n => n + 1000',
             '  | x :: xs, s, n => if x = s then n else place xs s (n + 1)', '',
             'def outcome : Result → String',
             '  | .ok (.bool true) => "TRUE"',
             '  | .ok (.bool false) => "FALSE"',
             '  | .ok _ => "VALUE"',
             '  | .error f => "FAIL " ++ toString (repr f)', '']
    main = []
    for index, (label, rule, values, order) in enumerate(cases):
        lines.append(f'def ord{index} (s : String) : Nat := place {json.dumps(order)} s 0')
        lines.append(f'def e{index}_0 : Env := {{ ctx := st, ord := ord{index} }}')
        count = 0
        for name, params, body in rule['parsed_defs']:
            prev = f'e{index}_{count}'
            count += 1
            if params:
                plist = '[' + ', '.join(lstr(p) for p in params) + ']'
                lines.append(f'def e{index}_{count} : Env := {{ {prev} with ops := ({lstr(name)}, '
                             f'defOp {prev} {plist} {lean(body)}) :: {prev}.ops }}')
            else:
                lines.append(f'def e{index}_{count} : Env := {{ {prev} with globals := ({lstr(name)}, '
                             f'defGlobal {prev} {lean(body)}) :: {prev}.globals }}')
        prev = f'e{index}_{count}'
        lines.append(f'def e{index} : Env := {{ {prev} with ops := ("Left", defOp {prev} ["v"] '
                     f'{lean(rule["parsed_left"])}) :: ("Right", defOp {prev} ["v"] '
                     f'{lean(rule["parsed_right"])}) :: {prev}.ops }}')
        for vindex, (text, value) in enumerate(values):
            v = lean(value)
            for pair, (a, b) in (('LR', ('Left', 'Right')), ('LL', ('Left', 'Left')),
                                 ('RR', ('Right', 'Right'))):
                name = f'r{index}_{vindex}_{pair}'
                lines.append(f'def {name} : String := outcome (eval e{index} '
                             f'(.eq (.call "{a}" {v}) (.call "{b}" {v})))')
                main.append(f'  IO.println ("{index}|{vindex}|{pair}|" ++ {name})')
        lines.append('')
    # Short `do` blocks: a long one passes the recursion limit of the elaborator.
    parts = [main[at:at + 40] for at in range(0, len(main), 40)]
    for number, part in enumerate(parts):
        lines += [f'def part{number} : IO Unit := do'] + part + ['']
    lines += ['def main : IO Unit := do'] + [f'  part{n}' for n in range(len(parts))]
    return '\n'.join(lines) + '\n'


# The TLC text of a failure, for each kind of the model that has a stable text.
TLC_TEXT = {'divZero': 'The second argument of \\div is 0', 'subseqIndex': 'SubSeq',
            'notSeq': 'Len', 'member': 'Attempted to check if', 'caseNone': 'CASE',
            'noField': 'record', 'notInDomain': 'domain'}


def tlc_outcome(text):
    if text is None:
        return 'TRUE'
    # `failure` cuts the position and the rest of the line: "Assumption ... is false".
    if re.fullmatch(r'(Error: )?Assumption\s*', text):
        return 'FALSE'
    return 'FAIL ' + text.replace('\n', ' / ')


def agree(model, tlc, output):
    """`output` is the whole TLC text: `failure` keeps only some lines of a message."""
    if model.startswith('FAIL') != tlc.startswith('FAIL'):
        return False
    if not model.startswith('FAIL'):
        return model == tlc
    kind = re.match(r'FAIL Emitter\.Failure\.(\w+)', model)
    if kind and kind.group(1) == 'assert':
        message = re.search(r'"(.*)"', model)
        # TLC prints the message on a line of its own.
        if message is not None:
            return message.group(1) in output and 'Assert' in output
        return 'Assert' in output
    if kind and kind.group(1) in TLC_TEXT:
        return TLC_TEXT[kind.group(1)] in output
    return True


def check_conformance(lean_bin, java, jar, temp, build, out, failed):
    from scripts.tlc import check_tla_rules as tla
    cases, skipped = [], []
    for file in sorted(RULES.glob('*.json')):
        for index, rule in enumerate(json.loads(file.read_text(encoding='utf-8'))):
            label = f'{file.stem}/{rule.get("name", index)}'
            try:
                rule = dict(rule)
                rule['parsed_defs'] = definitions(rule.get('definitions', ''))
                rule['parsed_left'] = parse(rule['left'])
                rule['parsed_right'] = parse(rule['right'])
                values = [(text, parse(text)) for text, _ in case_values(rule)]
            except Unsupported as reason:
                skipped.append(f'{label}: {reason}')
                continue
            order = first_written(tla.spec(rule, ''))
            cases.append((label, rule, values, order))
    program = temp / 'Conformance.lean'
    program.write_text(lean_program(cases), encoding='utf-8')
    run = run_lean(lean_bin, build, ['--run', str(program)], temp)
    if run.returncode != 0:
        failed.append('conformance program: ' + run.stdout[-2000:] + run.stderr[-2000:])
        return
    model = {}
    for line in run.stdout.splitlines():
        index, vindex, pair, result = line.split('|', 3)
        model[(int(index), int(vindex), pair)] = result
    records, runs = [], 0
    folder = temp / 'tlc'
    folder.mkdir()
    for index, (label, rule, values, order) in enumerate(cases):
        for vindex, (text, _) in enumerate(values):
            row = {'case': label, 'value': text}
            pairs = [('LR', 'Left', 'Right')]
            if model[(index, vindex, 'LR')].startswith('FAIL'):
                pairs += [('LL', 'Left', 'Left'), ('RR', 'Right', 'Right')]
            for pair, a, b in pairs:
                text_spec = tla.spec(rule, f'ASSUME {a}({text}) = {b}({text})')
                _, output = tla.run(java, jar, str(folder), text_spec)
                runs += 1
                # TLC writes the standard modules to the shared temporary folder; another TLC on the
                # host can make one parse fail. The spec text is the same, so run it again.
                if 'Parsing or semantic analysis failed' in output:
                    _, output = tla.run(java, jar, str(folder), text_spec)
                    runs += 1
                tlc = tlc_outcome(tla.failure(output))
                row[pair] = {'model': model[(index, vindex, pair)], 'tlc': tlc,
                             'agree': agree(model[(index, vindex, pair)], tlc, output)}
                if not row[pair]['agree']:
                    failed.append(f'conformance {label} {text} {pair}: model {row[pair]["model"]}, TLC {tlc}')
            records.append(row)
            marks = ' '.join(f'{p}:{"=" if row[p]["agree"] else "DIFF"}' for p, _, _ in pairs)
            print(f'{label} | {text} | {marks} | {row["LR"]["model"]}')
    print(f'conformance: {len(records)} values in {len(cases)} cases, {runs} TLC runs')
    for line in skipped:
        print(f'not compared: {line}')
    if out:
        (out / 'conformance.json').write_text(json.dumps({'records': records, 'skipped': skipped},
                                                         indent=2) + '\n', encoding='utf-8')


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('--lean', default=lean_default(ROOT))
    parser.add_argument('--java')
    parser.add_argument('--jar')
    parser.add_argument('--out', type=Path)
    parser.add_argument('--skip-variants', action='store_true')
    args = parser.parse_args()
    failed = []
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as temp:
        temp = Path(temp)
        build, axioms = check_proofs(args.lean, temp, failed)
        if args.out and axioms:
            (args.out / 'axioms.txt').write_text(axioms, encoding='utf-8')
        if axioms is not None and not args.skip_variants:
            check_variants(args.lean, temp, build, failed)
        if axioms is not None and args.java and args.jar:
            check_conformance(args.lean, args.java, args.jar, temp, build, args.out, failed)
    for line in failed:
        print(f'FAIL {line}')
    return 1 if failed else 0


if __name__ == '__main__':
    raise SystemExit(main())
