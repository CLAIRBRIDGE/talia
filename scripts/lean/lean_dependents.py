#!/usr/bin/env python3
"""Print each theorem of proofs/Talia that uses a definition, an assumption or a theorem.

    lean_dependents.py NAME [--lean LEAN] [--build DIR]
    lean_dependents.py --all [--lean LEAN] [--build DIR]

NAME is a constant of proofs/Talia: a full name (`Talia.View.R7`) or its last parts (`R7`,
`View.R7`). The script builds the library file by file, then asks Lean for the constants
that the type and the proof term of each declaration use (`proofs/tools/Dependents.lean`).
It prints each theorem that uses NAME, directly or through other declarations, with the
design section of its doc comment (its line `Design: ...`). A declaration that no design
text backs has the line `Design: none (helper of NAME)`, and the script prints
`helper of NAME` for it. For an inductive type or a structure, a use of its constructor, its
fields or its recursor counts as a use.

`--all` prints the whole table as markdown: each declaration that a file of proofs/Talia
writes (not the ones that Lean makes), with its design section and the theorems that use
it. It reads no Talia code and runs no Talia engine.
"""

import argparse
from collections import defaultdict, deque
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.build.native_tools import lean_default

ROOT = Path(__file__).resolve().parents[2]
PROOFS = ROOT / 'proofs'
TOOL = 'tools/Dependents.lean'
IMPORT = re.compile(r'^import\s+(\S+)', re.M)


def modules():
    """Each module of the library (`Talia.lean` and `Talia/**`), in the order of its imports.
    A module with a `main` (a program run by a check script) is built but not imported: two
    of them would declare `main` twice."""
    files = [PROOFS / 'Talia.lean', *sorted((PROOFS / 'Talia').rglob('*.lean'))]
    names = {'.'.join(path.relative_to(PROOFS).with_suffix('').parts): path for path in files}
    order, seen = [], set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        for dep in IMPORT.findall(names[name].read_text(encoding='utf-8')):
            if dep in names:
                visit(dep)
        order.append(name)

    for name in sorted(names):
        visit(name)
    programs = {name for name, path in names.items()
                if re.search(r'^def main\b', path.read_text(encoding='utf-8'), re.M)}
    return order, names, programs


def run_lean(lean, build, args):
    return subprocess.run([lean, *args], cwd=PROOFS, capture_output=True, text=True,
                          encoding='utf-8',
                          # `findSysroot` in the tool runs `lean --print-prefix`.
                          env={'LEAN_PATH': str(build),
                               'PATH': f'{Path(lean).resolve().parent}:/usr/bin:/bin'},
                          timeout=1800)


def read_constants(lean, build):
    order, names, programs = modules()
    for name in order:
        olean = build / Path(*name.split('.')).with_suffix('.olean')
        olean.parent.mkdir(parents=True, exist_ok=True)
        result = run_lean(lean, build, ['-o', str(olean), str(names[name].relative_to(PROOFS))])
        if result.returncode != 0:
            raise SystemExit(f'build {name}:\n{result.stdout}{result.stderr}')
    result = run_lean(lean, build, ['--run', TOOL, str(build),
                                    *[name for name in order if name not in programs]])
    if result.returncode != 0:
        raise SystemExit(f'{TOOL}:\n{result.stdout}{result.stderr}')
    return {item['name']: item for item in map(json.loads, result.stdout.splitlines())}


# The two forms of a design line in a doc comment: `Design: <design page>.md,
# section 11.3.` and `Design NNN, "<section name>".`
DESIGN = [re.compile(r'Design:\s*(.+?)(?:\n\S+:|\Z)', re.S),
          re.compile(r'(Design\s+\d{3},?\s+"[^"]+")', re.S)]
# Constants that Lean makes for an inductive type or a `simp` lemma.
MADE = {'ctorIdx', 'ctorElim', 'ctorElimType', 'noConfusion', 'noConfusionType', 'congr_simp',
        'casesOn', 'recOn', 'below', 'brecOn', 'binductionOn', 'ibelow', 'sizeOf', 'toCtorIdx',
        'ofNat', 'ofNat_ctorIdx', 'decEq', 'repr'}


# `Design: none (helper of T1_reach).`: no design text backs the declaration.
HELPER = re.compile(r'none \((helper of .+)\)')


def design_of(item):
    for pattern in DESIGN:
        match = pattern.search(item.get('doc') or '')
        if match:
            found = ' '.join(match.group(1).split()).rstrip('.')
            helper = HELPER.fullmatch(found)
            return helper.group(1) if helper else found
    return 'no design section'


def shown(item):
    """A declaration written in a file, not one that Lean made. A field of a structure counts
    as its structure."""
    return (not item['aux'] and item['kind'] not in ('recursor', 'constructor')
            and not item.get('parent') and item['name'].rsplit('.', 1)[-1] not in MADE
            # a derived instance (`deriving DecidableEq, Repr`)
            and not any(part.startswith('inst') for part in item['name'].split('.')))


def users_of(constants):
    users = defaultdict(set)
    for name, item in constants.items():
        for used in item['uses']:
            users[used].add(name)
    return users


def seeds(constants, name):
    """NAME and, for an inductive type, its constructors, fields and recursors."""
    found = {name} | {other for other, item in constants.items() if item.get('parent') == name}
    return found


def dependents(constants, users, name):
    """Each theorem that uses `name`, directly or through other declarations, with the
    written declaration next to it on the way (None: it uses `name` directly)."""
    starts = seeds(constants, name)
    parent = {start: None for start in starts}
    queue = deque(starts)
    while queue:
        current = queue.popleft()
        for user in users[current]:
            if user not in parent:
                parent[user] = current
                queue.append(user)
    result = {}
    for node in parent:
        item = constants[node]
        if node in starts or item['kind'] != 'theorem' or not shown(item):
            continue
        via, step = None, parent[node]
        while step is not None and step not in starts:
            if shown(constants[step]):
                via = step
                break
            step = parent[step]
        result[node] = via
    return result


def resolve(constants, query):
    if query in constants:
        return [query]
    return sorted(name for name, item in constants.items()
                  if shown(item) and (name.endswith('.' + query)))


def short(name):
    return name.removeprefix('Talia.')


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('name', nargs='?')
    parser.add_argument('--all', action='store_true')
    parser.add_argument('--lean', default=lean_default(ROOT))
    parser.add_argument('--build', type=Path, help='a folder for the .olean files (default: a temporary one)')
    args = parser.parse_args()
    if bool(args.name) == args.all:
        parser.error('give NAME or --all')
    with tempfile.TemporaryDirectory() as temp:
        build = (args.build or Path(temp)).resolve()
        constants = read_constants(args.lean, build)
    users = users_of(constants)
    if args.all:
        print('| Declaration | Kind | Design section | Theorems that use it |')
        print('| --- | --- | --- | --- |')
        for name in sorted(constants):
            item = constants[name]
            if not shown(item):
                continue
            found = dependents(constants, users, name)
            listed = ', '.join(f'`{short(user)}`' for user in sorted(found)) or 'none'
            print(f'| `{short(name)}` | {item["kind"]} | {design_of(item)} | {listed} |')
        return 0
    matches = resolve(constants, args.name)
    if not matches:
        print(f'{args.name}: no declaration of proofs/Talia has this name')
        return 1
    if len(matches) > 1:
        print(f'{args.name}: several declarations have this name; give one of:')
        for name in matches:
            print(f'  {name}')
        return 1
    name = matches[0]
    found = dependents(constants, users, name)
    item = constants[name]
    print(f'{name} ({item["kind"]}, {item["module"]}; design: {design_of(item)})')
    print(f'{len(found)} theorems use it:')
    for user in sorted(found):
        via = found[user]
        how = 'directly' if via is None else f'through {via}'
        print(f'  {user} ({how}); design: {design_of(constants[user])}')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
