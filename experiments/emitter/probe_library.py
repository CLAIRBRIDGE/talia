#!/usr/bin/env python3
"""Audit the reusable TLA+ AST/printer against canonical modules and official SANY."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.conformance.check_compiled import java_default, verify_jar
from scripts.build.native_tools import cargo_binary

BINARY = cargo_binary(Path(__file__).resolve().parent, 'talia-emitter-eval')


def sany(source, directory, java, jar):
    directory.mkdir(parents=True, exist_ok=False)
    temporary = directory / 'tmp'
    temporary.mkdir()
    result = subprocess.run([java, f'-Djava.io.tmpdir={temporary}', '-cp', str(jar),
                             'tla2sany.SANY', str(source)], cwd=directory,
                            capture_output=True, text=True, timeout=30, encoding='utf-8')
    output = result.stdout + result.stderr
    (directory / 'sany.log').write_text(output, encoding='utf-8')
    errors = re.search(r'(?:Parse|Lexical|Semantic|Fatal) errors?|\*\*\* (?:Errors|Abort)|Exception|Parsing or semantic analysis failed', output, re.I)
    # SANY can exit zero after rejecting a module. Require its semantic stage and no diagnostics.
    return {'accepted': result.returncode == 0 and 'Semantic processing of module Model' in output and not errors,
            'returncode': result.returncode, 'log': str(directory / 'sany.log')}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    jar, java = ROOT / '.tools/tla2tools-1.7.4.jar', java_default()
    verify_jar(jar)
    corpus = json.loads(args.corpus.read_text(encoding='utf-8'))
    records = []
    for index, case in enumerate(corpus['cases']):
        if case['outcome'] != 'accept':
            continue
        original = args.corpus.resolve().parent / f'{index:03}-build/Model.tla'
        destination = out / f'corpus-{index:03}'
        destination.mkdir()
        output = destination / 'Model.tla'
        reprint = subprocess.run([str(BINARY), 'reprint', str(original), str(output)], capture_output=True, text=True, encoding='utf-8')
        record = {'sources': case['sources'], 'parsed': reprint.returncode == 0, 'diagnostic': reprint.stderr}
        if reprint.returncode == 0:
            record['sany'] = sany(output, destination / 'sany', java, jar)
            if not record['sany']['accepted']:
                record['original_sany'] = sany(original, destination / 'sany-original', java, jar)
        records.append(record)
    probes = {
        'large_integer': 'Huge == 9223372036854775808',
        'escaped_newline': r'Label == "one\ntwo"',
        'mixed_conjunction_choice': "Next == (x' = TRUE /\\ UNCHANGED y) \\/ (UNCHANGED x /\\ y' = TRUE)",
    }
    boundaries = []
    for name, definition in probes.items():
        destination = out / name
        destination.mkdir()
        original = destination / 'original/Model.tla'
        original.parent.mkdir()
        original.write_text('---- MODULE Model ----\nVARIABLES x, y\n' + definition + '\n====\n', encoding='utf-8')
        before = sany(original, destination / 'sany-original', java, jar)
        output = destination / 'printed/Model.tla'
        output.parent.mkdir()
        reprint = subprocess.run([str(BINARY), 'reprint', str(original), str(output)], capture_output=True, text=True, encoding='utf-8')
        record = {'probe': name, 'original_sany': before, 'parsed': reprint.returncode == 0, 'diagnostic': reprint.stderr}
        if reprint.returncode == 0:
            record['printed_sany'] = sany(output, destination / 'sany-printed', java, jar)
        boundaries.append(record)
    report = {'library': 'tla-syntax 0.2.0', 'corpus': records, 'boundaries': boundaries,
              'scope': 'Parsing canonical outputs and official SANY acceptance of reprinted output; acceptance alone does not establish semantic equivalence.'}
    (out / 'library.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(f'Corpus: {sum(record["parsed"] for record in records)}/{len(records)} parsed; '
          f'{sum(record.get("sany", {}).get("accepted", False) for record in records)}/{len(records)} reprints accepted by SANY')
    for record in boundaries:
        print(record['probe'], 'original', record['original_sany']['accepted'], 'parsed', record['parsed'],
              'printed', record.get('printed_sany', {}).get('accepted'))
    return 0 if all(record['original_sany']['accepted'] for record in boundaries) else 1


if __name__ == '__main__':
    raise SystemExit(main())
