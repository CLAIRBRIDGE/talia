#!/usr/bin/env python3
"""Smoke-test the standalone binary from an empty cwd with only system tools on PATH."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import shutil

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.build.compiler_driver import prepare, compile_sources
from scripts.build.native_tools import executable_name

ROOT = Path(__file__).resolve().parents[2]


def workspace_version():
    result = subprocess.run(
        ['cargo', 'metadata', '--locked', '--offline', '--no-deps', '--format-version', '1'],
        cwd=ROOT, check=True, text=True, capture_output=True)
    metadata = json.loads(result.stdout)
    members = set(metadata['workspace_members'])
    packages = [package for package in metadata['packages']
                if package['id'] in members and package['name'] == 'talia']
    if len(packages) != 1:
        raise ValueError(f'expected one talia workspace package, found {len(packages)}')
    return packages[0]['version']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', type=Path, default=ROOT / 'dist' / executable_name('talia'))
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--skip-debug-compare', action='store_true')
    args = parser.parse_args()
    binary, out = args.binary.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    original_binary = binary
    relocated = out / 'relocated compiler'
    relocated.mkdir()
    binary = relocated / executable_name('talia')
    shutil.copy2(original_binary, binary)
    cwd = out / 'empty working directory 模型'
    cwd.mkdir()
    environment = dict(os.environ, PATH='')
    sources = [str(ROOT / 'examples/public/drafts/simple-execution.tal')]
    records = []

    def run(arguments, expected_code=0, message=None):
        result = subprocess.run([str(binary), *arguments], cwd=cwd, env=environment,
                                capture_output=True, text=True, timeout=30, encoding='utf-8')
        output = result.stdout + result.stderr
        passed = result.returncode == expected_code and (message is None or message in output)
        records.append({'arguments': arguments, 'returncode': result.returncode,
                        'output': output, 'passed': passed})
        if not passed:
            raise ValueError(f'binary smoke check failed: {arguments}: {output}')

    version = workspace_version()
    run(['--version'], message=f'Talia {version} ')
    run(['--help'], message='Compile emits TLA+')
    run(['validate', *sources], message='12 checking jobs')
    build = out / 'binary-build'
    run(['compile', *sources, '--out', str(build)], message='12 checking jobs')
    original = {path.name: path.read_bytes() for path in build.iterdir()}
    run(['compile', *sources, '--out', str(build)], expected_code=2)
    if original != {path.name: path.read_bytes() for path in build.iterdir()}:
        raise ValueError('refusing an existing directory changed its artifacts')
    invalid = ROOT / 'tests/compiler/fixtures/invalid/duplicate-write.tal'
    rejected = out / 'invalid-build'
    run(['compile', str(invalid), '--out', str(rejected)], expected_code=2, message='overlapping updates')
    if rejected.exists():
        raise ValueError('invalid source created an output directory')

    unicode_source = cwd / '模型 source.tal'
    fixture = ROOT / 'tests/fixtures/contracts/equivalent_map_forms.tal'
    unicode_source.write_bytes(fixture.read_bytes().replace(b'\n', b'\r\n'))
    unicode_build = out / 'Unicode source build'
    run(['validate', str(unicode_source)], message='7 checking jobs')
    run(['compile', str(unicode_source), '--out', str(unicode_build)], message='7 checking jobs')
    metadata = json.loads((unicode_build / 'manifest.json').read_text(encoding='utf-8'))
    if any(declaration['source']['file'] != str(unicode_source) for declaration in metadata['declarations']):
        raise ValueError('Unicode/CRLF source lost its authored filename')

    if args.skip_debug_compare:
        comparison = 'skipped (--skip-debug-compare)'
    else:
        # Debug/release agreement checks packaging; semantic oracles live in the TLC runners.
        prepare()
        baseline = compile_sources(sources, out / 'debug-build')
        reference = {path.name: path.read_bytes() for path in baseline.iterdir()}
        if original.keys() != reference.keys():
            raise ValueError('binary artifact file lists differ from the debug build')
        for name in original:
            equal = json.loads(original[name]) == json.loads(reference[name]) if name.endswith('.json') else original[name] == reference[name]
            if not equal:
                raise ValueError(f'binary artifact differs from debug build: {name}')
        comparison = 'native debug/release packaging consistency'
    report = {'binary': str(original_binary), 'relocated_binary': str(binary), 'binary_sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
              'size_bytes': binary.stat().st_size, 'runtime_path': environment['PATH'],
              'comparison': comparison, 'checks': records}
    if not args.skip_debug_compare:
        report['tla_configs_byte_identical'] = True
        report['manifest_values_identical'] = True
    report['passed'] = True
    (out / 'binary.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(f'Standalone binary smoke checks PASS: {out / "binary.json"}')


if __name__ == '__main__':
    main()
