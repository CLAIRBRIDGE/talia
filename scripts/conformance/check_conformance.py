#!/usr/bin/env python3
"""Run a conformance profile with retained logs. release-supplement requires a separate full Nextest run."""

import argparse
from datetime import datetime, timezone
import json
import hashlib
import os
import shutil
from pathlib import Path
import platform
import subprocess
import sys
import time

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.conformance.check_compiled import ROOT, java_default
from scripts.build.native_tools import lean_default


def source_hashes():
    directories = ['src', 'grammar', 'scripts', 'tests', 'proofs', 'examples',
                   'experiments/emitter/src', 'experiments/emitter/fixtures']
    paths = [path for directory in directories for path in (ROOT / directory).rglob('*')
             if path.is_file() and not {'.lake', 'node_modules'}.intersection(path.parts) and path.suffix in
             {'.rs', '.isle', '.pest', '.py', '.ts', '.json', '.tal', '.tla', '.cfg', '.lean', '.toml'}]
    paths.extend(ROOT.glob('experiments/emitter/*.py'))
    paths += [ROOT / name for name in ['scripts/bun.lock', 'justfile', '.gitattributes', '.config/nextest.toml', 'Cargo.toml', 'Cargo.lock', 'build.rs',
              'tests/compiler/contract-compile-cases.txt', 'examples/public/upstream/LICENSE.md',
              'experiments/emitter/Cargo.toml', 'experiments/emitter/Cargo.lock',
              'experiments/emitter/build.rs', 'experiments/emitter/scalar.isle',
              'src/certification/scalar.isle', 'experiments/emitter/rules.isle']]
    return {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest() for path in sorted(set(paths))}


def jar_default():
    return os.environ.get('TALIA_TLC_JAR') or str(ROOT / '.tools/tla2tools-1.7.4.jar')


def steps(profile, out, java, lean, jar=None):
    python = sys.executable
    jar = str(jar or jar_default())

    def script(name, *arguments):
        return [python, name, *map(str, arguments)]

    fast = [
        ('ci-scripts', ['bun', 'scripts/ci/test_scripts.ts']),
        ('rust', ['cargo', 'nextest', 'run', '--release', '--locked', '--offline', '--profile', 'full']),
        ('tooling', [python, '-B', '-m', 'unittest', 'discover', '-s', 'tests/python']),
        ('public-sources', script('scripts/conformance/verify_public_sources.py', '--out', out / 'provenance.json')),
        ('corpus', script('scripts/conformance/validate_compiler_corpus.py', '--out', out / 'corpus')),
    ]
    if profile == 'fast':
        return fast
    expanded = [
        ('syntax', script('scripts/conformance/validate_emitted_syntax.py', out / 'corpus/corpus.json', '--java', java, '--jar', jar, '--out', out / 'syntax')),
        *[(name, script(runner, '--java', java, '--jar', jar, '--out', out / name)) for name, runner in [
            ('contracts', 'scripts/conformance/validate_contracts.py'),
            ('simple', 'scripts/conformance/validate_simple.py'),
            ('jugs', 'scripts/conformance/validate_jugs.py'),
            ('handshake', 'scripts/conformance/validate_handshake.py'),
            ('semantics', 'scripts/conformance/validate_semantics.py'),
            ('choices', 'scripts/conformance/validate_choices.py'),
            ('fragments', 'scripts/conformance/validate_fragments.py')]],
        # Native is the default engine; it must agree with TLC wherever TLC runs.
        ('native-differential', script('scripts/conformance/validate_native_differential.py', '--out', out / 'native-differential')),
        ('symbolic-differential', script('scripts/conformance/validate_symbolic_differential.py', '--simple-timeout', '300', '--out', out / 'symbolic-differential')),
    ]
    if profile == 'expanded':
        return fast + expanded
    release = [
        ('backend-parity', script('scripts/conformance/validate_backend_parity.py', '--java', java, '--jar', jar, '--out', out / 'backend-parity')),
        ('backend-faults', script('scripts/conformance/validate_backend_faults.py', '--java', java, '--jar', jar, '--out', out / 'backend-faults')),
        ('pilot-tests', ['cargo', 'test', '--manifest-path', 'experiments/emitter/Cargo.toml', '--locked', '--offline']),
        ('scalar-certification', script('experiments/emitter/certify.py', '--lean', lean, '--out', out / 'scalar-certification')),
        ('scalar-graphs', script('experiments/emitter/check_pilot_graphs.py', out / 'scalar-certification', '--java', java, '--jar', jar, '--out', out / 'scalar-graphs')),
        ('abstract-proof', script('scripts/lean/check_lean.py', '--lean', lean, '--out', out / 'abstract-proof')),
        ('observed-proof', script('scripts/lean/check_lean_conformance.py', out / 'semantics', '--lean', lean, '--out', out / 'observed-proof')),
        ('build', script('scripts/build/build_compiler.py')),
        ('binary', script('scripts/conformance/validate_binary.py', '--out', out / 'binary')),
    ]
    stages = fast + expanded + release
    if profile == 'release-supplement':
        return [stage for stage in stages if stage[0] != 'rust']
    return stages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--profile', choices=['fast', 'expanded', 'release', 'release-supplement'], default='fast')
    parser.add_argument('--out', type=Path)
    parser.add_argument('--java', default=java_default())
    parser.add_argument('--jar', default=jar_default())
    parser.add_argument('--lean', default=lean_default(ROOT))
    parser.add_argument('--list', action='store_true', help='show stages without running them')
    args = parser.parse_args()
    if not args.list and args.out is None:
        parser.error('--out is required for a run')
    out = (args.out or Path('artifacts/profile-preview')).resolve()
    selected = steps(args.profile, out, args.java, args.lean, args.jar)
    if args.list:
        for name, command in selected:
            print(name + ': ' + ' '.join(command))
        return 0
    if args.profile != 'release-supplement' and shutil.which('cargo-nextest') is None:
        parser.error('cargo-nextest is required for isolated Rust tests')
    out.mkdir(parents=True, exist_ok=False)
    report = {'format': 1, 'profile': args.profile, 'started_at': datetime.now(timezone.utc).isoformat(),
              'host': {'system': platform.system(), 'machine': platform.machine()},
              'scope': ('Supplement only. Full Rust Nextest results required separately.'
                        if args.profile == 'release-supplement' else 'Conformance on this host only.'),
              'input_sha256': source_hashes(), 'inputs_unchanged': None,
              'passed': False, 'steps': [], 'unrun': [name for name, _ in selected]}
    for name, command in selected:
        start = time.monotonic()
        print(f'{name}: running', flush=True)
        log = out / (name + '.log')
        with log.open('wb') as stream:
            try:
                env = os.environ.copy()
                java_parent = Path(args.java).parent
                if str(java_parent) not in ('', '.'):
                    env['PATH'] = str(java_parent) + os.pathsep + env.get('PATH', '')
                env['TALIA_TLC_JAR'] = str(args.jar)
                if name == 'rust':
                    env.setdefault('RUST_MIN_STACK', '16777216')
                code = subprocess.run(command, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT, timeout=1800).returncode
                reason = None
            except (OSError, subprocess.TimeoutExpired) as error:
                code, reason = None, str(error)
        report['steps'].append({'name': name, 'command': command, 'returncode': code,
                                'reason': reason, 'seconds': round(time.monotonic() - start, 3), 'log': str(log)})
        report['unrun'].remove(name)
        report['passed'] = not report['unrun'] and all(step['returncode'] == 0 for step in report['steps'])
        if not report['unrun']:
            report['inputs_unchanged'] = report['input_sha256'] == source_hashes()
            report['passed'] &= report['inputs_unchanged']
        (out / 'profile.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
        print(f'{name}: {"PASS" if code == 0 else "FAIL"} ({log})', flush=True)
        if code != 0:
            return 1
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
