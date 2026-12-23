#!/usr/bin/env python3
"""Conformance gate for the scalar backend and its direct Lean JSON loader."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.build.native_tools import cargo_binary, executable_name, lean_default
from scripts.conformance.validate_backend_faults import (
    create_fresh_out_dir, latest_build_mtime_ns, prune_temp_enabled,
    remove_owned_dir, require_unique_binary, write_fresh_source)

ROOT = Path(__file__).resolve().parents[2]
EXPERIMENT = Path(__file__).resolve().parent
CASES = [
    ('swap_preserve', EXPERIMENT / 'fixtures/swap-preserve.tal'),
    ('partial', ROOT / 'tests/compiler/fixtures/valid/partial-update.tal'),
    ('integer_swap', ROOT / 'tests/compiler/fixtures/valid/swap.tal'),
    ('keep_all', EXPERIMENT / 'fixtures/keep-all.tal'),
    ('literal_read', EXPERIMENT / 'fixtures/literal-and-read.tal'),
]
LARGE_INTEGER = EXPERIMENT / 'fixtures/large-integer.tal'
UNSUPPORTED = [
    ('guarded', ROOT / 'tests/compiler/fixtures/valid/guarded-choice.tal', '4:3: guard statement'),
    ('computed', EXPERIMENT / 'fixtures/computed-rhs.tal', '4:24: binary `+` expression'),
    ('uniform', ROOT / 'tests/compiler/fixtures/valid/forward-uniform-domain.tal', '2:8: uniform map initialization'),
]
MUTATIONS = [
    ('drop_preservation', 'src/certification/scalar.isle', '(unchanged name)', '(equal (before name) (before name))'),
    ('discard_rhs', 'src/certification/scalar.isle', '(equal (after name) (lower_rhs rhs))', '(equal (after name) (before name))'),
    ('unprimed_helper', 'src/certification/scalar_isle.rs', 'self.term(Term::After(name))', 'self.term(Term::Before(name))'),
]


def run(command, log, timeout=360, **kwargs):
    result = subprocess.run(command, capture_output=True, text=True, timeout=timeout, **kwargs, encoding='utf-8')
    log.write_text(result.stdout + result.stderr, encoding='utf-8')
    return result


def dev_cargo_env():
    env = os.environ.copy()
    env.setdefault('CARGO_PROFILE_DEV_DEBUG', '0')
    env['CARGO_INCREMENTAL'] = '1'
    return env


def build(project, target, log):
    result = run(['cargo', 'build', '--manifest-path', str(project / 'Cargo.toml'),
                  '--target-dir', str(target), '--locked', '--offline'], log, cwd=ROOT, env=dev_cargo_env())
    if result.returncode:
        raise ValueError(f'compiler build failed: {log}')
    return cargo_binary(project, 'talia-emitter-eval', target=target)


def build_main(project, target, log):
    result = run(['cargo', 'build', '--manifest-path', str(project / 'Cargo.toml'),
                  '--target-dir', str(target), '--locked', '--offline', '--bin', 'talia'],
                 log, timeout=360, cwd=project, env=dev_cargo_env())
    if result.returncode:
        raise ValueError(f'main compiler build failed: {log}')
    return cargo_binary(project, 'talia', target=target)


def check(binary, source, destination, lean, should_accept):
    destination.mkdir(parents=True, exist_ok=False)
    frozen = destination / executable_name('compiler')
    shutil.copy2(binary, frozen)
    ir = destination / 'actual-ir.json'
    exported = run([str(frozen), 'ir', str(source), str(ir)], destination / 'ir.log', cwd=ROOT)
    if exported.returncode:
        raise ValueError(f'IR production failed, not a proof result: {destination}')
    build = destination / 'build'
    result = run([str(frozen), 'compile', 'scalar', str(source), str(build), '--certify', '--lean', str(lean)],
                 destination / 'compile.log', cwd=ROOT)
    output = result.stdout + result.stderr
    if should_accept:
        matched = result.returncode == 0
        if matched:
            model = (build / 'Model.json').read_bytes()
            checked = (build / 'certificate/packet.json').read_bytes()
            report = json.loads((build / 'certificate/report.json').read_text(encoding='utf-8'))
            matched = model == checked == ir.read_bytes() and report['ir_sha256'] == hashlib.sha256(model).hexdigest()
            proof_log = (build / 'certificate/CheckScalar.log').read_text(encoding='utf-8')
            matched &= 'sorryAx' not in proof_log and 'preserves_all_states' in proof_log
    else:
        matched = result.returncode == 2 and not build.exists() and 'decide' in output and 'false' in output.lower()
    print(f'{destination.name}: {"PASS" if matched else "FAIL"}', flush=True)
    return {'name': destination.name, 'expected': 'accepted' if should_accept else 'semantic certificate rejection',
            'returncode': result.returncode, 'matched': bool(matched),
            'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
            'binary_sha256': hashlib.sha256(frozen.read_bytes()).hexdigest(),
            'ir_sha256': hashlib.sha256(ir.read_bytes()).hexdigest()}


def check_main(binary, exporter, source, destination, lean, should_accept):
    destination.mkdir(parents=True, exist_ok=False)
    frozen = destination / executable_name('talia')
    shutil.copy2(binary, frozen)
    ir = destination / 'actual-ir.json'
    exported = run([str(exporter), 'ir', str(source), str(ir)], destination / 'ir.log', cwd=ROOT)
    if exported.returncode or not isinstance(json.loads(ir.read_text(encoding='utf-8')), dict):
        raise ValueError(f'main-path IR production failed, not a proof result: {destination}')
    build_dir = destination / 'build'
    environment = dict(os.environ, TALIA_LEAN=str(lean))
    result = run([str(frozen), 'compile', str(source), '--out', str(build_dir), '--certify-translation'],
                 destination / 'compile.log', cwd=ROOT, env=environment)
    output = result.stdout + result.stderr
    if should_accept:
        matched = result.returncode == 0
        if matched:
            packet = (build_dir / 'certificate/packet.json').read_bytes()
            manifest = json.loads((build_dir / 'certificate/manifest.json').read_text(encoding='utf-8'))
            matched = packet == ir.read_bytes() and manifest['packet_sha256'] == hashlib.sha256(packet).hexdigest()
            matched &= manifest['source_hashes'][str(source)] == hashlib.sha256(source.read_bytes()).hexdigest()
    else:
        matched = result.returncode == 2 and not build_dir.exists() and 'decide' in output and 'false' in output.lower()
    print(f'{destination.name}: {"PASS" if matched else "FAIL"}', flush=True)
    return {'name': destination.name, 'expected': 'accepted' if should_accept else 'semantic certificate rejection',
            'returncode': result.returncode, 'matched': bool(matched),
            'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
            'binary_sha256': hashlib.sha256(frozen.read_bytes()).hexdigest(),
            'ir_sha256': hashlib.sha256(ir.read_bytes()).hexdigest()}


def corrupt_ir(binary, original, out, lean):
    names = ['format_boolean', 'missing_state', 'undeclared_read', 'invalid_identifier', 'unknown_constructor', 'malformed_json']

    def run_case(name):
        data = json.loads(json.dumps(original))
        if name == 'format_boolean':
            data['format'] = True
        elif name == 'missing_state':
            data['input'].pop()
        elif name == 'undeclared_read':
            data['input'][0]['rhs'] = {'read': len(data['state_names'])}
        elif name == 'invalid_identifier':
            data['state_names'][0] = 'x\nASSUME FALSE'
        elif name == 'unknown_constructor':
            data['output'] = {'invented': 0}
        path = out / f'wire-{name}.json'
        path.write_text('{' if name == 'malformed_json' else json.dumps(data), encoding='utf-8')
        destination = out / f'wire-{name}-certificate'
        result = run([str(binary), 'certify-ir', str(path), str(destination), '--lean', str(lean)],
                     out / f'wire-{name}.log', cwd=ROOT)
        return {'name': name, 'rejected_without_output': result.returncode == 2 and not destination.exists()}

    with ThreadPoolExecutor(max_workers=min(len(names), os.cpu_count() or 1)) as pool:
        return list(pool.map(run_case, names))


def verify_fixtures():
    for _, source, *_ in [*CASES, ('large_integer', LARGE_INTEGER), *UNSUPPORTED]:
        if not source.is_file():
            raise FileNotFoundError(source)


def check_unsupported(binary, out):
    checks = []
    for name, source, diagnostic in UNSUPPORTED:
        destination = out / f'unsupported-{name}'
        result = run([str(binary), 'compile', 'scalar', str(source), str(destination)],
                     out / f'unsupported-{name}.log', cwd=ROOT)
        rejected = (result.returncode == 2 and not destination.exists()
                    and f'  {source}:{diagnostic}' in result.stderr.splitlines())
        checks.append({'name': name, 'diagnostic': diagnostic, 'rejected_without_output': rejected})
    return checks


def stage_isolated_project(root, destination):
    shutil.copytree(root, destination, symlinks=True, ignore=shutil.ignore_patterns(
        '.git', '.tools', '.lake', 'artifacts', 'design', 'mise.toml', 'node_modules',
        'perf', 'serve-ui', 'site', 'target', 'target-lane', 'vendor', '__pycache__'))
    (destination / 'vendor').symlink_to(root / 'vendor')


def run_main_mutations(root, project, mutant_target, main_binary, exporter, source, out, lean, *,
                       mutations=MUTATIONS, build=build_main, check_fn=check_main):
    built_target_binary = cargo_binary(project, 'talia', target=mutant_target)
    floor_ns = max(
        latest_build_mtime_ns(mutant_target, main_binary),
        latest_build_mtime_ns(mutant_target, built_target_binary),
    )
    seen_binaries = {hashlib.sha256(main_binary.read_bytes()).hexdigest(): 'control'}
    records = []
    for name, file, before, after in mutations:
        path = project / file
        pristine = (root / file).read_bytes()
        if path.read_bytes() != pristine:
            raise ValueError(f'isolated project drifted before mutation: {name}')
        contents = pristine.decode('utf-8')
        if contents.count(before) != 1:
            raise ValueError(f'mutation is no longer unique: {name}')
        try:
            mutated_bytes = contents.replace(before, after).encode('utf-8')
            floor_ns = write_fresh_source(path, mutated_bytes, floor_ns)
            mutant = build(project, mutant_target, out / f'{name}-build.log')
            floor_ns = max(floor_ns, latest_build_mtime_ns(mutant_target, mutant))
            mutant_sha256 = hashlib.sha256(mutant.read_bytes()).hexdigest()
            require_unique_binary(name, mutant_sha256, seen_binaries)
            records.append(check_fn(mutant, exporter, source, out / name, lean, False))
        finally:
            floor_ns = max(floor_ns, latest_build_mtime_ns(mutant_target, built_target_binary))
            floor_ns = write_fresh_source(path, pristine, floor_ns)
    return records


def cleanup_scalar_target(mutant_target, out, passed, *, prune=False):
    if prune and passed:
        remove_owned_dir(mutant_target, out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--lean', default=lean_default(ROOT))
    args = parser.parse_args()
    verify_fixtures()
    executable = shutil.which(args.lean)
    if executable is None:
        raise ValueError(f'Lean executable not found: {args.lean}')
    lean = Path(executable).absolute()  # Keep an elan proxy's basename; do not resolve symlinks.
    out = create_fresh_out_dir(args.out)
    prune = prune_temp_enabled()
    version = run([str(lean), '--version'], out / 'version.log').stdout.strip()
    if not re.search(r'\bversion 4\.24\.0\b', version):
        raise ValueError('expected pinned Lean 4.24.0')
    for source in (ROOT / 'proofs/translation').glob('*.lean'):
        if re.search(r'\b(sorry|admit|axiom|native_decide)\b', source.read_text(encoding='utf-8')):
            raise ValueError(f'proof escape hatch in {source}')
    binary = build(EXPERIMENT, EXPERIMENT / 'target', out / 'build.log')
    project = out / 'mutant-project'
    stage_isolated_project(ROOT, project)
    mutant_target = out / 'main-target'
    main_binary = build_main(project, mutant_target, out / 'main-build.log')
    workers = min(8, os.cpu_count() or 1)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        case_futures = [pool.submit(check, binary, source, out / name, lean, True) for name, source in CASES]
        # The integer IR no longer narrows through the comparison library's i64 AST.
        large_future = pool.submit(check, binary, LARGE_INTEGER, out / 'large_integer', lean, True)
        main_future = pool.submit(check_main, main_binary, binary, CASES[0][1], out / 'main_cli', lean, True)
        records = [future.result() for future in case_futures]
        large = large_future.result()
        records.append(main_future.result())
    records.extend(run_main_mutations(
        ROOT, project, mutant_target, main_binary, binary, CASES[0][1], out, lean))
    unsupported_checks = check_unsupported(binary, out)
    original = json.loads((out / 'swap_preserve/actual-ir.json').read_text(encoding='utf-8'))
    wire_checks = corrupt_ir(binary, original, out, lean)
    hashes = {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
              for directory in [EXPERIMENT / 'src', ROOT / 'src', ROOT / 'grammar', ROOT / 'proofs/translation']
              for path in directory.rglob('*') if path.is_file()}
    for path in [Path(__file__), ROOT / 'src/certification/scalar.isle', EXPERIMENT / 'rules.isle', EXPERIMENT / 'build.rs',
                 EXPERIMENT / 'Cargo.toml', EXPERIMENT / 'Cargo.lock', ROOT / 'Cargo.lock']:
        hashes[str(path.relative_to(ROOT))] = hashlib.sha256(path.read_bytes()).hexdigest()
    report = {'passed': all(record['matched'] for record in records) and large['matched'] and
              all(check['rejected_without_output'] for check in unsupported_checks + wire_checks),
              'lean': version, 'checks': records, 'large_integer': large,
              'unsupported_checks': unsupported_checks, 'wire_checks': wire_checks,
              'theorem_scope': 'Every accepted scalar source/target IR pair denotes the same transition relation for all before/after states.',
              'trusted_boundary': 'Source AST-to-IR extraction, standard JSON decoding and typed quotation, Lean kernel/toolchain, and text printing. No target-to-witness conversion or Python Lean-data code generation.',
              'input_sha256': hashes}
    (out / 'certification.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    cleanup_scalar_target(mutant_target, out, report['passed'], prune=prune)
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
