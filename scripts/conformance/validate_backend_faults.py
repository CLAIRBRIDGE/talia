#!/usr/bin/env python3
"""Compile deliberately wrong backends and require specific rejection evidence."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import queue
import shutil
import subprocess
import sys
import threading
import time

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.conformance.check_compiled import ROOT, classify, java_default, run_tlc, verify_jar
from scripts.build.native_tools import cargo_binary, executable_name

@dataclass(frozen=True)
class Mutation:
    name: str
    path: str
    before: str
    after: str
    source: str
    property: str | None
    scenario: str | None
    outcome: str | None
    text: str | None = None
    check: str = 'tlc'
    mutant_expected: str | None = None
    declaration: str | None = None
    correct_line: int | None = None
    mutant_line: int | None = None
    control_outcome: str | None = None
    control_returncode: int | None = None
    control_text: str | None = None


# Every control compiles an isolated, deliberately wrong compiler. Most then
# require a specific TLC outcome. ``compile_error`` requires the compiler's own
# structural validator to reject the wrong IR, ``expectation`` requires both a
# wrong planned expectation and the corresponding TLC mismatch, and
# ``declaration_source`` checks authored provenance in the emitted manifest.
MUTATIONS = [
    Mutation('drop_preservation', 'src/backend/rules.isle',
             '(unchanged (name state))', '(equal (name state) (name state))',
             'tests/compiler/fixtures/valid/partial-update.tal', '<structural>', None,
             'Error', 'Successor state is not completely specified'),
    Mutation('lose_false_equivalence', 'src/backend/rules.isle',
             '(or (and (lower a) (lower b))\n          (and (not (lower a)) (not (lower b))))',
             '(and (lower a) (lower b))',
             'tests/fixtures/contracts/bool_reflexive.tal', 'reflexive', None,
             'Counterexample'),
    Mutation('primed_read', 'src/backend/rules.isle',
             '(rule (lower_expr (Expr.Name symbol)) (name symbol))',
             '(rule (lower_expr (Expr.Name symbol)) (prime symbol))',
             'tests/compiler/fixtures/valid/swap.tal', None, None, None,
             'reads primed state', check='compile_error'),
    # Guards: a dropped guard enables the blocked branch.
    Mutation('drop_guard', 'src/backend/rules.isle',
             '(action_guard (lower condition) (lower_body body))', '(lower_body body)',
             'tests/fixtures/contracts/branch_guard.tal', 'changed', None, 'Witness'),
    # Choice: alternatives conjoined instead of chosen lose the single-write states.
    Mutation('choice_as_conjunction', 'src/backend/rules.isle',
             '(rule (lower_action (Action.Choice bodies)) (disjoin (lower_bodies bodies)))',
             '(rule (lower_action (Action.Choice bodies)) (conjoin (lower_bodies bodies)))',
             'tests/fixtures/contracts/choice_updates.tal', 'only_left', None, 'Deadlock'),
    # Choice: a bound choice taken for every element at once has no successor.
    Mutation('bound_choice_as_all', 'src/backend/rules.isle',
             '(rule (lower_action (Action.Bound binder source body)) (any binder (choice_domain source) (lower_body body)))',
             '(rule (lower_action (Action.Bound binder source body)) (all binder (choice_domain source) (lower_body body)))',
             'tests/fixtures/contracts/set_library.tal', 'chooses_everything', None, 'Unreachable'),
    # Fixed-domain maps: without the check, the write extends the fixed domain with key 1.
    Mutation('skip_domain_check', 'src/backend/lower/constructors/updates.rs',
             'checks.push(self.assertion(valid, message));', 'let _ = (valid, message);',
             'tests/fixtures/mutations/fixed_domain_write.tal', 'unchecked_write_extends_fixed_domain', 'main',
             'Witness', control_outcome='Error', control_returncode=14,
             control_text='{source}:11:5: indexed update is outside the fixed domain'),
    # Overlapping writes: an unchecked dynamic overlap lets the later write win.
    Mutation('skip_overlap_check', 'src/backend/lower/constructors/updates.rs',
             'checks.push(self.assertion(distinct, message));', 'let _ = (distinct, message);',
             'tests/fixtures/mutations/overlapping_write.tal', 'later_write_wins', 'main',
             'Witness', control_outcome='Error', control_returncode=14,
             control_text='{source}:7:5: indexed update targets overlap; first write at {source}:6:5'),
    # Fixed and dynamic maps: map.insert that keeps the old domain never grows the map.
    Mutation('insert_keeps_domain', 'src/backend/lower/constructors/updates.rs',
             '''if self.apalache {
            let domain = self.domain(source);
            let singleton = self.singleton(key);
            let domain = self.union(domain, singleton);''',
             '''if true {
            let domain = self.domain(source);''',
             'tests/fixtures/contracts/dynamic_map_growth.tal', 'both', None, 'Unreachable'),
    # Sets: reversed difference operands.
    Mutation('reversed_difference', 'src/backend/rules.isle',
             '(rule (lower_expr (Expr.SetDifference left right)) (difference (lower left) (lower right)))',
             '(rule (lower_expr (Expr.SetDifference left right)) (difference (lower right) (lower left)))',
             'tests/fixtures/contracts/set_library.tal', 'difference_works', None,
             'Error', 'The invariant of def_difference_works is equal to FALSE'),
    # Operators: reversed implication.
    Mutation('reversed_implication', 'src/backend/rules.isle',
             '(rule (lower_expr (Expr.Implies left right)) (implies (lower left) (lower right)))',
             '(rule (lower_expr (Expr.Implies left right)) (implies (lower right) (lower left)))',
             'tests/fixtures/contracts/case_forms.tal', 'done_turns_off', None, 'Counterexample'),
    # Enums: constructor values that lose their owning type no longer match it.
    Mutation('enum_label_dropped', 'src/backend/rules.isle',
             '(rule (lower_expr (Expr.Enumeration owner variant)) (enum_value owner variant))',
             '(rule (lower_expr (Expr.Enumeration owner variant)) (string variant))',
             'tests/fixtures/contracts/case_forms.tal', 'rank_matches_phase', 'main',
             'Counterexample', 'Invariant def_rank_matches_phase is violated by the initial state',
             control_outcome='Holds', control_returncode=0),
    # Fairness: weak fairness dropped from the spec.
    Mutation('drop_weak_fairness', 'src/backend/rules.isle',
             '(rule (fairness (Fairness.Weak) frame action) (weak_fair frame action))',
             '(rule (fairness (Fairness.Weak) frame action) (truth))',
             'tests/fixtures/contracts/env_fairness.tal', 'eventually_ready', 'main',
             'Counterexample'),
    # Fairness: strong fairness weakened to weak fairness.
    Mutation('strong_as_weak', 'src/backend/rules.isle',
             '(rule (fairness (Fairness.Strong) frame action) (strong_fair frame action))',
             '(rule (fairness (Fairness.Strong) frame action) (weak_fair frame action))',
             'tests/fixtures/contracts/strong_fairness.tal', 'eventually_taken', 'strong',
             'Counterexample'),

    # Controls for the fourteen formerly uncovered mutation cells.
    Mutation('init_as_next', 'src/backend/resolve/actions.rs',
             'self.updates(&updates, Phase::Initial, env, origin, true)?',
             'self.updates(&updates, Phase::Next, env, origin, true)?',
             'tests/fixtures/contracts/empty_collections.tal', None, None, None,
             'typed IR: invalid uniform initialization', check='compile_error'),
    Mutation('drop_assumption', 'src/backend/lower/module.rs',
             'source::DefinitionKind::Assume(_) => (vec![], c.assumption(checked, definition), true)',
             'source::DefinitionKind::Assume(_) => (vec![], c.assumption(checked, definition), false)',
             'tests/fixtures/contracts/false_assumption.tal', '<structural>', 'invalid', 'Holds'),
    Mutation('drop_spec_stuttering', 'src/backend/rules.isle',
             '(always (stutter (name next) (name frame)))',
             '(always (name next))',
             'examples/public/drafts/handshake.tal', 'eventually_consumer', 'main', 'Error',
             '[] followed by action not of form [A]_v'),
    Mutation('reach_expected_as_holds', 'src/plan/property_jobs.rs',
             'let mut expectation = if kind == "reach" {\n        Outcome::Witness',
             'let mut expectation = if kind == "reach" {\n        Outcome::Holds',
             'tests/fixtures/contracts/fragment_updates.tal', 'all_true', 'main', 'Witness',
             check='expectation', mutant_expected='Holds'),
    Mutation('drop_function_parameters', 'src/backend/lower/module.rs',
             '(parameters.clone(), value, false)\n            }\n            source::DefinitionKind::Action',
             '(vec![], value, false)\n            }\n            source::DefinitionKind::Action',
             'tests/fixtures/contracts/range_function_argument_holds.tal', '<structural>', 'main', 'Error',
             'The operator def_bump requires 0 arguments.'),
    Mutation('ignore_parameter_scope', 'src/backend/resolve/declarations.rs',
             'scope.insert(arg.name.clone(), id);',
             'scope.insert(arg.name.clone(), self.globals.get(self.checked.binding_name(&arg.name)).copied().unwrap_or(id));',
             'tests/fixtures/mutations/shadowing.tal', 'parameter_shadows_global', 'main',
             'Counterexample'),
    Mutation('erase_string_literals', 'src/backend/resolve/expression.rs',
             'ExprKind::Literal(Literal::String(v.clone()))',
             'ExprKind::Literal(Literal::String(String::new()))',
             'tests/fixtures/contracts/string_values.tal', 'text', 'latin1', 'Counterexample'),
    Mutation('collapse_source_origins', 'src/backend/lower/module.rs',
             'origin: s.origin.clone(),', 'origin: source.symbols[0].origin.clone(),',
             'tests/compiler/fixtures/valid/named-action.tal', None, None, None,
             check='declaration_source', declaration='announce', correct_line=3, mutant_line=1),
    Mutation('drop_update_fragments', 'src/backend/resolve/actions.rs',
             'body = self.compose_actions(body, fragment)?;', 'let _ = fragment;',
             'tests/fixtures/contracts/fragment_updates.tal', 'all_true', 'main', 'Unreachable'),
    Mutation('record_field_returns_record', 'src/backend/lower/special_records.rs',
             'self.node(tla::Kind::Field(value, field))', 'value',
             'tests/fixtures/contracts/records.tal', 'constructed', 'main', 'Error',
             'Attempted to apply the operator ~ to a non-boolean\n(a record)'),
    Mutation('list_append_prepends', 'src/backend/lower/special_lists.rs',
             '''let function = self.node(tla::Kind::Builtin(tla::Builtin::Append));
                let values = arguments
                    .into_iter()
                    .map(|argument| self.expression(argument))
                    .collect();
                self.node(tla::Kind::Call(function, values))''',
             '''let values = arguments
                    .into_iter()
                    .map(|argument| self.expression(argument))
                    .collect::<Vec<_>>();
                let singleton = self.node(tla::Kind::Tuple(vec![values[1]]));
                self.node(tla::Kind::Binary(tla::Binary::Concat, singleton, values[0]))''',
             'tests/fixtures/contracts/lists.tal', 'operations', 'main', 'Error',
             'The invariant of def_operations is equal to FALSE'),
    Mutation('drop_init_choice_continuation', 'src/backend/resolve/actions.rs',
             'continued.extend_from_slice(rest);', 'let _ = rest;',
             'tests/fixtures/contracts/init_choice.tal', None, None, None,
             'typed IR: incomplete state slot plan', check='compile_error'),
    Mutation('enforce_allowed_deadlock', 'src/plan/jobs.rs',
             'base.push_str("CHECK_DEADLOCK FALSE\\n");', 'let _ = &mut base;',
             'tests/fixtures/contracts/allow_deadlock.tal', 'boolean_done', 'main', 'Deadlock'),
    Mutation('ignore_spec_expectation', 'src/plan/property_jobs.rs',
             '''if annotation.targets.iter().any(|name| name == &d.name) {
            expectation = annotation.outcome.clone();
        }''',
             '''if false && annotation.targets.iter().any(|name| name == &d.name) {
            expectation = annotation.outcome.clone();
        }''',
             'tests/fixtures/contracts/shadowing.tal', 'state_count_read', 'main', 'Unreachable',
             check='expectation', mutant_expected='Witness'),
]

V1_104_MUTATIONS = frozenset({
    'init_as_next',
    'drop_assumption',
    'drop_spec_stuttering',
    'reach_expected_as_holds',
    'drop_function_parameters',
    'ignore_parameter_scope',
    'erase_string_literals',
    'collapse_source_origins',
    'drop_update_fragments',
    'record_field_returns_record',
    'list_append_prepends',
    'drop_init_choice_continuation',
    'enforce_allowed_deadlock',
    'ignore_spec_expectation',
})


def latest_build_mtime_ns(target, binary):
    mtimes = []
    if binary.exists():
        mtimes.append(binary.stat().st_mtime_ns)
    build_dir = target / 'debug/build'
    if build_dir.is_dir():
        for stamp in build_dir.glob('*/invoked.timestamp'):
            if stamp.is_file():
                mtimes.append(stamp.stat().st_mtime_ns)
    fingerprint_dir = target / 'debug/.fingerprint'
    if fingerprint_dir.is_dir():
        for entry in fingerprint_dir.glob('talia-*/*'):
            if entry.is_file():
                mtimes.append(entry.stat().st_mtime_ns)
    return max(mtimes, default=0)


def write_fresh_source(path, data, floor_ns, *, now_ns=time.time_ns, sleep=time.sleep):
    previous_ns = path.stat().st_mtime_ns if path.exists() else 0
    required_ns = max(previous_ns, floor_ns)
    path.write_bytes(data)
    actual_ns = path.stat().st_mtime_ns
    if actual_ns <= required_ns:
        target_ns = max(now_ns(), required_ns + 1_000_000)
        os.utime(path, ns=(target_ns, target_ns))
        actual_ns = path.stat().st_mtime_ns
        if actual_ns <= required_ns:
            target_ns = ((required_ns // 1_000_000_000) + 1) * 1_000_000_000
            os.utime(path, ns=(target_ns, target_ns))
            actual_ns = path.stat().st_mtime_ns
    wait_ns = actual_ns - now_ns()
    if wait_ns > 0:
        sleep(wait_ns / 1_000_000_000)
    return actual_ns


def require_unique_binary(name, binary_sha256, seen_binaries):
    prior = seen_binaries.get(binary_sha256)
    if prior is not None:
        raise ValueError(
            f'mutant {name} reused stale compiler binary identical to {prior} ({binary_sha256})'
        )
    seen_binaries[binary_sha256] = name


PRUNE_TEMP_ENV = 'TALIA_PRUNE_MUTATION_ARTIFACTS'


def prune_temp_enabled(environ=None):
    return (os.environ if environ is None else environ).get(PRUNE_TEMP_ENV) == '1'


def create_fresh_out_dir(path):
    candidate = Path(path)
    if candidate.is_symlink() or candidate.exists():
        raise FileExistsError(f'output directory must be freshly created: {candidate}')
    out = candidate.resolve()
    out.mkdir(parents=True, exist_ok=False)
    return out


def ensure_owned_path(path, root):
    root = Path(root).resolve()
    candidate = Path(path)
    if candidate.is_symlink():
        raise ValueError(f'refusing to remove symlink: {candidate}')
    resolved = candidate.resolve()
    if resolved == root or not resolved.is_relative_to(root):
        raise ValueError(f'refusing to remove path outside run output {root}: {candidate}')
    return resolved


def remove_owned_file(path, root):
    resolved = ensure_owned_path(path, root)
    if resolved.exists():
        if not resolved.is_file():
            raise ValueError(f'refusing to remove non-file as file: {resolved}')
        resolved.unlink()


def remove_owned_dir(path, root):
    resolved = ensure_owned_path(path, root)
    if resolved.exists():
        if not resolved.is_dir():
            raise ValueError(f'refusing to remove non-directory as directory: {resolved}')
        shutil.rmtree(resolved)


def cleanup_backend_target(target, out, *, prune=False):
    if prune:
        remove_owned_dir(target, out)


def copy_dir_fast(src, dst):
    if sys.platform == 'darwin':
        result = subprocess.run(['cp', '-Rc', str(src), str(dst)], capture_output=True)
        if result.returncode == 0:
            return
    shutil.copytree(src, dst, symlinks=True)


def build_compiler(project, target, out, name):
    command = ['cargo', 'build', '--manifest-path', str(project / 'Cargo.toml'),
               '--target-dir', str(target), '--locked', '--offline', '--bin', 'talia']
    env = os.environ.copy()
    env.setdefault('CARGO_PROFILE_DEV_DEBUG', '0')
    env['CARGO_INCREMENTAL'] = '1'
    result = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, timeout=240)
    (out / (name + '-build.log')).write_bytes(result.stdout + result.stderr)
    if result.returncode:
        raise ValueError(f'compiler build failed; this is not semantic detection: {name}')
    binary = out / executable_name(name + '-compiler')
    shutil.copy2(cargo_binary(project, 'talia', target=target), binary)
    return binary


def selected_job(mutation, manifest):
    job, = [job for job in manifest['jobs'] if job['property'] == mutation.property
            and mutation.scenario in (None, job['scenario'])]
    return job


def verify_control(mutation, binary, out, args):
    name = mutation.name + '-control'
    build = out / (name + '-model')
    source = ROOT / mutation.source
    command = [str(binary), 'compile', str(source),
               '--backend', 'structured', '--out', str(build)]
    result = subprocess.run(command, capture_output=True, timeout=30)
    (out / (name + '-compile.log')).write_bytes(result.stdout + result.stderr)
    if result.returncode:
        raise ValueError(f'control did not produce a model: {mutation.name}')
    manifest = json.loads((build / 'manifest.json').read_text(encoding='utf-8'))
    job = selected_job(mutation, manifest)
    run = run_tlc(build / 'Model.tla', build / job['config'], out / (name + '-check'), args.java, args.jar)
    actual, _ = classify(run['returncode'], run['output'], job)
    required = mutation.control_text.format(source=source) if mutation.control_text else None
    if (run['timeout'] or (actual, run['returncode']) != (mutation.control_outcome, mutation.control_returncode)
            or (required is not None and required not in run['output'])):
        raise ValueError(f'control did not establish its expected behavior: {mutation.name} '
                         f'(got {actual}, TLC exit {run["returncode"]})')
    return {'outcome': actual, 'required_text': required, 'operator': job['operator'],
            'compile_returncode': result.returncode, 'returncode': run['returncode'], 'timeout': run['timeout'],
            'binary_sha256': hashlib.sha256(binary.read_bytes()).hexdigest()}


def evaluate_mutant(mutation, binary, control, mutated_sha256, out, args, *, prune_binary=False):
    name = mutation.name
    build = out / (name + '-model')
    source_path = ROOT / mutation.source
    command = [str(binary), 'compile', str(source_path), '--backend', 'structured', '--out', str(build)]
    result = subprocess.run(command, capture_output=True, timeout=30)
    output = (result.stdout + result.stderr).decode('utf-8', errors='replace')
    (out / (name + '-compile.log')).write_text(output, encoding='utf-8')
    if mutation.check == 'compile_error':
        detected = result.returncode == 2 and not build.exists() and mutation.text in output
        evidence = f'compiler rejects mutant before output publication with {mutation.text!r}'
    else:
        if result.returncode:
            raise ValueError(f'mutant did not produce a model for behavioral checking: {name}')
        manifest = json.loads((build / 'manifest.json').read_text(encoding='utf-8'))
        if mutation.check == 'declaration_source':
            mapping, = [item for item in manifest['source_map']
                        if item['name'] == mutation.declaration]
            actual_line = mapping['source']['line']
            detected = actual_line == mutation.mutant_line and actual_line != mutation.correct_line
            evidence = (f'{mutation.declaration} source line changes from '
                        f'{mutation.correct_line} to {actual_line}')
        else:
            job = selected_job(mutation, manifest)
            run = run_tlc(build / 'Model.tla', build / job['config'],
                          out / (name + '-check'), args.java, args.jar)
            actual, matched = classify(run['returncode'], run['output'], job)
            detected = not run['timeout'] and actual == mutation.outcome
            if control is not None:
                detected &= job['operator'] == control['operator']
            if mutation.text is not None:
                detected &= mutation.text in run['output']
            if mutation.check == 'expectation':
                detected &= job['expected'] == mutation.mutant_expected and not matched
                evidence = (f'{mutation.property} is wrongly planned as '
                            f'{job["expected"]}; TLC gets {actual}, so the contract mismatches')
            else:
                evidence = f'{mutation.property} becomes {mutation.outcome} (got {actual})'
                if mutation.text is not None:
                    evidence += f'; TLC reports {mutation.text!r}'
    record = {'name': name, 'detected': detected, 'evidence': evidence,
              'binary_sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
              'source_sha256': hashlib.sha256(source_path.read_bytes()).hexdigest(),
              'mutated_file': mutation.path,
              'mutated_sha256': mutated_sha256}
    if control is not None:
        record['control'] = control
        record['mutant'] = {'outcome': actual, 'operator': job['operator'],
                            'compile_returncode': result.returncode,
                            'returncode': run['returncode'], 'timeout': run['timeout']}
    print(f'{name}: {"DETECTED" if detected else "MISSED"}', flush=True)
    if prune_binary and detected:
        remove_owned_file(binary, out)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--java', default=java_default())
    parser.add_argument('--jar', type=Path, default=ROOT / '.tools/tla2tools-1.7.4.jar')
    parser.add_argument('--mutation', action='append', help='run only named mutations; repeat to select several')
    parser.add_argument('--jobs', type=int, default=min(8, os.cpu_count() or 1),
                        help='parallel TLC mutant checks to run concurrently')
    parser.add_argument('--build-jobs', type=int, default=min(4, max(1, (os.cpu_count() or 1) // 12)),
                        help='parallel isolated Cargo slots for building mutants')
    args = parser.parse_args()
    if args.jobs < 1 or args.build_jobs < 1:
        parser.error('--jobs and --build-jobs must be positive')
    verify_jar(args.jar)
    out = create_fresh_out_dir(args.out)
    target = out / 'cargo-target'
    prune = prune_temp_enabled()
    selected = MUTATIONS
    if args.mutation:
        unknown = set(args.mutation) - {mutation.name for mutation in MUTATIONS}
        if unknown:
            parser.error(f'unknown mutations: {sorted(unknown)}')
        selected = [mutation for mutation in MUTATIONS if mutation.name in args.mutation]
    for mutation in selected:
        if (ROOT / mutation.path).read_text(encoding='utf-8').count(mutation.before) != 1:
            raise ValueError(f'mutation no longer matches exactly once: {mutation.name}')
    project_root = out / 'mutant-project'
    project = project_root / 'slot-0'
    project.mkdir(parents=True)
    for file in ('Cargo.toml', 'Cargo.lock', 'build.rs', 'tool-stack.conf'):
        shutil.copy2(ROOT / file, project / file)
    shutil.copytree(ROOT / 'src', project / 'src')
    shutil.copytree(ROOT / 'grammar', project / 'grammar')
    shutil.copytree(ROOT / 'libraries', project / 'libraries')
    shutil.copytree(ROOT / 'proofs/translation', project / 'proofs/translation')
    (project / 'vendor').symlink_to(ROOT / 'vendor')
    base_target = target / 'slot-0'
    control_binary = build_compiler(project, base_target, out, 'control')
    built_target_binary = cargo_binary(project, 'talia', target=base_target)
    base_floor_ns = latest_build_mtime_ns(base_target, built_target_binary)
    seen_binaries = {hashlib.sha256(control_binary.read_bytes()).hexdigest(): 'control'}
    seen_lock = threading.Lock()
    slot_count = min(args.build_jobs, max(1, len(selected)))
    slots = queue.Queue()
    slots.put((project, base_target, built_target_binary, base_floor_ns))

    def prepare_slot(index):
        slot_project = project_root / f'slot-{index}'
        slot_target = target / f'slot-{index}'
        copy_dir_fast(project, slot_project)
        copy_dir_fast(base_target, slot_target)
        slot_bin = cargo_binary(slot_project, 'talia', target=slot_target)
        return (slot_project, slot_target, slot_bin, latest_build_mtime_ns(slot_target, slot_bin))

    if slot_count > 1:
        with ThreadPoolExecutor(max_workers=slot_count - 1) as prep_pool:
            for slot in prep_pool.map(prepare_slot, range(1, slot_count)):
                slots.put(slot)

    def build_mutant(mutation):
        slot_project, slot_target, slot_bin, floor_ns = slots.get()
        name = mutation.name
        mutated = slot_project / mutation.path
        pristine = (ROOT / mutation.path).read_bytes()
        try:
            if mutated.read_bytes() != pristine:
                raise ValueError(f'isolated project drifted before mutation: {name}')
            original = pristine.decode('utf-8')
            if original.count(mutation.before) != 1:
                raise ValueError(f'mutation no longer matches exactly once: {name}')
            try:
                mutated_bytes = original.replace(mutation.before, mutation.after).encode('utf-8')
                floor_ns = write_fresh_source(mutated, mutated_bytes, floor_ns)
                mutated_sha256 = hashlib.sha256(mutated.read_bytes()).hexdigest()
                binary = build_compiler(slot_project, slot_target, out, name)
                floor_ns = max(floor_ns, latest_build_mtime_ns(slot_target, slot_bin))
                binary_sha256 = hashlib.sha256(binary.read_bytes()).hexdigest()
                with seen_lock:
                    require_unique_binary(name, binary_sha256, seen_binaries)
            finally:
                floor_ns = max(floor_ns, latest_build_mtime_ns(slot_target, slot_bin))
                floor_ns = write_fresh_source(mutated, pristine, floor_ns)
            return binary, mutated_sha256
        finally:
            slots.put((slot_project, slot_target, slot_bin, floor_ns))

    with ThreadPoolExecutor(max_workers=args.jobs) as eval_pool, ThreadPoolExecutor(max_workers=slot_count) as build_pool:
        control_futures = {
            mutation.name: eval_pool.submit(verify_control, mutation, control_binary, out, args)
            for mutation in selected if mutation.control_outcome is not None
        }
        build_futures = [(mutation, build_pool.submit(build_mutant, mutation)) for mutation in selected]
        submitted = []
        for mutation, bf in build_futures:
            binary, mutated_sha256 = bf.result()
            control_future = control_futures.get(mutation.name)
            submitted.append(
                eval_pool.submit(
                    lambda m=mutation, b=binary, cf=control_future, s=mutated_sha256: evaluate_mutant(
                        m, b, cf.result() if cf is not None else None, s, out, args, prune_binary=prune
                    )
                )
            )
        records = [future.result() for future in submitted]
    report = {'passed': all(record['detected'] for record in records), 'mutations': records,
              'scope': 'Actual compiled compilers; isolated source copies; specific behavioral, planner, provenance, or IR failures, not arbitrary tool crashes'}
    (out / 'faults.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    cleanup_backend_target(target, out, prune=prune)
    if prune:
        remove_owned_dir(project_root, out)
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
