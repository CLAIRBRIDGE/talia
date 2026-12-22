#!/usr/bin/env python3
"""Run separately attributed checking jobs emitted by the Talia compiler."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from datetime import datetime, timezone

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.build.tool_settings import JAVA_STACK_ARGUMENT

ROOT = Path(__file__).resolve().parents[2]
JAR_SHA256 = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"
MESSAGE = re.compile(r"@!@!@STARTMSG (\d+):(\d+) @!@!@\n(.*?)\n@!@!@ENDMSG \1 @!@!@", re.S)
TAUTOLOGY = 'Temporal formula is a tautology (its negation is unsatisfiable).'
LIVENESS_GUARD = 'TaliaLivenessGuard'


def java_default():
    candidate = Path('/opt/homebrew/opt/openjdk/bin/java')
    return str(candidate) if candidate.exists() else shutil.which('java') or 'java'


def verify_jar(path):
    data = Path(path).read_bytes()
    if hashlib.sha256(data).hexdigest() != JAR_SHA256:
        raise ValueError('TLC jar does not match the pinned reference version; use scripts/tlc/setup_tlc.py')


def classify(returncode, output, job, *, explicit_invariants=None):
    messages = [(int(code), int(severity), body) for code, severity, body in MESSAGE.findall(output)]
    errors = [(code, body) for code, severity, body in messages if severity == 1]
    codes = [code for code, _, _ in messages]
    if returncode == 0 and 2193 in codes and 2186 in codes and not errors:
        actual = 'Unreachable' if job['kind'] == 'reach' else 'Holds'
    elif returncode == 11 and codes.count(2114) == 1 and all(code in {2114, 2121} for code, _ in errors):
        actual = 'Deadlock'
    elif returncode == 12:
        violations = [(code, body) for code, body in errors if code in (2107, 2110)]
        allowed = {2107, 2110, 2121}
        if len(violations) != 1 or any(code not in allowed for code, _ in errors):
            return 'Error', False
        body = violations[0][1]
        named = re.search(r'\bInvariant\s+' + re.escape(job['operator']) + r'\s+is violated', body)
        # The verified retry config has one original PROPERTY. The added guard
        # supplies no invariant, so any implied invariant belongs to that job.
        implied = re.match(r'Invariant (.+?) is violated[.:]', body)
        if not named and not (
                job['kind'] == 'temporal' and explicit_invariants is not None
                and implied and implied[1] not in explicit_invariants):
            return 'Error', False
        actual = 'Witness' if job['kind'] == 'reach' else 'Counterexample'
    elif returncode == 13 and job['kind'] == 'temporal':
        if codes.count(2116) != 1 or any(code not in {2116, 2121, 2264} for code, _ in errors):
            return 'Error', False
        # Exactly one temporal property is placed in each generated config.
        actual = 'Counterexample'
    else:
        return 'Error', False
    return actual, actual == job['expected']


def readable(output, manifest):
    text = MESSAGE.sub(lambda m: m[3], output)
    segments = re.split(r'("(?:\\.|[^"\\])*")', text)
    for declaration in sorted(manifest['declarations'], key=lambda d: len(d['generated']), reverse=True):
        pattern = r'(?<![\w./\\])' + re.escape(declaration['generated']) + r'(?![\w./\\])'
        for index in range(0, len(segments), 2):
            segments[index] = re.sub(pattern, declaration['name'], segments[index])
    text = ''.join(segments)
    mappings = sorted(manifest['source_map'], key=lambda m: m['generated_line'])

    def location(match):
        earlier = [m for m in mappings if m['generated_line'] <= int(match[1])]
        if not earlier:
            return match[0]
        source = earlier[-1]['source']
        return f"{source['file']}:{source['line']}:{source['column']}"

    return re.sub(
        r'line (\d+), col(?:umn)? \d+(?: to line \d+, col(?:umn)? \d+)? of module ' + re.escape(manifest['module']),
        location, text,
    )


def run_tlc(module, config, destination, java, jar, search='bfs', timeout=60, graph=False):
    destination = Path(destination).resolve()
    destination.mkdir(parents=True, exist_ok=False)
    temporary = destination / 'tmp'
    temporary.mkdir()
    command = [java, JAVA_STACK_ARGUMENT, '-Xmx1024m', '-XX:+UseParallelGC', f'-Djava.io.tmpdir={temporary}',
               '-cp', str(Path(jar).resolve()),
               'tlc2.TLC', '-tool', '-workers', '1', '-seed', '1', '-fp', '0',
               '-metadir', str(destination / 'states'), '-config', str(Path(config).resolve())]
    if search == 'dfid':
        command += ['-dfid', '20']
    if graph:
        command += ['-dump', 'dot,actionlabels', str(destination / 'graph.dot')]
    command.append(str(Path(module).resolve()))
    try:
        result = subprocess.run(command, cwd=destination, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=timeout)
        output, returncode = result.stdout.decode(errors='replace'), result.returncode
        timed_out = False
    except subprocess.TimeoutExpired as error:
        output = (error.stdout or b'').decode(errors='replace')
        returncode, timed_out = None, True
    (destination / 'tlc.log').write_text(output, encoding='utf-8')
    return {'command': command, 'returncode': returncode, 'timeout': timed_out,
            'output': output, 'directory': str(destination)}


def stopped_at_tautology(result, job):
    if result['timeout'] or result['returncode'] != 77 or job['kind'] != 'temporal':
        return False
    messages = MESSAGE.findall(result['output'])
    errors = [(code, body) for code, severity, body in messages if severity == '1']
    return (errors == [('2253', TAUTOLOGY)]
            and sum(code == '2186' for code, _, _ in messages) == 1)


def retry_tautology(module, config, destination, job, java, jar, search, timeout):
    # TLC can emit 2253 for the temporal remainder after lifting a state-level
    # conjunct, before checking the conjunct. As in src/trace/tlc_guard.rs,
    # force a complete check with a true, state-reading second property.
    configuration = config.read_text(encoding='utf-8')
    clauses = [line.split() for line in configuration.splitlines() if line.strip()]
    properties = [name for keyword, *names in clauses if keyword in ('PROPERTY', 'PROPERTIES')
                  for name in names]
    if properties != [job['operator']]:
        raise ValueError('tautology retry requires exactly the selected PROPERTY')
    invariants = {name for keyword, *names in clauses if keyword in ('INVARIANT', 'INVARIANTS')
                  for name in names}
    source = module.read_text(encoding='utf-8')
    before, divider, after = source.rpartition('\n====')
    if not divider or re.search(rf'(?m)^{LIVENESS_GUARD}\s*(?:==|\()', source):
        raise ValueError('cannot append the reserved TLC liveness guard')
    inputs = destination / 'guarded-input'
    inputs.mkdir()
    for sibling in module.parent.glob('*.tla'):
        if sibling != module:
            shutil.copyfile(sibling, inputs / sibling.name)
    guarded_module = inputs / module.name
    guarded_config = inputs / config.name
    guarded_module.write_text(
        f'{before}\n{LIVENESS_GUARD} == <>(vars = vars){divider}{after}', encoding='utf-8')
    guarded_config.write_text(
        configuration.rstrip('\n') + f'\nPROPERTY {LIVENESS_GUARD}\n', encoding='utf-8')
    retry = run_tlc(guarded_module, guarded_config, destination / 'guarded-check',
                    java, jar, search, timeout)
    actual, matched = ('Timeout', False) if retry['timeout'] else classify(
        retry['returncode'], retry['output'], job, explicit_invariants=invariants)
    return dict(retry, actual=actual, matched=matched)


def run_build(build, destination, java, jar, search='bfs', timeout=60):
    build, destination = Path(build).resolve(), Path(destination).resolve()
    verify_jar(jar)
    manifest = json.loads((build / 'manifest.json').read_text(encoding='utf-8'))
    if manifest.get('format') != 1:
        raise ValueError('unsupported compiler manifest format')
    module = build / (manifest['module'] + '.tla')
    if module.parent != build:
        raise ValueError('invalid manifest module path')
    destination.mkdir(parents=True, exist_ok=False)
    report = {'started_at': datetime.now(timezone.utc).isoformat(), 'search': search,
              'jar_sha256': JAR_SHA256, 'module_sha256': hashlib.sha256(module.read_bytes()).hexdigest(),
              'scope': 'Every job in the compiled input bundle; each property checked separately', 'jobs': []}
    for job in manifest['jobs']:
        if Path(job['name']).name != job['name'] or Path(job['config']).name != job['config']:
            raise ValueError('invalid manifest checking-job path')
        if search == 'dfid' and job['kind'] == 'temporal':
            record = dict(job, actual='Unsupported', matched=False,
                          reason='Pinned TLC DFID does not support temporal checking; rerun with --search bfs')
        else:
            config = build / job['config']
            result = run_tlc(module, config, destination / job['name'], java, jar,
                             search, timeout, graph=job['kind'] == 'structural')
            actual, matched = ('Timeout', False) if result['timeout'] else classify(result['returncode'], result['output'], job)
            (Path(result['directory']) / 'readable.log').write_text(readable(result['output'], manifest), encoding='utf-8')
            record = dict(job, actual=actual, matched=matched,
                          **{k: v for k, v in result.items() if k != 'output'})
            record['config_sha256'] = hashlib.sha256(config.read_bytes()).hexdigest()
            if stopped_at_tautology(result, job):
                retry = retry_tautology(module, config, Path(result['directory']),
                                        job, java, jar, search, timeout)
                (Path(retry['directory']) / 'readable.log').write_text(
                    readable(retry.pop('output'), manifest), encoding='utf-8')
                record.update(actual=retry['actual'], matched=retry['matched'],
                              tautology_retry=retry)
        report['jobs'].append(record)
        (destination / 'results.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
        print(f"{job['scenario']} / {job['property']}: {record['actual']} (expected {job['expected']}; {'matched' if record['matched'] else 'NOT matched'})", flush=True)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--jar', type=Path, default=ROOT / '.tools/tla2tools-1.7.4.jar')
    parser.add_argument('--java', default=java_default())
    parser.add_argument('--search', choices=['bfs', 'dfid'], default='bfs')
    parser.add_argument('--timeout', type=int, default=60)
    args = parser.parse_args()
    try:
        report = run_build(args.build, args.out, args.java, args.jar, args.search, args.timeout)
    except (OSError, ValueError, KeyError) as error:
        print(error, file=sys.stderr)
        return 2
    return 0 if all(job['matched'] for job in report['jobs']) else 1


if __name__ == '__main__':
    raise SystemExit(main())
