#!/usr/bin/env python3
"""The acceptance of the Lean reference.

    check.py REF_BIN [TALIA_BIN] [MODEL...]

Each folder beside this file is one model of a fault found in the checker on 2026-11-12, as it was written then.
`expected.txt` holds the verdicts that were derived by hand, one line per job:
`entry<TAB>job<TAB>verdict`, and for a job of an indexed instance a fourth field: each index
that fails. `wrong.txt` holds the wrong verdicts that a build gave before its fix:
`entry<TAB>job<TAB>verdict<TAB>source`. `known.txt` holds each difference between the
reference and the current checker that is a known open fault of the checker:
`entry<TAB>job<TAB>the reason`; the script prints it and does not count it. A run of talia stops at an
evaluation fault and makes each job a ToolError, while the reference judges each job alone: when a job
of the reference is refused for a fault (`refused(fault: ...)`, a division by zero, a reached
`unreachable`), each ToolError of talia in that entry is counted apart. The job `*`
is for an entry that the checker refuses whole (a compile error) while the reference
decides or refuses its jobs one by one.

For each entry the script runs the reference, and `talia check` on native when TALIA_BIN is
given. It prints one line per model and each difference:
- the reference against `expected.txt` (job by job; a job that the reference refuses is a
  difference),
- the reference against talia (each job of talia; a job that only the reference has, for
  example a property under `maps` that no `check` line names, is not compared; a job that
  the reference refuses is counted apart; the index that talia names must be an index
  that fails in the reference),
- the reference against `wrong.txt`: the reference must disagree with each line (another
  verdict, or no such job; a refusal does not count).
- the reference against the flat project (`talia-ref --flat`: `check` of `flatten P`, the
  Lean model of the rewrite of the checker): each
  job of the reference must have the same verdict and the same count of states. A refusal
  of `flatten` (the whole entry, or one job) is counted apart, by its reason.
- the faulty walks of stage S2 against `bad.txt` (`entry<TAB>NAME<TAB>job<TAB>verdict`): the flat
  project of the faulty walk NAME (`talia-ref --bad NAME`) must give
  the job this verdict, a wrong verdict that was recorded when the fault was found, and the reference must give
  another one.
Exit 1 on a difference.
"""

import json
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent


def reference(ref, folder, entry, flat=False, walk=None):
    """The jobs of the reference: name -> (verdict, indexes); and the count of states.
    With `flat`: the jobs of the flat project. With `walk`: those of a faulty walk."""
    run = subprocess.run([ref] + (['--flat'] if flat else []) + (['--bad', walk] if walk else [])
                         + [entry], cwd=folder,
                         capture_output=True, text=True, timeout=120)
    jobs, states = {}, None
    for line in run.stdout.splitlines():
        parts = line.split('\t')
        if parts[0] == 'states':
            states = int(parts[1])
        elif parts[0] == 'job':
            jobs[parts[1]] = (parts[2], parts[3] if len(parts) > 3 else '')
        elif parts[0] == 'all':
            jobs['*'] = (parts[1], '')
    if run.returncode != 0:
        jobs['*'] = (f'failed({run.stderr.strip()[:200]})', '')
    return jobs, states


def stage(ref, folder, entry):
    """Whether the entry passes the check of stage S1 (the hypothesis of the theorem `s1_check`):
    ['true' or 'false', the parts, the count of the property lines that pass the check of the
    stage, the count of the property lines], or ['flat-refused']. And the second line of
    `--stage` as a table: each other hypothesis of `s1_jobs` and `units_s1` (`names`, `fair`,
    `depths1`, the static depth bound, with `need`, the depth that the step block needs;
    `whole` is the whole hypothesis of `s1_jobs`; `nodepthref` and `nodepthflat` are the check
    on the two runs that the theorem needed before the static bound), each limit of
    the stage (`noparam`, `initform`, `rangenobinder`; `noassert` is stage S5), and the count
    of the property lines that are outside the stage by the reason (`kind`, `reach`, `term`)."""
    run = subprocess.run([ref, '--stage', entry], cwd=folder, capture_output=True, text=True,
                         timeout=120)
    out = run.stdout.splitlines() or ['stage\tfailed']
    parts = out[0].split('\t')
    more = {}
    for line in out[1:]:
        fields = line.split('\t')
        if fields[0] == 'stageparts':
            more = dict(field.split('=', 1) for field in fields[1:])
    return (parts[2:] if len(parts) > 2 else parts[1:]), more


def talia(binary, folder, entry):
    """The jobs of talia on native: name with no index -> verdict; the states; an error text."""
    run = subprocess.run([binary, 'check', entry, '--json', '--engine', 'native', '--workers', '1',
                          '--timeout', '60'], cwd=folder, capture_output=True, text=True, timeout=300)
    try:
        report = json.loads(run.stdout)
    except ValueError:
        return {}, None, (run.stderr.strip() or run.stdout.strip())[:300]
    jobs, states = {}, None
    for job in report.get('jobs', []):
        name = re.sub(r'\[[^\]]*\]', '', job['property'])
        # One spec and one scenario here: a name shows one time.
        jobs[name] = (job['actual'], job['property'])
        states = job.get('states', states)
    return jobs, states, None


def table(path, width):
    rows = []
    if path.exists():
        for line in path.read_text().splitlines():
            parts = line.split('\t')
            if len(parts) >= width:
                rows.append(parts)
    return rows


def main():
    args = sys.argv[1:]
    if not args:
        print(__doc__)
        return 2
    ref = args[0]
    binary = args[1] if len(args) > 1 and args[1] != '-' else None
    only = set(args[2:])
    bad = 0
    totals = {'models': 0, 'entries': 0, 'jobs': 0, 'talia_jobs': 0, 'wrong': 0, 'flat_jobs': 0,
              'flat_ok': 0, 'walks': 0, 'walks_ok': 0}
    flat_refused = {}
    staged = {'entries': 0, 'accepted': 0, 'props': 0, 'props_all': 0, 'parts': {}}
    hyp, limit = {}, {}
    for folder in sorted(p for p in HERE.iterdir() if p.is_dir()):
        if only and folder.name not in only:
            continue
        expected = table(folder / 'expected.txt', 3)
        wrong = table(folder / 'wrong.txt', 3)
        entries = []
        for row in expected:
            if row[0] not in entries:
                entries.append(row[0])
        totals['models'] += 1
        lines = []
        known = {(row[0], row[1]): row[2] for row in table(folder / 'known.txt', 3)}
        counts = {'jobs': 0, 'ref_ok': 0, 'talia_jobs': 0, 'talia_ok': 0, 'wrong': 0, 'wrong_ok': 0,
                  'refused': 0, 'known': 0, 'fault': 0, 'flat_jobs': 0, 'flat_ok': 0, 'flat_refused': 0}
        for entry in entries:
            totals['entries'] += 1
            jobs, states = reference(ref, folder, entry)
            for row in (row for row in expected if row[0] == entry):
                job, verdict, marks = row[1], row[2], (row[3] if len(row) > 3 else '')
                counts['jobs'] += 1
                got, got_marks = jobs.get(job, jobs.get('*', ('no such job', '')))
                same = got.startswith('refused(') if verdict == 'refused' else got == verdict
                if same and (verdict == 'refused' or got_marks == marks):
                    counts['ref_ok'] += 1
                else:
                    lines.append(f'  {entry} {job}: expected {verdict} {marks}, the reference: {got} {got_marks}')
            flat_jobs, flat_states = reference(ref, folder, entry, flat=True)
            whole = flat_jobs.get('*', ('', ''))[0]
            for job, (verdict, marks) in jobs.items():
                if job == '*' or verdict.startswith('refused('):
                    continue
                counts['flat_jobs'] += 1
                got, got_marks = flat_jobs.get(job, (whole or 'no such job', ''))
                reason = re.match(r'(?:flat-)?refused\((.*)\)$', got)
                if reason and (got.startswith('flat-') or reason.group(1).startswith('flatten: ')):
                    counts['flat_refused'] += 1
                    key = re.sub(r'^[A-Za-z0-9_]+: ', '', reason.group(1))
                    flat_refused[key] = flat_refused.get(key, 0) + 1
                elif got == verdict and got_marks == marks:
                    counts['flat_ok'] += 1
                else:
                    lines.append(f'  {entry} {job}: the reference {verdict} {marks}, the flat project: {got} {got_marks}')
            in_stage, more = stage(ref, folder, entry)
            if more:
                lines_all = int(in_stage[3])
                for key in ('whole', 'names', 'fair', 'depths1', 'nodepthref', 'nodepthflat'):
                    if more[key] == 'true':
                        hyp[key] = hyp.get(key, 0) + 1
                # The static depth bound against the check on the two runs that it replaces.
                if more['nodepthref'] == 'true' and more['nodepthflat'] == 'true':
                    hyp['nodepth_both'] = hyp.get('nodepth_both', 0) + 1
                    if more['depths1'] == 'true':
                        hyp['depths1_of_nodepth'] = hyp.get('depths1_of_nodepth', 0) + 1
                hyp['need_max'] = max(hyp.get('need_max', 0), int(more.get('need', 0)))
                if in_stage[0] == 'true' and 'range=true' in in_stage[1]:
                    hyp['model'] = hyp.get('model', 0) + 1
                if more['whole'] == 'true':
                    hyp['whole_lines'] = hyp.get('whole_lines', 0) + int(in_stage[2])
                    hyp['whole_lines_all'] = hyp.get('whole_lines_all', 0) + lines_all
                for key in ('noparam', 'initform', 'rangenobinder', 'noassert'):
                    if more[key] == 'false':
                        limit[key] = [limit.get(key, [0, 0])[0] + 1, limit.get(key, [0, 0])[1] + lines_all]
                for key in ('kind', 'reach', 'term'):
                    limit[key] = limit.get(key, 0) + int(more[key])
                # Stage S2: the temporal property lines that `s2_state_jobs` covers (`propS2`: bound names,
                # states, primed names), in the entries with its whole hypothesis (that of `s1_jobs`, and
                # `stageFair`); the other lines by the reason (`prop2Why` of the program).
                hyp['temporal_all'] = hyp.get('temporal_all', 0) + int(more.get('temporal', 0))
                if more.get('depths2') == 'true':
                    hyp['depths2'] = hyp.get('depths2', 0) + 1
                hyp['costmax'] = max(hyp.get('costmax', 0), int(more.get('costmax', 0)))
                if more['whole'] == 'true' and more['fair'] == 'true' and more.get('depths2') == 'true':
                    hyp['s2_entries'] = hyp.get('s2_entries', 0) + 1
                    hyp['s2_lines'] = hyp.get('s2_lines', 0) + int(more.get('s2', 0))
                    hyp['s2_temporal'] = hyp.get('s2_temporal', 0) + int(more.get('temporal', 0))
                    for key in ('s2term', 's2goal', 's2shape', 's2lethead', 's2entryact', 's2act', 's2name',
                                's2owner'):
                        hyp[key] = hyp.get(key, 0) + int(more.get(key, 0))
                # An entry that only the terms keep out of the stage (the second limit).
                if (more['whole'] == 'false' and more['names'] == 'true' and more['depths1'] == 'true'
                        and all(more[key] == 'true' for key in ('noparam', 'initform', 'rangenobinder', 'noassert'))):
                    limit['terms_model'] = [limit.get('terms_model', [0, 0])[0] + 1,
                                            limit.get('terms_model', [0, 0])[1] + lines_all]
            if len(in_stage) > 3:
                staged['accepted'] += 1
                staged['props_all'] += int(in_stage[3])
            if in_stage[0] == 'true':
                staged['entries'] += 1
                staged['props'] += int(in_stage[2])
            elif len(in_stage) > 1:
                for part in in_stage[1].split():
                    if part.endswith('=false'):
                        staged['parts'][part] = staged['parts'].get(part, 0) + 1
            if not whole and states is not None and flat_states != states:
                lines.append(f'  {entry}: the flat project has {flat_states} states, the reference {states}')
            if binary:
                theirs, their_states, error = talia(binary, folder, entry)
                if error and (entry, '*') in known:
                    counts['known'] += 1
                    print(f"  known: {entry}: talia gives no report ({known[(entry, '*')]}): {error}")
                elif error:
                    lines.append(f'  {entry}: talia gives no report: {error}')
                fault = any(verdict.startswith('refused(fault: ') for verdict, _ in jobs.values())
                for job, (actual, shown) in theirs.items():
                    counts['talia_jobs'] += 1
                    got, got_marks = jobs.get(job, jobs.get('*', ('no such job', '')))
                    if fault and actual == 'ToolError':
                        counts['fault'] += 1
                    elif (entry, job) in known:
                        counts['known'] += 1
                        print(f'  known: {entry} {job}: talia {actual}, the reference: {got} ({known[(entry, job)]})')
                    elif got.startswith('refused('):
                        counts['refused'] += 1
                    elif got != actual:
                        lines.append(f'  {entry} {job}: talia {actual}, the reference: {got}')
                    elif shown != job and shown not in got_marks.split(', '):
                        lines.append(f'  {entry} {job}: talia names {shown}, the reference: {got_marks}')
                    else:
                        counts['talia_ok'] += 1
                if not error and their_states is not None and states is not None and their_states != states:
                    lines.append(f'  {entry}: talia has {their_states} states, the reference {states}')
            for row in (row for row in wrong if row[0] == entry):
                counts['wrong'] += 1
                got = jobs.get(row[1], jobs.get('*', ('no such job', '')))[0]
                # A recorded job that must not exist (a stray job of a loaded file) is refuted too.
                if got != row[2] and not got.startswith(('refused(', 'failed')):
                    counts['wrong_ok'] += 1
                else:
                    lines.append(f'  {entry} {row[1]}: the recorded wrong verdict {row[2]} is not refuted: {got}')
            walks = {}
            for row in (row for row in table(folder / 'bad.txt', 4) if row[0] == entry):
                if row[1] not in walks:
                    walks[row[1]] = reference(ref, folder, entry, walk=row[1])[0]
                totals['walks'] += 1
                got = walks[row[1]].get(row[2], walks[row[1]].get('*', ('no such job', '')))[0]
                ours = jobs.get(row[2], jobs.get('*', ('no such job', '')))[0]
                if got == row[3] and ours != row[3]:
                    totals['walks_ok'] += 1
                else:
                    lines.append(f'  {entry} {row[2]}: the faulty walk {row[1]} gives {got}, the recorded wrong '
                                 f'verdict is {row[3]}, the reference gives {ours}')
        bad += len(lines)
        totals['jobs'] += counts['jobs']
        totals['talia_jobs'] += counts['talia_jobs']
        totals['wrong'] += counts['wrong']
        totals['flat_jobs'] += counts['flat_jobs']
        totals['flat_ok'] += counts['flat_ok']
        talia_text = (f"; talia {counts['talia_ok']}/{counts['talia_jobs']} (refused by the reference "
                      f"{counts['refused']}, a fault of the run {counts['fault']}, known {counts['known']})") if binary else ''
        print(f"{folder.name}: {len(entries)} entries; expected {counts['ref_ok']}/{counts['jobs']}"
              f"{talia_text}; wrong outputs refuted {counts['wrong_ok']}/{counts['wrong']}"
              f"; flat {counts['flat_ok']}/{counts['flat_jobs']} (refused by flatten {counts['flat_refused']})")
        for line in lines:
            print(line)
    print(f"total: {totals['models']} models, {totals['entries']} entries, {totals['jobs']} expected jobs, "
          f"{totals['talia_jobs']} talia jobs, {totals['wrong']} recorded wrong verdicts, {bad} differences")
    print(f"flat: {totals['flat_ok']} of {totals['flat_jobs']} jobs of the reference equal in the flat project; "
          f"refused by flatten: {sum(flat_refused.values())}")
    for reason, count in sorted(flat_refused.items(), key=lambda item: -item[1]):
        print(f'  {count}: {reason}')
    print(f"faulty walks of stage S2: {totals['walks_ok']} of {totals['walks']} recorded wrong verdicts are "
          f"the verdict of the faulty walk and not of the reference")
    print(f"stage S1 (the hypothesis of s1_check): true for {staged['entries']} of {totals['entries']} entries "
          f"({staged['accepted']} accepted by flatten); in them {staged['props']} of the {staged['props_all']} "
          f"property lines of the accepted entries pass the check of the stage (the theorem gives their "
          f"verdict); parts that fail, by entry: "
          f"{', '.join(f'{k} {v}' for k, v in sorted(staged['parts'].items())) or 'none'}")
    zero = [0, 0]
    print(f"the hypothesis of s1_jobs, of the {staged['accepted']} entries that flatten accepts: the model and "
          f"the ranges (stageS1Full, stageRange) {hyp.get('model', 0)}; stageNames {hyp.get('names', 0)}; "
          f"the static depth bound depthS1 {hyp.get('depths1', 0)} (it holds for "
          f"{hyp.get('depths1_of_nodepth', 0)} of the {hyp.get('nodepth_both', 0)} entries where neither run "
          f"ends at the depth bound; noDepthRun of the run of the project {hyp.get('nodepthref', 0)}, of the "
          f"flat run {hyp.get('nodepthflat', 0)}; the largest need of a step block is "
          f"{hyp.get('need_max', 0)} of 100000); the WHOLE hypothesis {hyp.get('whole', 0)} entries, with "
          f"{hyp.get('whole_lines', 0)} of their {hyp.get('whole_lines_all', 0)} property lines in the stage "
          f"(of {staged['props_all']} property lines of the accepted entries) and {hyp.get('whole', 0)} jobs "
          f"<structural>; stageFair (units_s1) {hyp.get('fair', 0)}")
    print(f"the limits of stage S1, of the accepted entries (entries, their property lines): a param "
          f"{limit.get('noparam', zero)}; an init that is no list of next blocks {limit.get('initform', zero)}; "
          f"a range bound with a binder {limit.get('rangenobinder', zero)}; an assert in an action (stage S5) "
          f"{limit.get('noassert', zero)}; only the terms of the model (actions, init, step, ranges) "
          f"{limit.get('terms_model', zero)}. Property lines outside propS1: a temporal or refused kind "
          f"(stage S2 or later) {limit.get('kind', 0)}; a reach that reads a primed name {limit.get('reach', 0)}; "
          f"a term that reads more than bound names and states {limit.get('term', 0)}")
    print(f"stage S2 (s2_state_jobs: a temporal property over bound names, states, primed names, a test of "
          f"an action of the own module by name, for a copy a read of a step invariant of its template by "
          f"name under !, &&, ||, =>, for the entry a read a.P of a step invariant of a plain instance and "
          f"the name of a formula of the owner under !, &&, ||, =>; propS2P): the whole hypothesis (with the second "
          f"static depth bound depthS2, which holds for {hyp.get('depths2', 0)} entries; the largest cost of "
          f"an action is {hyp.get('costmax', 0)} of 100000) holds for {hyp.get('s2_entries', 0)} entries; in "
          f"them {hyp.get('s2_lines', 0)} of their {hyp.get('s2_temporal', 0)} temporal property lines pass "
          f"propS2P (of {hyp.get('temporal_all', 0)} temporal property lines of the accepted entries); "
          f"{hyp.get('s2act', 0)} of the lines that pass test an action by name; "
          f"{hyp.get('s2name', 0)} read a step invariant of the own template by name; "
          f"{hyp.get('s2owner', 0)} are properties of the entry that read a step invariant of an instance "
          f"(a.P) or a formula of the owner by its name (K3, K4), or test an action of an instance (a.go). The other lines, by the "
          f"reason: a term that reads more (a test with arguments, a read by name of an invariant, a read "
          f"through an instance) {hyp.get('s2term', 0)}; the goal reads a primed name {hyp.get('s2goal', 0)}; "
          f"a property of the entry that tests an action of the entry {hyp.get('s2entryact', 0)}; a copy "
          f"reads a step outside the two step shapes {hyp.get('s2shape', 0)}; a let chain that binds a step "
          f"value after a state value (Term.letHeadC) {hyp.get('s2lethead', 0)}")
    return 1 if bad else 0


if __name__ == '__main__':
    raise SystemExit(main())
