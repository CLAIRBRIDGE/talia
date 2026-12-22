use super::ports::{difference, normalized};
use talia::{backend, check, explore, parser, trace::Actual};

pub fn tla(source: &str) -> String {
    let declarations = parser::parse("model.tal", source).unwrap_or_else(|error| panic!("{error}"));
    let checked = check::check(declarations).unwrap_or_else(|error| panic!("{error}"));
    backend::compile(&checked, "Model")
        .unwrap_or_else(|error| panic!("{error}"))
        .artifacts
        .source
}

fn assert_same_model(process_form: &str, hand_written: &str) {
    let lowered = normalized(&tla(process_form));
    let expected = normalized(&tla(hand_written));
    assert!(lowered == expected, "{}", difference(&expected, &lowered));
}

const PREFIX: &str = "const ids = 1..2\n";
const SUFFIX: &str = "spec main {}\n";

fn model(body: &str) -> String {
    format!("{PREFIX}{body}{SUFFIX}")
}

#[test]
fn one_target_adds_the_guard_and_the_write() {
    assert_same_model(
        &model(
            "process worker(ids) tracks phase: Phase start Idle {\n  Idle\n  Busy\n}\nstate count: Int\ninit { count = 0 }\naction begin(self: worker[Idle -> Busy]) { next { count' = count + 1 } }\naction rest(self: worker[Busy -> Idle]) {}\nstep { worker }\n",
        ),
        &model(
            "type Phase {\n  Idle\n  Busy\n}\nstate phase[ids]: Phase\nstate count: Int\ninit {\n  count = 0\n  phase = {self in ids |-> Idle}\n}\naction begin(self: 1..2) {\n  require phase[self] == Idle\n  next {\n    count' = count + 1\n    phase'[self] = Busy\n  }\n}\naction rest(self: 1..2) {\n  require phase[self] == Busy\n  next { phase'[self] = Idle }\n}\naction worker(self) {\n  choose {\n    begin(self)\n    rest(self)\n  }\n}\nstep { choose self in ids { worker(self) } }\n",
        ),
    );
}

#[test]
fn a_target_set_keeps_the_writes_and_adds_the_guard() {
    assert_same_model(
        &model(
            "process worker(ids) tracks phase: Phase start Idle {\n  Idle\n  Busy\n  Done\n}\nstate count: Int\ninit { count = 0 }\naction work(p: worker[Idle -> {Busy, Done}]) {\n  when count > 0 {\n    next { phase'[p] = if count > 1 { Done } else { Busy } }\n  } else {\n    next {\n      count' = count + 1\n      phase'[p] = Busy\n    }\n  }\n}\naction stay(p: worker[Busy -> {Busy, Idle}]) { next { if count > 2 { phase'[p] = Idle } } }\nstep { worker }\n",
        ),
        &model(
            "type Phase {\n  Idle\n  Busy\n  Done\n}\nstate phase[ids]: Phase\nstate count: Int\ninit {\n  count = 0\n  phase = {p in ids |-> Idle}\n}\naction work(p: 1..2) {\n  require phase[p] == Idle\n  when count > 0 {\n    next { phase'[p] = if count > 1 { Done } else { Busy } }\n  } else {\n    next {\n      count' = count + 1\n      phase'[p] = Busy\n    }\n  }\n}\naction stay(p: 1..2) {\n  require phase[p] == Busy\n  next { if count > 2 { phase'[p] = Idle } }\n}\naction worker(p) {\n  choose {\n    work(p)\n    stay(p)\n  }\n}\nstep { choose p in ids { worker(p) } }\n",
        ),
    );
}

#[test]
fn source_sets_wildcards_and_exclusions_lower_to_the_port_guards() {
    assert_same_model(
        &model(
            "process node(ids) tracks pc: Pc start A {\n  A\n  B\n  C\n  Crash\n}\naction ab(i: node[{A, B} -> C]) {}\naction reset(i: node[_ -> A]) {}\naction crash(i: node[_ - {Crash} -> Crash]) {}\naction both(i: node[_ - {A, Crash} -> B]) {}\nstep { node }\n",
        ),
        &model(
            "type Pc {\n  A\n  B\n  C\n  Crash\n}\nstate pc[ids]: Pc\ninit { pc = {i in ids |-> A} }\naction ab(i: 1..2) {\n  require pc[i] == A || pc[i] == B\n  next { pc'[i] = C }\n}\naction reset(i: 1..2) { next { pc'[i] = A } }\naction crash(i: 1..2) {\n  require pc[i] != Crash\n  next { pc'[i] = Crash }\n}\naction both(i: 1..2) {\n  require pc[i] != A\n  require pc[i] != Crash\n  next { pc'[i] = B }\n}\naction node(i) {\n  choose {\n    ab(i)\n    reset(i)\n    crash(i)\n    both(i)\n  }\n}\nstep { choose i in ids { node(i) } }\n",
        ),
    );
}

#[test]
fn a_kept_stage_has_only_the_guard() {
    let hand = model(
        "type Pc {\n  Sent\n  Done\n}\nstate pc[ids]: Pc\nstate count: Int\ninit {\n  count = 0\n  pc = {self in ids |-> Sent}\n}\naction tick(self: 1..2) {\n  require pc[self] == Sent\n  next { count' = count + 1 }\n}\naction finish(self: 1..2) {\n  require pc[self] == Sent\n  next { pc'[self] = Done }\n}\naction node(self) {\n  choose {\n    tick(self)\n    finish(self)\n  }\n}\nstep { choose self in ids { node(self) } }\n",
    );
    for header in ["Sent", "Sent -> Sent"] {
        assert_same_model(
            &model(&format!(
                "process node(ids) tracks pc: Pc start Sent {{\n  Sent\n  Done\n}}\nstate count: Int\ninit {{ count = 0 }}\naction tick(self: node[{header}]) {{ next {{ count' = count + 1 }} }}\naction finish(self: node[Sent -> Done]) {{}}\nstep {{ node }}\n"
            )),
            &hand,
        );
    }
}

#[test]
fn env_members_and_members_with_other_parameters_are_not_in_the_group() {
    assert_same_model(
        &model(
            "process node(ids) tracks pc: Pc start Up {\n  Up\n  Down\n}\nenv action fail(i: node[Up -> Down]) {}\naction pass(i: node[Down -> Up], j: Int) { require j in ids }\naction rest(i: node[Up]) { next {} }\nstep {\n  choose {\n    node\n    choose i in ids { fail(i) }\n    choose i, j in ids { pass(i, j) }\n  }\n}\n",
        ),
        &model(
            "type Pc {\n  Up\n  Down\n}\nstate pc[ids]: Pc\ninit { pc = {i in ids |-> Up} }\nenv action fail(i: 1..2) {\n  require pc[i] == Up\n  next { pc'[i] = Down }\n}\naction pass(i: 1..2, j: Int) {\n  require pc[i] == Down\n  require j in ids\n  next { pc'[i] = Up }\n}\naction rest(i: 1..2) {\n  require pc[i] == Up\n  next {}\n}\naction node(i) {\n  choose {\n    rest(i)\n  }\n}\nstep {\n  choose {\n    choose i in ids { node(i) }\n    choose i in ids { fail(i) }\n    choose i, j in ids { pass(i, j) }\n  }\n}\n",
        ),
    );
}

#[test]
fn a_run_time_target_check_reports_the_write() {
    let source = model(
        "process node(ids) tracks pc: Pc start A {\n  A\n  B\n  C\n}\nfn next_of(stage: Pc) -> Pc { if stage == A { C } else { B } }\naction go(self: node[A -> {B}]) { next { pc'[self] = next_of(pc[self]) } }\nstep { node }\n",
    );
    let declarations = parser::parse("model.tal", &source).unwrap();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let job = &report.jobs[0];
    assert_eq!(job.actual, Actual::ToolError, "{job:#?}");
    let error = job.error.as_deref().unwrap_or_default();
    assert!(
        error.contains("model.tal:8:")
            && error.contains("call to 'go_next_stage' violates requires"),
        "{error}"
    );
}

#[test]
fn a_member_parameter_has_the_process_set_as_its_range() {
    let source = model(
        "process node(ids) tracks pc: Pc start A {\n  A\n  B\n}\naction go(self: node[A -> B]) {}\nstep { choose other in {3} { go(other) } }\n",
    );
    let declarations = parser::parse("model.tal", &source).unwrap();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let job = &report.jobs[0];
    assert_eq!(job.actual, Actual::ToolError, "{job:#?}");
    let error = job.error.as_deref().unwrap_or_default();
    assert!(
        error.contains("self is outside its declared range"),
        "{error}"
    );
}
