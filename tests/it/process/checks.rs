use talia::{check, parser};

fn rejected(source: &str) -> String {
    match parser::parse("model.tal", source) {
        Err(error) => error.to_string(),
        Ok(declarations) => match check::check(declarations) {
            Err(error) => error.to_string(),
            Ok(_) => panic!("accepted:\n{source}"),
        },
    }
}

fn model(members: &str) -> String {
    format!(
        "const ids = 1..2\nprocess node(ids) tracks pc: Pc start A {{\n  A\n  B\n  C\n}}\nstate count: Int\ninit {{ count = 0 }}\n{members}step {{ node }}\nspec main {{}}\n"
    )
}

fn location(source: &str, needle: &str) -> String {
    if needle
        .split(':')
        .all(|part| !part.is_empty() && part.chars().all(|c| c.is_ascii_digit()))
    {
        return needle.to_string();
    }
    let at = source
        .find(needle)
        .unwrap_or_else(|| panic!("{needle} is not in\n{source}"));
    let line = source[..at].matches('\n').count() + 1;
    let column = at - source[..at].rfind('\n').map_or(0, |newline| newline + 1) + 1;
    format!("{line}:{column}")
}

fn assert_rejected(source: &str, needle: &str, message: &str) {
    let location = location(source, needle);
    let error = rejected(source);
    assert!(
        error.starts_with(&format!("model.tal:{location}: ")) && error.contains(message),
        "expected {location}: {message}\ngot {error}\n{source}"
    );
}

#[test]
fn header_errors_are_located_on_the_header() {
    for (members, location, message) in [
        (
            "action go(self: node[A -> D]) {}\n",
            "D]) {}",
            "D is not a stage of process node; its stages are A, B, C",
        ),
        (
            "action go(self: other[A -> B]) {}\n",
            "other[",
            "other is not a process declared in this file",
        ),
        (
            "action go(self: node[A -> B], peer: node[B -> C]) {}\n",
            "node[B -> C]",
            "this action already has an edge on process node at parameter self",
        ),
        (
            "action go(self: node[_]) { next {} }\n",
            "node[_]",
            "a member that keeps its stage names one stage",
        ),
        (
            "action go(self: node[A]) {}\n",
            "node[A]",
            "this step changes nothing; write `next {}`",
        ),
        (
            "action go(self: node[A -> A]) { require count > 0 }\n",
            "node[A -> A]",
            "this step changes nothing; write `next {}`",
        ),
        (
            "action go(self: node[A -> {B, C}]) {}\n",
            "node[A -> {B, C}]",
            "a path of this member has no transition",
        ),
    ] {
        assert_rejected(&model(members), location, message);
    }
}

#[test]
fn stage_writes_follow_the_header() {
    for (members, location, message) in [
        (
            "action go(self: node[A -> B]) { next { pc'[self] = C } }\n",
            "pc'[self] = C",
            "the header sets pc'[self] = B; remove this write",
        ),
        (
            "action go(self: node[A]) { next { pc'[self] = B } }\n",
            "pc'[self] = B",
            "this member keeps its stage; remove this write of pc",
        ),
        (
            "action go(self: node[A -> {B, C}]) { choose other in ids { next { pc'[other] = B } } }\n",
            "pc'[other]",
            "a member writes only pc'[self]",
        ),
        (
            "action go(self: node[A -> {B, C}]) { next { pc'[self] = A } }\n",
            "A } }",
            "A is not a target of this member; the header allows B, C",
        ),
        (
            "action go(self: node[A -> {B, C}]) { next { if count > 0 { pc'[self] = B } } }\n",
            "pc'[self] = B } } }",
            "this path keeps stage A, which is not a target of this member",
        ),
        (
            "action go(self: node[A -> {B, C}]) {\n  choose {\n    next { pc'[self] = B }\n    next { count' = 1 }\n  }\n}\n",
            "next { count' = 1 }",
            "this path does not write pc'[self]; the header allows B, C",
        ),
        (
            "action go(self: node[A -> B]) { other(self) }\naction other(self: Int) { next {} }\n",
            "other(self) }",
            "a member that changes its stage ends each path in next",
        ),
        (
            "action reset { next { pc' = {i in ids |-> A} } }\n",
            "pc' = {",
            "pc is the stage of process node; only its members write it",
        ),
        (
            "update reset_one(i: Int) { pc'[i] = A }\naction go(self: node[A -> B]) { next { reset_one(self) } }\n",
            "pc'[i] = A",
            "pc is the stage of process node; only its members write it",
        ),
    ] {
        assert_rejected(&model(members), location, message);
    }
}

#[test]
fn a_member_without_a_transition_moves_and_an_action_without_one_is_an_error() {
    let accepted = model(
        "action go(self: node[A -> B]) {}\naction back(self: node[B -> A]) { require count == 0 }\n",
    );
    check::check(parser::parse("model.tal", &accepted).unwrap()).unwrap();
    let error = rejected(&model(
        "action go(self: node[A -> B]) {}\naction f(x: Int) {}\n",
    ));
    assert!(
        error.contains("an action path needs a transition"),
        "{error}"
    );
}

#[test]
fn process_declaration_errors() {
    let process = "process node(ids) tracks pc: Pc start A {\n  A\n  B\n}\n";
    let tail = "action go(self: node[A -> B]) {}\nstep { node }\nspec main {}\n";
    for (before, after, location, message) in [
        (
            "const node = 1\n",
            "",
            "3:9",
            "process node has the name of a constant",
        ),
        (
            "type node {\n  X\n}\n",
            "",
            "5:9",
            "process node has the name of a type",
        ),
        (
            "",
            "action node(i: Int) { next {} }\n",
            "2:9",
            "process node has the name of an action",
        ),
        (
            "type Pc {\n  X\n}\n",
            "",
            "5:30",
            "process node declares the type Pc, and a type has this name",
        ),
        (
            "state pc: Int\n",
            "",
            "3:26",
            "process node declares the state pc, and a state has this name",
        ),
        ("", process, "6:9", "process node is declared twice"),
        (
            "",
            "init { pc = {i in ids |-> B} }\n",
            "6:8",
            "process node starts pc at A with `start`; remove this line",
        ),
        (
            "",
            "fn f(x: node[A -> B]) -> Int { 1 }\n",
            "6:9",
            "a stage header belongs on an action parameter",
        ),
        (
            "",
            "update u(x: node[A -> B]) { count' = 1 }\nstate count: Int\n",
            "6:13",
            "a stage header belongs on an action parameter",
        ),
    ] {
        let source = format!("const ids = 1..2\n{before}{process}{after}{tail}");
        assert_rejected(&source, location, message);
    }
    for (source, location, message) in [
        (
            "process node(ids) tracks pc: Pc {\n  A\n  A\n}\n",
            "3:3",
            "stage A is listed twice",
        ),
        (
            "process node(ids) tracks pc: Pc {}\n",
            "1:9",
            "process node needs at least one stage",
        ),
        (
            "process node(ids) tracks pc: Pc start B {\n  A\n}\n",
            "1:39",
            "B is not a stage of process node; its stages are A",
        ),
        (
            "process node(ids) tracks pc: m.Pc {\n  A\n}\n",
            "1:30",
            "write a name without a module",
        ),
        (
            "process node(ids) tracks pc: Pc {\n  A\n}\nenv action go(i: node[A -> A]) { next {} }\nstep { node }\n",
            "5:8",
            "process node has no group action",
        ),
    ] {
        assert_rejected(source, location, message);
    }
}

fn warnings(source: &str) -> Vec<(String, usize, usize)> {
    let checked = check::check(parser::parse("model.tal", source).unwrap())
        .unwrap_or_else(|error| panic!("{error}"));
    check::warnings(&checked)
        .into_iter()
        .filter(|warning| warning.kind == check::CheckWarningKind::UnreachedStage)
        .map(|warning| (warning.message, warning.span.line, warning.span.column))
        .collect()
}

#[test]
fn a_stage_that_no_action_reaches_is_a_warning() {
    let source = model(
        "action go(self: node[A -> B]) {}\naction back(self: node[B -> A]) {}\naction stay(self: node[C]) { next {} }\n",
    );
    assert_eq!(
        warnings(&source),
        [(
            "no action reaches stage C of process node".to_string(),
            5,
            3
        )]
    );
    let source = model(
        "action go(self: node[_ -> B]) {}\naction stay(self: node[C -> {C}]) { next { pc'[self] = C } }\n",
    );
    assert_eq!(
        warnings(&source),
        [(
            "no action reaches stage C of process node".to_string(),
            5,
            3
        )]
    );
    let source = model(
        "action go(self: node[_ - {C} -> {B, C}]) { next { pc'[self] = if count > 0 { B } else { C } } }\n",
    );
    assert!(warnings(&source).is_empty());
}

#[test]
fn the_init_sets_the_initial_stages() {
    let process = "const ids = 1..2\nprocess node(ids) tracks pc: Pc {\n  A\n  B\n  C\n}\n";
    let members = "action go(self: node[A -> B]) {}\nstep { node }\nspec main {}\n";
    let literal = format!(
        "{process}init {{\n  choose ones in set.subsets(ids) {{\n    pc = {{i in ids |-> if i in ones {{ A }} else {{ B }}}}\n  }}\n}}\n{members}"
    );
    assert_eq!(
        warnings(&literal),
        [(
            "no action reaches stage C of process node".to_string(),
            5,
            3
        )]
    );
    let any = format!(
        "{process}const first = {{1: C, 2: A}}\ninit {{ pc = {{i in ids |-> first[i]}} }}\n{members}"
    );
    assert!(warnings(&any).is_empty());
}

#[test]
fn process_is_a_keyword_only_at_the_start_of_a_declaration() {
    for path in [
        "tests/fixtures/symmetry/temporal-fairness.tal",
        "tests/fixtures/contracts/records.tal",
    ] {
        let source = std::fs::read_to_string(path).unwrap();
        assert!(source.contains("process"), "{path}");
        parser::parse(path, &source).unwrap_or_else(|error| panic!("{error}"));
    }
    for source in [
        "const process = 1\n",
        "const tracks = 1\n",
        "const start = 1\n",
        "type R {\n  R(process: Int)\n}\n",
        "action serve(process: Int) { next {} }\n",
    ] {
        parser::parse("word.tal", source).unwrap_or_else(|error| panic!("{source}: {error}"));
    }
}

#[test]
fn a_guarded_stage_write_keeps_the_stage_when_its_guard_is_false() {
    let hint = "write pc'[self] = if c { B } else { C }";
    for members in [
        "action go(self: node[A -> {B, C}]) { next { if count > 0 { pc'[self] = B } } }\n",
        "action go(self: node[A -> {B, C}]) { next { if count > 0 { pc'[self] = B } else { count' = 1 } } }\n",
    ] {
        assert_rejected(
            &model(members),
            "pc'[self] = B",
            &format!(
                "this path keeps stage A, which is not a target of this member, when the guard of this write is false; the header allows B, C; {hint}"
            ),
        );
    }
    for members in [
        "action go(self: node[A -> {B, C}]) { next { if count > 0 { pc'[self] = B } else { pc'[self] = C } } }\n",
        "action go(self: node[A -> {B, C}]) { next { if self in {1} { pc'[self] = B } else { pc'[self] = C } } }\n",
        "action go(self: node[A -> {B, C}]) { next {\n  if count > 0 { pc'[self] = B } else if count < 0 { pc'[self] = C } else { pc'[self] = B }\n} }\n",
        "action go(self: node[A -> {A, B}]) { next { if count > 0 { pc'[self] = B } else { pc'[self] = A } } }\n",
        "action go(self: node[A -> {A, B}]) { next { if count > 0 { pc'[self] = B } } }\n",
    ] {
        let source = model(members);
        let declarations =
            parser::parse("model.tal", &source).unwrap_or_else(|error| panic!("{error}\n{source}"));
        check::check(declarations).unwrap_or_else(|error| panic!("{error}\n{source}"));
    }
}
