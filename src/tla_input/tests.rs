use super::ast::{DefBody, Kind, Unit};
use super::{lexer, parser::Parser};

fn module(text: &str) -> super::ast::Module {
    let tokens = lexer::lex("t.tla", text).unwrap();
    Parser::new("t.tla", tokens).module().unwrap()
}

fn body(text: &str, name: &str) -> Kind {
    let module = module(text);
    for unit in module.units {
        if let Unit::Def(def) = unit
            && def.name == name
        {
            let DefBody::Expr(body) = def.body else {
                panic!("not an expression")
            };
            return body.kind;
        }
    }
    panic!("no definition {name}")
}

fn shape(kind: &Kind) -> String {
    match kind {
        Kind::Junction(and, items) => format!(
            "{}[{}]",
            if *and { "and" } else { "or" },
            items
                .iter()
                .map(|item| shape(&item.kind))
                .collect::<Vec<_>>()
                .join(" ")
        ),
        Kind::Binary(op, a, b) => format!("({} {op} {})", shape(&a.kind), shape(&b.kind)),
        Kind::Name(name, args) if args.is_empty() => name.clone(),
        Kind::Num(value) => value.to_string(),
        Kind::Prime(inner) => format!("{}'", shape(&inner.kind)),
        other => format!("{other:?}").chars().take(12).collect(),
    }
}

#[test]
fn bulleted_lists_end_at_their_column() {
    let text = "---- MODULE t ----\nVARIABLE x, y\nA ==\n  /\\ x = 1\n  /\\ \\/ y = 2\n     \\/ y = 3\n  /\\ x' = x\nB == 0\n====\n";
    assert_eq!(
        shape(&body(text, "A")),
        "and[(x = 1) or[(y = 2) (y = 3)] (x' = x)]"
    );
    assert_eq!(shape(&body(text, "B")), "0");
}

#[test]
fn precedence_follows_the_book() {
    let text = "---- MODULE t ----\nA == a + b * c = d /\\ e\nB == x \\in S \\cup T\n====\n";
    assert_eq!(shape(&body(text, "A")), "and[((a + (b * c)) = d) e]");
    assert_eq!(shape(&body(text, "B")), "(x \\in (S \\cup T))");
}

#[test]
fn overlapping_precedence_is_an_error() {
    let text = "---- MODULE t ----\nA == a \\X b + c\n====\n";
    let tokens = lexer::lex("t.tla", text).unwrap();
    let error = Parser::new("t.tla", tokens).module().unwrap_err();
    assert!(error.to_string().contains("need parentheses"), "{error}");
}

#[test]
fn proofs_are_skipped_to_the_next_unit() {
    let text = "---- MODULE t ----\nTHEOREM T == A => B\n<1>1. A\n  BY DEF A\n<1> QED\n  OBVIOUS\nC == 1\n====\n";
    let module = module(text);
    let names: Vec<String> = module
        .units
        .iter()
        .filter_map(|unit| match unit {
            Unit::Def(def) => Some(def.name.clone()),
            _ => None,
        })
        .collect();
    assert_eq!(
        names,
        vec!["T".to_string(), "T!:".to_string(), "C".to_string()]
    );
}

#[test]
fn set_forms_and_functions() {
    let text = "---- MODULE t ----\nA == {x \\in S : x > 1}\nB == {x + 1 : x \\in S}\nC == [i \\in S |-> i]\nD == [r EXCEPT !.a = @ + 1]\nE == [Next]_v\n====\n";
    assert!(matches!(body(text, "A"), Kind::SetFilter(..)));
    assert!(matches!(body(text, "B"), Kind::SetMap(..)));
    assert!(matches!(body(text, "C"), Kind::FnCons(..)));
    assert!(matches!(body(text, "D"), Kind::Except(..)));
    assert!(matches!(body(text, "E"), Kind::Action(true, ..)));
}

#[test]
fn a_small_spec_imports_and_checks() {
    let folder = std::env::temp_dir().join(format!("talia-tla-input-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let tla = folder.join("Counter.tla");
    std::fs::write(
        &tla,
        "---- MODULE Counter ----\nEXTENDS Naturals\nCONSTANT N\nVARIABLE x\nInit == x = 0\nInc == x < N /\\ x' = x + 1\nReset == x = N /\\ x' = 0\nNext == Inc \\/ Reset\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nInRange == x \\in 0..N\nBack == []<>(x = 0)\n====\n",
    )
    .unwrap();
    std::fs::write(
        folder.join("Counter.cfg"),
        "CONSTANT N = 3\nSPECIFICATION Spec\nINVARIANT InRange\nPROPERTY Back\n",
    )
    .unwrap();
    let import = super::import(&tla, None);
    std::fs::remove_dir_all(&folder).unwrap();
    let import = import.unwrap();
    assert!(import.text.contains("param n: Int"), "{}", import.text);
    assert!(import.text.contains("fair next_"), "{}", import.text);
    assert_eq!(
        import.properties,
        vec![
            ("InRange".into(), "in_range".into()),
            ("Back".into(), "back".into())
        ]
    );
}

#[test]
fn an_undetermined_variable_stops_the_run_where_tlc_stops() {
    let folder = std::env::temp_dir().join(format!("talia-tla-refuse-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let tla = folder.join("Half.tla");
    std::fs::write(
        &tla,
        "---- MODULE Half ----\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x' = 1\n====\n",
    )
    .unwrap();
    std::fs::write(folder.join("Half.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let result = super::import(&tla, None);
    std::fs::remove_dir_all(&folder).unwrap();
    let text = result.unwrap().text;
    assert!(
        text.contains("an action path that does not set y' (TLC stops: the successor state is not completely specified)"),
        "{text}"
    );
}

#[test]
fn a_user_infix_symbol_is_a_call_and_an_instance_name_is_one_name() {
    let text = "---- MODULE t ----\nA == x \\prec y\nB == I!Op(x, 1)\nC == x \\cup y\n====\n";
    let Kind::Name(name, args) = body(text, "A") else {
        panic!("not a call")
    };
    assert_eq!((name.as_str(), args.len()), ("\\prec", 2));
    let Kind::Name(name, args) = body(text, "B") else {
        panic!("not a call")
    };
    assert_eq!((name.as_str(), args.len()), ("I!Op", 2));
    assert_eq!(shape(&body(text, "C")), "(x \\cup y)");
}

#[test]
fn instance_keeps_its_substitutions() {
    let module =
        module("---- MODULE t ----\nI == INSTANCE M WITH a <- 1, b <- x\nINSTANCE N\n====\n");
    let mut seen = Vec::new();
    for unit in module.units {
        match unit {
            Unit::Def(def) => {
                let DefBody::Instance(instance) = def.body else {
                    panic!("not an instance")
                };
                let with: Vec<&str> = instance
                    .with
                    .iter()
                    .map(|(name, _)| name.as_str())
                    .collect();
                seen.push(format!(
                    "{} {} {}",
                    def.name,
                    instance.module,
                    with.join(",")
                ));
            }
            Unit::Instance(instance) => seen.push(format!("- {}", instance.module)),
            _ => {}
        }
    }
    assert_eq!(seen, ["I M a,b", "- N"]);
}

#[test]
fn symbols_and_instance_names_are_spelled_in_letters() {
    use super::names::snake;
    assert_eq!(snake("\\prec"), "op_prec");
    assert_eq!(snake("++"), "op_plus_plus");
    assert_eq!(snake("I!Op"), "i_op");
    assert_eq!(snake(super::types::SHAPE), "record_shape");
}

#[test]
fn constant_calls_are_walked_once_per_call_site() {
    let steps = |k: usize| {
        let folder =
            std::env::temp_dir().join(format!("talia-tla-growth-{}-{k}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let mut text = String::from(
            "---- MODULE G ----\nEXTENDS Integers\nVARIABLE x\nS == {1, 2}\nA0(T) == CHOOSE v \\in T : \\A w \\in T : v <= w\n",
        );
        for i in 1..=k {
            text.push_str(&format!("A{i}(T) == A{}(S) + A{}(S)\n", i - 1, i - 1));
        }
        text.push_str(&format!(
            "Init == x = 0\nNext == x' = x\nInv == (CHOOSE s \\in {{1, 2}} : A{k}(S) >= s) >= x\n====\n"
        ));
        let tla = folder.join("G.tla");
        std::fs::write(&tla, text).unwrap();
        std::fs::write(
            folder.join("G.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        )
        .unwrap();
        let before = super::emit::stops::walk_steps();
        let result = super::import(&tla, None);
        let after = super::emit::stops::walk_steps();
        std::fs::remove_dir_all(&folder).unwrap();
        result.unwrap_or_else(|error| panic!("{error}"));
        after - before
    };
    let (small, large) = (steps(6), steps(12));
    assert!(
        large < 3 * small,
        "walk steps {small} for 6 operators, {large} for 12"
    );
}

#[test]
fn the_written_cfg_keeps_the_order_of_the_constant_lines() {
    use super::cfg::{Constant, Value, parse, write};
    let text =
        "CONSTANTS\n  None = [M]b\n  S = {a, b}\n  D <-[M] E\nCONSTANT\n  T = c\n  U = [M]d\n";
    let mut cfg = parse("t.cfg", text).unwrap();
    let constants = |text: &str| -> Vec<String> {
        text.lines()
            .filter(|line| !line.starts_with("CONSTANT") && !line.starts_with("CHECK"))
            .map(|line| line.trim().to_string())
            .collect()
    };
    let written = write(&cfg, &[], &[], false);
    assert_eq!(
        constants(&written),
        [
            "None = [M]b",
            "S = {a, b}",
            "D <-[M] E",
            "T = c",
            "U = [M]d"
        ],
        "{written}"
    );
    let place = super::Place::new("t.cfg", usize::MAX, 1);
    cfg.constants
        .push(Constant::Value("z".into(), Value::Model("z".into()), place));
    let written = write(&cfg, &[], &[], false);
    assert_eq!(
        constants(&written),
        [
            "None = [M]b",
            "S = {a, b}",
            "D <-[M] E",
            "T = c",
            "U = [M]d",
            "z = z"
        ],
        "{written}"
    );
}
