use super::decl::{AtomDecl, AtomValue, CtorDecl, Mapping, Payload, SumDecl, Tables};
use super::graph::{Cls, Graph};
use super::resolve::Resolver;
use super::ty::{Head, Nil, STy};
use crate::tla_input::Place;
use std::collections::BTreeMap;

fn place(line: usize) -> Place {
    Place::new("T.tla", line, 1)
}

fn tables() -> Tables {
    Tables {
        enums: vec![
            ("Val".into(), vec!["v1".into()]),
            ("Proc".into(), vec!["p1".into()]),
        ],
        lones: vec![("NoVal".into(), "NoVal".into()), ("M".into(), "M".into())],
        atoms: vec![
            AtomDecl {
                name: "NIL".into(),
                value: AtomValue::Model("NIL".into()),
                at: place(100),
            },
            AtomDecl {
                name: "NONE".into(),
                value: AtomValue::Model("NONE".into()),
                at: place(101),
            },
        ],
        sums: vec![SumDecl {
            name: "IntOrVal".into(),
            mapping: Mapping::Kind,
            ctors: vec![
                CtorDecl {
                    name: "A".into(),
                    payload: Payload::One(STy::Int),
                    tag: None,
                },
                CtorDecl {
                    name: "B".into(),
                    payload: Payload::One(STy::Enum(0)),
                    tag: None,
                },
            ],
            at: place(102),
        }],
        ..Tables::default()
    }
}

fn kinds() -> Vec<STy> {
    vec![
        STy::Int,
        STy::Str,
        STy::Enum(0),
        STy::Enum(1),
        STy::Lone(0),
        STy::Lone(1),
        STy::Atom(0),
        STy::Atom(1),
        STy::Sum(0),
        STy::Set(Box::new(STy::Int)),
        STy::Record(BTreeMap::from([("a".to_string(), STy::Int)])),
        STy::Tuple(vec![STy::Int, STy::Int]),
        STy::Opt(Box::new(STy::Int), Nil::Atom(0)),
    ]
}

type Outcome = (Result<STy, (usize, String)>, Vec<String>);

fn res(tables: &Tables, graph: &Graph, root: Cls, indices: &[usize], reach: bool) -> Outcome {
    let all = kinds();
    let mut r = Resolver::new(graph, tables);
    if reach {
        r.reach.insert(root);
    }
    let items = indices
        .iter()
        .map(|&i| {
            (
                all[i].head().expect("a known kind"),
                all[i].clone(),
                place(i + 1),
            )
        })
        .collect();
    let result = r.combine(root, items).map_err(|(at, text)| (at.line, text));
    (
        result,
        r.aliases.iter().map(|pair| format!("{pair:?}")).collect(),
    )
}

fn permutations(items: &[usize]) -> Vec<Vec<usize>> {
    if items.len() <= 1 {
        return vec![items.to_vec()];
    }
    let mut out = Vec::new();
    for (i, first) in items.iter().enumerate() {
        let mut rest = items.to_vec();
        rest.remove(i);
        for mut tail in permutations(&rest) {
            tail.insert(0, *first);
            out.push(tail);
        }
    }
    out
}

#[test]
fn res_is_a_function_of_the_set_of_heads() {
    let tables = tables();
    let mut graph = Graph::new(&tables);
    let root = graph.fresh();
    let n = kinds().len();
    let mut sets: Vec<Vec<usize>> = Vec::new();
    for a in 0..n {
        for b in a + 1..n {
            sets.push(vec![a, b]);
            for c in b + 1..n {
                sets.push(vec![a, b, c]);
            }
        }
    }
    for set in sets {
        for reach in [false, true] {
            let first = res(&tables, &graph, root, &set, reach);
            for order in permutations(&set) {
                assert_eq!(
                    res(&tables, &graph, root, &order, reach),
                    first,
                    "{set:?} in the order {order:?}"
                );
            }
        }
    }
}

#[test]
fn the_named_cases_of_the_table() {
    let tables = tables();
    let mut graph = Graph::new(&tables);
    let root = graph.fresh();
    let ok = |indices: &[usize], reach: bool| res(&tables, &graph, root, indices, reach).0;
    assert!(matches!(ok(&[6, 7], true), Err((7, text)) if text.contains("two none values")));
    assert!(matches!(ok(&[7, 12], true), Err((8, text)) if text.contains("two none values")));
    let (lone, aliases) = res(&tables, &graph, root, &[4, 2], false);
    assert_eq!(lone, Ok(STy::Enum(0)));
    assert_eq!(aliases, vec!["(Lone(0), Enum(0))".to_string()]);
    assert_eq!(ok(&[0, 2], true), Ok(STy::Sum(0)));
    assert!(
        matches!(ok(&[0, 2], false), Err((1, text)) if text.contains("an integer and a model value"))
    );
    assert_eq!(ok(&[8, 0], false), Ok(STy::Sum(0)));
    assert_eq!(
        ok(&[0, 4], false),
        Ok(STy::Opt(Box::new(STy::Int), Nil::Lone(0)))
    );
    assert_eq!(ok(&[0, 4], true), Ok(STy::Sum(0)));
    assert_eq!(
        ok(&[6, 9], false),
        Ok(STy::Opt(
            Box::new(STy::Set(Box::new(STy::Int))),
            Nil::Atom(0)
        ))
    );
    assert!(
        matches!(ok(&[0, 1], true), Err((1, text)) if text.contains("an integer and a string"))
    );
    assert!(matches!(ok(&[10, 11], true), Err((11, _))));
    assert_eq!(
        ok(&[0, 12], false),
        Ok(STy::Opt(Box::new(STy::Int), Nil::Atom(0)))
    );
    assert_eq!(
        ok(&[0, 12], true),
        Ok(STy::Opt(Box::new(STy::Int), Nil::Atom(0)))
    );
}

#[test]
fn two_sums_that_hold_each_other_end() {
    let ctor = |name: &str, payload: STy| CtorDecl {
        name: name.into(),
        payload: Payload::One(payload),
        tag: None,
    };
    let tables = Tables {
        sums: vec![
            SumDecl {
                name: "A".into(),
                mapping: Mapping::Kind,
                ctors: vec![ctor("AB", STy::Sum(1))],
                at: place(100),
            },
            SumDecl {
                name: "B".into(),
                mapping: Mapping::Kind,
                ctors: vec![ctor("BA", STy::Sum(0))],
                at: place(101),
            },
        ],
        ..Tables::default()
    };
    let mut graph = Graph::new(&tables);
    let root = graph.fresh();
    let mut r = Resolver::new(&graph, &tables);
    assert!(r.ctors_for(0, &STy::Int).is_empty());
    assert!(!r.accepts(&STy::Sum(0), &STy::Int, 0));
    r.reach.insert(root);
    let items = vec![
        (Head::Int, STy::Int, place(1)),
        (Head::Str, STy::Str, place(2)),
    ];
    let result = r.combine(root, items).map_err(|(at, text)| (at.line, text));
    assert_eq!(
        result,
        Err((
            1,
            "one value has two kinds: an integer and a string (typing class T2)".to_string()
        ))
    );
}
