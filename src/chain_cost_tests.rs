use crate::test_allocation::measure;

const FORMS: [(&str, u64, u64); 7] = [
    ("and", 500_000, 64_000),
    ("or", 110_000, 64_000),
    ("sum", 60_000, 64_000),
    ("minus", 50_000, 64_000),
    ("union", 200_000, 64_000),
    ("concat", 200_000, 64_000),
    ("iff", 300_000, 64_000),
];

fn chain_model(form: &str, n: usize) -> String {
    let chain = |operator: &str, terms: Vec<String>| terms.join(&format!(" {operator}\n  "));
    let body = match form {
        "and" => chain("&&", (0..n).map(|k| format!("value >= -{k}")).collect()),
        "or" => chain("||", (0..n).map(|k| format!("value >= {k}")).collect()),
        "sum" => {
            let terms = (0..n)
                .map(|k| if k % 2 == 0 { "value" } else { "-value" })
                .collect::<Vec<_>>();
            format!("{} == 0", terms.join(" + "))
        }
        "minus" => {
            let terms = (0..n / 2)
                .map(|k| format!(" + {k} - {k}"))
                .collect::<String>();
            format!("value{terms} == value")
        }
        "union" => format!(
            "value in {}",
            chain(
                "union",
                (0..n).map(|k| format!("{{value + {k}}}")).collect()
            )
        ),
        "concat" => format!(
            "length({}) == {n}",
            chain("+", (0..n).map(|k| format!("[value + {k}]")).collect())
        ),
        "iff" => chain("<=>", (0..n).map(|k| format!("value >= -{k}")).collect()),
        "ifchain" => {
            let arms = (0..n)
                .map(|k| format!("if value == -{k} {{\n    value >= 0\n  }} else "))
                .collect::<String>();
            format!("{arms}{{\n    True\n  }}")
        }
        _ => unreachable!("unknown chain form {form}"),
    };
    format!(
        "state value: Int\ninit {{ value = 0 }}\nstep {{ next {{}} }}\ninvariant large {{ {body} }}\nspec main {{}}\n"
    )
}

#[test]
fn long_operator_chains_parse_check_and_compile_in_linear_bytes() {
    for (form, allocated_per_term, peak_per_term) in FORMS {
        for n in [1_000, 10_000] {
            let source = chain_model(form, n);
            let ((), usage) = crate::stack::grow(|| {
                measure(|| {
                    let declarations = crate::parser::parse("chain.tal", &source).unwrap();
                    let checked = crate::check::check(declarations).unwrap();
                    crate::backend::compile(&checked, "Model").unwrap();
                })
            });
            let terms = n as u64;
            eprintln!(
                "chain {form} n={n}: {} bytes allocated, {} bytes at peak, per term {} and {}",
                usage.allocated,
                usage.peak,
                usage.allocated / terms,
                usage.peak / terms
            );
            assert!(
                usage.allocated <= allocated_per_term * terms,
                "{form} n={n}: {} bytes allocated, bound {}",
                usage.allocated,
                allocated_per_term * terms
            );
            assert!(
                usage.peak <= peak_per_term * terms,
                "{form} n={n}: {} bytes at peak, bound {}",
                usage.peak,
                peak_per_term * terms
            );
        }
    }
}

#[cfg(feature = "native")]
#[test]
fn long_conjunction_formats_in_linear_bytes() {
    for n in [1_000, 10_000] {
        let source = chain_model("and", n);
        let (formatted, usage) = crate::stack::grow(|| {
            measure(|| crate::format::format_checked("chain.tal", &source).unwrap())
        });
        assert!(formatted.contains("value >= -1 &&"), "{formatted}");
        let terms = n as u64;
        eprintln!(
            "fmt and n={n}: {} bytes allocated, {} bytes at peak",
            usage.allocated, usage.peak
        );
        assert!(
            usage.allocated <= 1_300_000 * terms,
            "fmt n={n}: {} bytes allocated",
            usage.allocated
        );
        assert!(
            usage.peak <= 64_000 * terms,
            "fmt n={n}: {} bytes at peak",
            usage.peak
        );
    }
}

#[test]
fn temporal_answers_cost_one_visit_per_node() {
    for n in [200, 400] {
        let source = chain_model("ifchain", n);
        let visits = crate::stack::grow(|| {
            let declarations = crate::parser::parse("chain.tal", &source).unwrap();
            let checked = crate::check::check(declarations).unwrap();
            let before = crate::test_allocation::temporal_visits();
            crate::backend::compile(&checked, "Model").unwrap();
            crate::test_allocation::temporal_visits() - before
        });
        eprintln!("temporal ifchain n={n}: {visits} visits");
        assert!(visits <= 100 * n as u64, "n={n}: {visits} visits");
    }
}
