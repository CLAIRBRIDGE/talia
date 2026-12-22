mod collections;
mod compare;
mod generate;
mod known;
mod run;
mod scalars;
mod twins;
mod types;

use generate::Generator;
use run::Tally;
use std::{fmt::Write as _, fs, path::PathBuf};

pub const FORMS: &[&str] = &[
    "int.lit",
    "int.var",
    "int.add",
    "int.sub",
    "int.mul",
    "int.div",
    "int.mod",
    "int.div_call",
    "int.mod_call",
    "int.pow",
    "int.neg",
    "int.abs",
    "int.min",
    "int.max",
    "int.set_size",
    "int.list_length",
    "int.map_size",
    "int.pos",
    "int.field",
    "int.index",
    "int.lookup",
    "int.pick",
    "int.pick_filter",
    "int.set_max",
    "int.set_min",
    "int.list_max",
    "int.list_min",
    "int.if",
    "int.case",
    "int.case_shape",
    "int.call",
    "int.sum_on",
    "bool.lit",
    "bool.var",
    "bool.not",
    "bool.and",
    "bool.or",
    "bool.implies",
    "bool.iff",
    "bool.eq",
    "bool.ne",
    "bool.eq_twin",
    "bool.lt",
    "bool.le",
    "bool.gt",
    "bool.ge",
    "bool.in",
    "bool.notin",
    "bool.in_list",
    "bool.in_map",
    "bool.subseteq",
    "bool.all",
    "bool.any",
    "bool.all_list",
    "bool.is_empty",
    "bool.list_contains",
    "bool.is_prefix",
    "bool.if",
    "str.lit",
    "str.var",
    "str.if",
    "str.index",
    "str.lookup",
    "str.pick",
    "str.pos",
    "color.lit",
    "color.var",
    "color.if",
    "color.index",
    "color.lookup",
    "color.pick",
    "color.set_max",
    "color.set_min",
    "color.list_max",
    "color.list_min",
    "color.field",
    "color.pos",
    "rec.lit",
    "rec.var",
    "rec.if",
    "rec.index",
    "rec.lookup",
    "rec.pick",
    "rec.set_max",
    "rec.set_min",
    "rec.list_max",
    "rec.list_min",
    "rec.copy",
    "rec.make",
    "shape.lit",
    "shape.var",
    "shape.if",
    "shape.index",
    "shape.lookup",
    "shape.pick",
    "shape.make",
    "pair.lit",
    "pair.var",
    "pair.if",
    "pair.index",
    "pair.lookup",
    "pair.pick",
    "pair.set_max",
    "pair.set_min",
    "pair.list_max",
    "pair.list_min",
    "pair.make",
    "set.lit",
    "set.var",
    "set.union",
    "set.intersect",
    "set.diff",
    "set.insert",
    "set.remove",
    "set.filter",
    "set.filter_pattern",
    "set.image",
    "set.image_filter",
    "set.range",
    "set.range_call",
    "set.enum",
    "set.keys",
    "set.to_set",
    "set.subsets",
    "set.product",
    "set.empty",
    "list.lit",
    "list.var",
    "list.concat",
    "list.append",
    "list.rest",
    "list.slice",
    "list.filter",
    "list.image",
    "list.to_list",
    "list.remove_at",
    "list.empty",
    "map.lit",
    "map.lit_dup",
    "map.lit_dup_computed",
    "map.var",
    "map.update",
    "map.from_keys",
    "map.insert",
];

fn compare(generator: &mut Generator, count: usize) -> (Tally, Vec<Vec<run::Row>>) {
    let (batches, dropped, rejected) = run::generate(generator, count, 25);
    let mut tally = Tally {
        dropped,
        rejected,
        ..Tally::default()
    };
    let mut all = Vec::new();
    for batch in batches {
        let rows = run::evaluate(batch).expect("a batch of checked constants compiles");
        tally.add(&rows);
        all.push(rows);
    }
    (tally, all)
}

#[test]
fn generated_constants_agree_on_every_evaluator() {
    let mut generator = Generator::new(20_261_110, false);
    generator.repeated_keys = true;
    let (tally, _) = compare(&mut generator, 200);
    assert!(
        tally.dropped.len() <= 4,
        "generator wrote constants that do not type-check: {:#?}",
        tally.dropped
    );
    assert_eq!(tally.rows + tally.dropped.len() + tally.rejected.len(), 200);
    eprintln!(
        "repeated keys: {} rejected by the checker ({} written as a repeat); computed: {} located errors, {} not evaluated, {} other errors",
        tally.rejected.len(),
        tally.rejected.iter().filter(|(_, marked)| *marked).count(),
        tally.repeated_runtime,
        tally.repeated_unevaluated,
        tally.repeated_other
    );
    assert!(tally.faults.is_empty(), "{}", tally.faults.join("\n"));
}

fn env(name: &str, default: usize) -> usize {
    std::env::var(name)
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(default)
}

fn write_engine_models(folder: &std::path::Path, batches: &[Vec<run::Row>]) -> usize {
    fs::create_dir_all(folder).unwrap();
    let mut written = 0;
    for (index, rows) in batches.iter().enumerate() {
        let kept = rows
            .iter()
            .filter(|row| row.native_value.is_some())
            .collect::<Vec<_>>();
        let cases = kept
            .iter()
            .map(|row| run::Case {
                name: row.case.name.clone(),
                ty: row.case.ty.clone(),
                text: row.case.text.clone(),
                forms: row.case.forms.clone(),
            })
            .collect::<Vec<_>>();
        let source = run::model(&cases, &run::invariants(&kept));
        fs::write(folder.join(format!("batch_{index}.tal")), source).unwrap();
        let mut tsv = String::new();
        for row in &kept {
            written += 1;
            writeln!(
                tsv,
                "v{}\t{}\t{}\t{}\t{}",
                &row.case.name[1..],
                row.case.forms.join(","),
                row.case.text.replace('\n', " "),
                row.native.short(),
                row.case.ty.syntax()
            )
            .unwrap();
        }
        fs::write(folder.join(format!("batch_{index}.tsv")), tsv).unwrap();
    }
    written
}

#[test]
#[ignore = "large run; scripts/testing/consteval_compare.sh"]
fn large_comparison() {
    let seed = env("TALIA_CONSTEVAL_SEED", 1) as u64;
    let out = PathBuf::from(std::env::var("TALIA_CONSTEVAL_OUT").expect("TALIA_CONSTEVAL_OUT"));
    let mut generator = Generator::new(seed, false);
    generator.repeated_keys = true;
    let (tally, _) = compare(&mut generator, env("TALIA_CONSTEVAL_COUNT", 12000));
    let engines = env("TALIA_CONSTEVAL_ENGINE", 2400);
    let mut tlc = Generator::new(seed + 1, true);
    tlc.repeated_keys = true;
    let (tlc_tally, tlc_batches) = compare(&mut tlc, engines);
    let mut z3 = Generator::new(seed + 2, false);
    z3.repeated_keys = true;
    z3.strings = false;
    let (z3_tally, z3_batches) = compare(&mut z3, engines);
    let written = [
        write_engine_models(&out.join("tlc"), &tlc_batches),
        write_engine_models(&out.join("z3"), &z3_batches),
    ];
    let mut summary = String::new();
    for (label, tally, counts) in [
        ("in-process", &tally, &generator.counts),
        ("TLC models, in-process", &tlc_tally, &tlc.counts),
        ("Z3 models, in-process", &z3_tally, &z3.counts),
    ] {
        writeln!(
            summary,
            "== {label}: seed {seed}, {} constants read",
            tally.rows
        )
        .unwrap();
        writeln!(
            summary,
            "dropped (did not type-check): {}",
            tally.dropped.len()
        )
        .unwrap();
        for (text, error) in tally.dropped.iter().take(20) {
            writeln!(summary, "  {text}\n    {error}").unwrap();
        }
        writeln!(summary, "compile-time vs native: {:?}", tally.compile).unwrap();
        writeln!(summary, "z3-fold vs native: {:?}", tally.symbolic).unwrap();
        writeln!(
            summary,
            "repeated keys: {} rejected by the checker ({} written as a repeat); computed: {} located errors, {} not evaluated, {} other errors",
            tally.rejected.len(),
            tally.rejected.iter().filter(|(_, marked)| *marked).count(),
            tally.repeated_runtime,
            tally.repeated_unevaluated,
            tally.repeated_other
        )
        .unwrap();
        for (text, _) in tally.rejected.iter().filter(|(_, marked)| !marked).take(20) {
            writeln!(summary, "  rejected, not written as a repeat: {text}").unwrap();
        }
        writeln!(summary, "faults: {}", tally.faults.len()).unwrap();
        let sparse = FORMS
            .iter()
            .map(|form| (*form, counts.get(form).copied().unwrap_or(0)))
            .filter(|(_, count)| *count < 20)
            .collect::<Vec<_>>();
        writeln!(summary, "forms under 20: {sparse:?}").unwrap();
        writeln!(summary, "form counts: {counts:?}").unwrap();
        writeln!(
            summary,
            "refusals (evaluator form: count): {:?}",
            tally.refusals
        )
        .unwrap();
    }
    writeln!(
        summary,
        "engine constants written: TLC {}, Z3 {}",
        written[0], written[1]
    )
    .unwrap();
    fs::write(out.join("summary.txt"), &summary).unwrap();
    let faults = [
        tally.faults.clone(),
        tlc_tally.faults.clone(),
        z3_tally.faults.clone(),
    ]
    .concat();
    fs::write(out.join("faults.txt"), faults.join("\n")).unwrap();
    println!("{summary}");
}
