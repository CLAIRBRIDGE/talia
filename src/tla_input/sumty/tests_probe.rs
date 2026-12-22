use super::solve;
use super::tests::ORDERS;
use crate::tla_input::Refusal;

fn shown(result: &Result<super::Solved, Refusal>) -> String {
    match result {
        Ok(solved) => format!("{solved:#?}"),
        Err(refusal) => format!("REFUSED {}: {}", refusal.place, refusal.message),
    }
}

#[test]
#[ignore = "a probe over whole models, run by hand"]
fn probe_whole_models() {
    let list = std::env::var("TALIA_SUMTY_PROBE").unwrap_or_default();
    for line in list.lines().filter(|line| !line.trim().is_empty()) {
        let (tla, cfg) = line.trim().split_once(' ').expect("`module.tla model.cfg`");
        let model = match crate::tla_input::load::load(tla.as_ref(), cfg.as_ref()) {
            Ok(model) => model,
            Err(refusal) => {
                println!(
                    "== {cfg}\nDOES NOT LOAD {}: {}",
                    refusal.place, refusal.message
                );
                continue;
            }
        };
        let first = shown(&solve(&model, ORDERS[0]));
        let differ: Vec<String> = ORDERS[1..]
            .iter()
            .filter(|order| shown(&solve(&model, **order)) != first)
            .map(|order| format!("{order:?}"))
            .collect();
        println!("== {cfg}\norders that differ: {differ:?}\n{first}");
    }
}
