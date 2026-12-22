use super::*;

fn import(spec: &str) -> (Option<i32>, String, String) {
    let out = new_folder(&format!("prec-{spec}"));
    let tla = fixture(&format!("semantic/precedence/{spec}.tla"));
    let cfg = tla.with_extension("cfg");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let text = std::fs::read_to_string(out.join(format!("{spec}.tal"))).unwrap_or_default();
    let _ = std::fs::remove_dir_all(&out);
    (
        output.status.code(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
        text,
    )
}

#[test]
fn mixes_that_sany_parses_are_parsed_as_sany_does() {
    for (spec, tree) in [
        ("PrecOplusMinus", "op_op_lus(2, 3 - 1)"),
        ("PrecOplusTimes", "op_op_lus(2, 3 * 2)"),
        ("PrecOminusTimes", "op_ominus(5, 2 * 2)"),
        ("PrecOminusPlus", "op_ominus(5, 2) + 1"),
        ("PrecCircledPlusMinus", "op_plus(2, 3 - 1)"),
        ("AcceptDomainCup", "(1..length([7])) union {5}"),
        ("AcceptDomainDots", "1..2 == 1 .. 2"),
        ("AcceptNegPlus", "-1 + 2"),
        ("AcceptNotEq", "!(1 == 2)"),
        ("AcceptSubsetCup", "set.subsets({1}) union {{5}}"),
        ("AcceptUnionCap", "intersect {2}"),
        ("ChainCap", "({1, 2} intersect {2, 3}) intersect {2}"),
        ("ChainCirc", "[1] + [2] + [3]"),
        ("ChainCup", "({1} union {2}) union {3}"),
        ("ChainLand", "True && True && False"),
        ("ChainLor", "False || False || True"),
        ("ChainTimes", "for x_2 in {1}, x_3 in {2}, x_4 in {3}"),
    ] {
        let (code, stderr, text) = import(spec);
        assert_eq!(code, Some(0), "{spec}: {stderr}");
        assert!(text.contains(tree), "{spec}: {tree:?} not in {text}");
    }
    for spec in [
        "AcceptBoxImplies",
        "AcceptDiamondAnd",
        "AcceptDiamondLeadsTo",
        "AcceptDomainDotsBare",
    ] {
        let (code, stderr, _) = import(spec);
        assert_eq!(code, Some(0), "{spec}: {stderr}");
    }
    let (_, stderr, text) = import("PrecSubsetDots");
    assert!(!text.contains("set.subsets(1 .. 2)"), "{stderr}{text}");
}

#[test]
fn mixes_that_sany_rejects_are_refused_as_conflicts() {
    for spec in [
        "ChainLeq",
        "ChainOslash",
        "PrecBangChain",
        "PrecDiamondEq",
        "PrecBoxEq",
        "PrecDomainDollar",
        "PrecDomainPlus",
        "PrecEnabledEq",
        "PrecNegDollar",
        "PrecOminusMinus",
        "PrecOplusPlus",
        "PrecSubsetX",
        "PrecUnchangedEq",
        "PrecUnionX",
        "PrecWrChain",
        "PrecWrHat",
    ] {
        let (code, stderr, _) = import(spec);
        assert_eq!(code, Some(2), "{spec}: {stderr}");
        assert!(
            stderr.contains("TLA+ syntax: ")
                && stderr.contains("need parentheses (their precedences overlap)"),
            "{spec}: {stderr}"
        );
    }
}

#[test]
fn synonym_chains_pass_the_precedence_check() {
    for spec in [
        "ChainOplus",
        "ChainOplusRev",
        "ChainOminus",
        "ChainOdot",
        "ChainOtimes",
    ] {
        let (code, stderr, _) = import(spec);
        assert_eq!(code, Some(2), "{spec}: {stderr}");
        assert!(
            !stderr.contains("need parentheses") && stderr.contains("unknown name"),
            "{spec}: {stderr}"
        );
    }
}
