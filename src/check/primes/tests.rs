use super::*;

#[test]
fn generated_refinement_helpers_skip_authored_prime_rewrites() {
    let mut declarations = crate::parser::parse(
        "prime-scope.tal",
        "state xs: List(Int)\ninvariant authored { xs.size' >= 0 }\ninvariant mapped__talia_refinement_step { let frozen = xs\nfrozen' == xs' }\n",
    )
    .unwrap();
    let generated = format!("{:?}", declarations[2].kind);
    let rewrites = canonicalize_property_primes(&mut declarations).unwrap();
    assert_eq!(rewrites.len(), 1);
    assert_eq!(format!("{:?}", declarations[2].kind), generated);
}
