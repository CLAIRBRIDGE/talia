mod branch_overlap;
mod grammar;
mod notin;
mod parentheses;
#[expect(
    clippy::module_inception,
    reason = "Keep existing integration test names usable as filters"
)]
mod parser;
mod primes;
mod textmate;

mod correctness;
