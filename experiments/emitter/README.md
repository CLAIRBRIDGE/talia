# Isolated emitter comparison

This experiment leaves the production compiler unchanged.

Start with these three implementations of the same rule:

- [rust_ast.rs](src/rust_ast.rs): construct TLA+ nodes with ordinary Rust matching.
- [rules.isle](rules.isle): typed translation rules compiled to Rust by Cranelift's ISLE.
- [next.txt](templates/next.txt): compile-time-checked Askama template.

[document.rs](src/document.rs) tests width-sensitive layout through `pretty`.
[isle.rs](src/isle.rs) contains the ISLE integration cost; do not assess only its
short rule file. [frontend.rs](src/frontend.rs) is a shared scalar-only adapter
using production parsing/checking. The borrowed `tla-syntax` AST/printer has known
failures captured by this experiment and is not recommended for production reuse.

## Run

From the repository root, with Rust 1.95, Java and the pinned TLC jar available:

```sh
cargo test --manifest-path experiments/emitter/Cargo.toml --locked
python3 experiments/emitter/validate.py --out artifacts/emitter-comparison

# The library audit takes a fresh accepted/rejected compiler corpus report.
python3 scripts/conformance/validate_compiler_corpus.py --out artifacts/emitter-corpus
python3 experiments/emitter/probe_library.py \
  --corpus artifacts/emitter-corpus/corpus.json --out artifacts/emitter-library-audit
```

`validate.py` checks six finite graphs against handwritten expectations, first for
the canonical compiler, then five rendering/translation combinations. It records
failed candidates as findings and exits successfully only when the matrix
completes and the deliberately incorrect swap is detected. Inspect
`all_candidates_match` and the per-case results: successful execution does not mean
all candidates passed. Two external-printer cases intentionally fail the current
comparison. Fixed module wrappers disable deadlock reporting for graph extraction.

`probe_library.py` records acceptance/rejection by official SANY; it also checks
original versions of rejected reprints. It treats the known library limitations as
investigation results, not tests to silently work around. SANY exit status alone
is insufficient because it can return zero after a parse error.

Use a fresh output directory for each run. TLC needs a local RMI socket for
breadth-first search. This crate has its own `Cargo.lock`.

For a single generated specimen:

```sh
cargo run --manifest-path experiments/emitter/Cargo.toml --locked -- \
  compile isle-pretty experiments/emitter/fixtures/swap-preserve.tal \
  artifacts/emitter-one
```

Methods are `rust`, `isle`, `template`, `pretty` and `isle-pretty`. The first two use
the external printer. The latter two use the experimental grouped `pretty`
adapter. These are comparison tools, not additional supported compiler backends.

## Direct scalar IR and optional certification

The experiment CLI delegates to the main crate’s scalar backend in `src/certification/`.
ISLE constructs the IR printed through `pretty`. Lean’s JSON decoder reads the same data.

```sh
cargo run --manifest-path experiments/emitter/Cargo.toml --locked -- \
  compile scalar experiments/emitter/fixtures/swap-preserve.tal artifacts/scalar-build

cargo run --manifest-path experiments/emitter/Cargo.toml --locked -- \
  compile scalar experiments/emitter/fixtures/swap-preserve.tal artifacts/scalar-certified \
  --certify --lean /absolute/path/to/lean

python3 experiments/emitter/certify.py --out artifacts/scalar-proof
python3 experiments/emitter/check_pilot_graphs.py artifacts/scalar-proof \
  --out artifacts/scalar-graphs
```

Normal compilation never invokes Lean. Certified compilation pins Lean 4.24.0 and
fails before publication if the IR is rejected. `Model.json` is byte-identical to
the checked `certificate/packet.json`. The proof still trusts source extraction,
standard data decoding/quotation and printing; it proves the `Next` IR relation.

The scalar backend excludes properties, helpers, configured scenarios, arithmetic
RHSs, guards and maps. It is an explicit pilot backend; the canonical compiler
continues to support its broader subset. The older `rust`, `isle`, `template`,
`pretty` and `isle-pretty` methods above remain research comparison specimens.
