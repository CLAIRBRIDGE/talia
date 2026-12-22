# Structural backend

The canonical path is:

```text
checked normalized source
  -> resolved source IR
  -> ISLE lowering rules
  -> owned TLA+ syntax tree
  -> layout printer
  -> compiled artifacts and checking jobs
```

`compile` returns the exact source IR, target tree and artifacts from one run.
`emit` returns only the artifacts. There is no automatic legacy fallback.

| File | Responsibility |
| --- | --- |
| `core.rs` | Source expression/action/slot nodes; value types, symbolic effects, symbols and origins |
| `resolve.rs` | Resolve names and declaration dependencies; construct typed nodes and complete write-slot plans |
| `rules.isle` | Visible expression, assertion, map insertion, assignment, frame, choice, spec and structural-type rules |
| `lower.rs` | Arena conversion, dependency/list walks, module construction and source-to-target expression mapping |
| `lower/constructors.rs` | Mechanical syntax allocation and collection walks; entry walks call the explicit ISLE rules |
| `tla.rs` | Target syntax primitives, including primed state and stuttering |
| `validate.rs` | Typed-source invariants and prohibition of primed reads in source-value lowering |
| `print.rs` | TLA+ spelling, parentheses, whitespace and declaration locations |
| `../plan.rs` | Shared checking jobs, expected outcomes and configuration literals |
| `../artifact.rs` | Shared artifact/source metadata format |

No source or target expression has a raw-code escape node. Integer text is a
validated digit token; identifiers and quoted strings are syntax data. The
printer does not select a language translation or construct update semantics.

## Scope and types

Names resolve to stable symbol IDs. Functions have parameter/result types and
symbolic result dependencies. A formal parameter contributes its own dependency;
an unused parameter does not raise the result level. Calls substitute argument
effects into the signature. Existing frontend normalization handles temporal
argument expansion and data-use restrictions before this stage.

State, parameters, constants and function interfaces have complete value types.
Local empty collections can retain scoped inference variables when their element
type is not observable. This preserves accepted vacuous/empty expressions without
inventing an unrestricted runtime type or allowing unresolved model interfaces.

## State updates

Each update is elaborated into one slot per declared state variable. A slot is
Keep, Set, Uniform or Entries. The ISLE rules give Initial writes unprimed targets
and Next writes primed targets. Keep emits `UNCHANGED`.

Indexed entry keys and values lower from the incoming source state. A separate
target-map fold inserts those already-lowered values. Domain and pairwise overlap
assertions use the entry's origin, and remain inside the action's guard. A disabled
guard does not evaluate an invalid update. Whole-map replacement is not rewritten
as indexed insertion; structural checking still enforces a fixed map's exact keys.

The target retains the source expression-to-node mapping. The incoming-state
validator rejects a primed reference reachable from any source value expression.
Primed assignment targets created by the update rules remain valid.

## Inspect the actual objects

```sh
cargo run --locked --example inspect_backend -- artifacts/inspect-jugs \
  examples/public/drafts/jugs.tal examples/public/drafts/jugs-execution.tal
```

This writes numbered source/target nodes, symbols, origins, the expression mapping,
the resulting module and its configs/manifest. It renders from the same target
object it dumps. Output directories must be new.

## Comparison and faults

`--backend legacy` explicitly selects `src/legacy.rs` for comparison. The flag is
hidden from `--help` and the CLI reference. It is internal test tooling, outside
the public CLI and its compatibility policy. The legacy backend uses shared
artifact/job planning; it is not consulted by the structural compiler.
`validate_backend_parity.py` checks CLI obligations, SANY, identical job
and symbol interfaces, identical configs and equal source origins. Layout locations
may differ. The forward uniform-domain fixture checks that the resolver
emits the domain definition before its use in initialization.

`validate_backend_faults.py` builds three wrong ISLE compilers in isolated copies:
dropped preservation, Boolean equivalence losing the both-False case, and primed
source reads. Detection requires a specific incomplete-successor error, the
intended reflexivity counterexample, or pre-output IR validation respectively.
An arbitrary build/checker crash cannot satisfy a control.

Independent public and generated graph suites remain behavioral gates. Matching
the legacy compiler or passing SANY alone is insufficient.

The existing scalar certification pilot remains separate and mandatory in the
release profile. It does not certify every new backend rule, the resolver,
normalization, printer, map updates or temporal semantics.
