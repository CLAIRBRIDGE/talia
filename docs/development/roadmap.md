# Roadmap

Talia is in beta. The language and command line may change before 1.0.
JSON reports may also change. The [changelog](changelog.md) explains how to migrate.

## Talia 0.7

| Area | Available in `0.7.0` |
| --- | --- |
| Native explorer | Checks invariants, reachability, refinement, and liveness ([Your first model](../learn/tutorial.md)). |
| TLA+ export | Exports TLA+ for TLC and Apalache ([Export to TLA+](../learn/export-to-tla.md)). |
| Symbolic checking | Bounded and inductive checks through the statically linked Z3 solver. |
| Workbench and MCP | Interactive web UI and agent protocol for native and TLC runs (Z3 and Apalache run from the CLI). |
| Lean trace replay | Independently replays supported finite counterexamples and witnesses, though it does not certify `Holds` verdicts ([Lean certification](../reference/certification.md)). |

## Experimental TLA+ import

[TLA+ import](../reference/tla-import.md) remains experimental and outside the beta stability
guarantees. To evaluate a translation, put `Spec.tla` and `Spec.cfg` in the same directory. The
first command writes a `.tal` model for supported constructs. The second compares TLC's verdict
on the original with the native checker's verdict on the translation.

```sh
talia import --experimental tla-import Spec.tla
talia check --experimental tla-import --engine parity Spec.tla
```

An import can succeed even if the models behave differently. Review the generated `.tal`
file and compare the verdicts before trusting the translation.

## Path from beta to 1.0

The [compatibility policy](../reference/compatibility.md) sets out when each interface becomes
stable.

| Milestone | Scope |
| --- | --- |
| `0.7.x` | Patch releases keep the language syntax and semantics fixed. We document CLI flag and JSON schema changes in the changelog and ship unsigned archives. |
| `v1.0.0-rc.1` | The language, CLI and JSON report schemas freeze. Breaking changes afterward are limited to defect fixes with migration notes. |
| `v1.0.0` | Finalized default engine policy and signed release archives. |

### Diagnostic precision

Some diagnostics for nested expressions highlight the whole statement. We want them to point to
the offending name, but have no release date for that change. A small `.tal` file and the line
and column you expected give us a regression test.

### Memory use on large liveness checks

Moving the state table to disk reduces memory use during exploration. Cycle detection still
keeps some data in memory and can exhaust it on large graphs. If a check runs out of memory,
include the model, bounds, `--memory-limit` and the reported stop reason so we can identify
which phase stopped.

[Known limits](../reference/known-limits.md) documents memory tradeoffs, platform requirements
and unsupported constructs. To work on a limitation,
follow the [contributing guide](contributing.md) to agree on the scope with a maintainer. You can also talk through an idea on the
[CLAIRBRIDGE Discord](https://discord.gg/4RF8W5gpVp).
