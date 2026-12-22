# Comparing generated models with TLA+ references

Two graphs can have the same number of states and disagree about which moves are possible.
The validators translate each state into the reference model’s representation, then compare
the initial states, reachable states and directed edges. A missing edge fails the comparison.

| Example | Expected result | Deliberate fault |
| --- | --- | --- |
| [Simple](SIMPLE-PORT.md) | 13, 51 and 723 states for 2, 3 and 5 workers | [Reading before publishing](../../tests/fixtures/integration/simple-read-first.tal) lets every worker observe an unset flag. |
| [Jugs](JUGS-RESULTS.md) | 16 states and 74 edges, with a six-step solution | A pour can leave six gallons in the five-gallon jug. |
| [Handshake](HANDSHAKE-RESULTS.md) | 4 states and 4 edges | Removing the producer guard gives 6 states and 8 edges. |

## Reproduce the comparisons

From the repository root, use the [build prerequisites](../../tests/README.md), Java and
the pinned TLC jar. The compiler build runs offline, so fetch its dependencies first.
Each command needs a fresh output directory. TLC uses a local RMI socket.

```sh
cargo fetch --locked
python3 scripts/tlc/setup_tlc.py
python3 scripts/conformance/validate_simple.py --out artifacts/simple-check
python3 scripts/conformance/validate_jugs.py --out artifacts/jugs-check
python3 scripts/conformance/validate_handshake.py --out artifacts/handshake-check
```

Use `--jar PATH` to supply an existing copy of the pinned jar. The reports cover the
listed finite configurations. The [reference baseline](BASELINE.md) separately checks
the TLA+ inputs without compiling Talia.
