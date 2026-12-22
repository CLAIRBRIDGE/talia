# Where the demo data comes from

`bun run talia:record` (scripts/record-talia.ts) records the data below with the talia CLI; `lib/demo/data/engine.json` names the version. `bun run talia:verify` fails when a binary gives other output than the records. `next build` first runs `bun run talia:check`, which fails when a recorded text no longer matches its file, or when a demo copy differs from its file in `examples/public/drafts`.

| File | Source |
| --- | --- |
| `jugs.tal` | copy of `examples/public/drafts/jugs.tal` |
| `jugs-fault.tal` | `jugs.tal` with line 29 changed: `min(small, 5 - big)` to `min(small, 6 - big)` |
| `check.json` | `talia check --json --deterministic --exact jugs-execution.tal`, with `jugs.tal` and `examples/public/drafts/jugs-execution.tal` (`use jugs *`) |
| `fault-check.json` | the same, with `jugs-fault.tal` in the place of `jugs.tal` (within_capacity: expected Holds, got Counterexample) |
| `graph.json`, `graph-fault.json` | the `graph` of the same checks with `--graph`, in the demo's shape: each state's values, and each edge with its action, line and changes |
| `simple.tal` | copy of `examples/public/drafts/simple.tal` |
| `sources.ts` | the `.tal` files as string constants |

Recorded with Talia 1.0.0-beta.1 on 2026-12-04: 16 states and 96 edges (correct), 20 states and 120 edges (fault); the checks report 74 and 98 transitions. These are the same states, edges and verdicts as the data of 2026-10-27, which came from an older engine.

## Model view

The home page's figures of the TCP model, the diagrams on the docs pages and the tour at /learn first show the output that `talia:record` writes to `lib/recorded/`: for each text, `talia view --json` (talia-view-v1, adapted by `lib/model-view.ts`), the layout of each diagram from `talia serve` (`POST /api/layout`, the engine's own layout), and, where the page shows a check, the check as `talia_check_json` gives it. Then `public/talia/talia.wasm` takes over in the browser (`TALIA_LIVE` in `lib/talia-core.ts`); `bun run talia:verify-wasm`, before every build, checks that it gives the same output for every recorded text.
