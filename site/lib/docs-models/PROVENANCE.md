# Models shown live on docs pages and on the home page

Copies of Talia models for `<LiveModel file="…" />` (components/docs/live-model.tsx). Copied by hand; when the
original changes, copy it again.

| File | Original | Used on |
| --- | --- | --- |
| `tcp.tal` | `examples/public/ports/tcp/model.tal` in the Talia repo, with the licence path of its header written from the repository root, on the same line | the home page (components/home/paper.tsx), and with one goal before it for the run of Figure 2 (lib/home-handshake-goal.ts) |
| `tickets.tal` | None: written for the page | docs/learn/why-talia.mdx, docs/learn/hidden-assumptions.mdx |
| `tickets_fixed.tal` | None: `tickets.tal` with a lock | docs/learn/why-talia.mdx, docs/learn/hidden-assumptions.mdx |
| `tickets_joined.tal` | None: `tickets.tal` with check and buy as one step | docs/learn/hidden-assumptions.mdx |
| `gate.tal` | None: written for the page | docs/learn/fairness.mdx |
| `orders.tal` | Sections 2 and 3 of `docs/learn/tutorial.md` (`orders.tal` and `orders-run.tal` combined into one file) | docs/learn/tutorial.md |
| `refinement/lock.tal` | `lock.tal` block in `docs/reference/modules-and-refinement.md` | docs/reference/modules-and-refinement.md |
| `refinement/lease_lock.tal` | `lease_lock.tal` block in `docs/reference/modules-and-refinement.md` | docs/reference/modules-and-refinement.md |

The states, edges and steps in `components/docs/ticket-states.tsx` and `components/docs/refinement-states.tsx` are recorded from `talia check --json --deterministic --exact --graph` by `scripts/record-talia.ts`. Run `bun run talia:record` when a model changes.
