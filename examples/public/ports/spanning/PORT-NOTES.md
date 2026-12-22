# spanning port notes

- Model values and constants: both models use one enum `Node { P1 P2 P3 NoPrnt }`.
  AP uses strings "p1_OF_PROC".. and "noprnt_OF_PROC". MC uses integers 1..3
  (spanning.tla lines 2-3, APspanning.tla lines 21-27, MC_spanning.tla line 3) and the model value `NoPrnt`.
  The structure is isomorphic, so the reachable state spaces are the same up to renaming.
- `Next` (spanning.tla lines 25-27) is `next_action`. The IF/ELSE over `Update` versus
  `Send \/ Parent \/ UNCHANGED` is `next_for`, with `action { next {} }` for the UNCHANGED stutter.
- APspanning.cfg uses INIT/NEXT (no fairness), so `ap_spec` has no `fair`. MC_spanning.cfg uses
  `Spec`, whose `WF_vars(Next)` (lines 29-33) is `fair next_action` in `mc_spec`.
- Not covered: `Termination` and `OneParent` (spanning.tla lines 42, 44) are commented out in
  MC_spanning.cfg (`\*PROPERTIES`) and not in APspanning.cfg, so no cfg checks them.
- Only MC_spanning.cfg lists `snt_msg` as an INVARIANT, but `ap_spec` also checks it by default
  (all invariants run). It holds there (expected `Holds`), so APspanning's result is unchanged.
- MC expects `Counterexample` for `type_ok`, because with nbrs {<1,2>,<1,3>} an Update sets a parent
  without the reverse edge in nbrs (the manifest's "safety failure").
