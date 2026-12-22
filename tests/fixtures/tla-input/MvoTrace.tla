---- MODULE MvoTrace ----
\* Scoped cfg values after the last plain line, under the trace replay (a gate of the
\* ordering of model values, 2026-11-16). MvoTrace.cfg writes S = {va}, then P = [MvoTraceM]vp,
\* then Q = [MvoTraceM]vq: TLC 1.7.4 orders va, vp, vq, so the CHOOSE gives vp.
\* The trace is x = vq, then x = vp, where Inv breaks (2 states). The import's
\* enum is va, vq, vp (Init reads I!Q first). The replay of the trace must write
\* the model values that it declares after the user's lines, or TLC meets vq
\* before vp there and rejects the right trace.
CONSTANT S
VARIABLE x
I == INSTANCE MvoTraceM
Init == x = I!Q
Next == x' = CHOOSE v \in {I!P, I!Q} : TRUE
Inv == x = I!Q /\ x \in S \cup {I!P, I!Q}
====
