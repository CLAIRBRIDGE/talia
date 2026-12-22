---
title: Invariants
draft: true
---

The light now has a walk signal. `cross` turns it on while the light is red.

An `invariant` is something that must be true in every state the system can reach.
Here: nobody walks on green.

Press **Run check**. The checker visits every reachable state, finds one where the
invariant is false, and shows the shortest run that gets there: someone starts to
cross, then the light turns green.

**Try it:** fix `go` so the walk signal turns off when the light turns green, then
check again.
