---
title: Ask for an example
draft: true
---

An invariant asks "can this ever go wrong?". Sometimes you want the opposite: "can
this ever happen?". That is a `reach` property.

This is the water jugs puzzle. You have a 5 gallon jug and a 3 gallon jug, a tap, and
no markings. Can you measure exactly 4 gallons?

When the checker can reach a state where the `reach` condition is true, it reports a
**witness**: the shortest run that gets there. Here, that run is the answer to the
puzzle.

**Try it:** add this under the invariant, then press **Run check**.

```talia
reach four_gallons {
  big == 4
}
```
