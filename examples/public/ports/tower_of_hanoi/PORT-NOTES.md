# tower_of_hanoi port notes

- Not covered: `ALIAS AnimAlias` in `Hanoi_anim.cfg`. It only writes SVG animation frames (SVG module, `TLCGet("level")`) and does not change states or checked properties. `Hanoi_anim.tla` adds no state or action. The `hanoi_anim` scenario covers its `INIT Init`, `NEXT Next`, `INVARIANT NotSolved` with D = 3, N = 3.
- `Bits.tla` `&` (Java override in `Bits.java`) maps to `talia:bits` `bits.and`.
- `Sum` (Hanoi.tla, copy of Bags) maps to `functions.sum`.
- `Inv` and `TypeOK` (Hanoi.tla lines 40 and 43-45) are defined upstream but no .cfg checks them. They are ported as extra invariants `inv` and `type_ok` (default expectation Holds), and they do not change the state space.
- `2^D` has no operator in Talia, so `pow2` is a recursive helper.
- `Nat` membership in `TypeOK` is written as `>= 0`.
