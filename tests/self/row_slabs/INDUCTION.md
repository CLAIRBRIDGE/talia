# Proof of the original release count

Use this proof only for `release_profile / reference_counts` in `original.tal.ref`.
That profile sets `debug_profile = False` and `failures_allowed = True`.
The proof does not use the schedules in `slabs.tal`.

## What the prior check established

The retained Talia encoder and Z3 5.1.0 checked the exact original init and step.
The [induction candidate](induction.tal.inc) includes the original equality
`all s in slabs { header_count[s] == owned(s) }`. The candidate adds facts about valid links
and generations, how open and in-flight map slots point to slabs, and which slabs can have owners.
The solver checked all of those facts at init and after each action. It did not assume them separately.

The independent review accounted for 864 action candidates in the original step:

- It kept 221 distinct calls, including stutter.
- It removed three duplicate calls of parameterless actions.
- It excluded 640 calls that the original first guards reject on every typed state. Those guards
  do not access an invalid slot, so their rejection cannot hide a runtime error.

Talia reported `InductiveHolds` for 197 calls. For the remaining calls, `remember` and `drop_handle`,
the encoder completed its initialization and error checks before timing out on preservation.
The prior run split each final solver query on the compiler's action selector. Z3 returned
`unsat` for the 24 action arms and two identity arms. The independent review checked that the
split retained the original assertions and covered every selector value. Both queries were
therefore discharged; a timeout itself discharged no query.

## Why the proof needs more than the count

`owned(s)` counts open slots, reservations, memo rows and occupied handles independently of the
header. Reserve adds one owner and one count. Publish exchanges a reservation for a handle.
Memo installs and clones add owners and counts. A transfer changes a holder, but not the count.
A release removes one owner and one count. Replacing a memo can add on one slab and subtract on
another; replacing a row by another on the same slab leaves the count unchanged.

Count equality alone does not rule out a `Free` slab with a memo owner. Such a typed state can
have a count of one. `map_install` would add an open owner while resetting the header to one,
so count equality would fail. The strengthened invariant rules out owners on a `Free` slab
before install. The encoder checked that fact together with the rest of the candidate.

## Records

The original model SHA-256 is `e970bfd529265a1b00701c63b3606f2b9994ada28204d7b4e77e9f4e780dad74`.
The reviewed candidate suffix SHA-256 is `16f26294e20e35c2e22ddcc33b2f46d7348a06445e7d595f14e6ee629cc09a37`.
This port did not rerun the proof or the large native job.
