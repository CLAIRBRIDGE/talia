# SpecifyingSystems-HourClock port notes

- APHourClock.tla and APHourClock2.tla only add the Apalache annotation `@type: Int` to `hr` and `INSTANCE` HourClock / HourClock2. `state hr: Int` carries that type, so they are scenarios `ap_hour_clock` (HC) and `ap_hour_clock2` (HC2) of the same model.
- HC and HC2 differ in the next-state relation, and a model has one `step`, so the param `clock` selects HCnxt (`Hc`) or HCnxt2 (`Hc2`).
- HourClock2.cfg (`SPECIFICATION HC`, `PROPERTY HC2`) is written as `refines abstract`, where hourclock2.tal is HC2 and the identity map `hr = hr` is used. TLA+ stuttering in `[][HCnxt]_hr` is covered by the refinement's "unchanged" case.
- THEOREM lines (`HC => []HCini`, `HC <=> HC2`) are proofs and are not checked by any .cfg. HourClock_proof.tla is skipped.
