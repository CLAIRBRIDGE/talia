; tests/fixtures/constraints/combined.tal. counter: 0..2; constraint below_one
; (counter < 1); view (counter >= 0). Only states that the constraint does not stop are
; merged, so both a and b satisfy counter < 1. The successor counter + 1 is stopped, so
; it is keyed by its full value. Observation: stopped_state_is_checked (counter == 0).
; Expected: unsat (safe).
(declare-const a Int)
(declare-const b Int)
(assert (and (<= 0 a) (<= a 2) (<= 0 b) (<= b 2) (< a 1) (< b 1)))
(assert (= (>= a 0) (>= b 0)))
(assert (or
  (not (= (= a 0) (= b 0)))
  (not (= (+ a 1) (+ b 1)))))
(check-sat)
