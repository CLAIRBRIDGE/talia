; a parity reproduction model and tests/fixtures/liveness/view-step-successor.tal.
; x: Int; inc: x' = x + 1, always enabled; view x % 2; step atom x' > x.
; Expected: unsat (safe).
(declare-const a Int)
(declare-const b Int)
(assert (= (mod a 2) (mod b 2)))
(assert (or
  (not (= (mod (+ a 1) 2) (mod (+ b 1) 2)))
  (not (= (> (+ a 1) a) (> (+ b 1) b)))))
(check-sat)
