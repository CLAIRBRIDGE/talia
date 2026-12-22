; tests/fixtures/constraints/view.tal. counter: 0..4; step: counter < 4 -> counter + 1;
; view (counter % 2, counter == 0). Observations: below_five (counter < 5), the atom of
; reaches_four (counter == 4), deadlock (no step: counter >= 4).
; Expected: sat (a = 2, b = 4).
(declare-const a Int)
(declare-const b Int)
(assert (and (<= 0 a) (<= a 4) (<= 0 b) (<= b 4)))
(assert (and (= (mod a 2) (mod b 2)) (= (= a 0) (= b 0))))
(assert (or
  (not (= (< a 5) (< b 5)))
  (not (= (= a 4) (= b 4)))
  (not (= (< a 4) (< b 4)))
  (and (< a 4) (< b 4)
       (not (and (= (mod (+ a 1) 2) (mod (+ b 1) 2)) (= (= (+ a 1) 0) (= (+ b 1) 0)))))))
(check-sat)
(get-model)
