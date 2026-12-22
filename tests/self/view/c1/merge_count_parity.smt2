; tests/self/view/merge_count.tal, spec with_parity. x: 0..3; inc: x < 3 -> x' = x + 1;
; view x % 2. Observations: never_three (x != 3), three and reaches_three (x == 3),
; returns_to_one (x == 1), and `inc` enabled (fair inc).
; Expected: sat (for example a = 1, b = 3).
(declare-const a Int)
(declare-const b Int)
(assert (and (<= 0 a) (<= a 3) (<= 0 b) (<= b 3) (= (mod a 2) (mod b 2))))
(assert (or
  (not (= (= a 3) (= b 3)))
  (not (= (= a 1) (= b 1)))
  (not (= (< a 3) (< b 3)))
  (and (< a 3) (< b 3) (not (= (mod (+ a 1) 2) (mod (+ b 1) 2))))))
(check-sat)
(get-model)
