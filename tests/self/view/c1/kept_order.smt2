; tests/self/view/kept_order.tal. x, y: 0..2; view x. zeta, alpha: x == 0 -> x' = 1
; (view 1); fire: x == 1 && y == 2 -> x' = 2 (view 2). Observation: never_two and the
; atom of stays_low (x != 2).
; Expected: sat (a = (1, 2), b = (1, 1)).
(declare-const ax Int)
(declare-const ay Int)
(declare-const bx Int)
(declare-const by Int)
(assert (and (<= 0 ax) (<= ax 2) (<= 0 ay) (<= ay 2) (<= 0 bx) (<= bx 2) (<= 0 by) (<= by 2)))
(assert (= ax bx))
(assert (or
  (not (= (= ax 2) (= bx 2)))
  (not (= (= ax 0) (= bx 0)))
  (not (= (and (= ax 1) (= ay 2)) (and (= bx 1) (= by 2))))))
(check-sat)
(get-model)
