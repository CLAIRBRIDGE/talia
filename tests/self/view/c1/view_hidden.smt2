; tests/fixtures/meaning/view_hidden.tal. x, y: 0..2; view x. a: x == 0 -> (1, 1);
; `next {}` always enabled. Observations: sees_x (x <= 2), sees_y (y != 2),
; sees_y_later's atom (y + 1 >= 1).
; Expected: first check sat with the types only (a = (0, 0), b = (0, 2)); second check,
; with the inductive invariant y == x, unsat.
(declare-const ax Int)
(declare-const ay Int)
(declare-const bx Int)
(declare-const by Int)
(assert (and (<= 0 ax) (<= ax 2) (<= 0 ay) (<= ay 2) (<= 0 bx) (<= bx 2) (<= 0 by) (<= by 2)))
(assert (= ax bx))
(assert (or
  (not (= (<= ax 2) (<= bx 2)))
  (not (= (not (= ay 2)) (not (= by 2))))
  (not (= (>= (+ ay 1) 1) (>= (+ by 1) 1)))
  (not (= (= ax 0) (= bx 0)))))
(check-sat)
(get-model)
(push)
(assert (and (= ay ax) (= by bx)))
(check-sat)
(pop)
