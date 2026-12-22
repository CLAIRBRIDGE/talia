; tests/self/view/tlc_edge_drop.tal. x: 0..2, y: 0..1; view x. Guards read x only:
; go x == 0 -> (1, y); up x == 1 -> (2, 0); back_a x == 2 -> (1, 0); back_b x == 2 -> (1, 1).
; Step atom back_a: x == 2 && x' == 1 && y' == 0. Fairness reads which action is enabled.
; Deadlock is checked: some action is enabled.
; Expected: unsat (safe).
(declare-const ax Int)
(declare-const ay Int)
(declare-const bx Int)
(declare-const by Int)
(assert (and (<= 0 ax) (<= ax 2) (<= 0 ay) (<= ay 1) (<= 0 bx) (<= bx 2) (<= 0 by) (<= by 1)))
(assert (= ax bx))
(define-fun atom ((x Int) (x2 Int) (y2 Int)) Bool (and (= x 2) (= x2 1) (= y2 0)))
(assert (or
  (not (= (= ax 0) (= bx 0)))
  (not (= (= ax 1) (= bx 1)))
  (not (= (= ax 2) (= bx 2)))
  (and (= ax 0) (not (= (atom ax 1 ay) (atom bx 1 by))))
  (and (= ax 1) (not (= (atom ax 2 0) (atom bx 2 0))))
  (and (= ax 2) (not (= (atom ax 1 0) (atom bx 1 0))))
  (and (= ax 2) (not (= (atom ax 1 1) (atom bx 1 1))))))
(check-sat)
