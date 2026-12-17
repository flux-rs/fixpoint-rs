; padding-example.smt2 as standard CHC, for z3's Horn engine. sat = safe, unsat = unsafe.
(set-logic HORN)
(declare-fun k (Int) Bool)
(assert (forall ((x Int) (v Int)) (=> (and (>= x 0) (= v x)) (k v))))
(assert (forall ((x Int) (y Int)) (=> (and (>= x 0) (k y)) (= y x))))
(check-sat)
