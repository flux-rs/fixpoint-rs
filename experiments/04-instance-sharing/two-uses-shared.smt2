; two-uses.smt2 encoded with one shared instance of $k for both uses (WRONG).
; Solution of $k: z = 1 or z = 2. Prints unsat, i.e. "valid": unsound.
(set-logic ALL)
(declare-const g Bool)
(declare-const z Int)
(declare-const x Int)
(declare-const y Int)
(assert (=> g (or (= z 1) (= z 2))))
(assert (and g (= x z)))
(assert (and g (= y z)))
(assert (not (= x y)))
(check-sat)
