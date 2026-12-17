; check-sat-assuming and get-value on Boolean terms, used by batched weakening
; (PLAN.md task F3): assume candidate literals, read which ones a model falsifies.
(set-option :produce-models true)
(declare-const x Int)
(declare-const p Bool)
(declare-const q Bool)
(assert (=> p (> x 0)))
(assert (=> q (> x 5)))
(push 1)
(assert (not (> x 3)))
(check-sat-assuming (p q))
(check-sat-assuming (p))
(get-value (x (> x 1) (> x (- 1))))
(pop 1)
