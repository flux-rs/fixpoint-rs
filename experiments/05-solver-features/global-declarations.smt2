; With :global-declarations, declarations made inside push/pop survive the pop.
; Lets the solver backend declare symbols lazily, at any scope depth.
; Expected: unsat (no error about unknown symbols after the pop).
(set-option :global-declarations true)
(set-logic ALL)
(push 1)
(declare-fun f (Int) Int)
(define-fun h ((x Int)) Int (+ (f x) 1))
(declare-datatypes ((P 1)) ((par (T) ((mk (a T) (b T))))))
(pop 1)
(assert (= (h 1) (f 1)))
(assert (= (a ((as mk (P Int)) 1 2)) 1))
(check-sat)
