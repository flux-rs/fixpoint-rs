;@ unsafe
; With `:higher-order-qualifiers`, polymorphic constants like `gt` are candidates for qualifier
; parameters. Instantiating `b` with `gt` must not bind `T0` to the
; uninstantiated sort of `gt`, which mentions its own parameter `A`: applying that
; binding to the sort of `f` would loop forever.

(set-option :higher-order-qualifiers true)

(qualif Q (par (T0) ((a Int) (b T0) (f (func (T0) Int)))) (= a (f b)))
(qualif GeZero ((v Int)) (>= v 0))

(declare-const gt (par (A) (func (A A) Bool)))

(var $k (Int))

(constraint
  (and
    ($k 0)
    (forall ((x Int)) (=> ($k x)
      (and
        ($k (+ x 1))
        (> x 0))))))
