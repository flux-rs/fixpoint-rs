;@ safe
(declare-const magic (func (Int Int ) Bool))
(define-fun c0 ((a0 Int)) Bool (and (and (and (magic 0 a0) (magic 1 a0)) (magic 2 a0)) (magic 3 a0)))
(define-fun c1 ((a1 Int)) Bool (or (or (or (= 0 a1) (= 1 a1)) (= 2 a1)) (= 3 a1)))

(constraint
 (forall ((n0 Int))
  (forall ((_$ Int)) (=> (and (and (and (magic 0 n0) (magic 1 n0)) (magic 2 n0)) (magic 3 n0))
   (tag (magic 3 n0) "0")))))
