;@ unsafe
;; As in `pos/higher_kinded01`, a qualifier's hole that its body applies matches `(list T)`, but the kvar's solution
;; `n = size x` doesn't give `n = size x + 1`.

(declare-datatype list (par (A) ((nil) (cons (head A) (tail (list A))))))
(declare-sort T 0)
(declare-const size (par ((B 1) A) (func ((B A)) Int)))
(qualif Size ((v Int) (xs ?a)) ((= v (size xs))))
(var $k (Int (list T)))
(cut $k)

(constraint
 (forall ((x (list T)))
  (forall ((n Int))
   (and
    (=> ((= n (size x))) ($k n x))
    (=> ($k n x) ((= n (+ (size x) 1))))))))
