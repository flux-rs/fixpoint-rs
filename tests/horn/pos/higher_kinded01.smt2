;@ safe
;; A qualifier's hole that its body applies: `size` takes `(B A)`, so `xs` is of a sort constructor applied, and the
;; qualifier gives the cut kvar `$k` its solution `n = size x` at `list` and at `Either Int`, matched curried.

(declare-datatype list (par (A) ((nil) (cons (head A) (tail (list A))))))
(declare-sort Either 2)
(declare-sort T 0)
(declare-const size (par ((B 1) A) (func ((B A)) Int)))
(qualif Size ((v Int) (xs ?a)) ((= v (size xs))))
(var $k (Int (list T)))
(var $j (Int (Either Int Bool)))
(cut $k)
(cut $j)

(constraint
 (and
  (forall ((x (list T)))
   (forall ((n Int))
    (and
     (=> ((= n (size x))) ($k n x))
     (=> ($k n x) ((= n (size x)))))))
  (forall ((y (Either Int Bool)))
   (forall ((n Int))
    (and
     (=> ((= n (size y))) ($j n y))
     (=> ($j n y) ((= n (size y)))))))))
