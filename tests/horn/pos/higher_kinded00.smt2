;@ safe
;; Sort constructors as sort parameters: `return` is used at `list` and at `Maybe`, the kvar `$k` is over `(M int)`
;; for a sort constructor `M` that its application instantiates at `list`, and a `forall`'s variable is of a sort
;; over a sort constructor.

(declare-datatype list (par (A) ((nil) (cons (head A) (tail (list A))))))
(declare-datatype Maybe (par (A) ((Nothing) (Just (fromJust A)))))
(declare-const return (par ((M 1) A) (func (A) (M A))))
(qualif Eq ((v ?a) (w ?a)) (= v w))
(var $k (par ((M 1)) ((M Int) (M Int))))
(cut $k)

(constraint
 (and
  (forall ((x (list Int)))
   (=> (= x (return 1)) ($k x (return 1))))
  (forall ((y (list Int)))
   (=> ($k y (return 1)) (= y (return 1))))
  (forall ((m (Maybe Int)))
   (=> (= m (return 2)) (= m (return 2))))
  (forall ((ret (par ((M 1) A) (func (A) (M A)))))
   (forall ((n (Maybe Int)))
    (=> (= n (ret 3)) (= n (ret 3)))))))
