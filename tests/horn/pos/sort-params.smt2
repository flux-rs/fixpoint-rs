;@ safe
; A sort constructor of two arguments, applied to a datatype's sort parameter in a field.
(declare-sort Map 2)
(declare-datatype Box (par (A) ((box (unbox (Map A Int))))))

(constraint
  (forall ((m (Map Int Int)))
    (forall ((n (Map Int Int)))
      (forall ((b (Box Int))) (=> ((= (unbox b) m))
        (=> ((= b (box n)))
          ((= m n))))))))
