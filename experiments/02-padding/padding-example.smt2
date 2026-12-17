; $k is not on a cycle, so it is eliminated. Its only declared argument is v.
; With implicit padding it also sees x, which is in scope at both occurrences,
; and the check y = x succeeds. As a Horn clause set it is unsafe: x in the
; second clause is a different variable from x in the first.
(var $k (Int))
(constraint
  (forall ((x Int) ((>= x 0)))
    (and
      (forall ((v Int) ((= v x))) ($k v))
      (forall ((y Int) ($k y)) ((= y x))))))
