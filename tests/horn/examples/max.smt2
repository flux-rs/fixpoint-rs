;@ safe
; The maximum of two numbers is at least as large as both.
(constraint
  (forall ((x Int))
    (forall ((y Int))
      (forall ((max Int))
        (=> ((= max (if (< x y) y x)))
          (and
            ((>= max x))
            ((>= max y))))))))
