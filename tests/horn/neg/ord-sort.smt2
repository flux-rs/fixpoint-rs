;@ unsafe
; Nothing makes two values of an ordered sort ordered one way.
(declare-ord-sort T 0)

(constraint
  (forall ((a T))
    (forall ((b T))
      ((<= a b)))))
