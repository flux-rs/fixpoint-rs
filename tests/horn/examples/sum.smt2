;@ safe
; sum(n) = if n <= 0 { 0 } else { n + sum(n - 1) } returns at least n.

; What the solution of a kvar may be built from.
(qualif AtLeast ((v Int) (n Int)) (>= v n))

; The unknown to solve for: ($sum v n) holds if sum(n) can return v.
(var $sum (Int Int))

(constraint
  (forall ((n Int))
    (and
      ; The base case returns 0.
      (=> ((<= n 0))
        ($sum 0 n))
      ; The recursive case returns n + r, where r is sum(n - 1).
      (=> ((> n 0))
        (forall ((r Int))
          (=> ($sum r (- n 1))
            ($sum (+ n r) n))))
      ; Any result is at least n.
      (forall ((v Int))
        (=> ($sum v n)
          (tag ((>= v n)) "at least n"))))))
