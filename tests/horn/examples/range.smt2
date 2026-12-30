;@ safe
; A range that starts valid stays valid, however often it grows.
(declare-datatype Range ((range (lo Int) (hi Int))))

(qualif Valid ((r Range)) (<= (lo r) (hi r)))

; ($reached r) holds if the loop can reach the range r.
(var $reached (Range))

(constraint
  (and
    ($reached (range 0 0))
    (forall ((r Range))
      (=> ($reached r)
        (and
          ($reached (range (- (lo r) 1) (+ (hi r) 1)))
          (tag ((<= (lo r) (hi r))) "valid"))))))
