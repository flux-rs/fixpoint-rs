;@ safe
; An ordered sort: `$k` is solved by an instance of the polymorphic `Lt` at `T`, and its values are totally ordered.
(declare-ord-sort T 0)

(qualif Lt ((x ?a) (y ?a)) (< x y))

(var $k (T T))

(constraint
  (and
    (forall ((a T))
      (forall ((b T)) (=> ((< a b))
        ($k b a))))
    (forall ((c T))
      (forall ((d T)) (=> ($k c d)
        ((> c d)))))
    (forall ((e T))
      (forall ((f T)) (=> ((not (< e f)))
        (=> ((not (< f e)))
          ((= e f))))))))
