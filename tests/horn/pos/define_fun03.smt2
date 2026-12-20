;@ safe
(define-fun foo ((m (Array int int))) bool ((= 99 (select m 0))))

(constraint
 (forall ((moo (Array int int))) (=> ((foo moo))
   (and
     (tag ((= (select moo 10) (select moo (+ 1 9)))) "1")
     (tag ((foo moo)) "0")
   ))
  ))