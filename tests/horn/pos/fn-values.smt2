;@ safe
; Function values taken out of a datatype's field and out of an array are applied, and the polymorphic `gt` is
; used at two instances.

(declare-datatype Box (par (T) ((box (fun (func (T) T))))))
(declare-const gt (par (A) (func (A A) Bool)))

(constraint
  (forall ((b (Box Int))) (=> (= ((fun b) 1) 2)
    (forall ((fs (Array Int (func (Int) Int)))) (=> (= (select fs 0) (fun b))
      (forall ((x Int)) (=> (gt x 1)
        (forall ((p Bool)) (=> (gt p true)
          (and
            (= ((select fs 0) 1) 2)
            (gt x 1)
            (gt p true)))))))))))
