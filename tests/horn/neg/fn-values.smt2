;@ unsafe
; As `pos/fn-values`, but the instances of `gt` at `int` and at `bool` are unrelated, and so are the values of the
; function of the box at different arguments.

(declare-datatype Box (par (T) ((box (fun (func (T) T))))))
(declare-const gt (par (A) (func (A A) Bool)))

(constraint
  (forall ((b (Box Int))) (=> (= ((fun b) 1) 2)
    (forall ((fs (Array Int (func (Int) Int)))) (=> (= (select fs 0) (fun b))
      (forall ((x Int)) (=> (gt x 1)
        (forall ((p Bool)) (=> (gt p true)
          (and
            (= ((select fs 0) 2) 2)
            (gt p false)))))))))))
