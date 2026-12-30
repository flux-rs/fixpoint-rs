;@ unsafe
; `f 0` at `int -> int` and at `bool -> bool` are values of different sorts, and so are the instances of `p` they
; are given to: nothing relates `p u u` to `p w w`. Applying functions through one `apply` per pair of encoded
; sorts, as LF does, makes `u` and `w` the same term, and `p u u` and `p w w` too, which proves this.

(declare-const f (par (A) (func (Int) A)))
(declare-const p (par (A) (func (A A) Bool)))

(constraint
  (forall ((u (func (Int) Int))) (=> (= u (f 0))
    (forall ((w (func (Bool) Bool))) (=> (= w (f 0))
      (forall ((z Int)) (=> (p u u)
        (p w w))))))))
