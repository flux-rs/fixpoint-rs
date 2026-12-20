;@ safe
(constraint
  (and
    (forall ((x_ (_ BitVec 4))) (=> ((= x_ #b1000))
      (forall ((y_ (_ BitVec 4))) (=> ((= y_ ((_ rotate_right 7) x_)))
        (forall ((z_ (_ BitVec 4))) (=> ((= z_ #b0001))
            ((= y_ z_)))
        ))
      ))
    )
    (forall ((x (_ BitVec 32)))
      (forall ((y (_ BitVec 32))) (=> ((= x y))
    	  ((= ((_ sign_extend 64) x) ((_ sign_extend 64) y))))
      )
    )
  )
)
