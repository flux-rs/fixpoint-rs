;@ error: irregular datatype
 
 
 
 
(declare-const len (par (A) (func ((FingerTree A)) Int)))
 
(declare-datatype Node (par (T)
 ((Node3 (Node3_lqdc_select_Node3_1 T) (Node3_lqdc_select_Node3_2 T) (Node3_lqdc_select_Node3_3 T))
  (Node2 (Node2_lqdc_select_Node2_1 T) (Node2_lqdc_select_Node2_2 T)))))
(declare-datatype Digit (par (T)
 ((Four (Four_lqdc_select_Four_1 T)
        (Four_lqdc_select_Four_2 T)
        (Four_lqdc_select_Four_3 T)
        (Four_lqdc_select_Four_4 T))
  (Three (Three_lqdc_select_Three_1 T) (Three_lqdc_select_Three_2 T) (Three_lqdc_select_Three_3 T))
  (Two (Two_lqdc_select_Two_1 T) (Two_lqdc_select_Two_2 T))
  (One (One_lqdc_select_One_1 T)))))
(declare-datatype FingerTree (par (T)
 ((Deep (Deep_lqdc_select_Deep_1 (Digit T))
        (Deep_lqdc_select_Deep_2 (FingerTree (Node T)))
        (Deep_lqdc_select_Deep_3 (Digit T)))
  (Single (Single_lqdc_select_Single_1 T))
  (EmptyT))))
 
 
(constraint
  (and
    (forall ((x (FingerTree Int)))
      (forall ((y (FingerTree Int))) (=> ((= y x))
        (forall ((z (FingerTree Int))) (=> ((= z y))
          ((= (len z) (len x))))))))))