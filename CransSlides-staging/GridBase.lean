import GridLocal
import GridImages
namespace TriDHTT.CransPowers.Coherent.Wire.Packed
open Bridge FreeBraid Diamond
set_option autoImplicit false

variable (A : BraidedGrayMonoid) (l : List A.Obj)
theorem sw0 (x y : A.Obj) (l : List A.Obj) : swapAt 0 (x::y::l) = y::x::l := rfl

theorem frontZero (j : Nat) (s t : Bool) (x y : A.Obj) :
    frontAt A (x :: y :: l) (i := 0) (j := j+2) (Nat.le_add_left 2 j) s t := by
  unfold frontAt front
  apply recover
  simp only [stripU,trim,pvS]
  erw [outer,inner]
  simp only [put,swTwo,sw0,C_zero,S_zero,S_two]

  refine col_transport _ _ _ (congrArg (foldObj A) (swapAt_involutive j l)) ?_
  have e := evalStep_inv_eq A j (!s) l
  rw [Bool.not_not] at e
  exact e

theorem rearZero (j : Nat) (s t : Bool) (x y : A.Obj) :
    rearAt A (x :: y :: l) (i := 0) (j := j+2) (Nat.le_add_left 2 j) s t := by
  unfold rearAt rear
  apply recover
  simp only [strip,trimU,pvS]
  erw [outer,inner]
  simp only [put,swTwo,sw0,C_zero,S_zero,S_two]

  apply row_cancel
  cases t with
  | false => exact A.R_rev y x
  | true => exact A.R_inv x y

theorem tripleZero {j k : Nat} (g : j+2 ≤ k) (s t r : Bool) (x y : A.Obj) :
    tripleAt A (x :: y :: l) (i := 0) (j := j+2) (k := k+2) (Nat.le_add_left 2 j) (Nat.succ_le_succ (Nat.succ_le_succ g)) s t r := by
  unfold tripleAt triple
  apply recover
  rw [Link.assoc]
  simp only [pvS]
  erw [outer,inner,outer,inner,outer,inner]
  simp only [put,swTwo,sw0,C_pair,C_zero,S_zero,S_two]

  exact cube_transport (braid A r x y)
    (evalStep A j t (swapAt k l)) (evalStep A k s l)
    (evalStep A k s (swapAt j l)) (evalStep A j t l)
    (congrArg (foldObj A) (swapAt_comm ((comm_iff j k).mpr (.inl g)) l))
    (evalStep_comm_lt A g t s l).hom

#print axioms frontZero
#print axioms rearZero
#print axioms tripleZero

end TriDHTT.CransPowers.Coherent.Wire.Packed

