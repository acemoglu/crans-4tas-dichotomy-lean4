import GridBase
namespace TriDHTT.CransPowers.Coherent.Wire.Packed
open Bridge FreeBraid Diamond
set_option autoImplicit false

variable (A : BraidedGrayMonoid)
theorem swNil (i : Nat) : swapAt (α := A.Obj) i [] = [] := by cases i <;> rfl
theorem swOne (i : Nat) (x : A.Obj) : swapAt i [x] = [x] := by cases i <;> rfl
theorem hunit {A : BraidedGrayMonoid} (x : A.Obj) :
    H (I (A.id₁ x)) (I (A.id₁ x)) = I (A.id₁ x) := pre_id _
theorem vunit {A : BraidedGrayMonoid} (x : A.Obj) :
    V (I (A.id₁ x)) (I (A.id₁ x)) = I (A.id₁ x) :=
  (pv _ _).symm.trans (congrArg (pack (A := A)) (A.hom2Cat.id_vcomp _))

theorem frontNil {i j : Nat} (h : i+2 ≤ j) (s t : Bool) :
    frontAt A [] h s t := by
  unfold frontAt front
  apply recover
  simp only [stripU,trim,pvS]
  erw [outer,inner]
  simp only [put,swNil,S_nil,C_nil,hunit,vunit]

theorem frontOne {i j : Nat} (h : i+2 ≤ j) (s t : Bool) (x : A.Obj) :
    frontAt A [x] h s t := by
  unfold frontAt front
  apply recover
  simp only [stripU,trim,pvS]
  erw [outer,inner]
  simp only [put,swOne,S_single,C_single,hunit,vunit]

theorem rearNil {i j : Nat} (h : i+2 ≤ j) (s t : Bool) :
    rearAt A [] h s t := by
  unfold rearAt rear
  apply recover
  simp only [strip,trimU,pvS]
  erw [outer,inner]
  simp only [put,swNil,S_nil,C_nil,hunit,vunit]

theorem rearOne {i j : Nat} (h : i+2 ≤ j) (s t : Bool) (x : A.Obj) :
    rearAt A [x] h s t := by
  unfold rearAt rear
  apply recover
  simp only [strip,trimU,pvS]
  erw [outer,inner]
  simp only [put,swOne,S_single,C_single,hunit,vunit]

theorem tripleNil {i j k : Nat} (h : i+2 ≤ j) (g : j+2 ≤ k) (s t r : Bool) :
    tripleAt A [] h g s t r := by
  unfold tripleAt triple
  apply recover
  simp only [pvS]
  erw [outer,inner,outer,inner,outer,inner]
  simp only [put,swNil,S_nil,C_nil,hunit,vunit]

theorem tripleOne {i j k : Nat} (h : i+2 ≤ j) (g : j+2 ≤ k) (s t r : Bool) (x : A.Obj) :
    tripleAt A [x] h g s t r := by
  unfold tripleAt triple
  apply recover
  simp only [pvS]
  erw [outer,inner,outer,inner,outer,inner]
  simp only [put,swOne,S_single,C_single,hunit,vunit]

end TriDHTT.CransPowers.Coherent.Wire.Packed

