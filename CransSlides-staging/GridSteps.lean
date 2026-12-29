import GridPacking
namespace TriDHTT.CransPowers.Coherent.Wire.Packed
open Bridge FreeBraid Diamond
set_option autoImplicit false

variable (A : BraidedGrayMonoid)
def S (i : Nat) (s : Bool) (l : List A.Obj) := I (evalStep A i s l)
def C {i j : Nat} (h : i+2 ≤ j) (s t : Bool) (l : List A.Obj) :
    SetC A := pack (evalStep_comm_lt A h s t l).hom

def braid (s : Bool) (x y : A.Obj) : A.Hom (A.tensor x y) (A.tensor y x) :=
  match s with
  | false => A.R x y
  | true => A.S y x

theorem S_nil (i : Nat) (s : Bool) : S A i s [] = I (A.id₁ A.unit) := by
  unfold S; erw [evalStep,reI]; rfl
theorem S_single (i : Nat) (s : Bool) (x : A.Obj) :
    S A i s [x] = I (A.id₁ (A.tensor x A.unit)) := by
  unfold S; erw [evalStep,reI]; rfl
theorem S_zero (s : Bool) (x y : A.Obj) (l : List A.Obj) :
    S A 0 s (x::y::l) = I (A.whiskerR (braid A s x y) (foldObj A l)) := by
  cases s <;> exact reI _ _ _
theorem S_cons (i : Nat) (s : Bool) (x : A.Obj) (l : List A.Obj) :
    S A (i+1) s (x::l) = L x (S A i s l) := by
  cases l with
  | nil =>
    rw [S_single,S_nil,L_I]
    exact congrArg (I (A := A)) (A.G.whiskerL₂_id _ _).symm
  | cons y l => exact (L_I _ _).symm
theorem S_two (i : Nat) (s : Bool) (x y : A.Obj) (l : List A.Obj) :
    S A (i+2) s (x::y::l) = I (A.whiskerL (A.tensor x y) (evalStep A i s l)) := by
  rw [S_cons,S_cons]
  exact (ll _ _ _).trans (L_I _ _)

variable {i j : Nat}
theorem C_cons_ne (h : i+2 ≤ j) (s t : Bool) (x y : A.Obj) (l : List A.Obj) :
    C A (i := i+1) (j := j+1) (Nat.succ_le_succ h) s t (x::y::l) =
      L x (C A h s t (y::l)) := by
  unfold C
  unfold evalStep_comm_lt
  dsimp only
  erw [eql,eqr,reP]
  exact pl _ _

theorem C_nil (h : i+2 ≤ j) (s t : Bool) : C A h s t [] = I (A.id₁ A.unit) := by
  obtain _|_|j := j
  · exact (Nat.not_succ_le_zero _ h).elim
  · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)).elim
  cases i <;> unfold C evalStep_comm_lt <;> dsimp only <;>
    exact congrArg (I (A := A)) (A.hom2Cat.id_comp₁ _)

theorem C_single (h : i+2 ≤ j) (s t : Bool) (x : A.Obj) :
    C A h s t [x] = I (A.id₁ (A.tensor x A.unit)) := by
  obtain _|_|j := j
  · exact (Nat.not_succ_le_zero _ h).elim
  · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)).elim
  cases i <;> unfold C evalStep_comm_lt <;> dsimp only <;>
    exact congrArg (I (A := A)) (A.hom2Cat.id_comp₁ _)

theorem C_cons (h : i+2 ≤ j) (s t : Bool) (x : A.Obj) (l : List A.Obj) :
    C A (i := i+1) (j := j+1) (Nat.succ_le_succ h) s t (x::l) =
      L x (C A h s t l) := by
  cases l with
  | nil =>
    rw [C_single,C_nil,L_I]
    exact congrArg (I (A := A)) (A.G.whiskerL₂_id _ _).symm
  | cons y l => exact C_cons_ne _ _ _ _ _ _ _
theorem C_two (h : i+2 ≤ j) (s t : Bool) (x y : A.Obj) (l : List A.Obj) :
    C A (i := i+2) (j := j+2) (Nat.succ_le_succ (Nat.succ_le_succ h)) s t (x::y::l) =
      L (A.tensor x y) (C A h s t l) := by
  rw [C_cons A (Nat.succ_le_succ h),C_cons A h]
  exact ll _ _ _

theorem C_zero (j : Nat) (s t : Bool) (x y : A.Obj) (l : List A.Obj) :
    C A (i := 0) (j := j+2) (Nat.le_add_left 2 j) s t (x::y::l) =
      pack (A.inter (braid A s x y) (evalStep A j t l)) := by
  cases l with
  | cons _ _ =>
    unfold C evalStep_comm_lt
    dsimp only
    erw [eql,eqr,reP]
    cases s <;> rfl
  | nil =>
    unfold C evalStep_comm_lt
    dsimp only
    erw [identity]
    erw [reI]
    change I (A.comp₁ (evalStep A 0 s [x,y]) (A.whiskerL x (A.id₁ (A.tensor y A.unit)))) = _
    erw [show A.whiskerL x (A.id₁ (A.tensor y A.unit)) = A.id₁ (foldObj A [x,y]) from A.G.whiskerL₂_id _ _]
    refine (congrArg (I (A := A)) (A.hom2Cat.comp₁_id (evalStep A 0 s [x,y]))).trans ?_
    cases j <;> exact (S_zero A s x y []).trans (unit_r _ _).symm

theorem C_back (h : i+2 ≤ j) (s t : Bool) (l : List A.Obj) :
    pack (evalStep_comm A ((comm_iff j i).mpr (.inr h)) t s l).inv = C A h s t l := by
  unfold evalStep_comm
  rw [dite_eq_right (show ¬ j + 2 ≤ i by omega)]
  change pack (A.vcomp _ (A.eqToHom₂ _)) = _
  erw [vr]
  have reInv : ∀ {x y x' y' : A.Obj} {f g : A.Hom x y} (hx : x = x') (hy : y = y')
      (e : IsoA A f g), pack (isoA_reidx A hx hy e).inv = pack e.inv := by
    intros; subst_vars; rfl
  erw [reInv]
  rfl

theorem swUp (i : Nat) (x : A.Obj) (l : List A.Obj) :
    swapAt (i+1) (x::l) = x :: swapAt i l := by
  cases l with
  | nil => cases i <;> rfl
  | cons => rfl
theorem swTwo (i : Nat) (x y : A.Obj) (l : List A.Obj) :
    swapAt (i+2) (x::y::l) = x :: y :: swapAt i l := by rw [swUp,swUp]

#print axioms C_cons
#print axioms C_zero
#print axioms C_back

end TriDHTT.CransPowers.Coherent.Wire.Packed

