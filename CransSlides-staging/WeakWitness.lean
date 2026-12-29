import WeakFullSharp

/-! A braiding component without even a one-sided strict inverse.
Objects and arrows use Boolean join. All parallel arrows have exactly
one cell between them. That cell need not be a transport along equality. -/
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full.Join
open Bridge Wire.Packed
set_option autoImplicit false

abbrev cat : Strict2Cat where
  Obj := Bool
  Hom _ _ := Bool
  Hom2 _ _ := Unit
  id₁ _ := false
  comp₁ g f := g || f
  id_comp₁ _ := rfl
  comp₁_id f := by cases f <;> rfl
  assoc₁ h g f := by cases h <;> rfl
  id₂ _ := ()
  vcomp _ _ := ()
  id_vcomp _ := rfl
  vcomp_id _ := rfl
  vcomp_assoc _ _ _ := rfl
  hcomp _ _ := ()
  hcomp_id _ _ := rfl
  interchange _ _ _ _ := rfl
  id_hcomp _ := rfl
  hcomp_id_right _ := rfl
  hcomp_assoc _ _ _ := rfl

theorem cast_zero {x y : cat.Obj} (e : x = y) : cat.eqToHom₁ e = false := by
  cases e; rfl

abbrev gray : GrayCategory where
  Obj := Unit
  hom _ _ := cat
  id₁ _ := false
  comp₁ x y := x || y
  id_comp₁ _ := rfl
  comp₁_id x := by cases x <;> rfl
  assoc₁ x _ _ := by cases x <;> rfl
  whiskerL₂ := fun {_ _ _} _ {_ _} f => f
  whiskerL₂_id := by intros; rfl
  whiskerL₂_comp := by intros; rfl
  whiskerL₃ := fun {_ _ _} _ {_ _ _ _} _ => ()
  whiskerL₃_id := by intros; rfl
  whiskerL₃_vcomp := by intros; rfl
  whiskerL₃_hcomp := by intros; rfl
  whiskerR₂ f _ := f
  whiskerR₂_id := by intros; rfl
  whiskerR₂_comp := by intros; rfl
  whiskerR₃ _ _ := ()
  whiskerR₃_id := by intros; rfl
  whiskerR₃_vcomp := by intros; rfl
  whiskerR₃_hcomp := by intros; rfl
  id_whiskerL₂ := by intros; (repeat erw [cast_zero]); exact (Bool.or_false _).symm
  whiskerR_id₂ := by intros; (repeat erw [cast_zero]); exact (Bool.or_false _).symm
  comp_whiskerL₂ := by intros; (repeat erw [cast_zero]); exact (Bool.or_false _).symm
  whiskerR_comp₂ := by intros; (repeat erw [cast_zero]); exact (Bool.or_false _).symm
  whisker_mid₂ := by intros; (repeat erw [cast_zero]); exact (Bool.or_false _).symm
  id_whiskerL₃ := by intros; rfl
  whiskerR_id₃ := by intros; rfl
  comp_whiskerL₃ := by intros; rfl
  whiskerR_comp₃ := by intros; rfl
  whisker_mid₃ := by intros; rfl
  inter _ _ := ()
  interInv _ _ := ()
  inter_inv_comp := by intros; rfl
  inter_comp_inv := by intros; rfl
  inter_natural := by intros; rfl
  inter_id_left := by intros; rfl
  inter_id_right := by intros; rfl
  inter_comp_left := by intros; rfl
  inter_comp_right := by intros; rfl
  inter_whiskerL := by intros; rfl
  inter_whiskerR := by intros; rfl
  inter_whiskerMid := by intros; rfl

abbrev exampleB : Braided where
  G := gray
  o := ()
  R x y := x && y
  S _ _ := false
  cup _ _ := ⟨(),(),rfl,rfl⟩
  capInv _ _ := ⟨(),(),rfl,rfl⟩
  triangleR _ _ := rfl
  triangleS _ _ := rfl
  move₁ _ _ := ⟨(),(),rfl,rfl⟩
  move₂ := fun _ {_ _} _ => ⟨(),(),rfl,rfl⟩
  hex₁ _ _ _ := ⟨(),(),rfl,rfl⟩
  hex₂ _ _ _ := ⟨(),(),rfl,rfl⟩
  R_unitL x := by cases x <;> rfl
  R_unitR x := by cases x <;> rfl
  move₁_nat2 := by intros; rfl
  move₂_nat2 := by intros; rfl
  move₁_id x y := by cases x <;> cases y <;> exact ⟨rfl,rfl⟩
  move₂_id x y := by cases x <;> cases y <;> exact ⟨rfl,rfl⟩
  move₁_comp := by intros; rfl
  move₂_comp := by intros; rfl
  move_interchange := by intros; rfl

theorem no_inverse (s : exampleB.Hom true true) :
    exampleB.comp₁ s (exampleB.R true true) ≠ exampleB.id₁ true ∧
    exampleB.comp₁ (exampleB.R true true) s ≠ exampleB.id₁ true := by
  cases s <;> constructor <;> intro h <;> cases h
#print axioms no_inverse

local macro "join_face" : tactic =>
  `(tactic| (unfold I; (repeat first | erw [← pl] | erw [← pr] | erw [← ph] | erw [← pv]) <;> rfl))

def full : FullBraided where
  toBraided := exampleB
  hex₁_unitL x y := by cases x <;> cases y <;> exact ⟨rfl,rfl⟩
  hex₁_unitM x y := by cases x <;> cases y <;> exact ⟨rfl,rfl⟩
  hex₁_unitR x y := by cases x <;> cases y <;> exact ⟨rfl,rfl⟩
  hex₂_unitL x y := by cases x <;> cases y <;> exact ⟨rfl,rfl⟩
  hex₂_unitM x y := by cases x <;> cases y <;> exact ⟨rfl,rfl⟩
  hex₂_unitR x y := by cases x <;> cases y <;> exact ⟨rfl,rfl⟩
  hex₁_nat₁ {a b} f c d := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> join_face
  hex₁_nat₂ c {a b} f d := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> join_face
  hex₁_nat₃ c d {a b} f := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> join_face
  hex₂_nat₁ {a b} f c d := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> join_face
  hex₂_nat₂ c {a b} f d := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> join_face
  hex₂_nat₃ c d {a b} f := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> join_face
  hex₁_assoc a b c d := by
    cases a <;> cases b <;> cases c <;> cases d <;> join_face
  hex₂_assoc a b c d := by
    cases a <;> cases b <;> cases c <;> cases d <;> join_face
  hex_mixed a b c d := by
    cases a <;> cases b <;> cases c <;> cases d <;> join_face
  yang_baxter a b c := by
    cases a <;> cases b <;> cases c <;> join_face

def resolution : Σ C : FullCrans4Tas, FullTwoSided full C := full_sharp_resolution full

#print axioms full
#print axioms resolution

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full.Join
