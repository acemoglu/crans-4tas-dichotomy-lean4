import WeakComparison

/-!
# A weak input with a nonassociative tensor on objects

Boolean NAND is used for composition of arrows and for the tensor of
objects. Parallel arrows have two cells between them. Both compositions
of cells are XOR, so all coherence cells can be chosen with bit zero.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Nand
open Bridge Frames
set_option autoImplicit false

def op (x y : Bool) := !(x && y)

abbrev B : Bicategory where
  Obj := Bool
  Hom _ _ := Bool
  Hom2 _ _ := Bool
  id₁ _ := false
  comp₁ := op
  id₂ _ := false
  vcomp := xor
  id_vcomp := Bool.false_xor
  vcomp_id := Bool.xor_false
  vcomp_assoc := Bool.xor_assoc
  hcomp := xor
  hcomp_id _ _ := rfl
  interchange a b c d := by cases a <;> cases b <;> cases c <;> cases d <;> rfl
  assocHom _ _ _ := false
  assocInv _ _ _ := false
  assoc_inv_hom _ _ _ := rfl
  assoc_hom_inv _ _ _ := rfl
  assoc_natural a b c := by cases a <;> cases b <;> cases c <;> rfl
  leftUnitorHom _ := false
  leftUnitorInv _ := false
  leftUnitor_inv_hom _ := rfl
  leftUnitor_hom_inv _ := rfl
  leftUnitor_natural a := by cases a <;> rfl
  rightUnitorHom _ := false
  rightUnitorInv _ := false
  rightUnitor_inv_hom _ := rfl
  rightUnitor_hom_inv _ := rfl
  rightUnitor_natural a := by cases a <;> rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

local macro "pairs" : tactic =>
  `(tactic| (rintro _ _ _ _ _ _ _ ⟨a,b⟩ ⟨c,d⟩
             cases a <;> cases b <;> cases c <;> cases d <;> rfl))

abbrev tensorB : Bin B where
  mapObj p := op p.1 p.2
  mapHom _ := false
  mapHom2 p := xor p.1 p.2
  map_id₂ _ := rfl
  map_vcomp := by
    rintro _ _ _ _ _ ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  mapCompHom _ _ := false
  mapCompInv _ _ := false
  mapComp_inv_hom _ _ := rfl
  mapComp_hom_inv _ _ := rfl
  mapComp_natural := by pairs
  mapIdHom _ := false
  mapIdInv _ := false
  mapId_inv_hom _ := rfl
  mapId_hom_inv _ := rfl
  map_assoc _ _ _ := rfl
  map_leftUnitor _ := rfl
  map_rightUnitor _ := rfl

abbrev unitB : Pseudofunctor Bicategory.terminal B where
  mapObj _ := false
  mapHom _ := false
  mapHom2 _ := false
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapCompHom _ _ := false
  mapCompInv _ _ := false
  mapComp_inv_hom _ _ := rfl
  mapComp_hom_inv _ _ := rfl
  mapComp_natural _ _ := rfl
  mapIdHom _ := false
  mapIdInv _ := false
  mapId_inv_hom _ := rfl
  mapId_hom_inv _ := rfl
  map_assoc _ _ _ := rfl
  map_leftUnitor _ := rfl
  map_rightUnitor _ := rfl

def adj (x y : Bool) : BicatAdjEquiv B (x := x) (y := y) false where
  inv := false
  unitHom := false
  unitInv := false
  unit_inv_hom := rfl
  unit_hom_inv := rfl
  counitHom := false
  counitInv := false
  counit_inv_hom := rfl
  counit_hom_inv := rfl
  triL := rfl
  triR := rfl

local macro "comparisonB" proof:tactic : term =>
  `(psNatAdjointEquivOfPointwise
      { app := fun _ => false
        natHom := fun _ => false
        natInv := fun _ => false
        nat_inv_hom := fun _ => rfl
        nat_hom_inv := fun _ => rfl
        nat_naturality := by $proof:tactic
        nat_id := fun _ => rfl
        nat_comp := fun _ _ => rfl }
      (fun _ => adj _ _))

abbrev dataB : GPSTricategoryData where
  Obj := Unit
  hom _ _ := B
  comp _ _ _ := tensorB
  unit _ := unitB
  assoc _ _ _ _ := comparisonB (rintro _ _ _ _ ⟨⟨a,b⟩,c⟩; cases a <;> cases b <;> cases c <;> rfl)
  leftUnitor _ _ := comparisonB (intro _ _ _ _ a; cases a <;> rfl)
  rightUnitor _ _ := comparisonB (intro _ _ _ _ a; cases a <;> rfl)

abbrev preB : GPSTricategoryPre where
  toGPSTricategoryData := dataB
  pentHom _ _ _ _ := false
  pentInv _ _ _ _ := false
  pent_inv_hom _ _ _ _ := rfl
  pent_hom_inv _ _ _ _ := rfl
  pent_nat _ _ _ _ := rfl
  muHom _ _ := false
  muInv _ _ := false
  mu_inv_hom _ _ := rfl
  mu_hom_inv _ _ := rfl
  mu_nat _ _ := rfl
  lamHom _ _ := false
  lamInv _ _ := false
  lam_inv_hom _ _ := rfl
  lam_hom_inv _ _ := rfl
  lam_nat _ _ := rfl
  rhoHom _ _ := false
  rhoInv _ _ := false
  rho_inv_hom _ _ := rfl
  rho_hom_inv _ _ := rfl
  rho_nat _ _ := rfl

def weak : GPSTricategory where
  toGPSTricategoryPre := preB
  ta1_K5 _ _ _ _ _ := rfl
  ta2_leftNorm _ _ _ := rfl
  ta3_midNorm _ _ _ := rfl
  ta4_rightNorm _ _ _ := rfl
  ta5_midRightNorm _ _ _ := rfl

def crossing : Crossing tensorB :=
  comparisonB (rintro _ _ _ _ ⟨a,b⟩; cases a <;> cases b <;> rfl)

def input : WeakInput weak () where
  braid := crossing
  hex := {
    first _ _ _ := ⟨false,false,rfl,rfl⟩
    second _ _ _ := ⟨false,false,rfl,rfl⟩ }

#print axioms weak
#print axioms input

/-- Tensor fails strict associativity and the hom has no strict
left inverse at the indicated braiding component. -/
theorem genuinelyWeak :
    mul tensorB (mul tensorB false true) true ≠ mul tensorB false (mul tensorB true true) ∧
    B.comp₁ (a := false) (b := false) (c := false) (B.id₁ false) false ≠ false ∧
    ∀ g : B.Hom true true, B.comp₁ (a := true) (b := true) (c := true)
      g (cross crossing false false) ≠ B.id₁ true := by
  refine ⟨by decide,by decide,?_⟩
  intro g
  cases g <;> decide

def resolved := weakResolution input

def marked (b : Bool) : (weak.hom () ()).Hom2
    (a := true) (b := true) (cross crossing false false) (cross crossing false false) := b

theorem distinctImages :
    (forward input).mapHom2 (a := true) (b := true) (f := false) (g := false) (marked true) ≠
    (forward input).mapHom2 (a := true) (b := true) (f := false) (g := false) (marked false) := by
  intro h
  have v : true = false := forward_injective input (x := true) (y := true)
    (f := false) (g := false) (p := marked true) (q := marked false) h
  exact Bool.noConfusion v

def braidComparison := gpsBraidingCell input false false

#print axioms genuinelyWeak
#print axioms resolved
#print axioms distinctImages
#print axioms braidComparison
end TriDHTT.CransPowers.Adjoint.Transport.Nand
