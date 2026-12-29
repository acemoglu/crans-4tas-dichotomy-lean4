import MixSection
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

variable {x y z : A.Obj}
theorem lead (f : A.Hom x y) :
    A.comp₁ (A.eqToHom₁ (sing y).symm) f =
    A.comp₁ (eval A (j f)) (A.eqToHom₁ (sing x).symm) := by
  rw [ej]
  suffices ∀ {i k : A.Obj} (a : x = i) (b : y = k),
    A.comp₁ (A.eqToHom₁ b) f = A.comp₁ (reidxA A a b f) (A.eqToHom₁ a) from this _ _
  intro i k a b
  cases a; cases b
  exact (A.hom2Cat.id_comp₁ f).trans (A.hom2Cat.comp₁_id f).symm

theorem back (f : A.Hom x y) :
    A.comp₁ (A.eqToHom₁ (sing y)) (eval A (j f)) =
    A.comp₁ f (A.eqToHom₁ (sing x)) := by
  rw [ej]
  suffices ∀ {i k : A.Obj} (a : i = x) (b : k = y),
    A.comp₁ (A.eqToHom₁ b) (reidxA A a.symm b.symm f) =
    A.comp₁ f (A.eqToHom₁ a) from this _ _
  intro i k a b
  cases a; cases b
  exact (A.hom2Cat.id_comp₁ f).trans (A.hom2Cat.comp₁_id f).symm

theorem unit_nat {f g : A.Hom x y} (u : A.Hom2 f g) :
    A.vcomp (A.whiskerR₁ (j₂ u) (A.eqToHom₁ (sing x).symm)) (A.eqToHom₂ (lead f)) =
    A.vcomp (A.eqToHom₂ (lead g)) (A.whiskerL₁ (A.eqToHom₁ (sing y).symm) u) := by
  apply inj
  exact (vr _ _).trans ((hr _ _).trans ((image_j u).trans ((hl _ _).symm.trans (vl _ _).symm)))

theorem back_nat {f g : A.Hom x y} (u : A.Hom2 f g) :
    A.vcomp (A.whiskerR₁ u (A.eqToHom₁ (sing x))) (A.eqToHom₂ (back f)) =
    A.vcomp (A.eqToHom₂ (back g)) (A.whiskerL₁ (A.eqToHom₁ (sing y)) (j₂ u)) := by
  apply inj
  exact (vr _ _).trans ((hr _ _).trans ((image_j u).symm.trans ((hl _ _).symm.trans (vl _ _).symm)))

theorem ej_comp (g : A.Hom y z) (f : A.Hom x y) :
    Plain (A := A) (((E A).comp (J A)).mapCompHom g f) :=
  plainV (jcPlain g f) (plainInv _ (show Clean (j g) (j f) from cleanL _ _))

macro "mix_base" : tactic =>
  `(tactic| (repeat' first
    | apply plainId
    | apply plainEq
    | apply plainV
    | apply plainH
    | apply jiPlain
    | apply ej_comp))

variable (A)
def unitTo : PseudonaturalTrans (Pseudofunctor.id A.homBicat) ((E A).comp (J A)) where
  app x := A.eqToHom₁ (sing x).symm
  natHom u := A.eqToHom₂ (lead u)
  natInv u := A.eqToHom₂ (lead u).symm
  nat_inv_hom u := (isoA_eq A (lead u)).inv_hom
  nat_hom_inv u := (isoA_eq A (lead u)).hom_inv
  nat_naturality := unit_nat
  nat_id x := by apply Plain.eq (A := A) <;> mix_base
  nat_comp g f := by apply Plain.eq (A := A) <;> mix_base

def unitFrom : PseudonaturalTrans ((E A).comp (J A)) (Pseudofunctor.id A.homBicat) where
  app x := A.eqToHom₁ (sing x)
  natHom u := A.eqToHom₂ (back u)
  natInv u := A.eqToHom₂ (back u).symm
  nat_inv_hom u := (isoA_eq A (back u)).inv_hom
  nat_hom_inv u := (isoA_eq A (back u)).hom_inv
  nat_naturality := back_nat
  nat_id x := by apply Plain.eq (A := A) <;> mix_base
  nat_comp g f := by apply Plain.eq (A := A) <;> mix_base


theorem invpath {i k : A.Obj} (h : i = k) :
    A.id₁ i = A.comp₁ (A.eqToHom₁ h.symm) (A.eqToHom₁ h) := by
  cases h; exact (A.hom2Cat.id_comp₁ _).symm

def unitU : InvertibleModification (PseudonaturalTrans.id (Pseudofunctor.id A.homBicat))
    ((unitFrom A).vcomp (unitTo A)) where
  hom := { app := fun x => A.eqToHom₂ (invpath A (sing x).symm)
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_base }
  inv := { app := fun x => A.eqToHom₂ (invpath A (sing x).symm).symm
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_base }
  inv_hom x := (isoA_eq A (invpath A (sing x).symm)).inv_hom
  hom_inv x := (isoA_eq A (invpath A (sing x).symm)).hom_inv

def unitC : InvertibleModification ((unitTo A).vcomp (unitFrom A))
    (PseudonaturalTrans.id ((E A).comp (J A))) where
  hom := { app := fun x => A.eqToHom₂ (invpath A (sing x)).symm
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_base }
  inv := { app := fun x => A.eqToHom₂ (invpath A (sing x))
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_base }
  inv_hom x := (isoA_eq A (invpath A (sing x))).hom_inv
  hom_inv x := (isoA_eq A (invpath A (sing x))).inv_hom

def unitEquiv : PseudonaturalAdjointEquiv (Pseudofunctor.id A.homBicat) ((E A).comp (J A)) where
  toFun := unitTo A
  invFun := unitFrom A
  unit := unitU A
  counit := unitC A
  triangle_left x := by apply Plain.eq (A := A) <;> mix_base
  triangle_right x := by apply Plain.eq (A := A) <;> mix_base

#print axioms unitEquiv

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

