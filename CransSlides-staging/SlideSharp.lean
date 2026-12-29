import SlideCube
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}


def iso {p q : Hom1 A x y} (s : IsoA A (eval A p) (eval A q)) :
    (B A).Iso2 p q := ⟨s.hom,s.inv,s.inv_hom,s.hom_inv⟩

def canonical {p q : Hom1 A x y} (e : p = q) : (B A).Iso2 p q where
  hom := (core A).eqToHom₂ e
  inv := (core A).eqToHom₂ e.symm
  inv_hom := by cases e; exact (core A).id_vcomp _
  hom_inv := by cases e; exact (core A).id_vcomp _

variable (A)
/-- The unit word calculations reuse the arrow proofs of FreeAltCrans4Tas. -/
abbrev braided : BraidedGrayMonoid where
  toGrayMonoid := monoid A
  R := freeR A
  S := freeS A
  R_inv := freeR_inv A
  R_rev := freeR_rev A
  move₁ := fun {_ _} u y => iso (slide₁ u y)
  move₂ := fun x {_ _} v => iso (slide₂ v x)
  hex₁ x y z := canonical (first A x y z)
  hex₂ x y z := canonical (second A x y z)
  R_unitL x := by
    have heq1 : ∀ {a b : List A.Obj} (e : a = b),
        (core A).eqToHom₁ e = Hom1.pure (e ▸ Braid.id a) := by
      intro _ _ e; cases e; rfl
    change Hom1.pure (Braid.R [] x) = (core A).eqToHom₁ _
    rw [heq1]; apply congrArg Hom1.pure; apply Braid.ext
    have hw_eq : ∀ {a b : List A.Obj} (e : a = b), (e ▸ Braid.id a : Braid a b).word = [] := by
      intro _ _ e; cases e; rfl
    rw [hw_eq]; rfl
  R_unitR x := by
    have heq1 : ∀ {a b : List A.Obj} (e : a = b),
        (core A).eqToHom₁ e = Hom1.pure (e ▸ Braid.id a) := by
      intro _ _ e; cases e; rfl
    change Hom1.pure (Braid.R x []) = (core A).eqToHom₁ _
    rw [heq1]; apply congrArg Hom1.pure; apply Braid.ext
    have hw_eq : ∀ {a b : List A.Obj} (e : a = b), (e ▸ Braid.id a : Braid a b).word = [] := by
      intro _ _ e; cases e; rfl
    rw [hw_eq]
    have h0 : ∀ n : Nat, tileR n 0 = [] := by
      intro n; induction n with
      | zero => rfl
      | succ k ih =>
        simp only [tileR, tileR1, ih]; rfl
    change nf (tileR x.length 0) = []
    rw [h0]; rfl
  move₁_nat2 := natural₁
  move₂_nat2 := fun x {_ _ _ _} t => natural₂ t x
  move₁_id := idle₁
  move₂_id := idle₂
  move₁_comp := comp₁
  move₂_comp := fun x {_ _ _} g f => comp₂ x g f
  move_interchange := cube

def sharp : StandardCrans4Tas where
  toBraidedGrayMonoid := braided A
  first_strict := first A
  second_strict := second A
  hex₁_strict _ _ _ := rfl
  hex₂_strict _ _ _ := rfl
  mixed_sharp := Sharp.mixed_sharp A

#print axioms braided
#print axioms sharp

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
