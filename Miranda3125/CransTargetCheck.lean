import WeakFullNaturality
import WeakFour
import WeakBraidedLegs

/-!
Extract the extra conditions in Crans (2000), Theorem 5.1.
The predicate on the original braided object does not depend on sharpness fields.
Also check the chosen adjunction data on the actual constructed target.
-/
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full.OutputCheck
open Bridge
set_option autoImplicit false

def Crans51 (M : Braided) : Prop :=
  (∀ x y : M.Obj, ∃ s : M.Hom (M.tensor y x) (M.tensor x y),
    M.comp₁ s (M.R x y) = M.id₁ (M.tensor x y) ∧
    M.comp₁ (M.R x y) s = M.id₁ (M.tensor y x)) ∧
  (∀ x y z, M.hom2Cat.IsEqToHom₂ (M.hex₁ x y z).hom ∧
            M.hom2Cat.IsEqToHom₂ (M.hex₁ x y z).inv) ∧
  (∀ x y z, M.hom2Cat.IsEqToHom₂ (M.hex₂ x y z).hom ∧
            M.hom2Cat.IsEqToHom₂ (M.hex₂ x y z).inv)

private theorem canonicalInv {M : Braided} {x y : M.Obj} {f g : M.Hom x y}
    (i : M.homBicat.Iso2 f g) (e : f = g) (h : i.hom = M.eqToHom₂ e) :
    M.hom2Cat.IsEqToHom₂ i.inv := by
  cases e
  refine ⟨rfl, ?_⟩
  have k := i.inv_hom
  rw [h] at k
  exact (M.hom2Cat.vcomp_id i.inv).symm.trans k

theorem crans51_of_full (C : FullCrans4Tas) : Crans51 C.toBraided :=
  ⟨fun x y => ⟨C.S x y, C.R_inv x y, C.R_rev x y⟩,
   fun x y z => ⟨⟨C.first_strict x y z, C.hex₁_strict x y z⟩,
      canonicalInv (C.hex₁ x y z) _ (C.hex₁_strict x y z)⟩,
   fun x y z => ⟨⟨C.second_strict x y z, C.hex₂_strict x y z⟩,
      canonicalInv (C.hex₂ x y z) _ (C.hex₂_strict x y z)⟩⟩

def CanonicalAdj (C : FullCrans4Tas) : Prop :=
  ∀ x y, C.hom2Cat.IsEqToHom₂ (C.cup x y).hom ∧
         C.hom2Cat.IsEqToHom₂ (C.cup x y).inv ∧
         C.hom2Cat.IsEqToHom₂ (C.capInv x y).hom ∧
         C.hom2Cat.IsEqToHom₂ (C.capInv x y).inv

theorem constructed_adj (A : FullBraided) : CanonicalAdj (fullSharp A) :=
  fun x y =>
    ⟨⟨((fullSharp A).R_inv x y).symm, rfl⟩, ⟨(fullSharp A).R_inv x y, rfl⟩,
     ⟨((fullSharp A).R_rev x y).symm, rfl⟩, ⟨(fullSharp A).R_rev x y, rfl⟩⟩

private theorem inverse_cast {M : GrayMonoid} {a b : M.Obj} (p : a = b) (s : M.Hom b a)
    (h : M.comp₁ s (M.eqToHom₁ p) = M.id₁ a) : s = M.eqToHom₁ p.symm := by
  cases p
  exact (M.hom2Cat.comp₁_id s).symm.trans h

theorem inverse_units (C : FullCrans4Tas) (x : C.Obj) :
    C.S C.unit x = C.eqToHom₁ ((C.G.comp₁_id x).trans (C.G.id_comp₁ x).symm) ∧
    C.S x C.unit = C.eqToHom₁ ((C.G.id_comp₁ x).trans (C.G.comp₁_id x).symm) := by
  constructor
  · have h := C.R_inv C.unit x
    rw [C.R_unitL] at h
    exact inverse_cast (M := C.toGrayMonoid) _ _ h
  · have h := C.R_inv x C.unit
    rw [C.R_unitR] at h
    exact inverse_cast (M := C.toGrayMonoid) _ _ h

def auditedResolution (A : FullBraided) :
    Σ C : FullCrans4Tas, {e : NaturalTwoSided A C //
      Crans51 C.toBraided ∧ CanonicalAdj C ∧
      e.into.toComparison.F = e.out.toComparison.inv} :=
  ⟨fullSharp A, naturalBothWays A, crans51_of_full _, constructed_adj A, rfl⟩

theorem four_check :
    Crans51 (auditedResolution fourFullBraided).1.toBraided ∧
    CanonicalAdj (auditedResolution fourFullBraided).1 ∧
    ¬ fourBraided.hom2Cat.IsEqToHom₂
      (fourFullBraided.hex₁ (Four.obj (true,false)) (Four.obj (true,false))
        (Four.obj (false,true))).hom :=
  ⟨crans51_of_full _, constructed_adj _, four_full_hexagon_sign.2.2⟩

#print axioms crans51_of_full
#print axioms inverse_units
#print axioms constructed_adj
#print axioms auditedResolution
#print axioms four_check
#print axioms natural_sharp_resolution
#print axioms naturality_inhabited
#print axioms Transport.Compose.strictLeg
#print axioms Transport.Compose.tensorLeg
#print axioms Transport.Compose.braidLeg

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full.OutputCheck
