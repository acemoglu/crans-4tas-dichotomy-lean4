import WeakNaturality

/-!
# The composite from a weak loop bicategory to a sharp presentation

The result includes the equivalence at the tensor unit. See WeakAudit
for the difference between this componentwise statement and the full
resolution theorem starting from a Gray monoid.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport
open Bridge
set_option autoImplicit false

structure UnitComparison (B : Bicategory) (x y : B.Obj) where
  to : B.Hom x y
  inv : B.Hom y x
  unit : B.Iso2 (B.id₁ x) (B.comp₁ inv to)
  counit : B.Iso2 (B.comp₁ to inv) (B.id₁ y)

variable {T : GPSTricategory} {a : T.Obj}

def unitAt {G : GrayCategory} (E : Triequivalence T G.toGPSTricategory) (x : T.Obj) :
    Σ p : (imagePoint E x).Hom (imagePoint E x).unit ((E.localBiequiv x x).toFun.mapObj (T.id₁ x)),
      BicatAdjEquiv (imagePoint E x).homBicat p := by
  rw [E.localBiequiv_eq]
  exact ⟨_,point (E.toFun.ι x) ()⟩

def extendUnit {A D : Braided} (H : Comparison A D) {x : A.Obj}
    (p : Σ f : A.Hom A.unit x, BicatAdjEquiv A.homBicat f) :
    UnitComparison D.homBicat D.unit (H.F.mapObj x) where
  to := D.comp₁ (H.F.mapHom p.1) H.e
  inv := D.comp₁ H.eInv (H.F.mapHom p.2.inv)
  unit := flip (shrink (flip H.eUnit) (flip (eta H.F p.2)))
  counit := shrink (eps H.F p.2) H.eCounit

def forwardUnit (u : WeakInput T a) :
    UnitComparison (weakResolution u).1.homBicat (weakResolution u).1.unit
      ((forward u).mapObj (T.id₁ a)) :=
  extendUnit (weakResolution u).2.into (unitAt (G := st T) (gpsCoherence T) a)

structure Passage (u : WeakInput T a) (C : StandardCrans4Tas) where
  F : Pseudofunctor (T.hom a a) C.homBicat
  G : Pseudofunctor C.homBicat (T.hom a a)
  equivalence : LocalData F G.mapObj
  atUnit : UnitComparison C.homBicat C.unit (F.mapObj (T.id₁ a))
  components : Components u.braid (weaken C.toBraidedGrayMonoid) F
  natural : Natural components

def sharpPassage (u : WeakInput T a) : Σ C : StandardCrans4Tas, Passage u C :=
  ⟨(weakResolution u).1, forward u, backward u, forwardLocal u, forwardUnit u,
    forwardComponents u, forwardNatural u⟩

#print axioms unitAt
#print axioms forwardUnit
#print axioms sharpPassage
end TriDHTT.CransPowers.Adjoint.Transport

