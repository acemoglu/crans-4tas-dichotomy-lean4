import WeakHexTransport
/-!
# Resolution from the endomorphism bicategory of a weak tricategory

The two source hexagons are families of invertible cells. The results
here construct the Bridge-level sharp model. They do not assert the
higher modification laws for the transported hexagons.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport
open Bridge Frames FreeAlt.Mixed
set_option autoImplicit false

def loopAssoc (T : GPSTricategory) (a : T.Obj) : Associator (loops T a) where
  to x y z := T.assoc₂ x y z
  adj x y z := point (T.assoc a a a a) ((x,y),z)

structure WeakInput (T : GPSTricategory) (a : T.Obj) where
  braid : Crossing (loops T a)
  hex : Hexagons (loopAssoc T a) braid

variable {T : GPSTricategory} {a : T.Obj} {G : GrayCategory}

abbrev imagePoint (E : Triequivalence T G.toGPSTricategory) (a : T.Obj) : GrayMonoid :=
  ⟨G,E.toFun.mapObj a⟩

/-- Use the tensor and associativity comparison from the same map. -/
def gpsOmega (E : Triequivalence T G.toGPSTricategory) (a : T.Obj) :
    Omega (M := imagePoint E a) (E.toFun.χ a a a) (loopAssoc T a) :=
  fun x y z => ⟨E.toFun.ωHom x y z,E.toFun.ωInv x y z,
    E.toFun.ω_inv_hom x y z,E.toFun.ω_hom_inv x y z⟩

def gpsTensor (E : Triequivalence T G.toGPSTricategory) (a : T.Obj) :
    Compare (loops T a) (tensor (imagePoint E a)) (E.localBiequiv a a).toFun := by
  rw [E.localBiequiv_eq]
  exact E.toFun.χ a a a

def gpsTensorLaw (E : Triequivalence T G.toGPSTricategory) (a : T.Obj) :
    Omega (M := imagePoint E a) (gpsTensor E a) (loopAssoc T a) := by
  let K := tensor (imagePoint E a)
  let F : Pseudofunctor (T.hom a a) (imagePoint E a).homBicat := E.toFun.mapHom
  have changeMap : ∀ (P : Pseudofunctor (T.hom a a) (imagePoint E a).homBicat) (h : P = F),
      Omega (M := imagePoint E a) (show Compare (loops T a) K P from by
        rw [h]; exact E.toFun.χ a a a) (loopAssoc T a) := by
    intro P h
    subst P
    exact gpsOmega E a
  exact changeMap _ (E.localBiequiv_eq a a)

def liftSplits (E : Triequivalence T G.toGPSTricategory) (u : WeakInput T a) :
    SplitCells (M := imagePoint E a) (atPoint E a u.braid) :=
  transportSplits (M := imagePoint E a) (loopAssoc T a) u.braid
    (E.localBiequiv a a) (gpsTensor E a) (gpsTensorLaw E a) u.hex

def gpsSplits (u : WeakInput T a) :
    SplitCells (M := strictPoint T a) (gpsCrossing T a u.braid) :=
  liftSplits (G := st T) (gpsCoherence T) u

def prepare (u : WeakInput T a) : Braided := fromGPS T a u.braid (gpsSplits u)

def weakResolution (u : WeakInput T a) :
    Σ C : StandardCrans4Tas, Slide.TwoSided (prepare u) C :=
  gpsSplitResolution T a u.braid (gpsSplits u)

def underlying (u : WeakInput T a) : Biequivalence (T.hom a a) (prepare u).homBicat :=
  (gpsCoherence T).localBiequiv a a

#print axioms gpsOmega
#print axioms gpsSplits
#print axioms prepare
#print axioms underlying
#print axioms weakResolution
end TriDHTT.CransPowers.Adjoint.Transport
