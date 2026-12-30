import WeakStrictLeg
import WeakDirect
import WeakFullNaturality

/-!
# Braided biequivalences and their composition

`BraidedBiequivalence` packages a biequivalence with its comparisons for the tensor, the
unit object and the braiding. The source and the middle of a composite can be weak, and the
target of the second leg is a braided Gray monoid.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Compose
open Bridge Frames Replace
set_option autoImplicit false

/-- A biequivalence with comparisons for a tensor, a unit object and a braiding. The tensor
comparison is pseudonatural, and the braiding comparison is a modification. No law about
associators, unitors or hexagons is part of this structure. -/
structure BraidedBiequivalence {B C : Bicategory} (T : Bin B) (e : B.Obj) (r : Crossing T)
    (S : Bin C) (i : C.Obj) (s : Crossing S) where
  /-- The biequivalence of bicategories. -/
  equivalence : Biequivalence B C
  /-- The tensor comparison, a pseudonatural adjoint equivalence. -/
  tensor : Compare T S equivalence.toFun
  /-- The unit comparison. -/
  unit : C.Hom i (equivalence.toFun.mapObj e)
  /-- The unit comparison is an adjoint equivalence. -/
  unitAdj : BicatAdjEquiv C unit
  /-- The braiding comparison, an invertible modification. -/
  braiding : Braiding r s tensor

/-- **Composition of braided biequivalences.** -/
def BraidedBiequivalence.comp {B C : Bicategory} {K : Strict2Cat} {T : Bin B} {e : B.Obj}
    {r : Crossing T} {S : Bin C} {i : C.Obj} {s : Crossing S}
    {U : Bin (Bicategory.ofStrict2Cat K)} {o : K.Obj} {t : Crossing U}
    (P : BraidedBiequivalence T e r S i s) (Q : BraidedBiequivalence S i s U o t) :
    BraidedBiequivalence T e r U o t where
  equivalence := biequivalence P.equivalence Q.equivalence
  tensor := compare P.tensor Q.tensor
  unit := K.comp₁ (Q.equivalence.toFun.mapHom P.unit) Q.unit
  unitAdj := adjComp (mapAdj Q.equivalence.toFun P.unitAdj) Q.unitAdj
  braiding := Compose.braiding P.braiding Q.braiding

/-- The strictification leg: a comparison of braided Gray monoids. -/
def strictLeg {A D : Braided} (H : Comparison A D) :
    BraidedBiequivalence (tensor A.toGrayMonoid) A.unit (crossingOf A)
      (tensor D.toGrayMonoid) D.unit (crossingOf D) where
  equivalence := H.homEquiv
  tensor := tensorLeg H
  unit := H.e
  unitAdj := adjointify ⟨H.eInv, H.eUnit, H.eCounit⟩
  braiding := braidLeg H

section Transfer
variable {B : Bicategory} {M : GrayMonoid} {T : Bin B} {e : B.Obj} (E : Biequivalence B M.homBicat)
  (χ : Compare T (tensor M) E.toFun) (r : Crossing T) (d : UnitTest M)
  (h : SplitCells (M := M) (transfer (S := M.hom2Cat) E χ r))
  (p : M.Hom M.unit (E.toFun.mapObj e)) (q : BicatAdjEquiv M.homBicat p)

/-- The leg given by a biequivalence into a Gray monoid and the transferred braiding. -/
def transferLeg : BraidedBiequivalence T e r (tensor M) M.unit
    (crossingOf (normalizedBraiding h d)) where
  equivalence := E
  tensor := χ
  unit := p
  unitAdj := q
  braiding := intoAssembled _ _ (normalBraid E χ r d (derivedUnits h))

variable {D : Braided} (H : Comparison (normalizedBraiding h d) D)

/-- The tensor arrows of the composite are the arrows of `combine`. -/
theorem composite_tensor (x y : B.Obj) :
    ((transferLeg E χ r d h p q).comp (strictLeg H)).tensor.toFun.app (x, y) =
      (combine (A := normalizedBraiding h d) (r := r) χ
        (normalizedPreservation E χ r d h) H).t x y := rfl

/-- The braiding cells of the composite are the cells of `combine`. -/
theorem composite_braiding (x y : B.Obj) :
    ((transferLeg E χ r d h p q).comp (strictLeg H)).braiding.hom.app (x, y) =
      ((combine (A := normalizedBraiding h d) (r := r) χ
        (normalizedPreservation E χ r d h) H).braid x y).hom :=
  braiding_app (intoAssembled _ _ (normalBraid E χ r d (derivedUnits h))) (braidLeg H) x y

/-- The tensor squares of the composite are the squares of `combine`. -/
theorem composite_square {x x' y y' : B.Obj} (u : B.Hom x x') (v : B.Hom y y') :
    ((transferLeg E χ r d h p q).comp (strictLeg H)).tensor.toFun.natHom
        (a := (x, y)) (b := (x', y')) (u, v) =
      ((combine (A := normalizedBraiding h d) (r := r) χ
        (normalizedPreservation E χ r d h) H).square u v).hom :=
  compare_natHom χ (tensorLeg H) u v
end Transfer

section GPS
variable {T : GPSTricategory} {a : T.Obj} (u : WeakInput T a)

/-- The GPS leg with `BraidMod.gpsBraidMod` as its braiding comparison. -/
def gpsLeg : BraidedBiequivalence (loops T a) (T.id₁ a) u.braid
    (tensor (prepare u).toGrayMonoid) (prepare u).unit (crossingOf (prepare u)) where
  equivalence := underlying u
  tensor := BraidMod.forwardTensorMod (loops T a) (tensor (strictPoint T a)) (underlying u)
    (tensorComparison u)
  unit := (unitAt (G := st T) (gpsCoherence T) a).1
  unitAdj := (unitAt (G := st T) (gpsCoherence T) a).2
  braiding := intoAssembled _ _ (BraidMod.gpsBraidMod u)

/-- The GPS leg with the tensor cells of the trihomomorphism `gpsCoherence T`. -/
def originalLeg : BraidedBiequivalence (loops T a) (T.id₁ a) u.braid
    (tensor (prepare u).toGrayMonoid) (prepare u).unit (crossingOf (prepare u)) :=
  transferLeg (T := loops T a) (M := strictPoint T a) (underlying u) (tensorComparison u) u.braid
    (gpsTest T a) (gpsSplits u) (unitAt (G := st T) (gpsCoherence T) a).1
    (unitAt (G := st T) (gpsCoherence T) a).2
end GPS

#print axioms BraidedBiequivalence.comp
#print axioms strictLeg
#print axioms gpsLeg
#print axioms originalLeg
#print axioms composite_tensor
#print axioms composite_braiding
#print axioms composite_square
end TriDHTT.CransPowers.Adjoint.Transport.Compose
