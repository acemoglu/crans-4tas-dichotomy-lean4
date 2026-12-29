import SlideNames
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}


structure PathView (p : Hom1 A x y) where
  arr : A.Hom (foldObj A x) (foldObj A y)
  flat : PathArrow arr
  cell : IsoA A (eval A p) arr

def viewLift (e : foldObj A x = foldObj A y) :
    PathView (lift (A := A) (i := x) (j := y) (A.eqToHom₁ e)) :=
  ⟨_,pathEq _,isoA_eq A (value _)⟩
def viewId (x : List A.Obj) : PathView (id1 A x) := ⟨_,pathId _,isoA_id A _⟩
def viewCast (e : x = y) : PathView ((core A).eqToHom₁ e) := by
  cases e; exact viewId _
def viewComp {p : Hom1 A y z} {q : Hom1 A x y} (P : PathView p) (Q : PathView q) :
    PathView (comp1 A p q) :=
  ⟨_,pathComp P.flat Q.flat,isoA_trans A (eval_comp A p q) (pairIso P.cell Q.cell)⟩

theorem pathShift {a' b' : A.Obj} (h : a = a') (k : b = b') {p : A.Hom a b}
    (e : PathArrow p) : PathArrow (reidxA A h k p) := by cases h; cases k; exact e

def viewL (x : List A.Obj) {p : Hom1 A y z} (P : PathView p) : PathView (whiskerL1 A x p) :=
  ⟨_,pathShift _ _ (pathL _ P.flat),isoA_trans A (isoA_eq A (eval_whiskerL A x p))
    (isoA_reidx A _ _ (isoA_whiskerL2 A _ P.cell))⟩
def viewR {p : Hom1 A y z} (P : PathView p) (x : List A.Obj) : PathView (whiskerR1 A p x) :=
  ⟨_,pathShift _ _ (pathR P.flat _),isoA_trans A (isoA_eq A (eval_whiskerR A p x))
    (isoA_reidx A _ _ (isoA_whiskerR2 A P.cell _))⟩

def pathCmp {p q : Hom1 A x y} (P : PathView p) (Q : PathView q) : (B A).Iso2 p q :=
  iso (isoA_trans A P.cell (isoA_trans A (asIso (pathIso P.flat Q.flat)) (isoA_symm A Q.cell)))

#print axioms pathCmp

end Include

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
