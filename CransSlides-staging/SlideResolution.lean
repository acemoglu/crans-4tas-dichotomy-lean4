import SlideBraiding
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}

variable (A)

/-- Evaluation of alternating words. Its compositor is the inverse
of the actual normalization cell, not an equality of arrows. -/
def evaluation : StandardBraidedMonoidalBiequiv (braided A) A where
  homEquiv := (underlyingBiequiv A).symm
  t := ten
  tInv := rev
  tUnit _ _ := pathIso (pathId _) (pathComp (pathEq _) (pathEq _))
  tCounit _ _ := pathIso (pathComp (pathEq _) (pathEq _)) (pathId _)
  l x _ _ v := padL x v
  r := padR
  swap := swap
  cellsL := fun x {_ _ _ _} t => cellsL x t
  cellsR := cellsR
  idL := idL
  idR := idR
  compL := fun x {_ _ _} g f => compL x g f
  compR := compR
  e := A.id₁ A.unit
  eInv := A.id₁ A.unit
  eUnit := pathIso (pathId _) (pathComp (pathId _) (pathId _))
  eCounit := pathIso (pathComp (pathId _) (pathId _)) (pathId _)
  a _ _ _ := pathIso (pathComp (pathEq _) (pathR (pathEq _) _))
    (pathComp (pathEq _) (pathComp (pathEq _) (pathComp (pathL _ (pathEq _)) (pathEq _))))
  lu _ := pathIso (pathComp (pathEq _) (pathR (pathId _) _)) (pathComp (pathEq _) (pathEq _))
  ru _ := pathIso (pathComp (pathEq _) (pathL _ (pathId _))) (pathComp (pathEq _) (pathEq _))
  b := braidCell
  b_move₁ := b_move₁
  b_move₂ := fun x {_ _} v => b_move₂ x v

def resolution : Σ C : StandardCrans4Tas, StandardBraidedMonoidalBiequiv C.toBraidedGrayMonoid A :=
  ⟨sharp A, evaluation A⟩

theorem exists_resolution :
    ∃ C : StandardCrans4Tas, Nonempty (StandardBraidedMonoidalBiequiv C.toBraidedGrayMonoid A) :=
  ⟨(resolution A).1, ⟨(resolution A).2⟩⟩

#print axioms evaluation
#print axioms resolution
#print axioms exists_resolution

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
