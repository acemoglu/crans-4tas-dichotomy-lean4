import SlideReturn
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

variable (A)

/-- The singleton inclusion carries its own tensor and braiding comparisons. -/
def inclusion : StandardBraidedMonoidalBiequiv A (braided A) where
  homEquiv := underlyingBiequiv A
  t := tensor
  tInv := tensorInv
  tUnit _ _ := pathCmp (viewId _) (viewComp (viewLift _) (viewLift _))
  tCounit _ _ := pathCmp (viewComp (viewLift _) (viewLift _)) (viewId _)
  l x _ _ v := leftCell x v
  r := rightCell
  swap := swap
  cellsL := fun x {_ _ _ _} t => cellsL x t
  cellsR := cellsR
  idL := idL
  idR := idR
  compL := fun x {_ _ _} g f => compL x g f
  compR := compR
  e := unit A
  eInv := unitInv A
  eUnit := pathCmp (viewId _) (viewComp (viewLift _) (viewLift _))
  eCounit := pathCmp (viewComp (viewLift _) (viewLift _)) (viewId _)
  a _ _ _ := pathCmp (viewComp (viewLift _) (viewR (viewLift _) _))
    (viewComp (viewCast _) (viewComp (viewLift _) (viewComp (viewL _ (viewLift _)) (viewCast _))))
  lu _ := pathCmp (viewComp (viewLift _) (viewR (viewLift _) _)) (viewComp (viewCast _) (viewCast _))
  ru _ := pathCmp (viewComp (viewLift _) (viewL _ (viewLift _))) (viewComp (viewCast _) (viewCast _))
  b := braidCmp
  b_move₁ := b_move₁
  b_move₂ := fun x {_ _} v => b_move₂ x v

#print axioms inclusion

end Include

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
