import SlideMoves
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}


theorem dest (x y : List A.Obj) :
    I (A := A) (braid x y).dst = I (A.R (foldObj A x) (foldObj A y)) :=
  reI _ _ _

theorem imageL {p q : Hom1 A x y} (i : List A.Obj) (t : A.Hom2 (eval A p) (eval A q)) :
    pack (freeWhiskerL2 i t) = pack (A.whiskerL2 (foldObj A i) t) :=
  Side.left.imageTwo i t
theorem imageR {p q : Hom1 A x y} (i : List A.Obj) (t : A.Hom2 (eval A p) (eval A q)) :
    pack (freeWhiskerR2 t i) = pack (A.whiskerR2 t (foldObj A i)) :=
  Side.right.imageTwo i t

theorem natural₁ {p q : Hom1 A x y} (t : A.Hom2 (eval A p) (eval A q)) (i : List A.Obj) :
    A.vcomp (freeHcomp (freeWhiskerL2 i t) (A.id₂ (eval A (freeR A x i)))) (slide₁ p i).hom =
    A.vcomp (slide₁ q i).hom (freeHcomp (A.id₂ (eval A (freeR A y i))) (freeWhiskerR2 t i)) := by
  have h := (step₁ p i).vertical ((bare (freeWhiskerL2 i t)).horizontal (fixed (braid x i)))
  have k := ((fixed (braid y i)).horizontal (bare (freeWhiskerR2 t i))).vertical (step₁ q i)
  apply h.same
  refine Eq.trans k ?_
  rw [dest, dest, imageL, imageR,← ph,← ph,← pv,← pv]
  exact congrArg (pack (A := A)) (A.move₁_nat2 t (foldObj A i)).symm

theorem natural₂ {p q : Hom1 A x y} (t : A.Hom2 (eval A p) (eval A q)) (i : List A.Obj) :
    A.vcomp (freeHcomp (freeWhiskerR2 t i) (A.id₂ (eval A (freeR A i x)))) (slide₂ p i).hom =
    A.vcomp (slide₂ q i).hom (freeHcomp (A.id₂ (eval A (freeR A i y))) (freeWhiskerL2 i t)) := by
  have h := (step₂ p i).vertical ((bare (freeWhiskerR2 t i)).horizontal (fixed (braid i x)))
  have k := ((fixed (braid i y)).horizontal (bare (freeWhiskerL2 i t))).vertical (step₂ q i)
  apply h.same
  refine Eq.trans k ?_
  rw [dest, dest, imageL, imageR,← ph,← ph,← pv,← pv]
  exact congrArg (pack (A := A)) (A.move₂_nat2 (foldObj A i) t).symm

#print axioms natural₁
#print axioms natural₂

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
