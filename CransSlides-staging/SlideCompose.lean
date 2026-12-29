import SlideExpand
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}

theorem combine₁ (g : Hom1 A y z) (f : Hom1 A x y) (i : List A.Obj) :
    Square
      (face (join (src₁ g i) (base (whiskerR1 A f i))))
      (face (join (base (whiskerL1 A i g)) (dst₁ f i)))
      (pack (A := A) (slide₁ (comp1 A g f) i).hom)
      (V (H (I (base (whiskerL1 A i g)).dst) (pack (A := A) (A.move₁ (eval A f) (foldObj A i)).hom))
         (H (pack (A := A) (A.move₁ (eval A g) (foldObj A i)).hom) (I (base (whiskerR1 A f i)).dst))) := by
  have n := congrArg (pack (A := A)) (A.move₁_nat2 (eval_comp A g f).hom (foldObj A i))
  have c := congrArg (pack (A := A)) (A.move₁_comp (eval A g) (eval A f) (foldObj A i))
  have r (g : Hom1 A y z) (f : Hom1 A x y) :
      mu A (whiskerR1 A g i) (whiskerR1 A f i) = pack (A.whiskerR2 (eval_comp A g f).hom (foldObj A i)) :=
    Side.right.tensor_mu i g f
  have l (g : Hom1 A y z) (f : Hom1 A x y) :
      mu A (whiskerL1 A i g) (whiskerL1 A i f) = pack (A.whiskerL2 (foldObj A i) (eval_comp A g f).hom) :=
    Side.left.tensor_mu i g f
  unfold src₁ dst₁
  rw [align,← align (base _) (base _) (braid _ _),expandL,expandR]
  have s := (step₁ (comp1 A g f) i).square
  unfold src₁ dst₁ at s
  conv at s => arg 1; rw [whiskerR1_comp]
  conv at s => arg 2; rw [whiskerL1_comp]
  refine widen s ?_
  unfold Square
  rw [dest,dest,r,l]
  change V _ _ = V (V (H (I (eval A (whiskerL1 A i g))) _) (H _ (I (eval A (whiskerR1 A f i))))) _
  rw [eval_whiskerL,eval_whiskerR,reI,reI]
  erw [← ph,← ph,← ph,← ph,← pv]
  refine n.trans ?_
  rw [vl,vr,pv _ (A.vcomp _ _),vl] at c
  exact (pv _ _).trans (both c rfl)

theorem combine₂ (g : Hom1 A y z) (f : Hom1 A x y) (i : List A.Obj) :
    Square
      (face (join (src₂ g i) (base (whiskerL1 A i f))))
      (face (join (base (whiskerR1 A g i)) (dst₂ f i)))
      (pack (A := A) (slide₂ (comp1 A g f) i).hom)
      (V (H (I (base (whiskerR1 A g i)).dst) (pack (A := A) (A.move₂ (foldObj A i) (eval A f)).hom))
         (H (pack (A := A) (A.move₂ (foldObj A i) (eval A g)).hom) (I (base (whiskerL1 A i f)).dst))) := by
  have n := congrArg (pack (A := A)) (A.move₂_nat2 (foldObj A i) (eval_comp A g f).hom)
  have c := congrArg (pack (A := A)) (A.move₂_comp (foldObj A i) (eval A g) (eval A f))
  have r (g : Hom1 A y z) (f : Hom1 A x y) :
      mu A (whiskerL1 A i g) (whiskerL1 A i f) = pack (A.whiskerL2 (foldObj A i) (eval_comp A g f).hom) :=
    Side.left.tensor_mu i g f
  have l (g : Hom1 A y z) (f : Hom1 A x y) :
      mu A (whiskerR1 A g i) (whiskerR1 A f i) = pack (A.whiskerR2 (eval_comp A g f).hom (foldObj A i)) :=
    Side.right.tensor_mu i g f
  unfold src₂ dst₂
  rw [align,← align (base _) (base _) (braid _ _),expandL,expandR]
  have s := (step₂ (comp1 A g f) i).square
  unfold src₂ dst₂ at s
  conv at s => arg 1; rw [whiskerL1_comp]
  conv at s => arg 2; rw [whiskerR1_comp]
  refine widen s ?_
  unfold Square
  rw [dest,dest,r,l]
  change V _ _ = V (V (H (I (eval A (whiskerR1 A g i))) _) (H _ (I (eval A (whiskerL1 A i f))))) _
  rw [eval_whiskerR,eval_whiskerL,reI,reI]
  erw [← ph,← ph,← ph,← ph,← pv]
  refine n.trans ?_
  rw [vl,vr,pv _ (A.vcomp _ _),vl] at c
  exact (pv _ _).trans (both c rfl)

#print axioms combine₁
#print axioms combine₂

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
