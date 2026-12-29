import FullHexagons

/-!
# Two-sided sharp resolution

The first part transports the ten non-unit equations through the chart calculus
of `FullHexagons`. Each pasting has an actual cell and a specified pair of
charts. Equality of the two displayed cells then reflects to equality upstairs.
The six unit equations follow from sharpness.

The source is the repository's `FullBraidedGrayMonoid`. In particular it already
provides a strict inverse for each braiding. No reduction of a general weak
braided monoidal bicategory to this input is used here.

The last part checks the extra laws on Four and tests the resolution on both
an odd self-crossing and a nonidentity hexagon.
-/

namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full
open Bridge FreeBraid Wire.Packed Cubical Slide
set_option autoImplicit false

namespace Diagram
variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}
variable {p q r : Hom1 A x y} {g : Hom1 A y z}

theorem lcat (i : List A.Obj) (C D : Label A) : l i (cat C D) = cat (l i C) (l i D) :=
  side_cat .left i C D
theorem rcat (i : List A.Obj) (C D : Label A) : rgt i (cat C D) = cat (rgt i C) (rgt i D) :=
  side_cat .right i C D

theorem idL (i : List A.Obj) (P : Chart p) :
    Film (i ++ x) (i ++ y) (l i (tag P)) (l i (tag P))
      (I (A := braided A) ((braided A).whiskerL i p)) (L (foldObj A i) (I P.dst)) := by
  rw [← L_I]; exact (ident P).left i

theorem idR (P : Chart p) (i : List A.Obj) :
    Film (x ++ i) (y ++ i) (rgt i (tag P)) (rgt i (tag P))
      (I (A := braided A) ((braided A).whiskerR p i)) (Rop (foldObj A i) (I P.dst)) := by
  rw [← R_I]; exact (ident P).right i

theorem idLR (i : List A.Obj) (P : Chart p) (j : List A.Obj) :
    Film (i ++ (x ++ j)) (i ++ (y ++ j)) (l i (rgt j (tag P))) (l i (rgt j (tag P)))
      (I (A := braided A) ((braided A).whiskerL i ((braided A).whiskerR p j)))
      (L (foldObj A i) (Rop (foldObj A j) (I P.dst))) := by
  rw [← L_I]; exact (idR P j).left i

theorem idRL (i : List A.Obj) (P : Chart p) (j : List A.Obj) :
    Film ((i ++ x) ++ j) ((i ++ y) ++ j) (rgt j (l i (tag P))) (rgt j (l i (tag P)))
      (I (A := braided A) ((braided A).whiskerR ((braided A).whiskerL i p) j))
      (Rop (foldObj A j) (L (foldObj A i) (I P.dst))) := by
  rw [← R_I]; exact (idL i P).right j

theorem tagL (i : List A.Obj) (p : Hom1 A x y) :
    tag (base (whiskerL1 A i p)) = l i (tag (base p)) := layer_id .left i p
theorem tagR (p : Hom1 A x y) (i : List A.Obj) :
    tag (base (whiskerR1 A p i)) = rgt i (tag (base p)) := layer_id .right i p

theorem idBase (p : Hom1 A x y) :
    Film x y (tag (base p)) (tag (base p)) (I (A := braided A) p) (I (eval A p)) :=
  ident (base p)
section
variable {a b c d : A.Obj}
theorem m1 (ha : a = c) (hb : b = d) (f : A.Hom a b) (z : A.Obj) :
    pack (A := A) (A.move₁ (reidxA A ha hb f) z).hom = pack (A.move₁ f z).hom := by
  cases ha; cases hb; rfl
theorem m2 (ha : a = c) (hb : b = d) (f : A.Hom a b) (z : A.Obj) :
    pack (A := A) (A.move₂ z (reidxA A ha hb f)).hom = pack (A.move₂ z f).hom := by
  cases ha; cases hb; rfl
theorem m2i (ha : a = c) (hb : b = d) (f : A.Hom a b) (z : A.Obj) :
    pack (A := A) (A.move₂ z (reidxA A ha hb f)).inv = pack (A.move₂ z f).inv := by
  cases ha; cases hb; rfl
theorem cr {a' b' c' d' : A.Obj} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (f : A.Hom a b) (g : A.Hom c d) :
    pack (A := A) (A.inter (reidxA A ha hb f) (reidxA A hc hd g)) = pack (A.inter f g) := by
  cases ha; cases hb; cases hc; cases hd; rfl
theorem crL (ha : a = c) (hb : b = d) (f : A.Hom a b) {e t : A.Obj} (g : A.Hom e t) :
    pack (A := A) (A.inter (reidxA A ha hb f) g) = pack (A.inter f g) := by
  cases ha; cases hb; rfl
theorem crR (ha : a = c) (hb : b = d) (f : A.Hom a b) {e t : A.Obj} (g : A.Hom e t) :
    pack (A := A) (interIso g (reidxA A ha hb f)).inv = pack (interIso g f).inv := by
  cases ha; cases hb; rfl
end


end Diagram
end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full

namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full
open Bridge FreeBraid Wire.Packed Cubical Slide
set_option autoImplicit false

namespace Diagram
variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}
variable {p q r : Hom1 A x y} {g : Hom1 A y z}

local macro "boundary" : tactic =>
  `(tactic| (first | rfl | simp only [lcat, rcat, tagL, tagR, middle, multil, multir, assoc, List.append_assoc]))
local macro "matchEnds" : tactic => `(tactic| (first | rfl | simp only [List.append_assoc]))

section
variable (M : FullBraidedGrayMonoid)
local notation "G" => M.toBraidedGrayMonoid
local notation "W" => braided M.toBraidedGrayMonoid

theorem lift_hex₁_nat₁ {x x' : List M.Obj} (u : Hom1 G x x')
    (y z : List M.Obj) :
    V (H (I (A := W) ((W).whiskerL z ((W).whiskerR u y))) (pack (A := W) ((W).hex₁ x y z).hom))
      (pack (A := W) ((W).move₁ ((W).whiskerR u y) z).hom) =
    V (H (Rop y (pack (A := W) ((W).move₁ u z).hom)) (I (A := W) ((W).whiskerL x ((W).R y z))))
      (V (H (I (A := W) ((W).whiskerR ((W).R x' z) y))
          (pack (A := W) ((W).G.interInv u ((W).R y z))))
        (H (pack (A := W) ((W).hex₁ x' y z).hom) (I (A := W) ((W).whiskerR ((W).whiskerR u y) z)))) := by
  have lhs :=
    ((((idL z (base (whiskerR1 G u y))).h
        (cutOne M x y z) (by matchEnds))).v
      (stepOne (base (whiskerR1 G u y)) z) (by boundary))
  have rhs :=
    ((((((stepOne (base u) z).right y)).h
        (idL x (Slide.braid (A := G) y z)) (by matchEnds))).v
      (((((idR (Slide.braid (A := G) x' z) y).h
        (crossBack (base u) (Slide.braid (A := G) y z)) (by matchEnds))).v
      (((cutOne M x' y z).h
        (idR (base (whiskerR1 G u y)) z) (by matchEnds)))
      (by boundary)))
    (by boundary))
  refine lhs.eq rhs (by boundary) (by boundary) ?_
  simp only [base, Slide.braid, eval_whiskerR, reI, crR, L_I, R_I]
  erw [eval_whiskerR,m1]
  exact M.hex₁_nat₁ (eval G u) (foldObj G y) (foldObj G z)

theorem lift_hex₁_nat₂ (x : List M.Obj) {y y' : List M.Obj}
    (v : Hom1 G y y') (z : List M.Obj) :
    V (H (I (A := W) ((W).whiskerL z ((W).whiskerL x v))) (pack (A := W) ((W).hex₁ x y z).hom))
      (pack (A := W) ((W).move₁ ((W).whiskerL x v) z).hom) =
    V (H (pack (A := W) ((W).inter ((W).R x z) v)) (I (A := W) ((W).whiskerL x ((W).R y z))))
      (V (H (I (A := W) ((W).whiskerR ((W).R x z) y')) (L x (pack (A := W) ((W).move₁ v z).hom)))
        (H (pack (A := W) ((W).hex₁ x y' z).hom) (I (A := W) ((W).whiskerR ((W).whiskerL x v) z)))) := by
  have lhs :=
    ((((idL z (base (whiskerL1 G x v))).h
        (cutOne M x y z) (by matchEnds))).v
      (stepOne (base (whiskerL1 G x v)) z) (by boundary))
  have rhs :=
    ((((crossAt (Slide.braid (A := G) x z) (base v)).h
        (idL x (Slide.braid (A := G) y z)) (by matchEnds))).v
      (((((idR (Slide.braid (A := G) x z) y').h
        (((stepOne (base v) z).left x)) (by matchEnds))).v
      (((cutOne M x y' z).h
        (idR (base (whiskerL1 G x v)) z) (by matchEnds)))
      (by boundary)))
    (by boundary))
  refine lhs.eq rhs (by boundary) (by boundary) ?_
  simp only [base, Slide.braid, eval_whiskerL, reI, crL, L_I, R_I]
  erw [eval_whiskerL,m1]
  exact M.hex₁_nat₂ (foldObj G x) (eval G v) (foldObj G z)

theorem lift_hex₁_nat₃ (x y : List M.Obj) {z z' : List M.Obj}
    (w : Hom1 G z z') :
    V (H (I (A := W) ((W).whiskerR w ((W).tensor x y))) (pack (A := W) ((W).hex₁ x y z).hom))
      (pack (A := W) ((W).move₂ ((W).tensor x y) w).hom) =
    V (H (Rop y (pack (A := W) ((W).move₂ x w).hom)) (I (A := W) ((W).whiskerL x ((W).R y z))))
      (V (H (I (A := W) ((W).whiskerR ((W).R x z') y)) (L x (pack (A := W) ((W).move₂ y w).hom)))
        (H (pack (A := W) ((W).hex₁ x y z').hom) (I (A := W) ((W).whiskerL ((W).tensor x y) w)))) := by
  have lhs :=
    ((((idR (base w) (x ++ y)).h
        (cutOne M x y z) (by matchEnds))).v
      (stepTwo (base w) (x ++ y)) (by boundary))
  have rhs :=
    ((((((stepTwo (base w) x).right y)).h
        (idL x (Slide.braid (A := G) y z)) (by matchEnds))).v
      (((((idR (Slide.braid (A := G) x z') y).h
        (((stepTwo (base w) y).left x)) (by matchEnds))).v
      (((cutOne M x y z').h
        (idL (x ++ y) (base w)) (by matchEnds)))
      (by boundary)))
    (by boundary))
  refine lhs.eq rhs (by boundary) (by boundary) ?_
  simp only [base, Slide.braid, reI, L_I, R_I]
  erw [foldObj_append]
  exact M.hex₁_nat₃ (foldObj G x) (foldObj G y) (eval G w)

theorem lift_hex₂_nat₁ {x x' : List M.Obj} (u : Hom1 G x x')
    (y z : List M.Obj) :
    V (H (I (A := W) ((W).whiskerL ((W).tensor y z) u)) (pack (A := W) ((W).hex₂ x y z).hom))
      (pack (A := W) ((W).move₁ u ((W).tensor y z)).hom) =
    V (H (L y (pack (A := W) ((W).move₁ u z).hom)) (I (A := W) ((W).whiskerR ((W).R x y) z)))
      (V (H (I (A := W) ((W).whiskerL y ((W).R x' z))) (Rop z (pack (A := W) ((W).move₁ u y).hom)))
        (H (pack (A := W) ((W).hex₂ x' y z).hom) (I (A := W) ((W).whiskerR u ((W).tensor y z))))) := by
  have lhs :=
    ((((idL (y ++ z) (base u)).h
        (cutTwo M x y z) (by matchEnds))).v
      (stepOne (base u) (y ++ z)) (by boundary))
  have rhs :=
    ((((((stepOne (base u) z).left y)).h
        (idR (Slide.braid (A := G) x y) z) (by matchEnds))).v
      (((((idL y (Slide.braid (A := G) x' z)).h
        (((stepOne (base u) y).right z)) (by matchEnds))).v
      (((cutTwo M x' y z).h
        (idR (base u) (y ++ z)) (by matchEnds)))
      (by boundary)))
    (by boundary))
  refine lhs.eq rhs (by boundary) (by boundary) ?_
  simp only [base, Slide.braid, reI, L_I, R_I]
  erw [foldObj_append]
  exact M.hex₂_nat₁ (eval G u) (foldObj G y) (foldObj G z)

theorem lift_hex₂_nat₂ (x : List M.Obj) {y y' : List M.Obj}
    (v : Hom1 G y y') (z : List M.Obj) :
    V (H (I (A := W) ((W).whiskerR ((W).whiskerR v z) x)) (pack (A := W) ((W).hex₂ x y z).hom))
      (pack (A := W) ((W).move₂ x ((W).whiskerR v z)).hom) =
    V (H (pack (A := W) ((W).G.interInv v ((W).R x z))) (I (A := W) ((W).whiskerR ((W).R x y) z)))
      (V (H (I (A := W) ((W).whiskerL y' ((W).R x z))) (Rop z (pack (A := W) ((W).move₂ x v).hom)))
        (H (pack (A := W) ((W).hex₂ x y' z).hom) (I (A := W) ((W).whiskerL x ((W).whiskerR v z))))) := by
  have lhs :=
    ((((idR (base (whiskerR1 G v z)) x).h
        (cutTwo M x y z) (by matchEnds))).v
      (stepTwo (base (whiskerR1 G v z)) x) (by boundary))
  have rhs :=
    ((((crossBack (base v) (Slide.braid (A := G) x z)).h
        (idR (Slide.braid (A := G) x y) z) (by matchEnds))).v
      (((((idL y' (Slide.braid (A := G) x z)).h
        (((stepTwo (base v) x).right z)) (by matchEnds))).v
      (((cutTwo M x y' z).h
        (idL x (base (whiskerR1 G v z))) (by matchEnds)))
      (by boundary)))
    (by boundary))
  refine lhs.eq rhs (by boundary) (by boundary) ?_
  simp only [base, Slide.braid, eval_whiskerR, reI, crR, L_I, R_I]
  erw [eval_whiskerR,m2]
  exact M.hex₂_nat₂ (foldObj G x) (eval G v) (foldObj G z)

theorem lift_hex₂_nat₃ (x y : List M.Obj) {z z' : List M.Obj}
    (w : Hom1 G z z') :
    V (H (I (A := W) ((W).whiskerR ((W).whiskerL y w) x)) (pack (A := W) ((W).hex₂ x y z).hom))
      (pack (A := W) ((W).move₂ x ((W).whiskerL y w)).hom) =
    V (H (L y (pack (A := W) ((W).move₂ x w).hom)) (I (A := W) ((W).whiskerR ((W).R x y) z)))
      (V (H (I (A := W) ((W).whiskerL y ((W).R x z'))) (pack (A := W) ((W).inter ((W).R x y) w)))
        (H (pack (A := W) ((W).hex₂ x y z').hom) (I (A := W) ((W).whiskerL x ((W).whiskerL y w))))) := by
  have lhs :=
    ((((idR (base (whiskerL1 G y w)) x).h
        (cutTwo M x y z) (by matchEnds))).v
      (stepTwo (base (whiskerL1 G y w)) x) (by boundary))
  have rhs :=
    ((((((stepTwo (base w) x).left y)).h
        (idR (Slide.braid (A := G) x y) z) (by matchEnds))).v
      (((((idL y (Slide.braid (A := G) x z')).h
        (crossAt (Slide.braid (A := G) x y) (base w)) (by matchEnds))).v
      (((cutTwo M x y z').h
        (idL x (base (whiskerL1 G y w))) (by matchEnds)))
      (by boundary)))
    (by boundary))
  refine lhs.eq rhs (by boundary) (by boundary) ?_
  simp only [base, Slide.braid, eval_whiskerL, reI, crL, L_I, R_I]
  erw [eval_whiskerL,m2]
  exact M.hex₂_nat₃ (foldObj G x) (foldObj G y) (eval G w)

theorem lift_hex₁_assoc (a b c d : List M.Obj) :
    V (H (Rop c (pack (A := W) ((W).hex₁ a b d).hom))
        (I (A := W) ((W).whiskerL ((W).tensor a b) ((W).R c d))))
      (pack (A := W) ((W).hex₁ ((W).tensor a b) c d).hom) =
    V (H (I (A := W) ((W).whiskerR ((W).R a d) ((W).tensor b c)))
        (L a (pack (A := W) ((W).hex₁ b c d).hom)))
      (pack (A := W) ((W).hex₁ a ((W).tensor b c) d).hom) := by
  have lhs :=
    ((((((cutOne M a b d).right c)).h
        (idL (a ++ b) (Slide.braid (A := G) c d)) (by matchEnds))).v
      (cutOne M (a ++ b) c d) (by boundary))
  have rhs :=
    ((((idR (Slide.braid (A := G) a d) (b ++ c)).h
        (((cutOne M b c d).left a)) (by matchEnds))).v
      (cutOne M a (b ++ c) d) (by boundary))
  refine lhs.eq rhs (congrArg (fun t => tag (Slide.braid (A := G) t d)) (List.append_assoc a b c)) (by boundary) ?_
  simp only [Slide.braid, reI, L_I, R_I]
  erw [foldObj_append G a b, foldObj_append G b c]
  exact M.hex₁_assoc (foldObj G a) (foldObj G b) (foldObj G c) (foldObj G d)

theorem lift_hex₂_assoc (a b c d : List M.Obj) :
    V (H (I (A := W) ((W).whiskerL ((W).tensor b c) ((W).R a d)))
        (Rop d (pack (A := W) ((W).hex₂ a b c).hom)))
      (pack (A := W) ((W).hex₂ a ((W).tensor b c) d).hom) =
    V (H (L b (pack (A := W) ((W).hex₂ a c d).hom))
        (I (A := W) ((W).whiskerR ((W).R a b) ((W).tensor c d))))
      (pack (A := W) ((W).hex₂ a b ((W).tensor c d)).hom) := by
  have lhs :=
    ((((idL (b ++ c) (Slide.braid (A := G) a d)).h
        (((cutTwo M a b c).right d)) (by matchEnds))).v
      (cutTwo M a (b ++ c) d) (by boundary))
  have rhs :=
    ((((((cutTwo M a c d).left b)).h
        (idR (Slide.braid (A := G) a b) (c ++ d)) (by matchEnds))).v
      (cutTwo M a b (c ++ d)) (by boundary))
  refine lhs.eq rhs (congrArg (fun t => tag (Slide.braid (A := G) a t)) (List.append_assoc b c d)) (by boundary) ?_
  simp only [Slide.braid, reI, L_I, R_I]
  erw [foldObj_append G b c, foldObj_append G c d]
  exact M.hex₂_assoc (foldObj G a) (foldObj G b) (foldObj G c) (foldObj G d)

theorem lift_hex_mixed (a b c d : List M.Obj) :
    V (H (I (A := W) ((W).whiskerR ((W).whiskerL c ((W).R a d)) b))
        (H (pack (A := W) ((W).inter ((W).R a c) ((W).R b d)))
          (I (A := W) ((W).whiskerL a ((W).whiskerR ((W).R b c) d)))))
      (V (H (Rop b (pack (A := W) ((W).hex₂ a c d).hom)) (L a (pack (A := W) ((W).hex₂ b c d).hom)))
        (pack (A := W) ((W).hex₁ a b ((W).tensor c d)).hom)) =
    V (H (L c (pack (A := W) ((W).hex₁ a b d).hom)) (Rop d (pack (A := W) ((W).hex₁ a b c).hom)))
      (pack (A := W) ((W).hex₂ ((W).tensor a b) c d).hom) := by
  have lhs :=
    ((((idRL c (Slide.braid (A := G) a d) b).h
        (((crossAt (Slide.braid (A := G) a c) (Slide.braid (A := G) b d)).h
        (idLR a (Slide.braid (A := G) b c) d) (by matchEnds))) (by matchEnds))).v
      (((((((cutTwo M a c d).right b)).h
        (((cutTwo M b c d).left a)) (by matchEnds))).v
      (cutOne M a b (c ++ d)) (by boundary)))
    (by boundary))
  have rhs :=
    ((((((cutOne M a b d).left c)).h
        (((cutOne M a b c).right d)) (by matchEnds))).v
      (cutTwo M (a ++ b) c d) (by boundary))
  refine lhs.eq rhs (by boundary) (by boundary) ?_
  simp only [Slide.braid, reI, cr, L_I, R_I]
  erw [foldObj_append G c d, foldObj_append G a b]
  exact M.hex_mixed (foldObj G a) (foldObj G b) (foldObj G c) (foldObj G d)

theorem lift_yang_baxter (a b c : List M.Obj) :
    V (H (I (A := W) ((W).whiskerL c ((W).R a b))) (pack (A := W) ((W).hex₁ a b c).hom))
      (V (pack (A := W) ((W).move₁ ((W).R a b) c).hom)
        (H (pack (A := W) ((W).hex₁ b a c).inv) (I (A := W) ((W).whiskerR ((W).R a b) c)))) =
    V (H (pack (A := W) ((W).hex₂ a c b).hom) (I (A := W) ((W).whiskerL a ((W).R b c))))
      (V (pack (A := W) ((W).move₂ a ((W).R b c)).inv)
        (H (I (A := W) ((W).whiskerR ((W).R b c) a)) (pack (A := W) ((W).hex₂ a b c).inv))) := by
  have lhs :=
    ((((idL c (Slide.braid (A := G) a b)).h
        (cutOne M a b c) (by matchEnds))).v
      (((stepOne (Slide.braid (A := G) a b) c).v
      ((((Film.flip
          ((W).hex₁ b a c)
          (M.hex₁ (foldObj G b) (foldObj G a) (foldObj G c)) (cutOne M b a c))).h
        (idR (Slide.braid (A := G) a b) c) (by matchEnds)))
      (by boundary)))
    (by boundary))
  have rhs :=
    ((((cutTwo M a c b).h
        (idL a (Slide.braid (A := G) b c)) (by matchEnds))).v
      ((((Film.flip
          ((W).move₂ a ((W).R b c)) (M.move₂ (foldObj G a) (Slide.braid (A := G) b c).dst) (stepTwo (Slide.braid (A := G) b c) a))).v
      (((idR (Slide.braid (A := G) b c) a).h
        ((Film.flip
          ((W).hex₂ a b c)
          (M.hex₂ (foldObj G a) (foldObj G b) (foldObj G c)) (cutTwo M a b c))) (by matchEnds)))
      (by boundary)))
    (by boundary))
  refine lhs.eq rhs (by boundary) (by boundary) ?_
  simp only [Slide.braid, reI, m1, m2i, L_I, R_I]
  exact M.yang_baxter (foldObj G a) (foldObj G b) (foldObj G c)
end

#print axioms lift_hex₁_nat₁
#print axioms lift_hex₁_nat₂
#print axioms lift_hex₁_nat₃
#print axioms lift_hex₂_nat₁
#print axioms lift_hex₂_nat₂
#print axioms lift_hex₂_nat₃
#print axioms lift_hex₁_assoc
#print axioms lift_hex₂_assoc
#print axioms lift_hex_mixed
#print axioms lift_yang_baxter
end Diagram

open Diagram

/-- Sharpen a full input, retaining its higher coherence through evaluation charts. -/
def fullSharp (A : FullBraidedGrayMonoid) : FullCrans4Tas where
  toBraidedGrayMonoid := braided A.toBraidedGrayMonoid
  hex₁_unitL _ _ := ⟨first _ _ _ _, rfl⟩
  hex₁_unitM _ _ := ⟨first _ _ _ _, rfl⟩
  hex₁_unitR _ _ := ⟨first _ _ _ _, rfl⟩
  hex₂_unitL _ _ := ⟨second _ _ _ _, rfl⟩
  hex₂_unitM _ _ := ⟨second _ _ _ _, rfl⟩
  hex₂_unitR _ _ := ⟨second _ _ _ _, rfl⟩
  hex₁_nat₁ := lift_hex₁_nat₁ A
  hex₁_nat₂ := lift_hex₁_nat₂ A
  hex₁_nat₃ := lift_hex₁_nat₃ A
  hex₂_nat₁ := lift_hex₂_nat₁ A
  hex₂_nat₂ := lift_hex₂_nat₂ A
  hex₂_nat₃ := lift_hex₂_nat₃ A
  hex₁_assoc := lift_hex₁_assoc A
  hex₂_assoc := lift_hex₂_assoc A
  hex_mixed := lift_hex_mixed A
  yang_baxter := lift_yang_baxter A
  first_strict := first A.toBraidedGrayMonoid
  second_strict := second A.toBraidedGrayMonoid
  hex₁_strict _ _ _ := rfl
  hex₂_strict _ _ _ := rfl
  mixed_sharp := Sharp.mixed_sharp A.toBraidedGrayMonoid

def fullEvaluation (A : FullBraidedGrayMonoid) :
    FullBraidedMonoidalBiequiv (fullSharp A).toFullBraidedGrayMonoid A where
  toStandardBraidedMonoidalBiequiv := evaluation A.toBraidedGrayMonoid
  pentagon := eval_pentagon A.toBraidedGrayMonoid
  tri_mid := eval_tri_mid A.toBraidedGrayMonoid
  tri_left := eval_tri_left A.toBraidedGrayMonoid
  tri_right := eval_tri_right A.toBraidedGrayMonoid
  b_hex₁ := eval_b_hex₁ A
  b_hex₂ := eval_b_hex₂ A

#print axioms fullSharp
#print axioms fullEvaluation

def fullInclusion (A : FullBraidedGrayMonoid) :
    FullBraidedMonoidalBiequiv A (fullSharp A).toFullBraidedGrayMonoid where
  toStandardBraidedMonoidalBiequiv := Include.inclusion A.toBraidedGrayMonoid
  pentagon := incl_pentagon
  tri_mid := incl_tri_mid
  tri_left := incl_tri_left
  tri_right := incl_tri_right
  b_hex₁ := incl_b_hex₁ A
  b_hex₂ := incl_b_hex₂ A

def fullBothWays (A : FullBraidedGrayMonoid) : FullTwoSided A (fullSharp A) where
  out := fullEvaluation A
  into := fullInclusion A
  out_eq := rfl
  into_eq := rfl

/-- Constructive two-sided sharp resolution for the full interface. -/
def full_sharp_resolution (A : FullBraidedGrayMonoid) :
    Σ C : FullCrans4Tas, FullTwoSided A C :=
  ⟨fullSharp A, fullBothWays A⟩

#print axioms fullInclusion
#print axioms fullBothWays
#print axioms full_sharp_resolution

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full

namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full
open Bridge FreeBraid Wire.Packed Cubical Slide
set_option autoImplicit false

/-! ## The four-colour instance

`form a i s` retains colour, arrow bit, and cell sign. The composition rules
match the entire middle boundary before reducing the sign equation.
-/
namespace Scalar
open Four
local notation "W" => fourBraidedGrayMonoid
variable {x y z w : (W).Obj}

def hue (x : (W).Obj) : Z := x.1
def bit (u : (W).Hom x y) : Bool := u.2
def signCell (a : Z) (p s : Bool) : (W).Hom2 (line a p) (line a p) := ⟨(),⟨s,rfl⟩⟩
def form (a : Z) (p s : Bool) := pack (A := W) (signCell a p s)

theorem classify {f g : (W).Hom x y} (u : (W).Hom2 f g) :
    pack (A := W) u = form (hue x) (bit f) u.2.1 := by
  rcases x with ⟨a,⟨⟩⟩; rcases y with ⟨b,⟨⟩⟩
  rcases f with ⟨⟨e⟩,i⟩; rcases g with ⟨⟨_⟩,j⟩
  rcases u with ⟨⟨⟩,s,h⟩
  cases e; change i = j at h; cases h; rfl

theorem formV (a : Z) (i s t : Bool) : V (form a i s) (form a i t) = form a i (xor s t) :=
  (pv (A := W) (signCell a i s) (signCell a i t)).symm
theorem formH (a : Z) (i j s t : Bool) :
    Wire.Packed.H (form a i s) (form a j t) = form a (xor i j) (xor s t) := by
  unfold form; erw [← ph]; rfl
theorem formL (x : (W).Obj) (a : Z) (i s : Bool) :
    L (A := W) x (form a i s) = form (add (hue x) a) i s := by
  unfold form; erw [← pl]; rfl
theorem formR (x : (W).Obj) (a : Z) (i s : Bool) :
    Rop (A := W) x (form a i s) = form (add a (hue x)) i s := by
  unfold form; erw [← pr]; rfl

theorem color (x y : (W).Obj) : hue ((W).tensor x y) = add (hue x) (hue y) := rfl
theorem bL (x : (W).Obj) (u : (W).Hom y z) : bit ((W).whiskerL x u) = bit u := rfl
theorem bR (u : (W).Hom x y) (z : (W).Obj) : bit ((W).whiskerR u z) = bit u := rfl
theorem bB (x y : (W).Obj) : bit ((W).R x y) = r (hue x) (hue y) := rfl
theorem id (f : (W).Hom x y) : I (A := W) f = form (hue x) (bit f) false :=
  classify ((W).id₂ f)
theorem hex1 (x y z : (W).Obj) :
    pack (A := W) ((W).hex₁ x y z).hom =
    form (add (add (hue x) (hue y)) (hue z)) (r (add (hue x) (hue y)) (hue z))
      (Four.H (hue x) (hue y) (hue z)) := classify _
theorem hex2 (x y z : (W).Obj) :
    pack (A := W) ((W).hex₂ x y z).hom =
    form (add (hue x) (add (hue y) (hue z))) (r (hue x) (add (hue y) (hue z)))
      (Four.J (hue x) (hue y) (hue z)) := classify _
theorem sameInv {f g : (W).Hom x y} (e : (W).homBicat.Iso2 f g)
    (s : e.inv.2.1 = e.hom.2.1) : pack (A := W) e.inv = pack (A := W) e.hom := by
  rw [classify,classify,s,show bit g = bit f from e.hom.2.2.symm]
theorem hex1i (x y z : (W).Obj) :
    pack (A := W) ((W).hex₁ x y z).inv = pack (A := W) ((W).hex₁ x y z).hom := sameInv _ rfl
theorem hex2i (x y z : (W).Obj) :
    pack (A := W) ((W).hex₂ x y z).inv = pack (A := W) ((W).hex₂ x y z).hom := sameInv _ rfl
theorem move1 (u : (W).Hom x y) (z : (W).Obj) :
    pack (A := W) ((W).move₁ u z).hom =
    form (add (hue x) (hue z)) (xor (r (hue x) (hue z)) (bit u)) (Four.p (hue x) (hue z) (bit u)) := by
  refine (classify _).trans ?_
  change form _ (xor (r (hue y) (hue z)) (bit u)) (Four.p (hue x) (hue z) (bit u)) = _
  rw [← show hue x = hue y from u.1.down]; rfl
theorem move2 (x : (W).Obj) (u : (W).Hom y z) :
    pack (A := W) ((W).move₂ x u).hom =
    form (add (hue x) (hue y)) (xor (r (hue x) (hue y)) (bit u)) (Four.q (hue x) (hue y) (bit u)) := by
  refine (classify _).trans ?_
  change form _ (xor (r (hue x) (hue z)) (bit u)) (Four.q (hue x) (hue y) (bit u)) = _
  rw [← show hue y = hue z from u.1.down]; rfl
theorem move2i (x : (W).Obj) (u : (W).Hom y z) :
    pack (A := W) ((W).move₂ x u).inv = pack (A := W) ((W).move₂ x u).hom := sameInv _ rfl
theorem inter (u : (W).Hom x y) (v : (W).Hom z w) :
    pack (A := W) ((W).inter u v) =
    form (add (hue x) (hue z)) (xor (bit u) (bit v)) (bit u && bit v) := classify _
theorem back (u : (W).Hom x y) (v : (W).Hom z w) :
    pack (A := W) ((W).G.interInv u v) =
    form (add (hue x) (hue z)) (xor (bit v) (bit u)) (bit u && bit v) := classify _

theorem ac (a b c : Z) : add a (add b c) = add b (add a c) := by
  rw [← add_assoc,add_comm a b,add_assoc]
theorem rL (a b c : Z) : r (add a b) c = xor (r a c) (r b c) :=
  (finite_diagrams.boundaries a b c).1
theorem rR (a b c : Z) : r a (add b c) = xor (r a b) (r a c) :=
  (finite_diagrams.boundaries a b c).2

theorem unitCell {f g : (W).Hom x y} (t : (W).Hom2 f g) (s : t.2.1 = false) :
    (W).hom2Cat.IsEqToHom₂ t := by
  apply plainAny (A := W) (d := f)
  rw [classify,id,s]


/-- Evaluate the boundaries and signs of packed composites. -/
local macro "scalar" : tactic =>
  `(tactic| simp only [hex1i, hex2i, move2i, hex1, hex2, move1, move2, inter, back, Scalar.id,
      formV, formH, formL, formR, bL, bR, bB, color, rL, rR,
      add_assoc, add_comm, ac, Bool.xor_false, Bool.false_xor, Bool.xor_assoc,
      Bool.xor_comm, Bool.xor_left_comm])



theorem four_hex₁_nat₁ {x x' : (W).Obj} (u : (W).Hom x x')
    (y z : (W).Obj) :
    V (Wire.Packed.H (I (A := W) ((W).whiskerL z ((W).whiskerR u y))) (pack (A := W) ((W).hex₁ x y z).hom))
      (pack (A := W) ((W).move₁ ((W).whiskerR u y) z).hom) =
    V (Wire.Packed.H (Rop y (pack (A := W) ((W).move₁ u z).hom)) (I (A := W) ((W).whiskerL x ((W).R y z))))
      (V (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).R x' z) y))
          (pack (A := W) ((W).G.interInv u ((W).R y z))))
        (Wire.Packed.H (pack (A := W) ((W).hex₁ x' y z).hom) (I (A := W) ((W).whiskerR ((W).whiskerR u y) z)))) := by
  scalar
  rw [← show hue x = hue x' from u.1.down]
  have h := (Four.finite_diagrams.splitNat (hue x) (hue y) (hue z) (bit u)).1
  rw [h]; scalar

theorem four_hex₁_nat₂ (x : (W).Obj) {y y' : (W).Obj}
    (v : (W).Hom y y') (z : (W).Obj) :
    V (Wire.Packed.H (I (A := W) ((W).whiskerL z ((W).whiskerL x v))) (pack (A := W) ((W).hex₁ x y z).hom))
      (pack (A := W) ((W).move₁ ((W).whiskerL x v) z).hom) =
    V (Wire.Packed.H (pack (A := W) ((W).inter ((W).R x z) v)) (I (A := W) ((W).whiskerL x ((W).R y z))))
      (V (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).R x z) y')) (L x (pack (A := W) ((W).move₁ v z).hom)))
        (Wire.Packed.H (pack (A := W) ((W).hex₁ x y' z).hom) (I (A := W) ((W).whiskerR ((W).whiskerL x v) z)))) := by
  scalar
  rw [← show hue y = hue y' from v.1.down]
  have h := (Four.finite_diagrams.splitNat (hue x) (hue y) (hue z) (bit v)).2.1
  rw [h]; scalar

theorem four_hex₁_nat₃ (x y : (W).Obj) {z z' : (W).Obj}
    (w : (W).Hom z z') :
    V (Wire.Packed.H (I (A := W) ((W).whiskerR w ((W).tensor x y))) (pack (A := W) ((W).hex₁ x y z).hom))
      (pack (A := W) ((W).move₂ ((W).tensor x y) w).hom) =
    V (Wire.Packed.H (Rop y (pack (A := W) ((W).move₂ x w).hom)) (I (A := W) ((W).whiskerL x ((W).R y z))))
      (V (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).R x z') y)) (L x (pack (A := W) ((W).move₂ y w).hom)))
        (Wire.Packed.H (pack (A := W) ((W).hex₁ x y z').hom) (I (A := W) ((W).whiskerL ((W).tensor x y) w)))) := by
  scalar
  rw [← show hue z = hue z' from w.1.down]
  have h := (Four.finite_diagrams.splitNat (hue x) (hue y) (hue z) (bit w)).2.2.1
  rw [h]; scalar

theorem four_hex₂_nat₁ {x x' : (W).Obj} (u : (W).Hom x x')
    (y z : (W).Obj) :
    V (Wire.Packed.H (I (A := W) ((W).whiskerL ((W).tensor y z) u)) (pack (A := W) ((W).hex₂ x y z).hom))
      (pack (A := W) ((W).move₁ u ((W).tensor y z)).hom) =
    V (Wire.Packed.H (L y (pack (A := W) ((W).move₁ u z).hom)) (I (A := W) ((W).whiskerR ((W).R x y) z)))
      (V (Wire.Packed.H (I (A := W) ((W).whiskerL y ((W).R x' z))) (Rop z (pack (A := W) ((W).move₁ u y).hom)))
        (Wire.Packed.H (pack (A := W) ((W).hex₂ x' y z).hom) (I (A := W) ((W).whiskerR u ((W).tensor y z))))) := by
  scalar
  rw [← show hue x = hue x' from u.1.down]
  have h := (Four.finite_diagrams.splitNat (hue x) (hue y) (hue z) (bit u)).2.2.2.2.2
  rw [h]; scalar

theorem four_hex₂_nat₂ (x : (W).Obj) {y y' : (W).Obj}
    (v : (W).Hom y y') (z : (W).Obj) :
    V (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).whiskerR v z) x)) (pack (A := W) ((W).hex₂ x y z).hom))
      (pack (A := W) ((W).move₂ x ((W).whiskerR v z)).hom) =
    V (Wire.Packed.H (pack (A := W) ((W).G.interInv v ((W).R x z))) (I (A := W) ((W).whiskerR ((W).R x y) z)))
      (V (Wire.Packed.H (I (A := W) ((W).whiskerL y' ((W).R x z))) (Rop z (pack (A := W) ((W).move₂ x v).hom)))
        (Wire.Packed.H (pack (A := W) ((W).hex₂ x y' z).hom) (I (A := W) ((W).whiskerL x ((W).whiskerR v z))))) := by
  scalar
  rw [← show hue y = hue y' from v.1.down]
  have h := (Four.finite_diagrams.splitNat (hue x) (hue y) (hue z) (bit v)).2.2.2.1
  rw [h]; scalar

theorem four_hex₂_nat₃ (x y : (W).Obj) {z z' : (W).Obj}
    (w : (W).Hom z z') :
    V (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).whiskerL y w) x)) (pack (A := W) ((W).hex₂ x y z).hom))
      (pack (A := W) ((W).move₂ x ((W).whiskerL y w)).hom) =
    V (Wire.Packed.H (L y (pack (A := W) ((W).move₂ x w).hom)) (I (A := W) ((W).whiskerR ((W).R x y) z)))
      (V (Wire.Packed.H (I (A := W) ((W).whiskerL y ((W).R x z'))) (pack (A := W) ((W).inter ((W).R x y) w)))
        (Wire.Packed.H (pack (A := W) ((W).hex₂ x y z').hom) (I (A := W) ((W).whiskerL x ((W).whiskerL y w))))) := by
  scalar
  rw [← show hue z = hue z' from w.1.down]
  have h := (Four.finite_diagrams.splitNat (hue x) (hue y) (hue z) (bit w)).2.2.2.2.1
  rw [h]; scalar

theorem four_hex₁_assoc (a b c d : (W).Obj) :
    V (Wire.Packed.H (Rop c (pack (A := W) ((W).hex₁ a b d).hom))
        (I (A := W) ((W).whiskerL ((W).tensor a b) ((W).R c d))))
      (pack (A := W) ((W).hex₁ ((W).tensor a b) c d).hom) =
    V (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).R a d) ((W).tensor b c)))
        (L a (pack (A := W) ((W).hex₁ b c d).hom)))
      (pack (A := W) ((W).hex₁ a ((W).tensor b c) d).hom) := by
  scalar
  exact congrArg (form _ _) ((Four.finite_diagrams.first (hue a) (hue b) (hue c) (hue d)).trans (Bool.xor_comm _ _))

theorem four_hex₂_assoc (a b c d : (W).Obj) :
    V (Wire.Packed.H (I (A := W) ((W).whiskerL ((W).tensor b c) ((W).R a d)))
        (Rop d (pack (A := W) ((W).hex₂ a b c).hom)))
      (pack (A := W) ((W).hex₂ a ((W).tensor b c) d).hom) =
    V (Wire.Packed.H (L b (pack (A := W) ((W).hex₂ a c d).hom))
        (I (A := W) ((W).whiskerR ((W).R a b) ((W).tensor c d))))
      (pack (A := W) ((W).hex₂ a b ((W).tensor c d)).hom) := by
  scalar
  exact congrArg (form _ _) (Four.finite_diagrams.second (hue a) (hue b) (hue c) (hue d))

theorem four_hex_mixed (a b c d : (W).Obj) :
    V (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).whiskerL c ((W).R a d)) b))
        (Wire.Packed.H (pack (A := W) ((W).inter ((W).R a c) ((W).R b d)))
          (I (A := W) ((W).whiskerL a ((W).whiskerR ((W).R b c) d)))))
      (V (Wire.Packed.H (Rop b (pack (A := W) ((W).hex₂ a c d).hom)) (L a (pack (A := W) ((W).hex₂ b c d).hom)))
        (pack (A := W) ((W).hex₁ a b ((W).tensor c d)).hom)) =
    V (Wire.Packed.H (L c (pack (A := W) ((W).hex₁ a b d).hom)) (Rop d (pack (A := W) ((W).hex₁ a b c).hom)))
      (pack (A := W) ((W).hex₂ ((W).tensor a b) c d).hom) := by
  scalar
  have h := Four.finite_diagrams.mixed (hue a) (hue b) (hue c) (hue d)
  have e := congrArg (fun s => xor s (Four.r (hue a) (hue c) && Four.r (hue b) (hue d))) h
  simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at e
  apply congrArg (form _ _)
  simp only [Bool.xor_comm, Bool.xor_left_comm, Bool.xor_assoc] at e ⊢
  exact e

theorem four_yang_baxter (a b c : (W).Obj) :
    V (Wire.Packed.H (I (A := W) ((W).whiskerL c ((W).R a b))) (pack (A := W) ((W).hex₁ a b c).hom))
      (V (pack (A := W) ((W).move₁ ((W).R a b) c).hom)
        (Wire.Packed.H (pack (A := W) ((W).hex₁ b a c).inv) (I (A := W) ((W).whiskerR ((W).R a b) c)))) =
    V (Wire.Packed.H (pack (A := W) ((W).hex₂ a c b).hom) (I (A := W) ((W).whiskerL a ((W).R b c))))
      (V (pack (A := W) ((W).move₂ a ((W).R b c)).inv)
        (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).R b c) a)) (pack (A := W) ((W).hex₂ a b c).inv))) := by
  scalar
  have h := Four.finite_diagrams.incubator (hue a) (hue b) (hue c)
  apply congrArg (form _ _)
  simp only [Bool.xor_comm] at h ⊢
  exact h

end Scalar

/-- The original four-colour model, equipped with proofs of all sixteen extra laws. -/
def fourFullBraidedGrayMonoid : FullBraidedGrayMonoid where
  toBraidedGrayMonoid := fourBraidedGrayMonoid
  hex₁_unitL x y := Scalar.unitCell _
    (Four.finite_diagrams.unit x.1 y.1 false).2.2.2.2.1
  hex₁_unitM x y := Scalar.unitCell _
    (Four.finite_diagrams.unit x.1 y.1 false).2.2.2.2.2.1
  hex₁_unitR x y := Scalar.unitCell _
    (Four.finite_diagrams.unit x.1 y.1 false).2.2.2.2.2.2.1
  hex₂_unitL _ _ := Scalar.unitCell _ rfl
  hex₂_unitM _ _ := Scalar.unitCell _ rfl
  hex₂_unitR _ _ := Scalar.unitCell _ rfl
  hex₁_nat₁ := Scalar.four_hex₁_nat₁
  hex₁_nat₂ := Scalar.four_hex₁_nat₂
  hex₁_nat₃ := Scalar.four_hex₁_nat₃
  hex₂_nat₁ := Scalar.four_hex₂_nat₁
  hex₂_nat₂ := Scalar.four_hex₂_nat₂
  hex₂_nat₃ := Scalar.four_hex₂_nat₃
  hex₁_assoc := Scalar.four_hex₁_assoc
  hex₂_assoc := Scalar.four_hex₂_assoc
  hex_mixed := Scalar.four_hex_mixed
  yang_baxter := Scalar.four_yang_baxter

#print axioms fourFullBraidedGrayMonoid

def fourFullResolution : Σ C : FullCrans4Tas, FullTwoSided fourFullBraidedGrayMonoid C :=
  full_sharp_resolution fourFullBraidedGrayMonoid

/-- The odd crossing detected by the actual evaluation in the full resolution
forces all powers of its lifted object to be distinct. -/
theorem four_full_detection :
    let C := fourFullResolution.1.toStandard
    let F : StandardBraidedMonoidalBiequiv C.toBraidedGrayMonoid fourBraidedGrayMonoid :=
      fourFullResolution.2.out.toStandardBraidedMonoidalBiequiv
    F.pullback.parity (C.towerAt F.oddObject).cross = true ∧
      ∀ m n : Nat, C.power F.oddObject m = C.power F.oddObject n → m = n :=
  Slide.four_detection

/-- A nonidentity hexagon survives a round trip through the sharp presentation. -/
theorem four_full_hexagon_sign :
    let a := Four.obj (true,false)
    let c := Four.obj (false,true)
    let u := (fourFullBraidedGrayMonoid.hex₁ a a c).hom
    let out := fourFullResolution.2.out.F
    let into := fourFullResolution.2.into.F
    u.2.1 = true ∧ (out.mapHom2 (into.mapHom2 u)).2.1 = true ∧
      ¬ fourBraidedGrayMonoid.hom2Cat.IsEqToHom₂ u := by
  refine ⟨rfl, ?_, ?_⟩
  · have h := image_j (A := fourBraidedGrayMonoid)
      (fourBraidedGrayMonoid.hex₁ (Four.obj (true,false)) (Four.obj (true,false)) (Four.obj (false,true))).hom
    let sign : Box fourBraidedGrayMonoid → Bool := fun b => match b with
      | .of t => t.2.1
    have bitEq : ∀ {x y z w : fourBraidedGrayMonoid.Obj}
        {f g : fourBraidedGrayMonoid.Hom x y} {p q : fourBraidedGrayMonoid.Hom z w}
        {s : fourBraidedGrayMonoid.Hom2 f g} {t : fourBraidedGrayMonoid.Hom2 p q},
        pack (A := fourBraidedGrayMonoid) s = pack (A := fourBraidedGrayMonoid) t → s.2.1 = t.2.1 := by
      intro _ _ _ _ _ _ _ _ s t e
      exact congrArg sign (show pack (A := fourBraidedGrayMonoid) t (.of s) from
        e ▸ (show pack (A := fourBraidedGrayMonoid) s (.of s) from rfl))
    exact bitEq h
  · rintro ⟨e,h⟩
    have z : ∀ {x y : fourBraidedGrayMonoid.Obj} {f g : fourBraidedGrayMonoid.Hom x y}
        (p : f = g), (fourBraidedGrayMonoid.eqToHom₂ p).2.1 = false := by
      intro _ _ _ _ p; cases p; rfl
    have t : true = false := (congrArg (fun a => a.2.1) h).trans (z e)
    exact Bool.noConfusion t

#print axioms fourFullResolution
#print axioms four_full_detection
#print axioms four_full_hexagon_sign

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full
