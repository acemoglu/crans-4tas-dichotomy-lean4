import WeakRawShift

/-!
# The raw laws give the coherence of the transported hexagon cells

`coherentOfRaw` turns the ten raw laws of a weak braided tensor into the ten equations of
`NormCoh.CoherentSplits` for the transported braiding and hexagon cells. The transport runs
along any biequivalence into a Gray monoid with a lawful tensor comparison.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Weak
open Bridge Pasting Frames Replace Tracked NormCoh
open Raw (SetC Box V H L pack I inj pv ph pl)
open Route (one cons append)
set_option autoImplicit false

variable {B : Bicategory} {T : Bin B} {M : GrayMonoid} (E : Biequivalence B M.homBicat)
  (χ : Compare T (tensor M) E.toFun) (r : Crossing T)
  {A : Assoc3 T} {π : Pentagon A} (o : Omega χ A.fam) (h : Hexagons A.fam r)
  (L : Lawful χ A π o) (N : RawLaws A π r h)
  {x y z w : M.Obj}

theorem m₁_cast {x y : M.Obj} (e : x = y) (z : M.Obj) :
    pack ((Raw.m₁ (rc E χ r) (M.eqToHom₁ e) z).hom : M.Hom2 _ _) =
      Id₂ (Raw.R (rc E χ r) x z) := by
  cases e; exact m₁_id E χ r x z
theorem m₂_cast (x : M.Obj) {y z : M.Obj} (e : y = z) :
    pack ((Raw.m₂ (rc E χ r) x (M.eqToHom₁ e)).hom : M.Hom2 _ _) =
      Id₂ (Raw.R (rc E χ r) x y) := by
  cases e; exact m₂_id E χ r x y
include L N
theorem fst_assoc (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z)
    (d : Frame E.toFun w) :
    V (H (Rop z (pack ((fst E χ r o h a b d).hom : M.Hom2 _ _)))
        (I (M.whiskerL (M.tensor x y) (Raw.R (rc E χ r) z w))))
      (pack ((fst E χ r o h (fz χ a b) c d).hom : M.Hom2 _ _)) =
    V (H (I (M.whiskerR (Raw.R (rc E χ r) x w) (M.tensor y z)))
        (Raw.L x (pack ((fst E χ r o h b c d).hom : M.Hom2 _ _))))
      (pack ((fst E χ r o h a (fz χ b c) d).hom : M.Hom2 _ _)) := by
  have p := ((br₁_rep E χ r (alS χ o a b c) d).then (Rep.after₂ (underL χ d (alS χ o a b c))
    (he₁_rep E χ r o h (fz χ a b) c d)
    (((Rep.tenR χ (he₁_rep E χ r o h a b d) c).before _).after _))).flatL
      (shift₁_flat E χ r o L a b c d)
  have q := Rep.before₂ (he₁_rep E χ r o h a (fz χ b c) d)
    ((((Rep.tenL χ a (he₁_rep E χ r o h b c d)).before _).after _).after _ |>.after _)
      (.one (underR χ (alS χ o a b c) d))
  have e := (p.cell (N.hex₁_assoc a.obj b.obj c.obj d.obj)).unique q
  rw [m₁_cast] at e
  slide [e] using Over.img, Over.app, Over.tenL, Over.tenR
theorem snd_assoc (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z)
    (d : Frame E.toFun w) :
    V (H (I (M.whiskerL (M.tensor y z) (Raw.R (rc E χ r) x w)))
        (Rop w (pack ((snd E χ r o h a b c).hom : M.Hom2 _ _))))
      (pack ((snd E χ r o h a (fz χ b c) d).hom : M.Hom2 _ _)) =
    V (H (Raw.L y (pack ((snd E χ r o h a c d).hom : M.Hom2 _ _)))
        (I (M.whiskerR (Raw.R (rc E χ r) x y) (M.tensor z w))))
      (pack ((snd E χ r o h a b (fz χ c d)).hom : M.Hom2 _ _)) := by
  have p := ((br₂_rep E χ r a (alS χ o b c d)).then (Rep.after₂ (underR χ (alS χ o b c d) a)
    (he₂_rep E χ r o h a (fz χ b c) d)
    ((((Rep.tenR χ (he₂_rep E χ r o h a b c) d).before _).after _).after _ |>.after _))).flatL
      (shift₂_flat E χ r o L a b c d)
  have q := Rep.before₂ (he₂_rep E χ r o h a b (fz χ c d))
    (((Rep.tenL χ b (he₂_rep E χ r o h a c d)).before _).after _)
      (.one (underL χ a (alS χ o b c d)))
  have e := (p.cell (N.hex₂_assoc a.obj b.obj c.obj d.obj)).unique q
  rw [m₂_cast] at e
  slide [e] using Over.img, Over.app, Over.tenL, Over.tenR
theorem fst_snd_mixed (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z)
    (d : Frame E.toFun w) :
    V (H (I (M.whiskerR (M.whiskerL z (Raw.R (rc E χ r) x w)) y))
        (H (pack (M.inter (Raw.R (rc E χ r) x z) (Raw.R (rc E χ r) y w)))
          (I (M.whiskerL x (M.whiskerR (Raw.R (rc E χ r) y z) w)))))
      (V (H (Rop y (pack ((snd E χ r o h a c d).hom : M.Hom2 _ _)))
          (Raw.L x (pack ((snd E χ r o h b c d).hom : M.Hom2 _ _))))
        (pack ((fst E χ r o h a b (fz χ c d)).hom : M.Hom2 _ _))) =
    V (H (Raw.L z (pack ((fst E χ r o h a b d).hom : M.Hom2 _ _)))
        (Rop w (pack ((fst E χ r o h a b c).hom : M.Hom2 _ _))))
      (pack ((snd E χ r o h (fz χ a b) c d).hom : M.Hom2 _ _)) := by
  have p := (((he₁_rep E χ r o h a b (fz χ c d)).then
    (((Rep.tenR χ (he₂_rep E χ r o h a c d) b).before _).after _)).then
    ((((((((Rep.tenL χ a (he₂_rep E χ r o h b c d)).before _).after _).after _).after _).after _).after
      _).after _ |>.after _)).then (shift₃_rep E χ r o L a b c d)
  have q := ((he₂_rep E χ r o h (fz χ a b) c d).then
    (((Rep.tenL χ c (he₁_rep E χ r o h a b d)).before _).after _)).then
    ((((((((Rep.tenR χ (he₁_rep E χ r o h a b c) d).before _).after _).after _).after _).after _).after
      _).after _ |>.after _)
  have e := (p.cell (N.hex_mixed a.obj b.obj c.obj d.obj)).unique q
  slide [e] using Over.img, Over.app, Over.tenL, Over.tenR
omit L in
theorem fst_snd_yang (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    V (H (I (M.whiskerL z (Raw.R (rc E χ r) x y))) (pack ((fst E χ r o h a b c).hom : M.Hom2 _ _)))
      (V (pack ((Raw.m₁ (rc E χ r) (Raw.R (rc E χ r) x y) z).hom : M.Hom2 _ _))
        (H (pack ((fst E χ r o h b a c).inv : M.Hom2 _ _))
          (I (M.whiskerR (Raw.R (rc E χ r) x y) z)))) =
    V (H (pack ((snd E χ r o h a c b).hom : M.Hom2 _ _)) (I (M.whiskerL x (Raw.R (rc E χ r) y z))))
      (V (pack ((Raw.m₂ (rc E χ r) x (Raw.R (rc E χ r) y z)).inv : M.Hom2 _ _))
        (H (I (M.whiskerR (Raw.R (rc E χ r) y z) x))
          (pack ((snd E χ r o h a b c).inv : M.Hom2 _ _)))) := by
  have p := ((((he₁'_rep E χ r o h b a c).before
      (.cons (underR χ (brS E χ r a b) c) (.one (aiS χ o a b c)))).then
    ((br₁_rep E χ r (brS E χ r a b) c).before (.one (aiS χ o a b c)))).then
    (((he₁_rep E χ r o h a b c).before (.one (aiS χ o a b c))).after
      (underL χ c (brS E χ r a b)))).flatL
    ((((delR_flat (underL χ a (brS E χ r b c)) (upS_flat a b c o)).after _).after _).after _ |>.after _)
  have q := ((((he₂'_rep E χ r o h a b c).after (underR χ (brS E χ r b c) a)).after
      (alS χ o c b a)).then
    ((br₂'_rep E χ r a (brS E χ r b c)).after (alS χ o c b a))).then
    (((he₂_rep E χ r o h a c b).before (.one (underL χ a (brS E χ r b c)))).after (alS χ o c b a))
    |>.flatL ((delL_flat (underL χ c (brS E χ r a b)) (upS_flat c b a o)).before _)
  have e := (p.cell (N.yang_baxter a.obj b.obj c.obj)).unique q
  slide [e] using Over.img, Over.app, Over.tenL, Over.tenR

/-- **Coherence transport.** The ten raw laws of a weak braided tensor give the ten equations
of `CoherentSplits` for the transported braiding and the transported hexagon cells. -/
theorem coherentOfRaw : CoherentSplits (rc E χ r) (transportSplits A.fam r E χ o h) where
  hex₁_nat₁ u y z := by
    have e := fst_nat₁ E χ r o h L N.toRawNatural (baseSq E u) (base E y) (base E z)
    exact e
  hex₁_nat₂ x _ _ v z := fst_nat₂ E χ r o h L N.toRawNatural (base E x) (baseSq E v) (base E z)
  hex₁_nat₃ x y _ _ k := fst_nat₃ E χ r o h L N.toRawNatural (base E x) (base E y) (baseSq E k)
  hex₂_nat₁ u y z := snd_nat₁ E χ r o h L N.toRawNatural (baseSq E u) (base E y) (base E z)
  hex₂_nat₂ x _ _ v z := snd_nat₂ E χ r o h L N.toRawNatural (base E x) (baseSq E v) (base E z)
  hex₂_nat₃ x y _ _ k := snd_nat₃ E χ r o h L N.toRawNatural (base E x) (base E y) (baseSq E k)
  hex₁_assoc x y z w := by
    have e := fst_assoc E χ r o h L N (base E x) (base E y) (base E z) (base E w)
    rw [← fst_all E χ r o h L N.toRawNatural, ← fst_all E χ r o h L N.toRawNatural, ← fst_all E χ r o h L N.toRawNatural,
      ← fst_all E χ r o h L N.toRawNatural] at e
    exact e
  hex₂_assoc x y z w := by
    have e := snd_assoc E χ r o h L N (base E x) (base E y) (base E z) (base E w)
    rw [← snd_all E χ r o h L N.toRawNatural, ← snd_all E χ r o h L N.toRawNatural, ← snd_all E χ r o h L N.toRawNatural,
      ← snd_all E χ r o h L N.toRawNatural] at e
    exact e
  hex_mixed x y z w := by
    have e := fst_snd_mixed E χ r o h L N (base E x) (base E y) (base E z) (base E w)
    rw [← fst_all E χ r o h L N.toRawNatural, ← snd_all E χ r o h L N.toRawNatural, ← snd_all E χ r o h L N.toRawNatural,
      ← fst_all E χ r o h L N.toRawNatural, ← fst_all E χ r o h L N.toRawNatural, ← snd_all E χ r o h L N.toRawNatural] at e
    exact e
  yang_baxter x y z := fst_snd_yang E χ r o h N (base E x) (base E y) (base E z)
#print axioms coherentOfRaw
end TriDHTT.CransPowers.Adjoint.Transport.Weak
