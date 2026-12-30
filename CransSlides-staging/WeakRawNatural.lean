import WeakRawBraid

/-!
# The modification equations of the hexagons, transported

The six raw naturality laws give the six naturality equations for the represented hexagon
cells, for arbitrary frames. As a consequence the represented hexagon cells do not depend
on the frames.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Weak
open Bridge Pasting Frames Replace Tracked NormCoh
open Raw (SetC Box V H L pack I inj pv ph pl)
open Route (one cons append)
set_option autoImplicit false

variable {B : Bicategory} {T : Bin B} {M : GrayMonoid} (E : Biequivalence B M.homBicat)
  (χ : Compare T (tensor M) E.toFun) (r : Crossing T)
  {A : Assoc3 T} {π : Pentagon A} (o : Omega χ A.fam) (h : Hexagons A.fam r)
  (L : Lawful χ A π o) (N : RawNatural A r h)
  {x y z x' y' z' : M.Obj}
  {a : Frame E.toFun x} {b : Frame E.toFun y} {c : Frame E.toFun z}
  {a' : Frame E.toFun x'} {b' : Frame E.toFun y'} {c' : Frame E.toFun z'}
  {u : B.Hom a.obj a'.obj} {v : B.Hom b.obj b'.obj} {t : B.Hom c.obj c'.obj}
  {f : M.Hom x x'} {g : M.Hom y y'} {k : M.Hom z z'}

include L N
theorem fst_nat₁ (φ : Shows a a' u f) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    V (H (I (M.whiskerL z (M.whiskerR f y))) (pack ((fst E χ r o h a b c).hom : M.Hom2 _ _)))
      (pack ((Raw.m₁ (rc E χ r) (M.whiskerR f y) z).hom : M.Hom2 _ _)) =
    V (H (Rop y (pack ((Raw.m₁ (rc E χ r) f z).hom : M.Hom2 _ _)))
        (I (M.whiskerL x (Raw.R (rc E χ r) y z))))
      (V (H (I (M.whiskerR (Raw.R (rc E χ r) x' z) y))
          (pack (M.G.interInv f (Raw.R (rc E χ r) y z))))
        (H (pack ((fst E χ r o h a' b c).hom : M.Hom2 _ _)) (I (M.whiskerR (M.whiskerR f y) z)))) := by
  have p := (br₁_rep E χ r (underR χ φ b) c).then
    ((he₁_rep E χ r o h a b c).after (underL χ c (underR χ φ b)))
  have q := (((((((he₁_rep E χ r o h a' b c).before (.one (underR χ (underR χ φ b) c))).flatL
      ((((nat₁_flat L φ b c).after _).after _).after _ |>.after _)).then
    ((((ex'_rep φ (brS E χ r b c)).before (.one (alS χ o a b c))).after _).after _ |>.after _)).flatL
      (((inv₁_flat L φ c b).before _).after _ |>.after _)).then
    (((Rep.tenR χ (br₁_rep E χ r φ c) b).before _).after _)).flatL
      ((nat₂_flat L c φ b).before _))
  have e := (p.cell (N.hex₁_nat₁ u b.obj c.obj)).unique q
  slide [e] using Over.img, Over.app, Over.tenL, Over.tenR
theorem fst_nat₂ (a : Frame E.toFun x) (ψ : Shows b b' v g) (c : Frame E.toFun z) :
    V (H (I (M.whiskerL z (M.whiskerL x g))) (pack ((fst E χ r o h a b c).hom : M.Hom2 _ _)))
      (pack ((Raw.m₁ (rc E χ r) (M.whiskerL x g) z).hom : M.Hom2 _ _)) =
    V (H (pack (M.inter (Raw.R (rc E χ r) x z) g)) (I (M.whiskerL x (Raw.R (rc E χ r) y z))))
      (V (H (I (M.whiskerR (Raw.R (rc E χ r) x z) y'))
          (Raw.L x (pack ((Raw.m₁ (rc E χ r) g z).hom : M.Hom2 _ _))))
        (H (pack ((fst E χ r o h a b' c).hom : M.Hom2 _ _)) (I (M.whiskerR (M.whiskerL x g) z)))) := by
  have p := (br₁_rep E χ r (underL χ a ψ) c).then
    ((he₁_rep E χ r o h a b c).after (underL χ c (underL χ a ψ)))
  have q := (((((((he₁_rep E χ r o h a b' c).before (.one (underR χ (underL χ a ψ) c))).flatL
      ((((nat₂_flat L a ψ c).after _).after _).after _ |>.after _)).then
    ((((Rep.tenL χ a (br₁_rep E χ r ψ c)).before (.one (alS χ o a b c))).after _).after _
      |>.after _)).flatL
      (((inv₃_flat L a c ψ).before _).after _ |>.after _)).then
    (((ex_rep (brS E χ r a c) ψ).before _).after _)).flatL
      ((nat₃_flat L c a ψ).before _))
  have e := (p.cell (N.hex₁_nat₂ a.obj v c.obj)).unique q
  slide [e] using Over.img, Over.app, Over.tenL, Over.tenR
theorem fst_nat₃ (a : Frame E.toFun x) (b : Frame E.toFun y) (ξ : Shows c c' t k) :
    V (H (I (M.whiskerR k (M.tensor x y))) (pack ((fst E χ r o h a b c).hom : M.Hom2 _ _)))
      (pack ((Raw.m₂ (rc E χ r) (M.tensor x y) k).hom : M.Hom2 _ _)) =
    V (H (Rop y (pack ((Raw.m₂ (rc E χ r) x k).hom : M.Hom2 _ _)))
        (I (M.whiskerL x (Raw.R (rc E χ r) y z))))
      (V (H (I (M.whiskerR (Raw.R (rc E χ r) x z') y))
          (Raw.L x (pack ((Raw.m₂ (rc E χ r) y k).hom : M.Hom2 _ _))))
        (H (pack ((fst E χ r o h a b c').hom : M.Hom2 _ _)) (I (M.whiskerL (M.tensor x y) k)))) := by
  have p := (br₂_rep E χ r (fz χ a b) ξ).then
    ((he₁_rep E χ r o h a b c).after (underR χ ξ (fz χ a b)))
  have q := (((((((he₁_rep E χ r o h a b c').before (.one (underL χ (fz χ a b) ξ))).flatL
      ((((nat₃_flat L a b ξ).after _).after _).after _ |>.after _)).then
    ((((Rep.tenL χ a (br₂_rep E χ r b ξ)).before (.one (alS χ o a b c))).after _).after _
      |>.after _)).flatL
      (((inv₂_flat L a ξ b).before _).after _ |>.after _)).then
    (((Rep.tenR χ (br₂_rep E χ r a ξ) b).before _).after _)).flatL
      ((nat₁_flat L ξ a b).before _))
  have e := (p.cell (N.hex₁_nat₃ a.obj b.obj t)).unique q
  slide [e] using Over.img, Over.app, Over.tenL, Over.tenR
theorem snd_nat₁ (φ : Shows a a' u f) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    V (H (I (M.whiskerL (M.tensor y z) f)) (pack ((snd E χ r o h a b c).hom : M.Hom2 _ _)))
      (pack ((Raw.m₁ (rc E χ r) f (M.tensor y z)).hom : M.Hom2 _ _)) =
    V (H (Raw.L y (pack ((Raw.m₁ (rc E χ r) f z).hom : M.Hom2 _ _)))
        (I (M.whiskerR (Raw.R (rc E χ r) x y) z)))
      (V (H (I (M.whiskerL y (Raw.R (rc E χ r) x' z)))
          (Rop z (pack ((Raw.m₁ (rc E χ r) f y).hom : M.Hom2 _ _))))
        (H (pack ((snd E χ r o h a' b c).hom : M.Hom2 _ _)) (I (M.whiskerR f (M.tensor y z))))) := by
  have p := (br₁_rep E χ r φ (fz χ b c)).then
    ((he₂_rep E χ r o h a b c).after (underL χ (fz χ b c) φ))
  have q := (((((((he₂_rep E χ r o h a' b c).before (.one (underR χ φ (fz χ b c)))).flatL
      ((((inv₁_flat L φ b c).after _).after _).after _ |>.after _)).then
    ((((Rep.tenR χ (br₁_rep E χ r φ b) c).before (.one (aiS χ o a b c))).after _).after _
      |>.after _)).flatL
      (((nat₂_flat L b φ c).before _).after _ |>.after _)).then
    (((Rep.tenL χ b (br₁_rep E χ r φ c)).before _).after _)).flatL
      ((inv₃_flat L b c φ).before _))
  have e := (p.cell (N.hex₂_nat₁ u b.obj c.obj)).unique q
  slide [e] using Over.img, Over.app, Over.tenL, Over.tenR
theorem snd_nat₂ (a : Frame E.toFun x) (ψ : Shows b b' v g) (c : Frame E.toFun z) :
    V (H (I (M.whiskerR (M.whiskerR g z) x)) (pack ((snd E χ r o h a b c).hom : M.Hom2 _ _)))
      (pack ((Raw.m₂ (rc E χ r) x (M.whiskerR g z)).hom : M.Hom2 _ _)) =
    V (H (pack (M.G.interInv g (Raw.R (rc E χ r) x z))) (I (M.whiskerR (Raw.R (rc E χ r) x y) z)))
      (V (H (I (M.whiskerL y' (Raw.R (rc E χ r) x z)))
          (Rop z (pack ((Raw.m₂ (rc E χ r) x g).hom : M.Hom2 _ _))))
        (H (pack ((snd E χ r o h a b' c).hom : M.Hom2 _ _)) (I (M.whiskerL x (M.whiskerR g z))))) := by
  have p := (br₂_rep E χ r a (underR χ ψ c)).then
    ((he₂_rep E χ r o h a b c).after (underR χ (underR χ ψ c) a))
  have q := (((((((he₂_rep E χ r o h a b' c).before (.one (underL χ a (underR χ ψ c)))).flatL
      ((((inv₂_flat L a ψ c).after _).after _).after _ |>.after _)).then
    ((((Rep.tenR χ (br₂_rep E χ r a ψ) c).before (.one (aiS χ o a b c))).after _).after _
      |>.after _)).flatL
      (((nat₁_flat L ψ a c).before _).after _ |>.after _)).then
    (((ex'_rep ψ (brS E χ r a c)).before _).after _)).flatL
      ((inv₁_flat L ψ c a).before _))
  have e := (p.cell (N.hex₂_nat₂ a.obj v c.obj)).unique q
  slide [e] using Over.img, Over.app, Over.tenL, Over.tenR
theorem snd_nat₃ (a : Frame E.toFun x) (b : Frame E.toFun y) (ξ : Shows c c' t k) :
    V (H (I (M.whiskerR (M.whiskerL y k) x)) (pack ((snd E χ r o h a b c).hom : M.Hom2 _ _)))
      (pack ((Raw.m₂ (rc E χ r) x (M.whiskerL y k)).hom : M.Hom2 _ _)) =
    V (H (Raw.L y (pack ((Raw.m₂ (rc E χ r) x k).hom : M.Hom2 _ _)))
        (I (M.whiskerR (Raw.R (rc E χ r) x y) z)))
      (V (H (I (M.whiskerL y (Raw.R (rc E χ r) x z'))) (pack (M.inter (Raw.R (rc E χ r) x y) k)))
        (H (pack ((snd E χ r o h a b c').hom : M.Hom2 _ _)) (I (M.whiskerL x (M.whiskerL y k))))) := by
  have p := (br₂_rep E χ r a (underL χ b ξ)).then
    ((he₂_rep E χ r o h a b c).after (underR χ (underL χ b ξ) a))
  have q := (((((((he₂_rep E χ r o h a b c').before (.one (underL χ a (underL χ b ξ)))).flatL
      ((((inv₃_flat L a b ξ).after _).after _).after _ |>.after _)).then
    ((((ex_rep (brS E χ r a b) ξ).before (.one (aiS χ o a b c))).after _).after _
      |>.after _)).flatL
      (((nat₃_flat L b a ξ).before _).after _ |>.after _)).then
    (((Rep.tenL χ b (br₂_rep E χ r a ξ)).before _).after _)).flatL
      ((inv₂_flat L b ξ a).before _))
  have e := (p.cell (N.hex₂_nat₃ a.obj b.obj t)).unique q
  slide [e] using Over.img, Over.app, Over.tenL, Over.tenR

/-! ### The represented hexagon cells do not depend on the frames -/
omit L N in
theorem m₁_id (x z : M.Obj) :
    pack ((Raw.m₁ (rc E χ r) (M.id₁ x) z).hom : M.Hom2 _ _) = Id₂ (Raw.R (rc E χ r) x z) :=
  (Raw.see₁ (rc E χ r) _ _).trans (Raw.idle _ _ _)
omit L N in
theorem m₂_id (x z : M.Obj) :
    pack ((Raw.m₂ (rc E χ r) x (M.id₁ z)).hom : M.Hom2 _ _) = Id₂ (Raw.R (rc E χ r) x z) :=
  (Raw.see₂ (rc E χ r) _ _).trans (Raw.idle _ _ _)
omit L N in
theorem m₁_flat (x z : M.Obj) {p : M.Hom x x} (e : p = M.id₁ x) :
    pack ((Raw.m₁ (rc E χ r) p z).hom : M.Hom2 _ _) = Id₂ (Raw.R (rc E χ r) x z) := by
  subst e; exact m₁_id E χ r x z
omit L N in
theorem m₂_flat (x z : M.Obj) {p : M.Hom z z} (e : p = M.id₁ z) :
    pack ((Raw.m₂ (rc E χ r) x p).hom : M.Hom2 _ _) = Id₂ (Raw.R (rc E χ r) x z) := by
  subst e; exact m₂_id E χ r x z

theorem fst_base₁ (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    ((fst E χ r o h (base E x) b c).hom : M.Hom2 _ _) = (fst E χ r o h a b c).hom := by
  have e := fst_nat₁ E χ r o h L N (cov E a) b c
  rw [m₁_flat E χ r (M.tensor x y) z (homR_id x y), m₁_id] at e
  refine inj (A := M) ?_
  slide [e]
theorem fst_base₂ (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    ((fst E χ r o h a (base E y) c).hom : M.Hom2 _ _) = (fst E χ r o h a b c).hom := by
  have e := fst_nat₂ E χ r o h L N a (cov E b) c
  rw [m₁_flat E χ r (M.tensor x y) z (homL_id x y), m₁_id] at e
  refine inj (A := M) ?_
  slide [e]
theorem fst_base₃ (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    ((fst E χ r o h a b (base E z)).hom : M.Hom2 _ _) = (fst E χ r o h a b c).hom := by
  have e := fst_nat₃ E χ r o h L N a b (cov E c)
  rw [m₂_id, m₂_id, m₂_id] at e
  refine inj (A := M) ?_
  slide [e]
theorem snd_base₁ (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    ((snd E χ r o h (base E x) b c).hom : M.Hom2 _ _) = (snd E χ r o h a b c).hom := by
  have e := snd_nat₁ E χ r o h L N (cov E a) b c
  rw [m₁_id, m₁_id, m₁_id] at e
  refine inj (A := M) ?_
  slide [e]
theorem snd_base₂ (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    ((snd E χ r o h a (base E y) c).hom : M.Hom2 _ _) = (snd E χ r o h a b c).hom := by
  have e := snd_nat₂ E χ r o h L N a (cov E b) c
  rw [m₂_flat E χ r x (M.tensor y z) (homR_id y z), m₂_id] at e
  refine inj (A := M) ?_
  slide [e]
theorem snd_base₃ (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    ((snd E χ r o h a b (base E z)).hom : M.Hom2 _ _) = (snd E χ r o h a b c).hom := by
  have e := snd_nat₃ E χ r o h L N a b (cov E c)
  rw [m₂_flat E χ r x (M.tensor y z) (homL_id y z), m₂_id] at e
  refine inj (A := M) ?_
  slide [e]

/-- The cells of `transportSplits` are represented by the hexagon cells for all frames. -/
theorem fst_all (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    ((transportSplits A.fam r E χ o h).first x y z).hom = (fst E χ r o h a b c).hom :=
  (fst_base₁ E χ r o h L N a (base E y) (base E z)).trans
    ((fst_base₂ E χ r o h L N a b (base E z)).trans (fst_base₃ E χ r o h L N a b c))
theorem snd_all (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    ((transportSplits A.fam r E χ o h).second x y z).hom = (snd E χ r o h a b c).hom :=
  (snd_base₁ E χ r o h L N a (base E y) (base E z)).trans
    ((snd_base₂ E χ r o h L N a b (base E z)).trans (snd_base₃ E χ r o h L N a b c))
end TriDHTT.CransPowers.Adjoint.Transport.Weak
