import WeakRawMates

/-!
# Braiding and hexagon cells of the raw laws are represented

The hexagon cells are compared for arbitrary frames of the three objects. The cells of
`transportSplits` are the ones for the base frames.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Weak
open Bridge Pasting Frames Replace Tracked
open Raw (SetC Box V H L pack I inj pv ph pl)
open Route (one cons append)
set_option autoImplicit false

variable {B : Bicategory} {T : Bin B} {M : GrayMonoid} (E : Biequivalence B M.homBicat)
  (χ : Compare T (tensor M) E.toFun) (r : Crossing T)
  {x y z w x' y' z' : M.Obj} {a : Frame E.toFun x} {b : Frame E.toFun y} {c : Frame E.toFun z}
  {a' : Frame E.toFun x'} {b' : Frame E.toFun y'} {c' : Frame E.toFun z'}

/-- The transferred braiding. -/
abbrev rc : Crossing (tensor M) := transfer (S := M.hom2Cat) E χ r
/-- The square of the braiding. -/
abbrev brS (a : Frame E.toFun x) (b : Frame E.toFun y) :
    Shows (fz χ a b) (fz χ b a) (br r a.obj b.obj) (Raw.R (rc E χ r) x y) :=
  onFrames (S := M.hom2Cat) E χ r a b

section Braid
variable {u : B.Hom a.obj a'.obj} {t : B.Hom c.obj c'.obj} {f : M.Hom x x'} {k : M.Hom z z'}

theorem br₁_rep (φ : Shows a a' u f) (c : Frame E.toFun z) :
    Rep (.cons (brS E χ r a' c) (.one (underR χ φ c)))
      (.cons (underL χ c φ) (.one (brS E χ r a c))) (br₁ r u c.obj)
      (pack ((Raw.m₁ (rc E χ r) f z).hom : M.Hom2 _ _)) :=
  (Flat.change (Flat.change' (TrS.braid E χ r φ (idle c))
    (seq_change (toL χ c φ) (Flat.id (brS E χ r a c))))
      (seq_change (Flat.id (brS E χ r a' c)) (fromR χ φ c))).congr
        (Raw.see₁ (r := rc E χ r) f z).symm
theorem br₂_rep (a : Frame E.toFun x) (ξ : Shows c c' t k) :
    Rep (.cons (brS E χ r a c') (.one (underL χ a ξ)))
      (.cons (underR χ ξ a) (.one (brS E χ r a c))) (br₂ r a.obj t)
      (pack ((Raw.m₂ (rc E χ r) x k).hom : M.Hom2 _ _)) :=
  (Flat.change (Flat.change' (TrS.braid E χ r (idle a) ξ)
    (seq_change (toR χ ξ a) (Flat.id (brS E χ r a c))))
      (seq_change (Flat.id (brS E χ r a c')) (fromL χ a ξ))).congr
        (Raw.see₂ (r := rc E χ r) x k).symm
theorem br₂'_rep (a : Frame E.toFun x) (ξ : Shows c c' t k) :
    Rep (.cons (underR χ ξ a) (.one (brS E χ r a c)))
      (.cons (brS E χ r a c') (.one (underL χ a ξ))) (br₂' r a.obj t)
      (pack ((Raw.m₂ (rc E χ r) x k).inv : M.Hom2 _ _)) :=
  TrS.inv' (i := seq (brS E χ r a c') (underL χ a ξ)) (j := seq (underR χ ξ a) (brS E χ r a c))
    (naturalIso r.toFun (a := (a.obj, c.obj)) (b := (a.obj, c'.obj)) (B.id₁ a.obj, t))
    (Raw.m₂ (rc E χ r) x k) (br₂_rep E χ r a ξ)
end Braid

section Hexagon
variable {A : Assoc3 T} (o : Omega χ A.fam) (h : Hexagons A.fam r)

/-- The long sides of the hexagons, shown. -/
abbrev path₁S (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    Over (fz χ (fz χ a b) c) (fz χ c (fz χ a b)) (path₁ A r a.obj b.obj c.obj) :=
  .cons (alS χ o c a b) (.cons (underR χ (brS E χ r a c) b) (.cons (aiS χ o a c b)
    (.cons (underL χ a (brS E χ r b c)) (.one (alS χ o a b c)))))
abbrev path₂S (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    Over (fz χ a (fz χ b c)) (fz χ (fz χ b c) a) (path₂ A r a.obj b.obj c.obj) :=
  .cons (aiS χ o b c a) (.cons (underL χ b (brS E χ r a c)) (.cons (alS χ o b a c)
    (.cons (underR χ (brS E χ r a b) c) (.one (aiS χ o a b c)))))

/-- The cells of `M` that the hexagon cells represent, for given frames. -/
def fst (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    M.homBicat.Iso2 (Raw.R (rc E χ r) (M.tensor x y) z) (M.splitFirst (Raw.R (rc E χ r)) x y z) :=
  Frames.reflect (brS E χ r (fz χ a b) c) (path₁S E χ r o a b c).sh (h.first a.obj b.obj c.obj)
def snd (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    M.homBicat.Iso2 (Raw.R (rc E χ r) x (M.tensor y z)) (M.splitSecond (Raw.R (rc E χ r)) x y z) :=
  Frames.reflect (brS E χ r a (fz χ b c)) (path₂S E χ r o a b c).sh (h.second a.obj b.obj c.obj)

theorem fst_base (x y z : M.Obj) : (transportSplits A.fam r E χ o h).first x y z =
    fst E χ r o h (base E x) (base E y) (base E z) := rfl
theorem snd_base (x y z : M.Obj) : (transportSplits A.fam r E χ o h).second x y z =
    snd E χ r o h (base E x) (base E y) (base E z) := rfl

theorem he₁_rep (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    Rep (.one (brS E χ r (fz χ a b) c)) (path₁S E χ r o a b c) (he₁ h a.obj b.obj c.obj)
      (pack ((fst E χ r o h a b c).hom : M.Hom2 _ _)) :=
  TrS.reflect (brS E χ r (fz χ a b) c) (path₁S E χ r o a b c).sh (h.first a.obj b.obj c.obj)
theorem he₂_rep (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    Rep (.one (brS E χ r a (fz χ b c))) (path₂S E χ r o a b c) (he₂ h a.obj b.obj c.obj)
      (pack ((snd E χ r o h a b c).hom : M.Hom2 _ _)) :=
  TrS.reflect (brS E χ r a (fz χ b c)) (path₂S E χ r o a b c).sh (h.second a.obj b.obj c.obj)
theorem he₁'_rep (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    Rep (path₁S E χ r o a b c) (.one (brS E χ r (fz χ a b) c)) (he₁' h a.obj b.obj c.obj)
      (pack ((fst E χ r o h a b c).inv : M.Hom2 _ _)) :=
  TrS.inv' (i := brS E χ r (fz χ a b) c) (j := (path₁S E χ r o a b c).sh)
    (h.first a.obj b.obj c.obj) (fst E χ r o h a b c) (he₁_rep E χ r o h a b c)
theorem he₂'_rep (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    Rep (path₂S E χ r o a b c) (.one (brS E χ r a (fz χ b c))) (he₂' h a.obj b.obj c.obj)
      (pack ((snd E χ r o h a b c).inv : M.Hom2 _ _)) :=
  TrS.inv' (i := brS E χ r a (fz χ b c)) (j := (path₂S E χ r o a b c).sh)
    (h.second a.obj b.obj c.obj) (snd E χ r o h a b c) (he₂_rep E χ r o h a b c)
end Hexagon
end TriDHTT.CransPowers.Adjoint.Transport.Weak
