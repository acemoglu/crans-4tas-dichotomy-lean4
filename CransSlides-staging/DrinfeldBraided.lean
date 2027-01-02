import DrinfeldShadow

/-!
# The braiding of the Drinfeld centre

`centerBraided M` is the centre with the braiding `R X Y = X.half.R Y.obj`, and
`drinfeldCenter M` proves all axioms of `FullBraided` for it. The axioms split as follows.

* `hex₁` is an identity cell, and `hex₂ X Y Z` is the hexagon cell of `X`.
* The laws in the first variable are the laws of 1-cells of the centre (`Mor.nat`, `Mor.tens`).
* The laws in the second and third variable are the laws of a half-braiding.
* B1 is an identity, B2 is `hex_assoc`, B3 is the definition of the tensor product of
  half-braidings, and B4 is the definition of the modification of the braiding.

`drinfeld_sharp_resolution` composes this with `natural_sharp_resolution`.
-/
namespace TriDHTT.CransPowers.Adjoint.Drinfeld
open Bridge Transport Transport.Pasting Transport.NormCoh
open Transport.Raw (SetC Box V H L pack I inj pv ph pl vl)
open Ctx (arr)
open FreeAlt.Mixed.Full (FullBraided FullCrans4Tas NaturalTwoSided natural_sharp_resolution)
set_option autoImplicit false

variable {M : GrayMonoid}

/-! ## Laws of the centre from laws of `M` -/
section Laws
variable {X Y Z : Obj M}

/-- A 2-cell of the centre whose value is an identity is canonical. Its source and target are
then equal as 1-cells of the centre. -/
theorem plain_two {f g : Mor X Y} (α : Two f g) {p : M.Hom X.obj Y.obj} (h : pack α.val = I p) :
    (homCat M).IsEqToHom₂ (f := f) (g := g) α := by
  obtain ⟨e, he⟩ := Raw.pure (A := M) h
  have k : f = g := by
    refine Mor.ext_pack e fun y => ?_
    have l := α.fitsT y
    rw [he] at l
    have a := (pv (A := M) _ _).symm.trans ((congrArg (pack (A := M)) l).trans (pv (A := M) _ _))
    have b : pack (M.hcomp (M.whiskerL2 y (M.eqToHom₂ e)) (M.id₂ (X.half.R y))) =
        I (M.comp₁ (M.whiskerL y f.hom) (X.half.R y)) := by rw [oL_cast]; exact (ph _ _).trans ((congrArg (fun t => H t _) (pack_eq_I _)).trans (Raw.hh _ _))
    have c : pack (M.hcomp (M.id₂ (Y.half.R y)) (M.whiskerR2 (M.eqToHom₂ e) y)) =
        I (M.comp₁ (Y.half.R y) (M.whiskerR f.hom y)) := by rw [oR_cast]; exact (ph _ _).trans ((congrArg (H _) (pack_eq_I _)).trans (Raw.hh _ _))
    exact (Raw.skipL (A := M) b _).symm.trans (a.trans (Raw.skipR (A := M) _ c))
  exact ⟨k, Two.ext (he.trans (cast_val k).symm)⟩

theorem pack_wR {f g : Mor Y Z} (α : Two f g) (h : Mor X Y) :
    pack ((homCat M).whiskerR α h : Two (f.comp h) (g.comp h)).val = H (pack α.val) (I h.hom) := ph _ _
theorem pack_wL (h : Mor Y Z) {f g : Mor X Y} (α : Two f g) :
    pack ((homCat M).whiskerL h α : Two (h.comp f) (h.comp g)).val = H (I h.hom) (pack α.val) := ph _ _

/-- The triangle law of the centre is the triangle law of `M`. -/
theorem zig_law {f : Mor X Y} {g : Mor Y X} (u : (homCat M).Iso2 (Mor.one X) (g.comp f))
    (v : (homCat M).Iso2 (Mor.one Y) (f.comp g))
    (h : H (pack (Two.val v.hom)) (I f.hom) = H (I f.hom) (pack (Two.val u.hom))) :
    Zigzag (centerGray M) f g u v := by
  refine pack_ext ((pack_wR v.hom f).trans (h.trans ?_))
  exact ((val_cast_left _ _).trans ((val_cast_right _ _).trans (pack_wL f u.hom))).symm

theorem zig_pack {x y : M.Obj} {f : M.Hom x y} {g : M.Hom y x}
    {u : M.hom2Cat.Iso2 (M.id₁ x) (M.comp₁ g f)} {v : M.hom2Cat.Iso2 (M.id₁ y) (M.comp₁ f g)}
    (h : Zigzag M f g u v) : H (pack v.hom) (I f) = H (I f) (pack u.hom) :=
  (ph _ _).symm.trans ((congrArg (pack (A := M)) h).trans
    ((vl _ _).trans ((Raw.vr _ _).trans (ph _ _))))

/-- An isomorphism of the centre from two inverse 2-cells. -/
def mkTwo {f g : Mor X Y} (α : Two f g) (β : Two g f) (p : M.vcomp β.val α.val = M.id₂ f.hom)
    (q : M.vcomp α.val β.val = M.id₂ g.hom) : (homCat M).Iso2 (f := X) (g := Y) f g :=
  ⟨α, β, Two.ext p, Two.ext q⟩
def mkTwoB {f g : Mor X Y} (α : Two f g) (β : Two g f) (p : M.vcomp β.val α.val = M.id₂ f.hom)
    (q : M.vcomp α.val β.val = M.id₂ g.hom) :
    (centerGray M).homBicat.Iso2 (a := X) (b := Y) f g :=
  ⟨α, β, Two.ext p, Two.ext q⟩

/-- The shape of `move₁_comp` and `move₂_comp`. -/
theorem comp_law {f₀ f₁ f₂ f₃ f₄ f₅ : Mor X Y} (a : f₀ = f₁) (A : Two f₁ f₂) (b : f₂ = f₃)
    (C : Two f₀ f₄) (c : f₄ = f₅) (B : Two f₅ f₃)
    (h : pack A.val = V (pack B.val) (pack C.val)) :
    (homCat M).vcomp ((homCat M).eqToHom₂ (f := X) (g := Y) b)
      ((homCat M).vcomp A ((homCat M).eqToHom₂ (f := X) (g := Y) a)) =
    (homCat M).vcomp B ((homCat M).vcomp ((homCat M).eqToHom₂ (f := X) (g := Y) c) C) :=
  pack_ext ((val_cast_left _ _).trans ((val_cast_right _ _).trans (h.trans
    ((congrArg (V _) (val_cast_left c C).symm).trans (pv (A := M) _ _).symm))))

theorem val_v {f g h : Mor X Y} (β : Two g h) (α : Two f g) {P : SetC M} (e : pack α.val = P) :
    pack ((homCat M).vcomp β α : Two f h).val = V (pack β.val) P :=
  (pv (A := M) _ _).trans (congrArg (V _) e)
theorem val_cl {f g h : Mor X Y} (e : g = h) (α : Two f g) {P : SetC M} (k : pack α.val = P) :
    pack ((homCat M).vcomp ((homCat M).eqToHom₂ (f := X) (g := Y) e) α : Two f h).val = P :=
  (val_cast_left e α).trans k

/-- The shape of `move_interchange`. -/
theorem inter_law {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ g₁ g₂ g₃ g₄ : Mor X Y} (A : Two f₀ f₁) (a : f₁ = f₂)
    (B : Two f₂ f₃) (b : f₃ = f₄) (C : Two f₄ f₅) (c : f₅ = f₆) (D : Two f₆ f₇)
    (d : f₀ = g₁) (E : Two g₁ g₂) (e : g₂ = g₃) (F : Two g₃ g₄) (k : g₄ = f₇)
    (h : V (pack D.val) (V (pack C.val) (V (pack B.val) (pack A.val))) =
      V (pack F.val) (pack E.val)) :
    (homCat M).vcomp D ((homCat M).vcomp ((homCat M).eqToHom₂ (f := X) (g := Y) c)
      ((homCat M).vcomp C ((homCat M).vcomp ((homCat M).eqToHom₂ (f := X) (g := Y) b)
        ((homCat M).vcomp B ((homCat M).vcomp ((homCat M).eqToHom₂ (f := X) (g := Y) a) A))))) =
    (homCat M).vcomp ((homCat M).eqToHom₂ (f := X) (g := Y) k) ((homCat M).vcomp F
      ((homCat M).vcomp ((homCat M).eqToHom₂ (f := X) (g := Y) e) ((homCat M).vcomp E
        ((homCat M).eqToHom₂ (f := X) (g := Y) d)))) := by
  refine pack_ext (Eq.trans (val_v D _ (val_cl c _ (val_v C _ (val_cl b _ (val_v B _
    (val_cl a A rfl)))))) (Eq.trans h (Eq.symm ?_)))
  exact val_cl k _ (val_v F _ (val_cl e _ (val_cast_right d E)))
end Laws

/-! ## The braided structure -/

/-- The cells of the braiding, as isomorphisms of the centre. -/
def cMove₁ {X X' : Obj M} (u : Mor X X') (Y : Obj M) :
    (centerGray M).homBicat.Iso2 (a := tensObj X Y) (b := tensObj Y X')
      ((braid X' Y).comp (u.right Y)) ((u.left Y).comp (braid X Y)) :=
  mkTwoB (braidMove₁ u Y) (braidMove₁' u Y) (u.cell Y.obj).inv_hom (u.cell Y.obj).hom_inv
def cMove₂ (X : Obj M) {Y Y' : Obj M} (v : Mor Y Y') :
    (centerGray M).homBicat.Iso2 (a := tensObj X Y) (b := tensObj Y' X)
      ((braid X Y').comp (v.left X)) ((v.right X).comp (braid X Y)) :=
  mkTwoB (braidMove₂ X v) (braidMove₂' X v) (X.half.move v.hom).inv_hom (X.half.move v.hom).hom_inv
def cHex₁ (X Y Z : Obj M) : (centerGray M).homBicat.Iso2
    (a := tensObj (tensObj X Y) Z) (b := tensObj Z (tensObj X Y))
    (braid (tensObj X Y) Z) ((centerGray M).splitFirst braid X Y Z) :=
  eqI (M := centerGray M) (braid_first X Y Z)
def cHex₂ (X Y Z : Obj M) : (centerGray M).homBicat.Iso2
    (a := tensObj X (tensObj Y Z)) (b := tensObj (tensObj Y Z) X)
    (braid X (tensObj Y Z)) ((centerGray M).splitSecond braid X Y Z) :=
  mkTwoB (braidHex X Y Z) (braidHex' X Y Z) (hexIso X Y Z).inv_hom (hexIso X Y Z).hom_inv

/-- **The centre as a Gray-monoid with a braiding by adjoint equivalences.** -/
def centerBraided (M : GrayMonoid) : Braided where
  toGrayMonoid := centerGray M
  R := braid
  S := braidInv
  cup X Y := mkTwo (braidCup X Y) (braidCup' X Y) (X.half.cup Y.obj).inv_hom (X.half.cup Y.obj).hom_inv
  capInv X Y := mkTwo (braidCap X Y) (braidCap' X Y) (X.half.capInv Y.obj).inv_hom
    (X.half.capInv Y.obj).hom_inv
  triangleR X Y := zig_law _ _ (zig_pack (X.half.triangleR Y.obj))
  triangleS X Y := zig_law _ _ (zig_pack (X.half.triangleS Y.obj))
  move₁ := cMove₁
  move₂ := cMove₂
  hex₁ := cHex₁
  hex₂ := cHex₂
  R_unitL := braid_unitL
  R_unitR := braid_unitR
  move₁_nat2 α Y := Two.ext (α.fits Y.obj)
  move₂_nat2 X _ _ _ _ β := Two.ext (X.half.move_nat2 β.val)
  move₁_id X Y := plain_two (braidMove₁ (Mor.one X) Y)
    (pack_eq_I (M := M) _)
  move₂_id X Y := plain_two (braidMove₂ X (Mor.one Y)) (pack_of_plain (X.half.move_id Y.obj))
  move₁_comp g f Y := comp_law _ _ _ _ _ _ (by
    change pack (A := M) ((g.comp f).cell Y.obj).hom =
      V (pack (M.hcomp (M.id₂ (M.whiskerL Y.obj g.hom)) (f.cell Y.obj).hom))
        (pack (M.hcomp (g.cell Y.obj).hom (M.id₂ (M.whiskerR f.hom Y.obj))))
    dslide using Mor.comp, tr, lay, eqI, mkI)
  move₂_comp X _ _ _ g f := comp_law _ _ _ _ _ _ (by
    change pack (A := M) (X.half.move (M.comp₁ g.hom f.hom)).hom =
      V (pack (M.hcomp (M.id₂ (M.whiskerR g.hom X.obj)) (X.half.move f.hom).hom))
        (pack (M.hcomp (X.half.move g.hom).hom (M.id₂ (M.whiskerL X.obj f.hom))))
    dslide)
  move_interchange {X X' Y Y'} u v := inter_law _ _ _ _ _ _ _ _ _ _ _ _ (by
    change V (pack (M.hcomp (M.inter v.hom u.hom) (M.id₂ (X.half.R Y.obj))))
        (V (pack (M.hcomp (M.id₂ (M.whiskerR v.hom X'.obj)) (u.cell Y.obj).hom))
          (V (pack (M.hcomp (X'.half.move v.hom).hom (M.id₂ (M.whiskerR u.hom Y.obj))))
            (pack (M.hcomp (M.id₂ (X'.half.R Y'.obj)) (M.inter u.hom v.hom))))) =
      V (pack (M.hcomp (M.id₂ (M.whiskerL Y'.obj u.hom)) (X.half.move v.hom).hom))
        (pack (M.hcomp (u.cell Y'.obj).hom (M.id₂ (M.whiskerL X.obj v.hom))))
    dslide [u.nat v.hom])

/-! ## The higher axioms -/

/-- 2-cells of the centre are 2-cells of `M`. -/
def centerShadow (M : GrayMonoid) : Shadow (centerBraided M) M where
  ob := Obj.obj
  ar := Mor.hom
  val := Two.val
  val_id _ := rfl
  val_v u v := pv (A := M) u.val v.val
  val_h u v := ph (A := M) u.val v.val
  val_l a _ _ _ _ u := pl (A := M) a.obj u.val
  val_r u a := NormCoh.pr (M := M) u.val a.obj
  faithful h := Two.ext (inj h)

section Higher
variable {X X' Y Y' Z Z' : Obj M}

theorem see_hex₁ (X Y Z : (centerBraided M).Obj) :
    pack ((centerShadow M).val ((centerBraided M).hex₁ X Y Z).hom) =
      I (braid (tensObj X Y) Z).hom := val_cast (M := M) (braid_first X Y Z)
theorem see_hex₁i (X Y Z : (centerBraided M).Obj) :
    pack ((centerShadow M).val ((centerBraided M).hex₁ X Y Z).inv) =
      I (braid (tensObj X Y) Z).hom :=
  (val_cast (M := M) (braid_first X Y Z).symm).trans
    (congrArg (fun t : Mor (tensObj (tensObj X Y) Z) (tensObj Z (tensObj X Y)) => I t.hom)
      (braid_first X Y Z).symm)
theorem see_hex₂ (X Y Z : (centerBraided M).Obj) :
    pack ((centerShadow M).val ((centerBraided M).hex₂ X Y Z).hom) =
      pack (Obj.half X |>.hex (Obj.obj Y) (Obj.obj Z)).hom :=
  vl (split_second X Y Z) (Obj.half X |>.hex (Obj.obj Y) (Obj.obj Z)).hom
theorem see_hex₂i (X Y Z : (centerBraided M).Obj) :
    pack ((centerShadow M).val ((centerBraided M).hex₂ X Y Z).inv) =
      pack (Obj.half X |>.hex (Obj.obj Y) (Obj.obj Z)).inv :=
  Raw.vr (Obj.half X |>.hex (Obj.obj Y) (Obj.obj Z)).inv (split_second X Y Z).symm

theorem m_hex₁_nat₁ (u : Mor X X') (Y Z : Obj M) :
    V (H (I (M.whiskerL Z.obj (M.whiskerR u.hom Y.obj))) (I (braid (tensObj X Y) Z).hom))
      (pack (A := M) ((u.right Y).cell Z.obj).hom) =
    V (H (Rop Y.obj (pack (u.cell Z.obj).hom)) (I (M.whiskerL X.obj (Y.half.R Z.obj))))
      (V (H (I (M.whiskerR (X'.half.R Z.obj) Y.obj)) (pack (M.interInv u.hom (Y.half.R Z.obj))))
        (H (I (braid (tensObj X' Y) Z).hom) (I (M.whiskerR (M.whiskerR u.hom Y.obj) Z.obj)))) := by
  dslide using braid, Mor.right, tensObj, Ten.half, Ten.R, tr, lay, eqI, mkI, oL, oR, it, sy

theorem m_hex₁_nat₂ (X : Obj M) (v : Mor Y Y') (Z : Obj M) :
    V (H (I (M.whiskerL Z.obj (M.whiskerL X.obj v.hom))) (I (braid (tensObj X Y) Z).hom))
      (pack (A := M) ((v.left X).cell Z.obj).hom) =
    V (H (pack (M.inter (X.half.R Z.obj) v.hom)) (I (M.whiskerL X.obj (Y.half.R Z.obj))))
      (V (H (I (M.whiskerR (X.half.R Z.obj) Y'.obj)) (L X.obj (pack (v.cell Z.obj).hom)))
        (H (I (braid (tensObj X Y') Z).hom) (I (M.whiskerR (M.whiskerL X.obj v.hom) Z.obj)))) := by
  dslide using braid, Mor.left, tensObj, Ten.half, Ten.R, tr, lay, eqI, mkI, oL, oR, it, sy

theorem m_hex₁_nat₃ (X Y : Obj M) (w : Mor Z Z') :
    V (H (I (M.whiskerR w.hom (M.tensor X.obj Y.obj))) (I (braid (tensObj X Y) Z).hom))
      (pack (A := M) ((tensObj X Y).half.move w.hom).hom) =
    V (H (Rop Y.obj (pack (X.half.move w.hom).hom)) (I (M.whiskerL X.obj (Y.half.R Z.obj))))
      (V (H (I (M.whiskerR (X.half.R Z'.obj) Y.obj)) (L X.obj (pack (Y.half.move w.hom).hom)))
        (H (I (braid (tensObj X Y) Z').hom) (I (M.whiskerL (M.tensor X.obj Y.obj) w.hom)))) := by
  dslide using braid, tensObj, Ten.half, Ten.R, Ten.move, tr, lay, eqI, mkI, oL, oR, it, sy

theorem m_hex₁_assoc (X Y Z W : Obj M) :
    V (H (Rop Z.obj (I (braid (tensObj X Y) W).hom))
        (I (M.whiskerL (M.tensor X.obj Y.obj) (Z.half.R W.obj))))
      (I (braid (tensObj (tensObj X Y) Z) W).hom) =
    V (H (I (M.whiskerR (X.half.R W.obj) (M.tensor Y.obj Z.obj)))
        (L X.obj (I (braid (tensObj Y Z) W).hom)))
      (I (braid (tensObj X (tensObj Y Z)) W).hom) := by
  dslide using braid, tensObj, Ten.half, Ten.R

theorem m_hex_mixed (X Y Z W : Obj M) :
    V (H (I (M.whiskerR (M.whiskerL Z.obj (X.half.R W.obj)) Y.obj))
        (H (pack (M.inter (X.half.R Z.obj) (Y.half.R W.obj)))
          (I (M.whiskerL X.obj (M.whiskerR (Y.half.R Z.obj) W.obj)))))
      (V (H (Rop Y.obj (pack (X.half.hex Z.obj W.obj).hom)) (L X.obj (pack (Y.half.hex Z.obj W.obj).hom)))
        (I (braid (tensObj X Y) (tensObj Z W)).hom)) =
    V (H (L Z.obj (I (braid (tensObj X Y) W).hom)) (Rop W.obj (I (braid (tensObj X Y) Z).hom)))
      (pack (A := M) ((tensObj X Y).half.hex Z.obj W.obj).hom) := by
  dslide using braid, tensObj, Ten.half, Ten.R, Ten.hex, tr, lay, eqI, mkI, oL, oR, it, sy

theorem m_yang_baxter (X Y Z : Obj M) :
    V (H (I (M.whiskerL Z.obj (X.half.R Y.obj))) (I (braid (tensObj X Y) Z).hom))
      (V (pack (A := M) ((braid X Y).cell Z.obj).hom)
        (H (I (braid (tensObj Y X) Z).hom) (I (M.whiskerR (X.half.R Y.obj) Z.obj)))) =
    V (H (pack (X.half.hex Z.obj Y.obj).hom) (I (M.whiskerL X.obj (Y.half.R Z.obj))))
      (V (pack (X.half.move (Y.half.R Z.obj)).inv)
        (H (I (M.whiskerR (Y.half.R Z.obj) X.obj)) (pack (X.half.hex Y.obj Z.obj).inv))) := by
  dslide using braid, braidCell, cross, tensObj, Ten.half, Ten.R, tr, lay, eqI, mkI, oL, oR, it, sy
end Higher

/-- **The Drinfeld centre as a full braided Gray-monoid.** -/
def drinfeldCenter (M : GrayMonoid) : FullBraided where
  toBraided := centerBraided M
  hex₁_unitL Y Z := ⟨braid_first _ Y Z, rfl⟩
  hex₁_unitM X Z := ⟨braid_first X _ Z, rfl⟩
  hex₁_unitR X Y := ⟨braid_first X Y _, rfl⟩
  hex₂_unitL Y Z := plain_two (braidHex (unitObj M) Y Z)
    ((see_hex₂ _ Y Z).trans (pack_eq_I (M := M) _))
  hex₂_unitM X Z := plain_two (braidHex X (unitObj M) Z)
    ((see_hex₂ X _ Z).trans (pack_of_plain (X.half.hex_unitL Z.obj)))
  hex₂_unitR X Y := plain_two (braidHex X Y (unitObj M))
    ((see_hex₂ X Y _).trans (pack_of_plain (X.half.hex_unitR Y.obj)))
  hex₁_nat₁ u Y Z := (both_hex₁_nat₁ (centerShadow M) u Y Z).descend (by
    rw [see_hex₁, see_hex₁]; exact m_hex₁_nat₁ u Y Z)
  hex₁_nat₂ X _ _ v Z := (both_hex₁_nat₂ (centerShadow M) X v Z).descend (by
    rw [see_hex₁, see_hex₁]; exact m_hex₁_nat₂ X v Z)
  hex₁_nat₃ X Y _ _ w := (both_hex₁_nat₃ (centerShadow M) X Y w).descend (by
    rw [see_hex₁, see_hex₁]; exact m_hex₁_nat₃ X Y w)
  hex₂_nat₁ u Y Z := (both_hex₂_nat₁ (centerShadow M) u Y Z).descend (by
    rw [see_hex₂, see_hex₂]; exact u.tens Y.obj Z.obj)
  hex₂_nat₂ X _ _ v Z := (both_hex₂_nat₂ (centerShadow M) X v Z).descend (by
    rw [see_hex₂, see_hex₂]; exact X.half.hex_nat₁ v.hom Z.obj)
  hex₂_nat₃ X Y _ _ w := (both_hex₂_nat₃ (centerShadow M) X Y w).descend (by
    rw [see_hex₂, see_hex₂]; exact X.half.hex_nat₂ Y.obj w.hom)
  hex₁_assoc X Y Z W := (both_hex₁_assoc (centerShadow M) X Y Z W).descend (by
    rw [see_hex₁, see_hex₁, see_hex₁, see_hex₁]; exact m_hex₁_assoc X Y Z W)
  hex₂_assoc X Y Z W := (both_hex₂_assoc (centerShadow M) X Y Z W).descend (by
    rw [see_hex₂, see_hex₂, see_hex₂, see_hex₂]; exact X.half.hex_assoc Y.obj Z.obj W.obj)
  hex_mixed X Y Z W := (both_hex_mixed (centerShadow M) X Y Z W).descend (by
    rw [see_hex₂, see_hex₂, see_hex₂, see_hex₁, see_hex₁, see_hex₁]; exact m_hex_mixed X Y Z W)
  yang_baxter X Y Z := (both_yang_baxter (centerShadow M) X Y Z).descend (by
    rw [see_hex₂, see_hex₂i, see_hex₁, see_hex₁i]; exact m_yang_baxter X Y Z)

/-- **Sharp Drinfeld centre theorem.** The Drinfeld centre of any Gray-monoid is braided
monoidally biequivalent, in both directions and with natural constraints, to a sharp
Crans 4-tas. -/
def drinfeld_sharp_resolution (M : Bridge.GrayMonoid) :
    Σ C : FullCrans4Tas, NaturalTwoSided (drinfeldCenter M) C :=
  natural_sharp_resolution (drinfeldCenter M)

/-! ## The forgetful functor -/
section Forget

/-- For equal boundaries, a law up to casts along reflexivity is an equation. -/
theorem refl_law₁ {x y : M.Obj} {f g : M.Hom x y} (h : f = g) :
    M.comp₁ (M.eqToHom₁ rfl) f = M.comp₁ g (M.eqToHom₁ rfl) :=
  (hom_id_comp f).trans (h.trans (hom_comp_id g).symm)
theorem refl_law₂ {x y : M.Obj} {f g f' g' : M.Hom x y}
    (e : M.comp₁ (M.eqToHom₁ rfl) g = M.comp₁ g' (M.eqToHom₁ rfl))
    (e' : M.comp₁ (M.eqToHom₁ rfl) f = M.comp₁ f' (M.eqToHom₁ rfl)) (u : M.Hom2 f g)
    (v : M.Hom2 f' g') (h : pack u = pack v) :
    M.vcomp (M.eqToHom₂ e) (M.whiskerL₁ (M.eqToHom₁ rfl) u) =
      M.vcomp (M.whiskerR₁ v (M.eqToHom₁ rfl)) (M.eqToHom₂ e') :=
  inj (A := M) ((vl _ _).trans ((Raw.hl rfl u).trans
    (h.trans ((Raw.vr _ _).trans (Raw.hr v rfl)).symm)))

/-- **The forgetful functor `Z(M) ⟶ M`.** It is a strict Gray-functor between the one-object
Gray-categories, so it preserves tensor products, whiskers and interchangers strictly. It
sends `(x, h)` to `x`, a 1-cell to its underlying 1-cell and a 2-cell to its value. -/
def forgetCenter (M : Bridge.GrayMonoid) : StrictGrayFunctor (centerGray M).G M.G where
  map₀ _ := M.o
  map₁ X := Obj.obj X
  map₂ f := Mor.hom f
  map₃ α := Two.val α
  map_id₁ _ := rfl
  map_comp₁ _ _ := rfl
  map_id₂ _ := rfl
  map_vcomp₂ _ _ := rfl
  map_id₃ _ := rfl
  map_vcomp₃ _ _ := rfl
  map_whiskerL₂ _ _ _ _ := refl_law₁ (M := M) rfl
  map_whiskerR₂ _ _ := refl_law₁ (M := M) rfl
  map_inter _ _ hs ht := refl_law₂ (M := M) ht hs _ _ rfl
  map_hcomp₃ _ _ := ((M.hom2Cat.id_vcomp _).trans (M.hom2Cat.vcomp_id _).symm)
  map_whiskerL₃ _ _ _ _ _ _ := refl_law₂ (M := M) _ _ _ _ rfl
  map_whiskerR₃ _ _ := refl_law₂ (M := M) _ _ _ _ rfl

/-- The forgetful functor is faithful on 2-cells. -/
theorem forgetCenter_faithful (M : Bridge.GrayMonoid) {X Y : Obj M} {f g : Mor X Y}
    {α β : Two f g} (h : α.val = β.val) : α = β := Two.ext h

/-- The forgetful functor sends the braiding to the half-braiding of the first object. -/
theorem forgetCenter_braid (M : Bridge.GrayMonoid) (X Y : Obj M) :
    Mor.hom ((drinfeldCenter M).R X Y) = X.half.R Y.obj := rfl
end Forget
end TriDHTT.CransPowers.Adjoint.Drinfeld
