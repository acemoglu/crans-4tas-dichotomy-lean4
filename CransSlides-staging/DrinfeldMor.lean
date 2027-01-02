import DrinfeldTensor

/-!
# 1-cells and 2-cells of the centre
-/
namespace TriDHTT.CransPowers.Adjoint.Drinfeld
open Bridge Transport Transport.Pasting Transport.NormCoh
open Transport.Raw (SetC Box V H L pack I inj pv ph pl)
open Ctx (arr)
set_option autoImplicit false

variable {M : GrayMonoid}

/-- **1-cell of the centre.** The cells `cell y` form an invertible modification
from `R_Y ∘ (hom ⊗ -)` to `(- ⊗ hom) ∘ R_X`. -/
structure Mor (X Y : Obj M) where
  hom : M.Hom X.obj Y.obj
  cell : ∀ y : M.Obj, M.homBicat.Iso2 (M.comp₁ (Y.half.R y) (M.whiskerR hom y))
    (M.comp₁ (M.whiskerL y hom) (X.half.R y))
  /-- Modification law in the free variable. -/
  nat : ∀ {y y' : M.Obj} (v : M.Hom y y'),
    V (H (pack (M.inter v hom)) (I (X.half.R y)))
      (V (H (I (M.whiskerR v Y.obj)) (pack (cell y).hom))
        (V (H (pack (Y.half.move v).hom) (I (M.whiskerR hom y)))
          (H (I (Y.half.R y')) (pack (M.inter hom v))))) =
    V (H (I (M.whiskerL y' hom)) (pack (X.half.move v).hom))
      (H (pack (cell y').hom) (I (M.whiskerL X.obj v)))
  /-- Compatibility with the hexagon cells. -/
  tens : ∀ y z : M.Obj,
    V (H (I (M.whiskerL (M.tensor y z) hom)) (pack (X.half.hex y z).hom))
      (pack (cell (M.tensor y z)).hom) =
    V (H (L y (pack (cell z).hom)) (I (M.whiskerR (X.half.R y) z)))
      (V (H (I (M.whiskerL y (Y.half.R z))) (Rop z (pack (cell y).hom)))
        (H (pack (Y.half.hex y z).hom) (I (M.whiskerR hom (M.tensor y z)))))

namespace Mor
variable {X Y : Obj M}

/-- 1-cells of the centre are equal when their data agree after packing. -/
theorem ext_pack {f g : Mor X Y} (h : f.hom = g.hom)
    (k : ∀ y, pack (A := M) (f.cell y).hom = pack (g.cell y).hom) : f = g := by
  obtain ⟨f, c, _, _⟩ := f
  obtain ⟨g, d, _, _⟩ := g
  change f = g at h; subst h
  obtain rfl : c = d := funext fun y => iso_ext (inj (A := M) (k y))
  rfl

variable (f : Mor X Y)

/-- Typed form of `nat`. -/
theorem natT {y y' : M.Obj} (v : M.Hom y y') :
    @Eq (M.Hom2 (M.comp₁ (Y.half.R y') (M.comp₁ (M.whiskerR f.hom y') (M.whiskerL X.obj v)))
        (M.comp₁ (M.whiskerL y' f.hom) (M.comp₁ (M.whiskerR v X.obj) (X.half.R y))))
      (M.vcomp (M.eqToHom₂ (by dpath_eq))
        (M.vcomp (ly (M.id₁ _) (M.inter v f.hom) (X.half.R y) (by dpath_eq))
          (M.vcomp (ly (M.whiskerR v Y.obj) (f.cell y).hom (M.id₁ _) (by dpath_eq))
            (M.vcomp (ly (M.id₁ _) (Y.half.move v).hom (M.whiskerR f.hom y) (by dpath_eq))
              (ly (Y.half.R y') (M.inter f.hom v) (M.id₁ _) (by dpath_eq))))))
      (M.vcomp (M.eqToHom₂ (by dpath_eq))
        (M.vcomp (ly (M.whiskerL y' f.hom) (X.half.move v).hom (M.id₁ _) (by dpath_eq))
          (ly (M.id₁ _) (f.cell y').hom (M.whiskerL X.obj v) (by dpath_eq)))) := by
  dslide [f.nat v]

/-- Typed form of `tens`. -/
theorem tensT (y z : M.Obj) :
    M.vcomp (ly (M.whiskerL (M.tensor y z) f.hom) (X.half.hex y z).hom (M.id₁ _) (by dpath_eq))
      (f.cell (M.tensor y z)).hom =
    M.vcomp (M.eqToHom₂ (by dpath_eq))
      (M.vcomp (ly (M.eqToHom₁ (M.G.assoc₁ y z Y.obj).symm) (M.whiskerL2 y (f.cell z).hom)
          (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y X.obj z))
            (M.comp₁ (M.whiskerR (X.half.R y) z) (M.eqToHom₁ (M.G.assoc₁ X.obj y z).symm)))
          (by dpath_eq))
        (M.vcomp (ly (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y z Y.obj).symm)
              (M.comp₁ (M.whiskerL y (Y.half.R z)) (M.eqToHom₁ (M.G.assoc₁ y Y.obj z))))
            (M.whiskerR2 (f.cell y).hom z) (M.eqToHom₁ (M.G.assoc₁ X.obj y z).symm) (by dpath_eq))
          (ly (M.id₁ _) (Y.half.hex y z).hom (M.whiskerR f.hom (M.tensor y z)) (by dpath_eq)))) := by
  dslide [f.tens y z]

/-- The law at the unit object follows from the law at `1 ⊗ 1`. -/
theorem unit_plain : M.hom2Cat.IsEqToHom₂ (f.cell M.unit).hom := by
  have k := congrArg (V (pack (A := M) (f.cell M.unit).inv)) (f.tens M.unit M.unit)
  refine plain_of_pack
    (p := M.comp₁ (Y.half.R M.unit) (M.whiskerR f.hom M.unit)) (Eq.trans ?_ (k.symm.trans ?_))
  · dslide
  · dslide
end Mor

/-- The condition on a 2-cell of `M` between 1-cells of the centre. -/
def Fits {X Y : Obj M} (f g : Mor X Y) (α : M.Hom2 f.hom g.hom) : Prop :=
  ∀ y : M.Obj, M.vcomp (M.whiskerR₁ (M.whiskerL2 y α) (X.half.R y)) (f.cell y).hom =
    M.vcomp (g.cell y).hom (M.whiskerL₁ (Y.half.R y) (M.whiskerR2 α y))

/-- `Fits` in packed form, for a cell with another name for its boundary. -/
theorem fits_of_pack {X Y : Obj M} {f g : Mor X Y} {α : M.Hom2 f.hom g.hom} {x y : M.Obj}
    {p q : M.Hom x y} {β : M.Hom2 p q} (e : pack α = pack β)
    (h : ∀ z : M.Obj,
      V (H (pack (M.whiskerL2 z β)) (I (X.half.R z))) (pack (A := M) (f.cell z).hom) =
        V (pack (g.cell z).hom) (H (I (Y.half.R z)) (pack (M.whiskerR2 β z)))) : Fits f g α := by
  intro z
  refine inj (A := M) ?_
  have l := (pv (A := M) (M.whiskerR₁ (M.whiskerL2 z α) (X.half.R z)) (f.cell z).hom)
  have r := (pv (A := M) (g.cell z).hom (M.whiskerL₁ (Y.half.R z) (M.whiskerR2 α z)))
  refine l.trans (Eq.trans ?_ r.symm)
  rw [show pack (M.whiskerR₁ (M.whiskerL2 z α) (X.half.R z)) = _ from ph _ _,
    show pack (M.whiskerL₁ (Y.half.R z) (M.whiskerR2 α z)) = _ from ph _ _,
    oL_congr z e, oR_congr z e]
  exact h z

/-- **2-cell of the centre.** -/
structure Two {X Y : Obj M} (f g : Mor X Y) where
  val : M.Hom2 f.hom g.hom
  fits : Fits f g val

namespace Two
variable {X Y : Obj M}
theorem ext {f g : Mor X Y} {α β : Two f g} (h : α.val = β.val) : α = β := by
  obtain ⟨a, _⟩ := α
  obtain ⟨b, _⟩ := β
  change a = b at h; subst h; rfl
theorem fitsT {f g : Mor X Y} (α : Two f g) (y : M.Obj) :
    M.vcomp (M.hcomp (M.whiskerL2 y α.val) (M.id₂ (X.half.R y))) (f.cell y).hom =
      M.vcomp (g.cell y).hom (M.hcomp (M.id₂ (Y.half.R y)) (M.whiskerR2 α.val y)) := α.fits y
end Two

/-! ## Identities, composites and whiskers -/
namespace Mor

def one (X : Obj M) : Mor X X where
  hom := M.id₁ X.obj
  cell y := eqI (by dpath_eq)
  nat {_ _} v := by dslide using eqI
  tens y z := by dslide using eqI

def comp {X Y Z : Obj M} (g : Mor Y Z) (f : Mor X Y) : Mor X Z where
  hom := M.comp₁ g.hom f.hom
  cell y := tr (lay (M.id₁ _) (g.cell y) (M.whiskerR f.hom y) (by dpath_eq))
    (tr (lay (M.whiskerL y g.hom) (f.cell y) (M.id₁ _) (by dpath_eq)) (eqI (by dpath_eq)))
  nat {y y'} v := by dslide [g.natT v, f.natT v] using tr, lay, eqI, mkI
  tens y z := by dslide [g.tensT y z, f.tensT y z] using tr, lay, eqI, mkI

/-- `X ⊗ f`. -/
def left {Y Z : Obj M} (f : Mor Y Z) (X : Obj M) : Mor (tensObj X Y) (tensObj X Z) where
  hom := M.whiskerL X.obj f.hom
  cell y := tr (lay (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y X.obj Z.obj))
        (M.comp₁ (M.whiskerR (X.half.R y) Z.obj) (M.eqToHom₁ (M.G.assoc₁ X.obj y Z.obj).symm)))
      (oL X.obj (f.cell y)) (M.eqToHom₁ (M.G.assoc₁ X.obj Y.obj y))
      (by dpath_eq using tensObj, Ten.half, Ten.R))
    (tr (lay (M.eqToHom₁ (M.G.assoc₁ y X.obj Z.obj)) (it (X.half.R y) f.hom)
        (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ X.obj y Y.obj).symm)
          (M.comp₁ (M.whiskerL X.obj (Y.half.R y)) (M.eqToHom₁ (M.G.assoc₁ X.obj Y.obj y))))
        (by dpath_eq))
      (eqI (by dpath_eq using tensObj, Ten.half, Ten.R)))
  nat {y y'} v := by
    dslide [f.natT v, inter_nat (X.half.move v).hom (M.id₂ f.hom)]
      using tensObj, Ten.half, Ten.R, Ten.move, tr, lay, eqI, mkI, oL, oR, it
  tens y z := by
    dslide [f.tensT y z, inter_nat (X.half.hex y z).hom (M.id₂ f.hom),
        inter_nat (M.id₂ (X.half.R y)) (f.cell z).hom]
      using tensObj, Ten.half, Ten.R, Ten.hex, tr, lay, eqI, mkI, oL, oR, it

/-- `f ⊗ Z`. -/
def right {X Y : Obj M} (f : Mor X Y) (Z : Obj M) : Mor (tensObj X Z) (tensObj Y Z) where
  hom := M.whiskerR f.hom Z.obj
  cell y := tr (lay (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y Y.obj Z.obj))
        (M.comp₁ (M.whiskerR (Y.half.R y) Z.obj) (M.eqToHom₁ (M.G.assoc₁ Y.obj y Z.obj).symm)))
      (sy (it f.hom (Z.half.R y))) (M.eqToHom₁ (M.G.assoc₁ X.obj Z.obj y))
      (by dpath_eq using tensObj, Ten.half, Ten.R))
    (tr (lay (M.eqToHom₁ (M.G.assoc₁ y Y.obj Z.obj)) (oR (f.cell y) Z.obj)
        (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ X.obj y Z.obj).symm)
          (M.comp₁ (M.whiskerL X.obj (Z.half.R y)) (M.eqToHom₁ (M.G.assoc₁ X.obj Z.obj y))))
        (by dpath_eq))
      (eqI (by dpath_eq using tensObj, Ten.half, Ten.R)))
  nat {y y'} v := by
    dslide [f.natT v, interInv_nat (M.id₂ f.hom) (Z.half.move v).hom]
      using tensObj, Ten.half, Ten.R, Ten.move, tr, lay, eqI, mkI, oL, oR, it, sy
  tens y z := by
    dslide [f.tensT y z, interInv_nat (M.id₂ f.hom) (Z.half.hex y z).hom,
        inter_nat (f.cell y).hom (M.id₂ (Z.half.R z))]
      using tensObj, Ten.half, Ten.R, Ten.hex, tr, lay, eqI, mkI, oL, oR, it, sy
end Mor
end TriDHTT.CransPowers.Adjoint.Drinfeld
