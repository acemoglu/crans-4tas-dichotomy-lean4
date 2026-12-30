import WeakTrackedSet
import WeakBraidMod

/-!
# The counit squares of a biequivalence, side by side

The comparison `d` used to conjugate a braiding is built from the inverse of two counit
components side by side. Its naturality square is the tensor of the two counit squares.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Tracked
open Bridge Pasting Frames Replace BraidMod
open Raw (SetC Box V H L pack I inj pv ph pl)
set_option autoImplicit false

variable {B : Bicategory} {M : GrayMonoid} (E : Biequivalence B M.homBicat)
  {i i' j j' : M.Obj}

abbrev ep (i : M.Obj) : M.Hom (E.toFun.mapObj (E.invFun.mapObj i)) i := E.counit.toFun.app i
abbrev eb (i : M.Obj) : M.Hom i (E.toFun.mapObj (E.invFun.mapObj i)) := E.counit.invFun.app i
abbrev fg (f : M.Hom i i') : M.Hom (E.toFun.mapObj (E.invFun.mapObj i))
    (E.toFun.mapObj (E.invFun.mapObj i')) := E.toFun.mapHom (E.invFun.mapHom f)
abbrev en (f : M.Hom i i') : M.Hom2 (M.comp₁ (ep E i') (fg E f)) (M.comp₁ f (ep E i)) :=
  E.counit.toFun.natHom f
abbrev enInv (f : M.Hom i i') : M.Hom2 (M.comp₁ f (ep E i)) (M.comp₁ (ep E i') (fg E f)) :=
  E.counit.toFun.natInv f
abbrev ebn (f : M.Hom i i') : M.Hom2 (M.comp₁ (eb E i') f) (M.comp₁ (fg E f) (eb E i)) :=
  E.counit.invFun.natHom f
abbrev ec (i : M.Obj) : M.Hom2 (M.comp₁ (ep E i) (eb E i)) (M.id₁ i) := E.counit.counit.hom.app i

/-- The square of the base frames at a 1-cell. -/
def baseSq (f : M.Hom i i') : Shows (base E i) (base E i') (E.invFun.mapHom f) f :=
  naturalIso E.counit.invFun f

theorem baseSq_hom (f : M.Hom i i') : ((baseSq E f).hom : M.Hom2 _ _) = ebn E f := rfl

theorem counit_nat (f : M.Hom i i') :
    V (W (Ctx.arr f) (pack (ec E i)) Ctx.one)
      (V (W Ctx.one (pack (en E f)) (Ctx.arr (eb E i))) (W (Ctx.arr (ep E i')) (pack (ebn E f)) Ctx.one)) =
    W Ctx.one (pack (ec E i')) (Ctx.arr f) := by
  have k := E.counit.counit.hom.naturality f
  slide [k] using PseudonaturalTrans.vcomp, PseudonaturalTrans.id

/-- The naturality square of two counit components side by side. -/
abbrev capCell (f : M.Hom i i') (g : M.Hom j j') :
    M.Hom2 (M.comp₁ (par (ep E i') (ep E j')) (par (fg E f) (fg E g)))
      (M.comp₁ (par f g) (par (ep E i) (ep E j))) :=
  (cap (tensor M) E).natHom (a := (i, j)) (b := (i', j')) (f, g)

theorem capCell_def (f : M.Hom i i') (g : M.Hom j j') : capCell E f g =
    M.vcomp (M.vcomp (M.G.compMapCompInv f (ep E i) g (ep E j) : M.Hom2 _ _)
      (par₂ (en E f) (en E g)))
        (M.G.compMapCompHom (ep E i') (fg E f) (ep E j') (fg E g) : M.Hom2 _ _) := rfl

/-- The counit of the inverse of two counit components. -/
abbrev capCounit (i j : M.Obj) :
    M.Hom2 (M.comp₁ (par (ep E i) (ep E j)) (par (eb E i) (eb E j))) (M.id₁ (M.tensor i j)) :=
  (capAdj (tensor M) E).counit.hom.app (i, j)

theorem capCounit_def (i j : M.Obj) : capCounit E i j =
    M.vcomp (M.vcomp ((tensor M).mapIdInv (i, j) : M.Hom2 _ _) (par₂ (ec E i) (ec E j)))
      (M.G.compMapCompHom (ep E i) (eb E i) (ep E j) (eb E j) : M.Hom2 _ _) := rfl

/-- The naturality cell of the chosen inverse. -/
abbrev capInvCell (f : M.Hom i i') (g : M.Hom j j') :
    M.Hom2 (M.comp₁ (par (eb E i') (eb E j')) (par f g))
      (M.comp₁ (par (fg E f) (fg E g)) (par (eb E i) (eb E j))) :=
  (capAdj (tensor M) E).invFun.natHom (a := (i, j)) (b := (i', j')) (f, g)

theorem capInv_nat (f : M.Hom i i') (g : M.Hom j j') :
    V (W (Ctx.arr (par f g)) (pack (capCounit E i j)) Ctx.one)
      (V (W Ctx.one (pack (capCell E f g)) (Ctx.arr (par (eb E i) (eb E j))))
        (W (Ctx.arr (par (ep E i') (ep E j'))) (pack (capInvCell E f g)) Ctx.one)) =
    W Ctx.one (pack (capCounit E i' j')) (Ctx.arr (par f g)) := by
  have k : M.vcomp (M.hcomp (M.id₂ (par f g)) (capCounit E i j))
      (M.vcomp (M.homBicat.assocHom (par f g) (par (ep E i) (ep E j)) (par (eb E i) (eb E j)))
        (M.vcomp (M.hcomp (capCell E f g) (M.id₂ (par (eb E i) (eb E j))))
          (M.vcomp (M.homBicat.assocInv (par (ep E i') (ep E j')) (par (fg E f) (fg E g))
              (par (eb E i) (eb E j)))
            (M.vcomp (M.hcomp (M.id₂ (par (ep E i') (ep E j'))) (capInvCell E f g))
              (M.homBicat.assocHom (par (ep E i') (ep E j')) (par (eb E i') (eb E j')) (par f g)))))) =
      M.vcomp (M.vcomp (M.homBicat.rightUnitorInv (par f g)) (M.homBicat.leftUnitorHom (par f g)))
        (M.hcomp (capCounit E i' j') (M.id₂ (par f g))) :=
    (capAdj (tensor M) E).counit.hom.naturality (a := (i, j)) (b := (i', j')) (f, g)
  slide [k]

theorem counit_nat' (f : M.Hom i i') :
    M.vcomp (M.hcomp (M.id₂ f) (ec E i))
      (M.vcomp (M.homBicat.assocHom f (ep E i) (eb E i))
        (M.vcomp (M.hcomp (en E f) (M.id₂ (eb E i)))
          (M.vcomp (M.homBicat.assocInv (ep E i') (fg E f) (eb E i))
            (M.vcomp (M.hcomp (M.id₂ (ep E i')) (ebn E f))
              (M.homBicat.assocHom (ep E i') (eb E i') f))))) =
      M.vcomp (M.vcomp (M.homBicat.rightUnitorInv f) (M.homBicat.leftUnitorHom f))
        (M.hcomp (ec E i') (M.id₂ f)) := E.counit.counit.hom.naturality f

/-- Two base squares side by side. -/
def baseCell (f : M.Hom i i') (g : M.Hom j j') :
    M.Hom2 (M.comp₁ (par (eb E i') (eb E j')) (par f g))
      (M.comp₁ (par (fg E f) (fg E g)) (par (eb E i) (eb E j))) :=
  M.vcomp (M.G.compMapCompInv (fg E f) (eb E i) (fg E g) (eb E j) : M.Hom2 _ _)
    (M.vcomp (par₂ (ebn E f) (ebn E g)) (M.G.compMapCompHom (eb E i') f (eb E j') g : M.Hom2 _ _))

theorem baseCell_nat (f : M.Hom i i') (g : M.Hom j j') :
    V (W (Ctx.arr (par f g)) (pack (capCounit E i j)) Ctx.one)
      (V (W Ctx.one (pack (capCell E f g)) (Ctx.arr (par (eb E i) (eb E j))))
        (W (Ctx.arr (par (ep E i') (ep E j'))) (pack (baseCell E f g)) Ctx.one)) =
    W Ctx.one (pack (capCounit E i' j')) (Ctx.arr (par f g)) := by
  rw [capCounit_def, capCell_def, capCounit_def]
  slide_rw [interInv_nat (M.id₂ (eb E i)) (en E g), inter_nat (ec E i) (M.id₂ g),
    interInv_nat (ebn E f) (M.id₂ (ep E j')), counit_nat' E f, counit_nat' E g,
    interInv_nat (M.id₂ f) (ec E j')]
    using baseCell

/-- The chosen inverse has the expected naturality cells. -/
theorem capInv_eq (f : M.Hom i i') (g : M.Hom j j') : capInvCell E f g = baseCell E f g := by
  have k : ∀ Z : M.Hom2 (M.comp₁ (par (eb E i') (eb E j')) (par f g))
        (M.comp₁ (par (fg E f) (fg E g)) (par (eb E i) (eb E j))),
      pack (M.hcomp (M.id₂ (par (ep E i') (ep E j'))) Z) =
        V (W Ctx.one (pack ((cap (tensor M) E).natInv (a := (i, j)) (b := (i', j')) (f, g) : M.Hom2
              (M.comp₁ (par f g) (par (ep E i) (ep E j)))
              (M.comp₁ (par (ep E i') (ep E j')) (par (fg E f) (fg E g)))))
            (Ctx.arr (par (eb E i) (eb E j))))
          (V (W (Ctx.arr (par f g)) (pack ((capAdj (tensor M) E).counit.inv.app (i, j) :
                M.Hom2 (M.id₁ (M.tensor i j)) (M.comp₁ (par (ep E i) (ep E j)) (par (eb E i) (eb E j)))))
              Ctx.one)
            (V (W (Ctx.arr (par f g)) (pack (capCounit E i j)) Ctx.one)
              (V (W Ctx.one (pack (capCell E f g)) (Ctx.arr (par (eb E i) (eb E j))))
                (W (Ctx.arr (par (ep E i') (ep E j'))) (pack Z) Ctx.one)))) := by
    intro Z; slide
  have a : BicatAdjEquiv M.homBicat (par (ep E i') (ep E j')) :=
    mapAdj (tensor M) (pair (point E.counit i') (point E.counit j'))
  refine cancelOnL a (inj ((k _).trans (Eq.trans ?_ (k _).symm)))
  rw [capInv_nat, baseCell_nat]
end TriDHTT.CransPowers.Adjoint.Transport.Tracked
