import WeakFullNaturality

/-!
# Sylleptic and symmetric braided Gray-monoids

This file adds the syllepsis layer on top of `FullBraided` (Day–Street 1997, §5;
Crans 2000, §5–§6; Gurski 2011, §2; Schommer-Pries 2011).

A syllepsis is an invertible 2-cell

  `ν x y : R y x ∘ R x y ⟹ 1_{x ⊗ y}`

which is a modification (`ν_nat₁`, `ν_nat₂`), is normalised at the unit, and
satisfies one hexagon axiom for each variable:

* `syl_hex₁`: `ν (x ⊗ y) z` is the pasting of `hex₁ x y z`, `hex₂ z x y`,
  `ν x z ⊗ y` and `x ⊗ ν y z`;
* `syl_hex₂`: `ν x (y ⊗ z)` is the pasting of `hex₂ x y z`, `hex₁ y z x`,
  `y ⊗ ν x z` and `ν x y ⊗ z`.

It is a symmetry when moreover `R x y ∗ ν x y = ν y x ∗ R x y`.

Both sides of every equation are named, as functions of an *arbitrary* family
`ν` of invertible 2-cells on an *arbitrary* `Braided`. The fields of the
structures and the non-vacuity theorems below therefore speak about literally
the same terms. Equations are written in `Wire.Packed`, where an ill-typed
composite is empty; the section `Inhabited` proves that no side of any equation
is of that kind, without assuming any of the equations.
-/

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
open Bridge Wire.Packed
set_option autoImplicit false

/-- A family of invertible 2-cells of the type of a syllepsis. No law is assumed. -/
abbrev SylFamily (A : Braided) : Type :=
  ∀ x y : A.Obj, A.homBicat.Iso2 (A.comp₁ (A.R y x) (A.R x y)) (A.id₁ (A.tensor x y))

/-! ## The two sides of each equation -/
namespace Syl
section Sides
variable {A : Braided} (ν : SylFamily A)

/-- `R y x' ∘ R x' y ∘ (u ⊗ y) ⟹ u ⊗ y`, sliding `u` through both crossings
with `move₁ u y` and `move₂ y u`, then cancelling them with `ν x y`. -/
abbrev nat₁L {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj) : SetC A :=
  V (H (I (A.whiskerR u y)) (pack (ν x y).hom))
    (V (H (pack (A.move₂ y u).hom) (I (A.R x y)))
      (H (I (A.R y x')) (pack (A.move₁ u y).hom)))

/-- `R y x' ∘ R x' y ∘ (u ⊗ y) ⟹ u ⊗ y`, cancelling with `ν x' y` directly. -/
abbrev nat₁R {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj) : SetC A :=
  H (pack (ν x' y).hom) (I (A.whiskerR u y))

/-- `R y' x ∘ R x y' ∘ (x ⊗ v) ⟹ x ⊗ v`, sliding `v` through both crossings
with `move₂ x v` and `move₁ v x`, then cancelling them with `ν x y`. -/
abbrev nat₂L (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') : SetC A :=
  V (H (I (A.whiskerL x v)) (pack (ν x y).hom))
    (V (H (pack (A.move₁ v x).hom) (I (A.R x y)))
      (H (I (A.R y' x)) (pack (A.move₂ x v).hom)))

/-- `R y' x ∘ R x y' ∘ (x ⊗ v) ⟹ x ⊗ v`, cancelling with `ν x y'` directly. -/
abbrev nat₂R (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') : SetC A :=
  H (pack (ν x y').hom) (I (A.whiskerL x v))

/-- The syllepsis on the block `(x ⊗ y) , z`. -/
abbrev hex₁L (x y z : A.Obj) : SetC A := pack (ν (A.tensor x y) z).hom

/-- Split both block crossings, cancel the inner pair `R z x ∘ R x z`, then the
outer pair `R z y ∘ R y z`. -/
abbrev hex₁R (x y z : A.Obj) : SetC A :=
  V (L x (pack (ν y z).hom))
    (V (H (I (A.whiskerL x (A.R z y)))
        (H (Rop y (pack (ν x z).hom)) (I (A.whiskerL x (A.R y z)))))
      (H (pack (A.hex₂ z x y).hom) (pack (A.hex₁ x y z).hom)))

/-- The syllepsis on the block `x , (y ⊗ z)`. -/
abbrev hex₂L (x y z : A.Obj) : SetC A := pack (ν x (A.tensor y z)).hom

/-- Split both block crossings, cancel the inner pair `R z x ∘ R x z`, then the
outer pair `R y x ∘ R x y`. -/
abbrev hex₂R (x y z : A.Obj) : SetC A :=
  V (Rop z (pack (ν x y).hom))
    (V (H (I (A.whiskerR (A.R y x) z))
        (H (L y (pack (ν x z).hom)) (I (A.whiskerR (A.R x y) z))))
      (H (pack (A.hex₁ y z x).hom) (pack (A.hex₂ x y z).hom)))

/-- `R x y ∘ R y x ∘ R x y ⟹ R x y`, cancelling the first two crossings. -/
abbrev symL (x y : A.Obj) : SetC A := H (I (A.R x y)) (pack (ν x y).hom)

/-- `R x y ∘ R y x ∘ R x y ⟹ R x y`, cancelling the last two crossings. -/
abbrev symR (x y : A.Obj) : SetC A := H (pack (ν y x).hom) (I (A.R x y))

/-- The symmetry equation for one pair of objects. -/
abbrev SymAt (x y : A.Obj) : Prop := symL ν x y = symR ν x y
end Sides

section MapSides
variable {A B : Braided} (E : Comparison A B) (νA : SylFamily A) (νB : SylFamily B)

/-- `t ∘ R_B ∘ R_B ⟹ F(1) ∘ t`: carry both crossings across `t` with `b`,
compose them in the source, and cancel them with `F(ν_A)`. -/
abbrev mapL (x y : A.Obj) : SetC B :=
  V (H (pack (E.F.mapHom2 (νA x y).hom)) (I (E.t x y)))
    (V (H (pack (E.F.mapCompHom (A.R y x) (A.R x y))) (I (E.t x y)))
      (V (H (I (E.F.mapHom (A.R y x))) (pack (E.b x y).hom))
        (H (pack (E.b y x).hom) (I (B.R (E.F.mapObj x) (E.F.mapObj y))))))

/-- `t ∘ R_B ∘ R_B ⟹ F(1) ∘ t`: cancel with `ν_B`, then use `1 ⟹ F(1)`. -/
abbrev mapR (x y : A.Obj) : SetC B :=
  V (H (pack (E.F.mapIdHom (A.tensor x y))) (I (E.t x y)))
    (H (I (E.t x y)) (pack (νB (E.F.mapObj x) (E.F.mapObj y)).hom))
end MapSides
end Syl

/-! ## The structures -/

/-- **Sylleptic braided Gray-monoid** (Day–Street 1997; Crans 2000; Gurski 2011). -/
structure FullSylleptic extends FullBraided where
  /-- The syllepsis. -/
  ν : ∀ x y : toBraided.Obj, toBraided.homBicat.Iso2
    (toBraided.comp₁ (R y x) (R x y)) (toBraided.id₁ (toBraided.tensor x y))
  /-- `ν` is a modification in its first variable. -/
  ν_nat₁ : ∀ {x x' : toBraided.Obj} (u : toBraided.Hom x x') (y : toBraided.Obj),
    Syl.nat₁L ν u y = Syl.nat₁R ν u y
  /-- `ν` is a modification in its second variable. -/
  ν_nat₂ : ∀ (x : toBraided.Obj) {y y' : toBraided.Obj} (v : toBraided.Hom y y'),
    Syl.nat₂L ν x v = Syl.nat₂R ν x v
  /-- Left unit normalisation. -/
  ν_unitL : ∀ x : toBraided.Obj,
    toBraided.hom2Cat.IsEqToHom₂ (ν toBraided.unit x).hom
  /-- Right unit normalisation. -/
  ν_unitR : ∀ x : toBraided.Obj,
    toBraided.hom2Cat.IsEqToHom₂ (ν x toBraided.unit).hom
  /-- First syllepsis hexagon, on `ν (x ⊗ y) z`. -/
  syl_hex₁ : ∀ x y z : toBraided.Obj, Syl.hex₁L ν x y z = Syl.hex₁R ν x y z
  /-- Second syllepsis hexagon, on `ν x (y ⊗ z)`. -/
  syl_hex₂ : ∀ x y z : toBraided.Obj, Syl.hex₂L ν x y z = Syl.hex₂R ν x y z

/-- **Symmetric braided Gray-monoid** (Crans 2000, §6; Gurski 2011, Def. 2.3):
the two ways of cancelling in `R x y ∘ R y x ∘ R x y` agree. -/
structure FullSymmetric extends FullSylleptic where
  sym_law : ∀ x y : toBraided.Obj, Syl.symL ν x y = Syl.symR ν x y

/-- A sharp doubly degenerate Crans 4-tas with a syllepsis. -/
structure SyllepticCrans4Tas extends FullCrans4Tas, FullSylleptic

/-- A sharp doubly degenerate Crans 4-tas with a symmetry. -/
structure SymmetricCrans4Tas extends FullCrans4Tas, FullSymmetric

def SymmetricCrans4Tas.toSyllepticCrans4Tas (C : SymmetricCrans4Tas) :
    SyllepticCrans4Tas where
  toFullCrans4Tas := C.toFullCrans4Tas
  ν := C.ν
  ν_nat₁ := C.ν_nat₁
  ν_nat₂ := C.ν_nat₂
  ν_unitL := C.ν_unitL
  ν_unitR := C.ν_unitR
  syl_hex₁ := C.syl_hex₁
  syl_hex₂ := C.syl_hex₂

/-- **Sylleptic braided monoidal biequivalence** (Gurski 2011; Schommer-Pries 2011):
a `NaturalFullBiequiv` whose braiding comparison `b` carries `ν_A` to `ν_B`. -/
structure SyllepticFullBiequiv (A B : FullSylleptic)
    extends NaturalFullBiequiv A.toFullBraided B.toFullBraided where
  b_syl : ∀ x y : A.Obj,
    Syl.mapL toComparison A.ν x y = Syl.mapR toComparison B.ν x y

/-- Both orientations of a sylleptic biequivalence on one sharp 4-tas. -/
structure SyllepticTwoSided (D : FullSylleptic) (C : SyllepticCrans4Tas) where
  out : SyllepticFullBiequiv C.toFullSylleptic D
  into : SyllepticFullBiequiv D C.toFullSylleptic
  out_eq : out.toComparison.F = into.toComparison.inv
  into_eq : into.toComparison.F = out.toComparison.inv

/-- Forget the syllepsis. -/
def SyllepticTwoSided.toNaturalTwoSided {D : FullSylleptic} {C : SyllepticCrans4Tas}
    (h : SyllepticTwoSided D C) : NaturalTwoSided D.toFullBraided C.toFullCrans4Tas where
  out := h.out.toNaturalFullBiequiv
  into := h.into.toNaturalFullBiequiv
  out_eq := h.out_eq
  into_eq := h.into_eq

/-- Both orientations of a symmetric biequivalence. Symmetry is a property of
the syllepsis, so a symmetric biequivalence is a sylleptic one. -/
structure SymmetricTwoSided (D : FullSymmetric) (C : SymmetricCrans4Tas) where
  out : SyllepticFullBiequiv C.toFullSymmetric.toFullSylleptic D.toFullSylleptic
  into : SyllepticFullBiequiv D.toFullSylleptic C.toFullSymmetric.toFullSylleptic
  out_eq : out.toComparison.F = into.toComparison.inv
  into_eq : into.toComparison.F = out.toComparison.inv

/-! ## Non-vacuity

`A`, `B`, the comparison `E` and the families `ν` are arbitrary: none of the
equations above is assumed. -/
section Inhabited
open Boundary
variable {A B : Braided}

theorem arr_splitFirst (A : Braided) (x y z : A.Obj) :
    arr (A.splitFirst A.R x y z) =
      comp (arr (A.whiskerR (A.R x z) y)) (arr (A.whiskerL x (A.R y z))) := by
  refine (cast_comp _ _).trans ((arr_comp _ _).trans (congrArg (comp _) ?_))
  exact (cast_comp _ _).trans (comp_cast _ _)

theorem arr_splitSecond (A : Braided) (x y z : A.Obj) :
    arr (A.splitSecond A.R x y z) =
      comp (arr (A.whiskerL y (A.R x z))) (arr (A.whiskerR (A.R x y) z)) := by
  refine (cast_comp _ _).trans ((arr_comp _ _).trans (congrArg (comp _) ?_))
  exact (cast_comp _ _).trans (comp_cast _ _)

theorem arr_id_cast {x y : A.Obj} (e : x = y) :
    arr (A.id₁ x) = arr (A.id₁ y) := by cases e; rfl

section Source
variable (ν : SylFamily A)

theorem cell_ν (x y : A.Obj) :
    Cell (pack (ν x y).hom) (A.tensor x y) (A.tensor x y)
      (comp (arr (A.R y x)) (arr (A.R x y))) (arr (A.id₁ (A.tensor x y))) :=
  (Cell.ofPack _).bound (arr_comp _ _) rfl

theorem cell_move₁ {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj) :
    Cell (pack (A.move₁ u y).hom) (A.tensor x y) (A.tensor y x')
      (comp (arr (A.R x' y)) (arr (A.whiskerR u y)))
      (comp (arr (A.whiskerL y u)) (arr (A.R x y))) :=
  (Cell.ofPack _).bound (arr_comp _ _) (arr_comp _ _)

theorem cell_move₂ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') :
    Cell (pack (A.move₂ x v).hom) (A.tensor x y) (A.tensor y' x)
      (comp (arr (A.R x y')) (arr (A.whiskerL x v)))
      (comp (arr (A.whiskerR v x)) (arr (A.R x y))) :=
  (Cell.ofPack _).bound (arr_comp _ _) (arr_comp _ _)

theorem cell_Lν (a x y : A.Obj) :
    Cell (L a (pack (ν x y).hom)) (A.tensor a (A.tensor x y)) (A.tensor a (A.tensor x y))
      (comp (arr (A.whiskerL a (A.R y x))) (arr (A.whiskerL a (A.R x y))))
      (arr (A.id₁ (A.tensor a (A.tensor x y)))) :=
  (Cell.left a _).bound (arr_Lcomp _ _ _) (congrArg arr (A.G.whiskerL₂_id _ _))

theorem cell_Rν (x y c : A.Obj) :
    Cell (Rop c (pack (ν x y).hom)) (A.tensor (A.tensor x y) c) (A.tensor (A.tensor x y) c)
      (comp (arr (A.whiskerR (A.R y x) c)) (arr (A.whiskerR (A.R x y) c)))
      (arr (A.id₁ (A.tensor (A.tensor x y) c))) :=
  (Cell.right c _).bound (arr_Rcomp _ _ _) (congrArg arr (A.G.whiskerR₂_id _ _))

theorem ν_nat₁_meaningful {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj) :
    Meaningful (Syl.nat₁L ν u y) (Syl.nat₁R ν u y) := by
  have a := (Cell.ofI (A.R y x')).horiz (cell_move₁ u y)
  have b := (cell_move₂ y u).horiz (Cell.ofI (A.R x y))
  have c := (Cell.ofI (A.whiskerR u y)).horiz (cell_ν ν x y)
  have l := c.vert ((b.bound (comp_assoc _ _ _) (comp_assoc _ _ _)).vert a)
  have r := (cell_ν ν x' y).horiz (Cell.ofI (A.whiskerR u y))
  exact Meaningful.ofCells (l.bound rfl (comp_id _ rfl))
    (r.bound (comp_assoc _ _ _) (id_comp _ rfl))

theorem ν_nat₂_meaningful (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') :
    Meaningful (Syl.nat₂L ν x v) (Syl.nat₂R ν x v) := by
  have a := (Cell.ofI (A.R y' x)).horiz (cell_move₂ x v)
  have b := (cell_move₁ v x).horiz (Cell.ofI (A.R x y))
  have c := (Cell.ofI (A.whiskerL x v)).horiz (cell_ν ν x y)
  have l := c.vert ((b.bound (comp_assoc _ _ _) (comp_assoc _ _ _)).vert a)
  have r := (cell_ν ν x y').horiz (Cell.ofI (A.whiskerL x v))
  exact Meaningful.ofCells (l.bound rfl (comp_id _ rfl))
    (r.bound (comp_assoc _ _ _) (id_comp _ rfl))

theorem syl_hex₁_meaningful (x y z : A.Obj) :
    Meaningful (Syl.hex₁L ν x y z) (Syl.hex₁R ν x y z) := by
  have a := (Cell.ofPack (A.hex₂ z x y).hom).horiz (Cell.ofPack (A.hex₁ x y z).hom)
  have b := (Cell.ofI (A.whiskerL x (A.R z y))).horiz
    (((cell_Rν ν x z y).cast (A.G.assoc₁ x z y) (A.G.assoc₁ x z y)).horiz
      (Cell.ofI (A.whiskerL x (A.R y z))))
  have c := cell_Lν ν x y z
  have r := c.vert ((b.bound rfl (congrArg (comp _) (id_comp _ (A.G.assoc₁ x z y)))).vert
    ((a.cast (A.G.assoc₁ x y z) (A.G.assoc₁ x y z)).bound rfl
      (by rw [arr_splitFirst, arr_splitSecond, comp_assoc, comp_assoc])))
  exact Meaningful.ofCells (cell_ν ν (A.tensor x y) z)
    ((r.cast (A.G.assoc₁ x y z).symm (A.G.assoc₁ x y z).symm).bound rfl
      (arr_id_cast (A.G.assoc₁ x y z).symm))

theorem syl_hex₂_meaningful (x y z : A.Obj) :
    Meaningful (Syl.hex₂L ν x y z) (Syl.hex₂R ν x y z) := by
  have a := (Cell.ofPack (A.hex₁ y z x).hom).horiz (Cell.ofPack (A.hex₂ x y z).hom)
  have b := (Cell.ofI (A.whiskerR (A.R y x) z)).horiz
    (((cell_Lν ν y x z).cast (A.G.assoc₁ y x z).symm (A.G.assoc₁ y x z).symm).horiz
      (Cell.ofI (A.whiskerR (A.R x y) z)))
  have c := cell_Rν ν x y z
  have r := c.vert ((b.bound rfl
      (congrArg (comp _) (id_comp _ (A.G.assoc₁ y x z).symm))).vert
    ((a.cast (A.G.assoc₁ x y z).symm (A.G.assoc₁ x y z).symm).bound rfl
      (by rw [arr_splitFirst, arr_splitSecond, comp_assoc, comp_assoc])))
  exact Meaningful.ofCells (cell_ν ν x (A.tensor y z))
    ((r.cast (A.G.assoc₁ x y z) (A.G.assoc₁ x y z)).bound rfl
      (arr_id_cast (A.G.assoc₁ x y z)))

theorem sym_law_meaningful (x y : A.Obj) :
    Meaningful (Syl.symL ν x y) (Syl.symR ν x y) := by
  have l := (Cell.ofI (A.R x y)).horiz (cell_ν ν x y)
  have r := (cell_ν ν y x).horiz (Cell.ofI (A.R x y))
  exact Meaningful.ofCells (l.bound rfl (comp_id _ rfl))
    (r.bound (comp_assoc _ _ _) (id_comp _ rfl))
end Source

section Map
variable (E : Comparison A B)

theorem cell_b (x y : A.Obj) :
    Cell (pack (E.b x y).hom) (B.tensor (E.F.mapObj x) (E.F.mapObj y))
      (E.F.mapObj (A.tensor y x))
      (comp (arr (E.t y x)) (arr (B.R (E.F.mapObj x) (E.F.mapObj y))))
      (comp (arr (M := B.toGrayMonoid) (E.F.mapHom (A.R x y))) (arr (E.t x y))) :=
  (Cell.ofPack _).bound (arr_comp _ _) (arr_comp _ _)

theorem cell_mapComp {x y z : A.Obj} (g : A.Hom y z) (f : A.Hom x y) :
    Cell (pack (A := B) (E.F.mapCompHom g f)) (E.F.mapObj x) (E.F.mapObj z)
      (comp (arr (M := B.toGrayMonoid) (E.F.mapHom g))
        (arr (M := B.toGrayMonoid) (E.F.mapHom f)))
      (arr (M := B.toGrayMonoid) (E.F.mapHom (A.comp₁ g f))) :=
  (Cell.ofPack (B := B) _).bound (arr_comp _ _) rfl

variable (νA : SylFamily A) (νB : SylFamily B)

theorem b_syl_meaningful (x y : A.Obj) :
    Meaningful (Syl.mapL E νA x y) (Syl.mapR E νB x y) := by
  have a := (cell_b E y x).horiz (Cell.ofI (B.R (E.F.mapObj x) (E.F.mapObj y)))
  have b := (Cell.ofI (B := B) (E.F.mapHom (A.R y x))).horiz (cell_b E x y)
  have c := (cell_mapComp E (A.R y x) (A.R x y)).horiz (Cell.ofI (E.t x y))
  have d := (Cell.ofPack (B := B) (E.F.mapHom2 (νA x y).hom)).horiz (Cell.ofI (E.t x y))
  have l := d.vert (c.vert ((b.bound rfl (comp_assoc _ _ _).symm).vert
    (a.bound rfl (comp_assoc _ _ _))))
  have e := (Cell.ofI (E.t x y)).horiz (cell_ν νB (E.F.mapObj x) (E.F.mapObj y))
  have f := (Cell.ofPack (B := B) (E.F.mapIdHom (A.tensor x y))).horiz (Cell.ofI (E.t x y))
  have r := (f.bound (id_comp _ rfl) rfl).vert (e.bound rfl (comp_id _ rfl))
  exact Meaningful.ofCells l (r.bound (comp_assoc _ _ _).symm rfl)
end Map
end Inhabited

/-- For arbitrary data, both sides of each new equation inside one braided
Gray-monoid are inhabited singletons. None of the equations is assumed. -/
theorem syllepsis_inhabited {A : Braided} (ν : SylFamily A) :
    (∀ {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj),
      Boundary.Singleton (Syl.nat₁L ν u y) ∧ Boundary.Singleton (Syl.nat₁R ν u y)) ∧
    (∀ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y'),
      Boundary.Singleton (Syl.nat₂L ν x v) ∧ Boundary.Singleton (Syl.nat₂R ν x v)) ∧
    (∀ x y z : A.Obj,
      Boundary.Singleton (Syl.hex₁L ν x y z) ∧ Boundary.Singleton (Syl.hex₁R ν x y z)) ∧
    (∀ x y z : A.Obj,
      Boundary.Singleton (Syl.hex₂L ν x y z) ∧ Boundary.Singleton (Syl.hex₂R ν x y z)) ∧
    (∀ x y : A.Obj,
      Boundary.Singleton (Syl.symL ν x y) ∧ Boundary.Singleton (Syl.symR ν x y)) :=
  ⟨fun u y => ⟨(ν_nat₁_meaningful ν u y).left, (ν_nat₁_meaningful ν u y).right⟩,
   fun x _ _ v => ⟨(ν_nat₂_meaningful ν x v).left, (ν_nat₂_meaningful ν x v).right⟩,
   fun x y z => ⟨(syl_hex₁_meaningful ν x y z).left, (syl_hex₁_meaningful ν x y z).right⟩,
   fun x y z => ⟨(syl_hex₂_meaningful ν x y z).left, (syl_hex₂_meaningful ν x y z).right⟩,
   fun x y => ⟨(sym_law_meaningful ν x y).left, (sym_law_meaningful ν x y).right⟩⟩

/-- For an arbitrary comparison and arbitrary families on both ends, both sides
of `b_syl` are inhabited singletons. -/
theorem b_syl_inhabited {A B : Braided} (E : Comparison A B)
    (νA : SylFamily A) (νB : SylFamily B) (x y : A.Obj) :
    Boundary.Singleton (Syl.mapL E νA x y) ∧ Boundary.Singleton (Syl.mapR E νB x y) :=
  ⟨(b_syl_meaningful E νA νB x y).left, (b_syl_meaningful E νA νB x y).right⟩

#print axioms FullSylleptic
#print axioms FullSymmetric
#print axioms SyllepticCrans4Tas
#print axioms SymmetricCrans4Tas
#print axioms SyllepticFullBiequiv
#print axioms SyllepticTwoSided
#print axioms SymmetricTwoSided
#print axioms ν_nat₁_meaningful
#print axioms ν_nat₂_meaningful
#print axioms syl_hex₁_meaningful
#print axioms syl_hex₂_meaningful
#print axioms sym_law_meaningful
#print axioms b_syl_meaningful
#print axioms syllepsis_inhabited
#print axioms b_syl_inhabited

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
