import DrinfeldMor

/-!
# The Drinfeld centre of a Gray-monoid

`centerGray M` is a Gray-monoid. Its objects are half-braidings, its 1-cells are the
1-cells of `M` with a modification `cell`, and its 2-cells are the 2-cells of `M` that are
compatible with `cell`. A 2-cell is a 2-cell of `M` with a property, so all equations
between 2-cells follow from those of `M`. The equations between objects and between
1-cells also concern the additional data, and are proved here.
-/
namespace TriDHTT.CransPowers.Adjoint.Drinfeld
open Bridge Transport Transport.Pasting Transport.NormCoh
open Transport.Raw (SetC Box V H L pack I inj pv ph pl)
open Ctx (arr)
set_option autoImplicit false

variable {M : GrayMonoid}

/-! ## Operations on 2-cells -/
namespace Two
variable {X Y Z W : Obj M}

def id₂ (f : Mor X Y) : Two f f := ⟨M.id₂ f.hom, fun y => by dslide⟩

def vcomp {f g h : Mor X Y} (β : Two g h) (α : Two f g) : Two f h :=
  ⟨M.vcomp β.val α.val, fun y => by dslide [β.fitsT y, α.fitsT y]⟩

def hcomp {g g' : Mor Y Z} {f f' : Mor X Y} (β : Two g g') (α : Two f f') :
    Two (g.comp f) (g'.comp f') :=
  ⟨M.hcomp β.val α.val, fun y => by
    dslide [β.fitsT y, α.fitsT y] using Mor.comp, tr, lay, eqI, mkI⟩

/-- An inverse in `M` of a 2-cell of the centre is a 2-cell of the centre. -/
theorem fits_inv {f g : Mor X Y} (α : Two f g) (β : M.Hom2 g.hom f.hom)
    (p : M.vcomp β α.val = M.id₂ f.hom) (q : M.vcomp α.val β = M.id₂ g.hom) : Fits g f β := by
  intro y
  let i : Iso f.hom g.hom := ⟨α.val, β, p, q⟩
  have k : M.vcomp (M.hcomp (M.whiskerL2 y i.hom) (M.id₂ (X.half.R y))) (f.cell y).hom =
      M.vcomp (g.cell y).hom (M.hcomp (M.id₂ (Y.half.R y)) (M.whiskerR2 i.hom y)) := α.fits y
  change M.vcomp (M.whiskerR₁ (M.whiskerL2 y i.inv) (X.half.R y)) (g.cell y).hom =
    M.vcomp (f.cell y).hom (M.whiskerL₁ (Y.half.R y) (M.whiskerR2 i.inv y))
  clear_value i
  dslide [k]

/-- `X ⊗ α`. -/
def left (X : Obj M) {f g : Mor Y Z} (α : Two f g) : Two (f.left X) (g.left X) :=
  ⟨M.whiskerL2 X.obj α.val, fun y => by
    dslide [α.fitsT y, inter_nat (M.id₂ (X.half.R y)) α.val]
      using Mor.left, tensObj, Ten.half, Ten.R, tr, lay, eqI, mkI, oL, oR, it⟩

/-- `α ⊗ Z`. -/
def right {f g : Mor X Y} (α : Two f g) (Z : Obj M) : Two (f.right Z) (g.right Z) :=
  ⟨M.whiskerR2 α.val Z.obj, fun y => by
    dslide [α.fitsT y, interInv_nat α.val (M.id₂ (Z.half.R y))]
      using Mor.right, tensObj, Ten.half, Ten.R, tr, lay, eqI, mkI, oL, oR, it, sy⟩

/-- The Gray interchanger of the centre. -/
def inter (f : Mor X Y) (g : Mor Z W) :
    Two ((f.right W).comp (g.left X)) ((g.left Y).comp (f.right Z)) :=
  ⟨M.inter f.hom g.hom, fun y => by
    dslide [inter_nat (f.cell y).hom (M.id₂ g.hom), inter_nat (M.id₂ f.hom) (g.cell y).hom]
      using Mor.comp, Mor.left, Mor.right, tensObj, Ten.half, Ten.R, tr, lay, eqI, mkI, oL, oR, it, sy⟩

def interInv (f : Mor X Y) (g : Mor Z W) :
    Two ((g.left Y).comp (f.right Z)) ((f.right W).comp (g.left X)) :=
  ⟨M.interInv f.hom g.hom, fits_inv (inter f g) _ (M.G.inter_inv_comp _ _) (M.G.inter_comp_inv _ _)⟩
end Two

/-! ## The strict 2-category of objects, 1-cells and 2-cells -/

/-- The data of the 2-category and the laws without casts. -/
abbrev coreCat (M : GrayMonoid) : Strict2CatCore where
  Obj := Obj M
  Hom := Mor
  Hom2 := Two
  id₁ := Mor.one
  comp₁ := Mor.comp
  id_comp₁ f := Mor.ext_pack (M.hom2Cat.id_comp₁ f.hom) fun y => by
    dslide using Mor.comp, Mor.one, tr, lay, eqI, mkI
  comp₁_id f := Mor.ext_pack (M.hom2Cat.comp₁_id f.hom) fun y => by
    dslide using Mor.comp, Mor.one, tr, lay, eqI, mkI
  assoc₁ h g f := Mor.ext_pack (M.hom2Cat.assoc₁ h.hom g.hom f.hom) fun y => by
    dslide using Mor.comp, tr, lay, eqI, mkI
  id₂ := Two.id₂
  vcomp := Two.vcomp
  id_vcomp α := Two.ext (M.hom2Cat.id_vcomp α.val)
  vcomp_id α := Two.ext (M.hom2Cat.vcomp_id α.val)
  vcomp_assoc γ β α := Two.ext (M.hom2Cat.vcomp_assoc γ.val β.val α.val)
  hcomp := Two.hcomp
  hcomp_id g f := Two.ext (M.hom2Cat.hcomp_id g.hom f.hom)
  interchange b₂ b₁ a₂ a₁ := Two.ext (M.hom2Cat.interchange b₂.val b₁.val a₂.val a₁.val)

section Casts
variable {X Y : Obj M}

theorem cast_val {f g : Mor X Y} (h : f = g) :
    ((coreCat M).eqToHom₂ (f := X) (g := Y) h : Two f g).val = M.eqToHom₂ (congrArg Mor.hom h) := by
  cases h; rfl
theorem cast_hom (h : X = Y) :
    ((coreCat M).eqToHom₁ h : Mor X Y).hom = M.eqToHom₁ (congrArg Obj.obj h) := by cases h; rfl
/-- The cell of a cast is an identity. -/
theorem cast_cell (h : X = Y) (y : M.Obj) :
    pack (A := M) (((coreCat M).eqToHom₁ h : Mor X Y).cell y).hom = I (X.half.R y) := by
  cases h
  change pack (M.eqToHom₂ _) = _
  refine (pack_eq_I (M := M) _).trans ?_
  exact congrArg (I (A := M)) ((congrArg (M.comp₁ _) (homR_id _ _)).trans (hom_comp_id _))
end Casts

/-- The 2-category underlying the centre. -/
abbrev homCat (M : GrayMonoid) : Strict2Cat where
  toStrict2CatCore := coreCat M
  id_hcomp {X Y f g} α := Two.ext (by
    change M.vcomp ((coreCat M).eqToHom₂ _ : Two _ _).val _ = M.vcomp _ ((coreCat M).eqToHom₂ _ : Two _ _).val
    rw [cast_val, cast_val]; exact M.hom2Cat.id_hcomp α.val)
  hcomp_id_right {X Y f g} α := Two.ext (by
    change M.vcomp ((coreCat M).eqToHom₂ _ : Two _ _).val _ = M.vcomp _ ((coreCat M).eqToHom₂ _ : Two _ _).val
    rw [cast_val, cast_val]; exact M.hom2Cat.hcomp_id_right α.val)
  hcomp_assoc c b a := Two.ext (by
    change M.vcomp ((coreCat M).eqToHom₂ _ : Two _ _).val _ = M.vcomp _ ((coreCat M).eqToHom₂ _ : Two _ _).val
    rw [cast_val, cast_val]; exact M.hom2Cat.hcomp_assoc c.val b.val a.val)

/-! ## Removing casts from the Gray laws -/
section CastLaws
variable {X Y X' Y' : Obj M}

/-- A law between 1-cells that holds up to casts of the endpoints. -/
theorem mor_law (hx : X = X') (hy : Y = Y') (f : Mor X Y) (g : Mor X' Y')
    (h : arr f.hom = arr g.hom) (k : ∀ y, pack (A := M) (f.cell y).hom = pack (g.cell y).hom) :
    (homCat M).comp₁ ((homCat M).eqToHom₁ hy) f = (homCat M).comp₁ g ((homCat M).eqToHom₁ hx) := by
  cases hx; cases hy
  exact ((homCat M).id_comp₁ f).trans ((Mor.ext_pack (arr_inj h) k).trans
    ((homCat M).comp₁_id g).symm)

theorem val_cast_left {f g h : Mor X Y} (e : g = h) (α : Two f g) :
    pack ((homCat M).vcomp ((homCat M).eqToHom₂ (f := X) (g := Y) e) α : Two f h).val = pack α.val := by
  cases e; exact congrArg pack (M.hom2Cat.id_vcomp α.val)
theorem val_cast_right {f g h : Mor X Y} (e : f = g) (α : Two g h) :
    pack ((homCat M).vcomp α ((homCat M).eqToHom₂ (f := X) (g := Y) e) : Two f h).val = pack α.val := by
  cases e; exact congrArg pack (M.hom2Cat.vcomp_id α.val)
theorem val_cast {f g : Mor X Y} (e : f = g) :
    pack ((homCat M).eqToHom₂ (f := X) (g := Y) e : Two f g).val = I f.hom := by cases e; rfl

theorem pack_ext {f g : Mor X Y} {α β : Two f g} (h : pack α.val = pack β.val) : α = β :=
  Two.ext (inj h)

/-- The shape of axioms G5 and G6. -/
theorem val_five {f₀ f₁ f₂ f₃ f₄ f₅ : Mor X Y} (e₁ : f₀ = f₁) (α : Two f₁ f₂) (e₂ : f₂ = f₃)
    (β : Two f₃ f₄) (e₃ : f₄ = f₅) (γ : Two f₀ f₅)
    (h : pack γ.val = V (pack β.val) (pack α.val)) :
    γ = (homCat M).vcomp ((homCat M).eqToHom₂ (f := X) (g := Y) e₃) ((homCat M).vcomp β
      ((homCat M).vcomp ((homCat M).eqToHom₂ (f := X) (g := Y) e₂) ((homCat M).vcomp α
        ((homCat M).eqToHom₂ (f := X) (g := Y) e₁)))) := by
  refine pack_ext (h.trans ?_)
  refine Eq.symm ((val_cast_left e₃ _).trans ((pv _ _).trans ?_))
  exact congrArg (V (pack β.val)) ((val_cast_left e₂ _).trans (val_cast_right e₁ α))

theorem inter_two_left {x y z a b : M.Obj} (q : M.Hom y z) (p : M.Hom x y) (v : M.Hom a b) :
    pack (M.inter (M.comp₁ q p) v) =
      V (pack (M.hcomp (M.inter q v) (M.id₂ (M.whiskerR p a))))
        (pack (M.hcomp (M.id₂ (M.whiskerR q b)) (M.inter p v))) := by dslide
theorem inter_two_right {x y a b c : M.Obj} (u : M.Hom x y) (q : M.Hom b c) (p : M.Hom a b) :
    pack (M.inter u (M.comp₁ q p)) =
      V (pack (M.hcomp (M.id₂ (M.whiskerL y q)) (M.inter u p)))
        (pack (M.hcomp (M.inter u q) (M.id₂ (M.whiskerL x p)))) := by dslide

/-- The shape of axioms G3 and G4. -/
theorem val_plain {f g h : Mor X Y} (e : g = h) (e' : f = h) (α : Two f g)
    (k : pack α.val = I h.hom) :
    (homCat M).vcomp ((homCat M).eqToHom₂ (f := X) (g := Y) e) α =
      (homCat M).eqToHom₂ (f := X) (g := Y) e' :=
  pack_ext ((val_cast_left e α).trans (k.trans ((val_cast e').trans (by rw [e'])).symm))

/-- A law between 2-cells that holds up to casts of the 1-cells. -/
theorem two_law {f g f' g' : Mor X Y} (e : g = g') (e' : f = f') (α : Two f g) (β : Two f' g')
    (h : pack α.val = pack β.val) :
    (homCat M).vcomp ((homCat M).eqToHom₂ (f := X) (g := Y) e) α =
      (homCat M).vcomp β ((homCat M).eqToHom₂ (f := X) (g := Y) e') :=
  pack_ext ((val_cast_left e α).trans (h.trans (val_cast_right e' β).symm))

/-- A law between 2-cells that holds up to casts of the objects. -/
theorem gray_law (hx : X = X') (hy : Y = Y') {f g : Mor X Y} {f' g' : Mor X' Y'}
    (e : (homCat M).comp₁ ((homCat M).eqToHom₁ hy) g = (homCat M).comp₁ g' ((homCat M).eqToHom₁ hx))
    (e' : (homCat M).comp₁ ((homCat M).eqToHom₁ hy) f = (homCat M).comp₁ f' ((homCat M).eqToHom₁ hx))
    (α : Two f g) (β : Two f' g') (h : pack α.val = pack β.val) :
    (homCat M).vcomp ((homCat M).eqToHom₂ e) ((homCat M).whiskerL ((homCat M).eqToHom₁ hy) α) =
      (homCat M).vcomp ((homCat M).whiskerR β ((homCat M).eqToHom₁ hx)) ((homCat M).eqToHom₂ e') := by
  cases hx; cases hy
  refine two_law e e' _ _ ?_
  exact ((ph _ _).trans (Raw.post_id (A := M) α.val)).trans
    (h.trans ((ph _ _).trans (Raw.pre_id (A := M) β.val)).symm)
end CastLaws

/-! ## The Gray-category -/

/-- The underlying sesquicategory. It has one object. -/
abbrev centerCore (M : GrayMonoid) : GrayCore where
  Obj := Unit
  hom _ _ := homCat M
  id₁ _ := unitObj M
  comp₁ := tensObj
  id_comp₁ := unit_tens
  comp₁_id := tens_unit
  assoc₁ := tens_assoc
  whiskerL₂ g _ _ α := Mor.left α g
  whiskerR₂ β f := Mor.right β f
  whiskerL₃ g _ _ _ _ α := Two.left g α
  whiskerR₃ β f := Two.right β f
  whiskerL₂_id g f := Mor.ext_pack (M.G.whiskerL₂_id g.obj f.obj) fun y => by
    dslide using Mor.left, Mor.one, tensObj, Ten.half, Ten.R, tr, lay, eqI, mkI, oL, oR, it
  whiskerL₂_comp g _ _ _ α β := Mor.ext_pack (M.G.whiskerL₂_comp g.obj α.hom β.hom) fun y => by
    dslide using Mor.left, Mor.comp, tensObj, Ten.half, Ten.R, tr, lay, eqI, mkI, oL, oR, it
  whiskerL₃_id g _ _ α := Two.ext (M.G.whiskerL₃_id g.obj α.hom)
  whiskerL₃_vcomp g _ _ _ _ _ β α := Two.ext (M.G.whiskerL₃_vcomp g.obj β.val α.val)
  whiskerL₃_hcomp g _ _ _ _ _ _ _ β α := two_law _ _ _ _ (oL_hcomp (M := M) g.obj β.val α.val)
  whiskerR₂_id g f := Mor.ext_pack (M.G.whiskerR₂_id g.obj f.obj) fun y => by
    dslide using Mor.right, Mor.one, tensObj, Ten.half, Ten.R, tr, lay, eqI, mkI, oL, oR, it, sy
  whiskerR₂_comp α β f := Mor.ext_pack (M.G.whiskerR₂_comp α.hom β.hom f.obj) fun y => by
    dslide using Mor.right, Mor.comp, tensObj, Ten.half, Ten.R, tr, lay, eqI, mkI, oL, oR, it, sy
  whiskerR₃_id α f := Two.ext (M.G.whiskerR₃_id α.hom f.obj)
  whiskerR₃_vcomp β α f := Two.ext (M.G.whiskerR₃_vcomp β.val α.val f.obj)
  whiskerR₃_hcomp β α f := two_law _ _ _ _ (oR_hcomp (M := M) β.val α.val f.obj)
  id_whiskerL₂ α := mor_law _ _ _ _ (Ctx.L_unit α.hom) fun y => by
    dslide using Mor.left, unitObj, tensObj, Ten.half, One.half, Ten.R, One.R, tr, lay, eqI, mkI, oL, oR, it
  whiskerR_id₂ β := mor_law _ _ _ _ (Ctx.R_unit β.hom) fun y => by
    dslide using Mor.right, unitObj, tensObj, Ten.half, One.half, Ten.R, One.R, tr, lay, eqI, mkI, oL, oR, it, sy
  comp_whiskerL₂ h g _ _ α := mor_law _ _ _ _ (Ctx.L_L h.obj g.obj α.hom).symm fun y => by
    dslide using Mor.left, tensObj, Ten.half, Ten.R, tr, lay, eqI, mkI, oL, oR, it
  whiskerR_comp₂ γ g f := mor_law _ _ _ _ (Ctx.R_R γ.hom g.obj f.obj) fun y => by
    dslide using Mor.right, tensObj, Ten.half, Ten.R, tr, lay, eqI, mkI, oL, oR, it, sy
  whisker_mid₂ h _ _ β f := mor_law _ _ _ _ (Ctx.R_L h.obj β.hom f.obj) fun y => by
    dslide using Mor.left, Mor.right, tensObj, Ten.half, Ten.R, tr, lay, eqI, mkI, oL, oR, it, sy
  id_whiskerL₃ α := gray_law _ _ _ _ _ _ (oL_unit (M := M) α.val)
  whiskerR_id₃ β := gray_law _ _ _ _ _ _ (oR_unit (M := M) β.val)
  comp_whiskerL₃ h g _ _ _ _ α := gray_law _ _ _ _ _ _ (oL_L (M := M) h.obj g.obj α.val).symm
  whiskerR_comp₃ γ g f := gray_law _ _ _ _ _ _ (oR_R (M := M) γ.val g.obj f.obj)
  whisker_mid₃ h _ _ _ _ β f := gray_law _ _ _ _ _ _ (oR_L (M := M) h.obj β.val f.obj)

/-- The Gray-category of the centre, with one object and all interchanger axioms. -/
abbrev centerCat (M : GrayMonoid) : GrayCategory where
  toGrayCore := centerCore M
  inter := Two.inter
  interInv := Two.interInv
  inter_inv_comp β α := Two.ext (M.G.inter_inv_comp β.hom α.hom)
  inter_comp_inv β α := Two.ext (M.G.inter_comp_inv β.hom α.hom)
  inter_natural Ψ Φ := Two.ext (M.G.inter_natural Ψ.val Φ.val)
  inter_id_left g _ _ α := val_plain _ _ _ (Raw.unitL (A := M) g.obj α.hom)
  inter_id_right β f := val_plain _ _ _ (Raw.unitR (A := M) β.hom f.obj)
  inter_comp_left β₂ β₁ α := val_five _ _ _ _ _ _ (inter_two_left (M := M) β₂.hom β₁.hom α.hom)
  inter_comp_right β α₂ α₁ := val_five _ _ _ _ _ _ (inter_two_right (M := M) β.hom α₂.hom α₁.hom)
  inter_whiskerL h _ _ _ _ β α := gray_law _ _ _ _ _ _ (inter_wL (M := M) h.obj β.hom α.hom)
  inter_whiskerR β α e := gray_law _ _ _ _ _ _ (inter_wR (M := M) β.hom α.hom e.obj).symm
  inter_whiskerMid γ g _ _ α := gray_law _ _ _ _ _ _ (inter_wM (M := M) γ.hom g.obj α.hom)

/-- **The Drinfeld centre `Z(M)` as a Gray-monoid.** -/
abbrev centerGray (M : GrayMonoid) : GrayMonoid := ⟨centerCat M, ()⟩
end TriDHTT.CransPowers.Adjoint.Drinfeld
