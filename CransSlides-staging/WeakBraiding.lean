import CellPaths
import CellGrid

/-!
# Braiding by adjoint equivalences

The underlying tensor is Gray. The two expansions are the unit and the
inverse counit. Their compatibility is the triangle in expansion form.
The remaining braiding fields follow the local Bridge interface.
-/
namespace TriDHTT.CransPowers.Adjoint
open Bridge
set_option autoImplicit false

def Zigzag (M : GrayMonoid) {x y : M.Obj} (f : M.Hom x y) (g : M.Hom y x)
    (u : M.hom2Cat.Iso2 (M.id₁ x) (M.comp₁ g f))
    (v : M.hom2Cat.Iso2 (M.id₁ y) (M.comp₁ f g)) : Prop :=
  M.whiskerR₁ v.hom f =
    M.vcomp (M.eqToHom₂ (M.hom2Cat.assoc₁ f g f).symm)
      (M.vcomp (M.whiskerL₁ f u.hom)
        (M.eqToHom₂ ((M.hom2Cat.id_comp₁ f).trans (M.hom2Cat.comp₁_id f).symm)))

structure Braided extends GrayMonoid where
  R : ∀ x y : toGrayMonoid.Obj, toGrayMonoid.Hom (toGrayMonoid.tensor x y) (toGrayMonoid.tensor y x)
  S : ∀ x y : toGrayMonoid.Obj, toGrayMonoid.Hom (toGrayMonoid.tensor y x) (toGrayMonoid.tensor x y)
  cup : ∀ x y, toGrayMonoid.hom2Cat.Iso2 (toGrayMonoid.id₁ (toGrayMonoid.tensor x y))
    (toGrayMonoid.comp₁ (S x y) (R x y))
  capInv : ∀ x y, toGrayMonoid.hom2Cat.Iso2 (toGrayMonoid.id₁ (toGrayMonoid.tensor y x))
    (toGrayMonoid.comp₁ (R x y) (S x y))
  triangleR : ∀ x y, Zigzag toGrayMonoid (R x y) (S x y) (cup x y) (capInv x y)
  triangleS : ∀ x y, Zigzag toGrayMonoid (S x y) (R x y) (capInv x y) (cup x y)
  move₁ : ∀ {x x' : toGrayMonoid.Obj} (u : toGrayMonoid.Hom x x') (y : toGrayMonoid.Obj),
    toGrayMonoid.homBicat.Iso2
      (toGrayMonoid.comp₁ (R x' y) (toGrayMonoid.whiskerR u y))
      (toGrayMonoid.comp₁ (toGrayMonoid.whiskerL y u) (R x y))
  move₂ : ∀ (x : toGrayMonoid.Obj) {y y' : toGrayMonoid.Obj} (v : toGrayMonoid.Hom y y'),
    toGrayMonoid.homBicat.Iso2
      (toGrayMonoid.comp₁ (R x y') (toGrayMonoid.whiskerL x v))
      (toGrayMonoid.comp₁ (toGrayMonoid.whiskerR v x) (R x y))

  hex₁ : ∀ x y z : toGrayMonoid.Obj,
    toGrayMonoid.homBicat.Iso2 (R (toGrayMonoid.tensor x y) z) (toGrayMonoid.splitFirst R x y z)
  hex₂ : ∀ x y z : toGrayMonoid.Obj,
    toGrayMonoid.homBicat.Iso2 (R x (toGrayMonoid.tensor y z)) (toGrayMonoid.splitSecond R x y z)

  -- Unit laws for braiding
  R_unitL : ∀ x : toGrayMonoid.Obj,
    R toGrayMonoid.unit x = toGrayMonoid.eqToHom₁ ((G.id_comp₁ x).trans (G.comp₁_id x).symm)
  R_unitR : ∀ x : toGrayMonoid.Obj,
    R x toGrayMonoid.unit = toGrayMonoid.eqToHom₁ ((G.comp₁_id x).trans (G.id_comp₁ x).symm)

  -- Naturality of `move₁` and `move₂` on 2-cells
  move₁_nat2 : ∀ {x x' : toGrayMonoid.Obj} {u₁ u₂ : toGrayMonoid.Hom x x'}
    (α : toGrayMonoid.Hom2 u₁ u₂) (y : toGrayMonoid.Obj),
    toGrayMonoid.vcomp (toGrayMonoid.whiskerR₁ (toGrayMonoid.whiskerL2 y α) (R x y)) (move₁ u₁ y).hom =
      toGrayMonoid.vcomp (move₁ u₂ y).hom (toGrayMonoid.whiskerL₁ (R x' y) (toGrayMonoid.whiskerR2 α y))
  move₂_nat2 : ∀ (x : toGrayMonoid.Obj) {y y' : toGrayMonoid.Obj} {v₁ v₂ : toGrayMonoid.Hom y y'}
    (β : toGrayMonoid.Hom2 v₁ v₂),
    toGrayMonoid.vcomp (toGrayMonoid.whiskerR₁ (toGrayMonoid.whiskerR2 β x) (R x y)) (move₂ x v₁).hom =
      toGrayMonoid.vcomp (move₂ x v₂).hom (toGrayMonoid.whiskerL₁ (R x y') (toGrayMonoid.whiskerL2 x β))

  -- Functoriality of `move₁` and `move₂` on identities and composition
  move₁_id : ∀ x y : toGrayMonoid.Obj,
    toGrayMonoid.hom2Cat.IsEqToHom₂ (move₁ (toGrayMonoid.id₁ x) y).hom
  move₂_id : ∀ x y : toGrayMonoid.Obj,
    toGrayMonoid.hom2Cat.IsEqToHom₂ (move₂ x (toGrayMonoid.id₁ y)).hom
  move₁_comp : ∀ {x x' x'' : toGrayMonoid.Obj}
    (g : toGrayMonoid.Hom x' x'') (f : toGrayMonoid.Hom x x') (y : toGrayMonoid.Obj),
    toGrayMonoid.vcomp
        (toGrayMonoid.eqToHom₂
          ((congrArg (fun z => toGrayMonoid.comp₁ z (R x y)) (G.whiskerL₂_comp y g f)).trans
            (toGrayMonoid.hom2Cat.assoc₁ _ _ _)))
      (toGrayMonoid.vcomp (move₁ (toGrayMonoid.comp₁ g f) y).hom
        (toGrayMonoid.eqToHom₂
          ((toGrayMonoid.hom2Cat.assoc₁ (R x'' y) _ _).trans
            (congrArg (toGrayMonoid.comp₁ (R x'' y)) (G.whiskerR₂_comp g f y).symm)))) =
    toGrayMonoid.vcomp (toGrayMonoid.whiskerL₁ (toGrayMonoid.whiskerL y g) (move₁ f y).hom)
      (toGrayMonoid.vcomp (toGrayMonoid.eqToHom₂ (toGrayMonoid.hom2Cat.assoc₁ _ _ _))
        (toGrayMonoid.whiskerR₁ (move₁ g y).hom (toGrayMonoid.whiskerR f y)))
  move₂_comp : ∀ (x : toGrayMonoid.Obj) {y y' y'' : toGrayMonoid.Obj}
    (g : toGrayMonoid.Hom y' y'') (f : toGrayMonoid.Hom y y'),
    toGrayMonoid.vcomp
        (toGrayMonoid.eqToHom₂
          ((congrArg (fun z => toGrayMonoid.comp₁ z (R x y)) (G.whiskerR₂_comp g f x)).trans
            (toGrayMonoid.hom2Cat.assoc₁ _ _ _)))
      (toGrayMonoid.vcomp (move₂ x (toGrayMonoid.comp₁ g f)).hom
        (toGrayMonoid.eqToHom₂
          ((toGrayMonoid.hom2Cat.assoc₁ (R x y'') _ _).trans
            (congrArg (toGrayMonoid.comp₁ (R x y'')) (G.whiskerL₂_comp x g f).symm)))) =
    toGrayMonoid.vcomp (toGrayMonoid.whiskerL₁ (toGrayMonoid.whiskerR g x) (move₂ x f).hom)
      (toGrayMonoid.vcomp (toGrayMonoid.eqToHom₂ (toGrayMonoid.hom2Cat.assoc₁ _ _ _))
        (toGrayMonoid.whiskerR₁ (move₂ x g).hom (toGrayMonoid.whiskerL x f)))

  -- Braided interchange: sliding `u` and `v` past `R` in either order commutes with `inter`
  move_interchange : ∀ {x x' y y' : toGrayMonoid.Obj}
    (u : toGrayMonoid.Hom x x') (v : toGrayMonoid.Hom y y'),
    toGrayMonoid.vcomp (toGrayMonoid.whiskerR₁ (toGrayMonoid.inter v u) (R x y))
      (toGrayMonoid.vcomp (toGrayMonoid.eqToHom₂ (toGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)
        (toGrayMonoid.vcomp (toGrayMonoid.whiskerL₁ (toGrayMonoid.whiskerR v x') (move₁ u y).hom)
          (toGrayMonoid.vcomp (toGrayMonoid.eqToHom₂ (toGrayMonoid.hom2Cat.assoc₁ _ _ _))
            (toGrayMonoid.vcomp (toGrayMonoid.whiskerR₁ (move₂ x' v).hom (toGrayMonoid.whiskerR u y))
              (toGrayMonoid.vcomp (toGrayMonoid.eqToHom₂ (toGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)
                (toGrayMonoid.whiskerL₁ (R x' y') (toGrayMonoid.inter u v))))))) =
    toGrayMonoid.vcomp (toGrayMonoid.eqToHom₂ (toGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)
      (toGrayMonoid.vcomp (toGrayMonoid.whiskerL₁ (toGrayMonoid.whiskerL y' u) (move₂ x v).hom)
        (toGrayMonoid.vcomp (toGrayMonoid.eqToHom₂ (toGrayMonoid.hom2Cat.assoc₁ _ _ _))
          (toGrayMonoid.vcomp (toGrayMonoid.whiskerR₁ (move₁ u y').hom (toGrayMonoid.whiskerL x v))
            (toGrayMonoid.eqToHom₂ (toGrayMonoid.hom2Cat.assoc₁ _ _ _).symm))))

end TriDHTT.CransPowers.Adjoint
namespace TriDHTT.CransPowers.Adjoint.FreeBraid
open Bridge
set_option autoImplicit false
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
section Eval
open Bridge

variable (A : Braided)

/-- Fold a list of objects of `A` via `A.tensor` (right-associated, matching `Word.read id`). -/
def foldObj : List A.Obj → A.Obj
  | [] => A.unit
  | a :: t => A.tensor a (foldObj t)

theorem foldObj_append (x y : List A.Obj) :
    foldObj A (x ++ y) = A.tensor (foldObj A x) (foldObj A y) := by
  induction x with
  | nil => exact (A.G.id_comp₁ (foldObj A y)).symm
  | cons a x ih =>
    change A.tensor a (foldObj A (x ++ y)) = A.tensor (A.tensor a (foldObj A x)) (foldObj A y)
    rw [ih]
    exact (A.G.assoc₁ a (foldObj A x) (foldObj A y)).symm

/-- Reindexing an arrow of `A` along object equalities. -/
def reidxA {x x' y y' : A.Obj} (hx : x = x') (hy : y = y') (u : A.Hom x y) : A.Hom x' y' :=
  hx ▸ hy ▸ u

/-- Choice-free 1-cell evaluation of a single signed crossing `(i, inv)` on word `x`. -/
def evalStep : (i : Nat) → Bool → (x : List A.Obj) → A.Hom (foldObj A x) (foldObj A (swapAt i x))
  | _, _, [] => reidxA A rfl (by cases ‹Nat› <;> rfl) (A.id₁ A.unit)
  | _, _, [a] => reidxA A rfl (by cases ‹Nat› <;> rfl) (A.id₁ (A.tensor a A.unit))
  | 0, false, a :: b :: t =>
    reidxA A (A.G.assoc₁ a b (foldObj A t)) (A.G.assoc₁ b a (foldObj A t))
      (A.whiskerR (A.R a b) (foldObj A t))
  | 0, true, a :: b :: t =>
    reidxA A (A.G.assoc₁ a b (foldObj A t)) (A.G.assoc₁ b a (foldObj A t))
      (A.whiskerR (A.S b a) (foldObj A t))
  | i + 1, s, a :: b :: t =>
    A.whiskerL a (evalStep i s (b :: t))

/-- Choice-free 1-cell evaluation of any raw step word. -/
def evalWord : (w : List Step) → (x : List A.Obj) → A.Hom (foldObj A x) (foldObj A (applyWord w x))
  | [], x => A.id₁ (foldObj A x)
  | g :: w, x => A.comp₁ (evalStep A g.1 g.2 (applyWord w x)) (evalWord w x)

/-- **Choice-free evaluation of any typed RAAG braid** `b : Braid x y` directly into `A.Hom`! -/
def evalB {x y : List A.Obj} (b : Braid x y) : A.Hom (foldObj A x) (foldObj A y) :=
  b.target ▸ evalWord A b.word x

end Eval
section EvalCoh
variable (A : Braided)

/-! ## 1. Elementary `IsoA` & `reidxA` Combinators -/

/-- Invertible 2-cell in `A`. -/
abbrev IsoA {x y : A.Obj} (f g : A.Hom x y) := A.hom2Cat.Iso2 f g

def isoA_id {x y : A.Obj} (f : A.Hom x y) : IsoA A f f where
  hom := A.id₂ f
  inv := A.id₂ f
  inv_hom := A.hom2Cat.id_vcomp _
  hom_inv := A.hom2Cat.id_vcomp _

def isoA_symm {x y : A.Obj} {f g : A.Hom x y} (e : IsoA A f g) : IsoA A g f where
  hom := e.inv
  inv := e.hom
  inv_hom := e.hom_inv
  hom_inv := e.inv_hom

def isoA_trans {x y : A.Obj} {f g h : A.Hom x y} (e₁ : IsoA A f g) (e₂ : IsoA A g h) :
    IsoA A f h where
  hom := A.hom2Cat.vcomp e₂.hom e₁.hom
  inv := A.hom2Cat.vcomp e₁.inv e₂.inv
  inv_hom := by
    rw [← A.hom2Cat.vcomp_assoc, A.hom2Cat.vcomp_assoc e₁.inv e₂.inv e₂.hom,
        e₂.inv_hom, A.hom2Cat.vcomp_id, e₁.inv_hom]
  hom_inv := by
    rw [← A.hom2Cat.vcomp_assoc, A.hom2Cat.vcomp_assoc e₂.hom e₁.hom e₁.inv,
        e₁.hom_inv, A.hom2Cat.vcomp_id, e₂.hom_inv]

def isoA_eq {x y : A.Obj} {f g : A.Hom x y} (h : f = g) : IsoA A f g where
  hom := A.eqToHom₂ h
  inv := A.eqToHom₂ h.symm
  inv_hom := by cases h; exact A.hom2Cat.id_vcomp _
  hom_inv := by cases h; exact A.hom2Cat.id_vcomp _

def isoA_whiskerL₁ {x y z : A.Obj} (g : A.Hom y z) {f₁ f₂ : A.Hom x y} (e : IsoA A f₁ f₂) :
    IsoA A (A.comp₁ g f₁) (A.comp₁ g f₂) where
  hom := A.whiskerL₁ g e.hom
  inv := A.whiskerL₁ g e.inv
  inv_hom := by
    change A.hom2Cat.vcomp (A.hom2Cat.hcomp (A.hom2Cat.id₂ g) e.inv)
      (A.hom2Cat.hcomp (A.hom2Cat.id₂ g) e.hom) = A.hom2Cat.id₂ (A.hom2Cat.comp₁ g f₁)
    rw [A.hom2Cat.interchange, A.hom2Cat.id_vcomp, e.inv_hom, A.hom2Cat.hcomp_id]
  hom_inv := by
    change A.hom2Cat.vcomp (A.hom2Cat.hcomp (A.hom2Cat.id₂ g) e.hom)
      (A.hom2Cat.hcomp (A.hom2Cat.id₂ g) e.inv) = A.hom2Cat.id₂ (A.hom2Cat.comp₁ g f₂)
    rw [A.hom2Cat.interchange, A.hom2Cat.id_vcomp, e.hom_inv, A.hom2Cat.hcomp_id]

def isoA_whiskerR₁ {x y z : A.Obj} {g₁ g₂ : A.Hom y z} (e : IsoA A g₁ g₂) (f : A.Hom x y) :
    IsoA A (A.comp₁ g₁ f) (A.comp₁ g₂ f) where
  hom := A.whiskerR₁ e.hom f
  inv := A.whiskerR₁ e.inv f
  inv_hom := by
    change A.hom2Cat.vcomp (A.hom2Cat.hcomp e.inv (A.hom2Cat.id₂ f))
      (A.hom2Cat.hcomp e.hom (A.hom2Cat.id₂ f)) = A.hom2Cat.id₂ (A.hom2Cat.comp₁ g₁ f)
    rw [A.hom2Cat.interchange, A.hom2Cat.id_vcomp, e.inv_hom, A.hom2Cat.hcomp_id]
  hom_inv := by
    change A.hom2Cat.vcomp (A.hom2Cat.hcomp e.hom (A.hom2Cat.id₂ f))
      (A.hom2Cat.hcomp e.inv (A.hom2Cat.id₂ f)) = A.hom2Cat.id₂ (A.hom2Cat.comp₁ g₂ f)
    rw [A.hom2Cat.interchange, A.hom2Cat.id_vcomp, e.hom_inv, A.hom2Cat.hcomp_id]

def isoA_whiskerL2 (a : A.Obj) {x y : A.Obj} {f₁ f₂ : A.Hom x y} (e : IsoA A f₁ f₂) :
    IsoA A (A.whiskerL a f₁) (A.whiskerL a f₂) where
  hom := A.whiskerL2 a e.hom
  inv := A.whiskerL2 a e.inv
  inv_hom := by
    change (A.G.hom A.o A.o).vcomp (A.G.whiskerL₃ a e.inv) (A.G.whiskerL₃ a e.hom) = _
    rw [← A.G.whiskerL₃_vcomp, e.inv_hom, A.G.whiskerL₃_id]
  hom_inv := by
    change (A.G.hom A.o A.o).vcomp (A.G.whiskerL₃ a e.hom) (A.G.whiskerL₃ a e.inv) = _
    rw [← A.G.whiskerL₃_vcomp, e.hom_inv, A.G.whiskerL₃_id]

def isoA_whiskerR2 {x y : A.Obj} {f₁ f₂ : A.Hom x y} (e : IsoA A f₁ f₂) (a : A.Obj) :
    IsoA A (A.whiskerR f₁ a) (A.whiskerR f₂ a) where
  hom := A.whiskerR2 e.hom a
  inv := A.whiskerR2 e.inv a
  inv_hom := by
    change (A.G.hom A.o A.o).vcomp (A.G.whiskerR₃ e.inv a) (A.G.whiskerR₃ e.hom a) = _
    rw [← A.G.whiskerR₃_vcomp, e.inv_hom, A.G.whiskerR₃_id]
  hom_inv := by
    change (A.G.hom A.o A.o).vcomp (A.G.whiskerR₃ e.hom a) (A.G.whiskerR₃ e.inv a) = _
    rw [← A.G.whiskerR₃_vcomp, e.hom_inv, A.G.whiskerR₃_id]

def isoA_inter {x x' y y' : A.Obj} (u : A.Hom x x') (v : A.Hom y y') :
    IsoA A (A.comp₁ (A.whiskerR u y') (A.whiskerL x v))
           (A.comp₁ (A.whiskerL x' v) (A.whiskerR u y)) :=
  A.G.interIso u v

def isoA_reidx {x x' y y' : A.Obj} (hx : x = x') (hy : y = y')
    {f g : A.Hom x y} (e : IsoA A f g) :
    IsoA A (reidxA A hx hy f) (reidxA A hx hy g) := by
  cases hx; cases hy; exact e

theorem reidxA_comp {x x' y y' z z' : A.Obj} (hx : x = x') (hy : y = y') (hz : z = z')
    (g : A.Hom y z) (f : A.Hom x y) :
    A.comp₁ (reidxA A hy hz g) (reidxA A hx hy f) = reidxA A hx hz (A.comp₁ g f) := by
  cases hx; cases hy; cases hz; rfl

theorem reidxA_id {x x' : A.Obj} (hx : x = x') :
    reidxA A hx hx (A.id₁ x) = A.id₁ x' := by
  cases hx; rfl

theorem reidxA_trans {x x' x'' y y' y'' : A.Obj}
    (hx₁ : x = x') (hx₂ : x' = x'') (hy₁ : y = y') (hy₂ : y' = y'') (f : A.Hom x y) :
    reidxA A hx₂ hy₂ (reidxA A hx₁ hy₁ f) = reidxA A (hx₁.trans hx₂) (hy₁.trans hy₂) f := by
  cases hx₁; cases hx₂; cases hy₁; cases hy₂; rfl

theorem reidxA_whiskerL (a : A.Obj) {x x' y y' : A.Obj} (hx : x = x') (hy : y = y')
    (f : A.Hom x y) :
    A.whiskerL a (reidxA A hx hy f) =
      reidxA A (congrArg (A.tensor a) hx) (congrArg (A.tensor a) hy) (A.whiskerL a f) := by
  cases hx; cases hy; rfl

theorem reidxA_whiskerR {x x' y y' : A.Obj} (hx : x = x') (hy : y = y') (a : A.Obj)
    (f : A.Hom x y) :
    A.whiskerR (reidxA A hx hy f) a =
      reidxA A (congrArg (fun z => A.tensor z a) hx) (congrArg (fun z => A.tensor z a) hy)
        (A.whiskerR f a) := by
  cases hx; cases hy; rfl

theorem reidxA_eq_conj {x x' y y' : A.Obj} (hx : x = x') (hy : y = y') (f : A.Hom x y) :
    reidxA A hx hy f =
      A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ hy) (A.hom2Cat.comp₁ f (A.hom2Cat.eqToHom₁ hx.symm)) := by
  cases hx; cases hy
  change f = A.hom2Cat.comp₁ (A.hom2Cat.id₁ y) (A.hom2Cat.comp₁ f (A.hom2Cat.id₁ x))
  rw [A.hom2Cat.comp₁_id, A.hom2Cat.id_comp₁]

private theorem eqToHom₁_inv_right {a b : A.Obj} (e : a = b) :
    A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ e) (A.hom2Cat.eqToHom₁ e.symm) = A.hom2Cat.id₁ b := by
  cases e; exact A.hom2Cat.id_comp₁ _

private theorem eqToHom₁_inv_left {a b : A.Obj} (e : a = b) :
    A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ e.symm) (A.hom2Cat.eqToHom₁ e) = A.hom2Cat.id₁ a := by
  cases e; exact A.hom2Cat.id_comp₁ _

theorem whiskerL_tensor (u v : A.Obj) {x y : A.Obj} (g : A.Hom x y) :
    A.whiskerL u (A.whiskerL v g) =
      reidxA A (A.G.assoc₁ u v x) (A.G.assoc₁ u v y) (A.whiskerL (A.tensor u v) g) := by
  have h : A.hom2Cat.comp₁ (A.whiskerL u (A.whiskerL v g)) (A.hom2Cat.eqToHom₁ (A.G.assoc₁ u v x)) =
      A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ (A.G.assoc₁ u v y)) (A.whiskerL (A.tensor u v) g) :=
    (A.G.comp_whiskerL₂ u v g).symm
  have h2 := congrArg (fun k => A.hom2Cat.comp₁ k (A.hom2Cat.eqToHom₁ (A.G.assoc₁ u v x).symm)) h
  rw [A.hom2Cat.assoc₁, A.hom2Cat.assoc₁, eqToHom₁_inv_right A, A.hom2Cat.comp₁_id] at h2
  exact h2.trans (reidxA_eq_conj A _ _ _).symm

theorem whiskerR_tensor {x y : A.Obj} (f : A.Hom x y) (u v : A.Obj) :
    A.whiskerR f (A.tensor u v) =
      reidxA A (A.G.assoc₁ x u v) (A.G.assoc₁ y u v) (A.whiskerR (A.whiskerR f u) v) := by
  have h : A.hom2Cat.comp₁ (A.whiskerR f (A.tensor u v)) (A.hom2Cat.eqToHom₁ (A.G.assoc₁ x u v)) =
      A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ (A.G.assoc₁ y u v)) (A.whiskerR (A.whiskerR f u) v) :=
    (A.G.whiskerR_comp₂ f u v).symm
  have h2 := congrArg (fun k => A.hom2Cat.comp₁ k (A.hom2Cat.eqToHom₁ (A.G.assoc₁ x u v).symm)) h
  rw [A.hom2Cat.assoc₁, A.hom2Cat.assoc₁, eqToHom₁_inv_right A, A.hom2Cat.comp₁_id] at h2
  exact h2.trans (reidxA_eq_conj A _ _ _).symm

theorem whiskerL_whiskerR_eq (u : A.Obj) {x y : A.Obj} (f : A.Hom x y) (v : A.Obj) :
    A.whiskerL u (A.whiskerR f v) =
      reidxA A (A.G.assoc₁ u x v) (A.G.assoc₁ u y v) (A.whiskerR (A.whiskerL u f) v) := by
  have h : A.hom2Cat.comp₁ (A.whiskerL u (A.whiskerR f v)) (A.hom2Cat.eqToHom₁ (A.G.assoc₁ u x v)) =
      A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ (A.G.assoc₁ u y v)) (A.whiskerR (A.whiskerL u f) v) :=
    (A.G.whisker_mid₂ u f v).symm
  have h2 := congrArg (fun k => A.hom2Cat.comp₁ k (A.hom2Cat.eqToHom₁ (A.G.assoc₁ u x v).symm)) h
  rw [A.hom2Cat.assoc₁, A.hom2Cat.assoc₁, eqToHom₁_inv_right A, A.hom2Cat.comp₁_id] at h2
  exact h2.trans (reidxA_eq_conj A _ _ _).symm

theorem whiskerL_unit {x y : A.Obj} (f : A.Hom x y) :
    A.whiskerL A.unit f =
      reidxA A (A.G.id_comp₁ x).symm (A.G.id_comp₁ y).symm f := by
  have h : A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ (A.G.id_comp₁ y)) (A.whiskerL A.unit f) =
      A.hom2Cat.comp₁ f (A.hom2Cat.eqToHom₁ (A.G.id_comp₁ x)) :=
    A.G.id_whiskerL₂ f
  have h2 := congrArg (fun k => A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ (A.G.id_comp₁ y).symm) k) h
  rw [← A.hom2Cat.assoc₁, eqToHom₁_inv_left A, A.hom2Cat.id_comp₁] at h2
  exact h2.trans (reidxA_eq_conj A _ _ _).symm

/-! ## 2. Exact Cancellation & Disjoint Interchange for `evalStep` -/

/-- `evalStep (i + 1) s (u :: y)` is always `A.whiskerL u (evalStep i s y)` for non-empty `y`. -/
theorem evalStep_cons (i : Nat) (s : Bool) (u : A.Obj) (y : List A.Obj) (hy : y ≠ []) :
    evalStep A (i + 1) s (u :: y) =
      reidxA A rfl (by cases y with | nil => exact False.elim (hy rfl) | cons _ _ => rfl)
        (A.whiskerL u (evalStep A i s y)) := by
  cases y with
  | nil => exact False.elim (hy rfl)
  | cons v t => rfl

theorem evalB_eq_reidxA {x y : List A.Obj} (b : Braid x y) :
    evalB A b = reidxA A rfl (congrArg (foldObj A) b.target) (evalWord A b.word x) := by
  cases b with | mk bw bnf bv bt =>
  unfold evalB; dsimp only; cases bt; rfl

theorem evalStep_reidx_comp {x : A.Obj} {y₁ y₂ : List A.Obj} (i : Nat) (s : Bool)
    (hy : y₁ = y₂) (f : A.Hom x (foldObj A y₁)) :
    reidxA A rfl (congrArg (foldObj A) (congrArg (swapAt i) hy))
      (A.comp₁ (evalStep A i s y₁) f) =
    A.comp₁ (evalStep A i s y₂) (reidxA A rfl (congrArg (foldObj A) hy) f) := by
  cases hy; rfl

theorem evalWord_reidx_eq {w₁ w₂ : List Step} (hw : w₁ = w₂) (x : List A.Obj)
    {y : List A.Obj} (h₁ : applyWord w₁ x = y) (h₂ : applyWord w₂ x = y) :
    reidxA A rfl (congrArg (foldObj A) h₁) (evalWord A w₁ x) =
      reidxA A rfl (congrArg (foldObj A) h₂) (evalWord A w₂ x) := by
  cases hw; rfl

theorem reidxA_comp_assoc {w x y z z' : A.Obj} (hz : z = z')
    (h : A.Hom y z) (g : A.Hom x y) (f : A.Hom w x) :
    reidxA A rfl hz (A.comp₁ h (A.comp₁ g f)) =
      A.comp₁ (reidxA A rfl hz (A.comp₁ h g)) f := by
  cases hz; exact (A.hom2Cat.assoc₁ h g f).symm

private theorem wL_id (a x : A.Obj) : A.whiskerL a (A.id₁ x) = A.id₁ (A.tensor a x) :=
  A.G.whiskerL₂_id a x

private theorem wL_comp (a : A.Obj) {x y z : A.Obj} (g : A.Hom y z) (f : A.Hom x y) :
    A.whiskerL a (A.comp₁ g f) = A.comp₁ (A.whiskerL a g) (A.whiskerL a f) :=
  A.G.whiskerL₂_comp a g f

private theorem wR_id (x a : A.Obj) : A.whiskerR (A.id₁ x) a = A.id₁ (A.tensor x a) :=
  A.G.whiskerR₂_id x a

private theorem wR_comp {x y z : A.Obj} (g : A.Hom y z) (f : A.Hom x y) (a : A.Obj) :
    A.whiskerR (A.comp₁ g f) a = A.comp₁ (A.whiskerR g a) (A.whiskerR f a) :=
  A.G.whiskerR₂_comp g f a

private theorem id_c {x y : A.Obj} (f : A.Hom x y) : A.comp₁ (A.id₁ y) f = f :=
  A.hom2Cat.id_comp₁ f

private theorem c_id {x y : A.Obj} (f : A.Hom x y) : A.comp₁ f (A.id₁ x) = f :=
  A.hom2Cat.comp₁_id f


/-- Extend the two orientations of the adjunction to every wire position. -/
def expand0 (s : Bool) (a b : A.Obj) (t : List A.Obj) :
    IsoA A (A.id₁ (foldObj A (a::b::t)))
      (A.comp₁ (evalStep A 0 (!s) (b::a::t)) (evalStep A 0 s (a::b::t))) := by
  let d := foldObj A t
  let h := A.G.assoc₁ a b d
  cases s with
  | false =>
    refine isoA_trans A (isoA_eq A ?_) (isoA_trans A
      (isoA_reidx A h h (isoA_whiskerR2 A (A.cup a b) d)) (isoA_eq A ?_))
    · rw [wR_id,reidxA_id]; rfl
    · change _ = A.comp₁ (reidxA A (A.G.assoc₁ b a d) h (A.whiskerR (A.S a b) d))
        (reidxA A h (A.G.assoc₁ b a d) (A.whiskerR (A.R a b) d))
      rw [reidxA_comp,wR_comp]
  | true =>
    refine isoA_trans A (isoA_eq A ?_) (isoA_trans A
      (isoA_reidx A h h (isoA_whiskerR2 A (A.capInv b a) d)) (isoA_eq A ?_))
    · rw [wR_id,reidxA_id]; rfl
    · change _ = A.comp₁ (reidxA A (A.G.assoc₁ b a d) h (A.whiskerR (A.R b a) d))
        (reidxA A h (A.G.assoc₁ b a d) (A.whiskerR (A.S b a) d))
      rw [reidxA_comp,wR_comp]

def expandStep (i : Nat) (s : Bool) (x : List A.Obj) :
    IsoA A (A.id₁ (foldObj A x))
      (reidxA A rfl (congrArg (foldObj A) (swapAt_involutive i x))
        (A.comp₁ (evalStep A i (!s) (swapAt i x)) (evalStep A i s x))) := by
  induction i generalizing x with
  | zero =>
    match x with
    | [] => exact isoA_eq A (id_c A _).symm
    | [_] => exact isoA_eq A (id_c A _).symm
    | a::b::t => exact expand0 A s a b t
  | succ i ih =>
    match x with
    | [] => exact isoA_eq A (id_c A _).symm
    | [_] => exact isoA_eq A (id_c A _).symm
    | a::b::t =>
      refine isoA_trans A (isoA_eq A (wL_id A a _).symm)
        (isoA_trans A (isoA_whiskerL2 A a (ih (b::t))) (isoA_eq A ?_))
      have hne : swapAt i (b :: t) ≠ [] := by
        intro h; have r := swapAt_length i (b :: t); rw [h] at r; exact Nat.noConfusion r
      have hc := evalStep_cons A i (!s) a (swapAt i (b :: t)) hne
      change _ = reidxA A rfl _
        (A.comp₁ (evalStep A (i+1) (!s) (a::swapAt i (b::t))) (A.whiskerL a (evalStep A i s (b::t))))
      rw [hc]
      have hcomp : ∀ {z : A.Obj} (hz : A.tensor a (foldObj A (swapAt i (swapAt i (b :: t)))) = z),
          A.comp₁ (reidxA A rfl hz (A.whiskerL a (evalStep A i (!s) (swapAt i (b :: t)))))
            (A.whiskerL a (evalStep A i s (b :: t))) =
          reidxA A rfl hz (A.whiskerL a (A.comp₁ (evalStep A i (!s) (swapAt i (b :: t))) (evalStep A i s (b :: t)))) := by
        intro _ hz; cases hz; exact (wL_comp A a _ _).symm
      erw [hcomp,reidxA_trans,reidxA_whiskerL A a rfl]

def insertCup {w x y z : A.Obj} (e : z = x) (g : A.Hom y z) (f : A.Hom x y)
    (u : IsoA A (A.id₁ x) (reidxA A rfl e (A.comp₁ g f))) (p : A.Hom w x) :
    IsoA A (reidxA A rfl e.symm p) (A.comp₁ g (A.comp₁ f p)) := by
  cases e
  exact isoA_trans A (isoA_eq A (id_c A _).symm)
    (isoA_trans A (isoA_whiskerR₁ A u p) (isoA_eq A (A.hom2Cat.assoc₁ _ _ _)))

def oppositeCup (g h : Step) (hc : g.1 = h.1 ∧ g.2 ≠ h.2) (l : List A.Obj) :
    IsoA A (A.id₁ (foldObj A l))
      (reidxA A rfl (congrArg (foldObj A) (by rw [hc.1,swapAt_involutive]))
        (A.comp₁ (evalStep A g.1 g.2 (swapAt h.1 l)) (evalStep A h.1 h.2 l))) := by
  have he : g = invStep h := by
    refine Prod.ext hc.1 ?_
    change g.2 = !h.2
    cases hg : g.2 <;> cases hh : h.2 <;> simp_all
  subst g; exact expandStep A _ _ _
#print axioms expandStep
/-- Disjoint interchange for `evalStep`: when `a + 2 ≤ b`, `evalStep a` and `evalStep b`
commute up to `A.inter`! -/
def evalStep_comm_lt : ∀ {a b : Nat} (hab : a + 2 ≤ b) (sa sb : Bool) (x : List A.Obj),
    IsoA A
      (reidxA A rfl (congrArg (foldObj A) (swapAt_comm ((comm_iff a b).mpr (.inl hab)) x))
        (A.comp₁ (evalStep A a sa (swapAt b x)) (evalStep A b sb x)))
      (A.comp₁ (evalStep A b sb (swapAt a x)) (evalStep A a sa x)) := by
  intro a
  induction a with
  | zero =>
    intro b hab sa sb x
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hab)
    | succ b' =>
      cases b' with
      | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hab))
      | succ b'' =>
        cases x with
        | nil => exact isoA_id A _
        | cons u t =>
          cases t with
          | nil => exact isoA_id A _
          | cons v t' =>
            cases t' with
            | nil =>
              refine isoA_eq A ?_
              have h1 : A.comp₁ (evalStep A 0 sa [u, v]) (A.whiskerL u (A.id₁ (A.tensor v A.unit))) =
                  evalStep A 0 sa [u, v] :=
                (congrArg (A.comp₁ (evalStep A 0 sa [u, v])) (wL_id A u (A.tensor v A.unit))).trans (c_id A _)
              have h2 : A.comp₁ (A.whiskerL v (A.id₁ (A.tensor u A.unit))) (evalStep A 0 sa [u, v]) =
                  evalStep A 0 sa [u, v] :=
                (congrArg (fun k => A.comp₁ k (evalStep A 0 sa [u, v])) (wL_id A v (A.tensor u A.unit))).trans (id_c A _)
              exact h1.trans h2.symm
            | cons w t'' =>
              let f : A.Hom (A.tensor u v) (A.tensor v u) :=
                match sa with | false => A.R u v | true => A.S v u
              let g : A.Hom (foldObj A (w :: t'')) (foldObj A (swapAt b'' (w :: t''))) :=
                evalStep A b'' sb (w :: t'')
              have hwl1 := whiskerL_tensor A u v g
              have hwl2 := whiskerL_tensor A v u g
              have hL : reidxA A rfl (congrArg (foldObj A) rfl)
                  (A.comp₁ (evalStep A 0 sa (swapAt (b'' + 2) (u :: v :: w :: t'')))
                           (evalStep A (b'' + 2) sb (u :: v :: w :: t''))) =
                  reidxA A (A.G.assoc₁ u v (foldObj A (w :: t'')))
                           (A.G.assoc₁ v u (foldObj A (swapAt b'' (w :: t''))))
                           (A.comp₁ (A.whiskerR f (foldObj A (swapAt b'' (w :: t''))))
                                    (A.whiskerL (A.tensor u v) g)) := by
                cases sa <;> {
                  change A.comp₁
                    (reidxA A (A.G.assoc₁ u v _) (A.G.assoc₁ v u _) (A.whiskerR f _))
                    (A.whiskerL u (A.whiskerL v g)) = _
                  rw [hwl1, reidxA_comp]
                }
              have hR : A.comp₁ (evalStep A (b'' + 2) sb (swapAt 0 (u :: v :: w :: t'')))
                                (evalStep A 0 sa (u :: v :: w :: t'')) =
                  reidxA A (A.G.assoc₁ u v (foldObj A (w :: t'')))
                           (A.G.assoc₁ v u (foldObj A (swapAt b'' (w :: t''))))
                           (A.comp₁ (A.whiskerL (A.tensor v u) g)
                                    (A.whiskerR f (foldObj A (w :: t'')))) := by
                cases sa <;> {
                  change A.comp₁
                    (A.whiskerL v (A.whiskerL u g))
                    (reidxA A (A.G.assoc₁ u v _) (A.G.assoc₁ v u _) (A.whiskerR f _)) = _
                  rw [hwl2, reidxA_comp]
                }
              exact isoA_trans A (isoA_eq A hL)
                (isoA_trans A (isoA_reidx A _ _ (isoA_inter A f g)) (isoA_eq A hR.symm))
  | succ a ih =>
    intro b hab sa sb x
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hab)
    | succ b' =>
      cases x with
      | nil => exact isoA_id A _
      | cons u t =>
        cases t with
        | nil => exact isoA_id A _
        | cons v t' =>
          have hab' : a + 2 ≤ b' := Nat.le_of_succ_le_succ hab
          have hne_b : swapAt b' (v :: t') ≠ [] := by
            intro h; have hlen := swapAt_length b' (v :: t'); rw [h] at hlen; exact Nat.noConfusion hlen
          have hne_a : swapAt a (v :: t') ≠ [] := by
            intro h; have hlen := swapAt_length a (v :: t'); rw [h] at hlen; exact Nat.noConfusion hlen
          have htarget : A.tensor u (foldObj A (swapAt b' (swapAt a (v :: t')))) =
              foldObj A (swapAt (b' + 1) (swapAt (a + 1) (u :: v :: t'))) := by
            change A.tensor u (foldObj A (swapAt b' (swapAt a (v :: t')))) =
              foldObj A (swapAt (b' + 1) (u :: swapAt a (v :: t')))
            cases h2 : swapAt a (v :: t') with
            | nil => exact False.elim (hne_a h2)
            | cons _ _ => rfl
          have hL : reidxA A rfl (congrArg (foldObj A) (swapAt_comm ((comm_iff (a + 1) (b' + 1)).mpr (.inl hab)) (u :: v :: t')))
              (A.comp₁ (evalStep A (a + 1) sa (swapAt (b' + 1) (u :: v :: t')))
                       (evalStep A (b' + 1) sb (u :: v :: t'))) =
              reidxA A rfl htarget
                (A.whiskerL u (reidxA A rfl (congrArg (foldObj A) (swapAt_comm ((comm_iff a b').mpr (.inl hab')) (v :: t')))
                  (A.comp₁ (evalStep A a sa (swapAt b' (v :: t'))) (evalStep A b' sb (v :: t'))))) := by
            have hc1 := evalStep_cons A a sa u (swapAt b' (v :: t')) hne_b
            change reidxA A rfl _ (A.comp₁ (evalStep A (a + 1) sa (u :: swapAt b' (v :: t')))
              (A.whiskerL u (evalStep A b' sb (v :: t')))) = _
            rw [hc1]
            have hmid : ∀ {z : A.Obj} (hz : A.tensor u (foldObj A (swapAt a (swapAt b' (v :: t')))) = z),
                A.comp₁ (reidxA A rfl hz (A.whiskerL u (evalStep A a sa (swapAt b' (v :: t')))))
                  (A.whiskerL u (evalStep A b' sb (v :: t'))) =
                reidxA A rfl hz (A.whiskerL u (A.comp₁ (evalStep A a sa (swapAt b' (v :: t'))) (evalStep A b' sb (v :: t')))) := by
              intro _ hz; cases hz; exact (wL_comp A u _ _).symm
            erw [hmid, reidxA_trans, reidxA_whiskerL A u rfl, reidxA_trans]
          have hR : A.comp₁ (evalStep A (b' + 1) sb (swapAt (a + 1) (u :: v :: t')))
                            (evalStep A (a + 1) sa (u :: v :: t')) =
              reidxA A rfl htarget
                (A.whiskerL u (A.comp₁ (evalStep A b' sb (swapAt a (v :: t'))) (evalStep A a sa (v :: t')))) := by
            have hc2 := evalStep_cons A b' sb u (swapAt a (v :: t')) hne_a
            change A.comp₁ (evalStep A (b' + 1) sb (u :: swapAt a (v :: t')))
              (A.whiskerL u (evalStep A a sa (v :: t'))) = _
            rw [hc2]
            have h1 : ∀ {z₁ z₂ : A.Obj} (hz : z₁ = z₂) (g : A.Hom (A.tensor u (foldObj A (swapAt a (v :: t')))) z₁)
                (f : A.Hom (foldObj A (u :: v :: t')) (A.tensor u (foldObj A (swapAt a (v :: t'))))),
                A.comp₁ (reidxA A rfl hz g) f = reidxA A rfl hz (A.comp₁ g f) := by
              intro _ _ hz _ _; cases hz; rfl
            exact (h1 _ _ _).trans (congrArg (reidxA A rfl htarget) (wL_comp A u _ _).symm)
          exact isoA_trans A (isoA_eq A hL)
            (isoA_trans A (isoA_reidx A rfl htarget (isoA_whiskerL2 A u (ih hab' sa sb (v :: t'))))
              (isoA_eq A hR.symm))

/-- Symmetric disjoint interchange for `evalStep`: whenever `comm i j = true`. -/
def evalStep_comm {i j : Nat} (hij : comm i j = true) (si sj : Bool) (x : List A.Obj) :
    IsoA A
      (reidxA A rfl (congrArg (foldObj A) (swapAt_comm hij x))
        (A.comp₁ (evalStep A i si (swapAt j x)) (evalStep A j sj x)))
      (A.comp₁ (evalStep A j sj (swapAt i x)) (evalStep A i si x)) :=
  if h : i + 2 ≤ j then
    evalStep_comm_lt A h si sj x
  else
    have h' : j + 2 ≤ i := ((comm_iff i j).mp hij).resolve_left h
    isoA_trans A
      (isoA_reidx A rfl _ (isoA_symm A (evalStep_comm_lt A h' sj si x)))
      (isoA_eq A (by rw [reidxA_trans]; rfl))

/-! ## 3. Choice-Free 2-Cell Coherence for `ins`, `appNF`, `Braid.comp`, `whiskerL`, `whiskerR` -/

private theorem if_t' {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem if_f' {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

/-- `evalWord (ins g w) x ≅ evalStep g (applyWord w x) ∘ evalWord w x`. -/
def evalWord_ins (g : Step) : ∀ (w : List Step) (x : List A.Obj),
    IsoA A
      (reidxA A rfl (congrArg (foldObj A) (applyWord_ins g w x)) (evalWord A (ins g w) x))
      (A.comp₁ (evalStep A g.1 g.2 (applyWord w x)) (evalWord A w x))
  | [], x =>
    isoA_eq A (by
      change evalWord A [g] x = A.comp₁ (evalStep A g.1 g.2 x) (A.id₁ (foldObj A x))
      rfl)
  | h :: t, x => by
    if hc : g.1 = h.1 ∧ g.2 ≠ h.2 then
      have hins : ins g (h :: t) = t := by simp only [ins, if_t' hc]
      let e : swapAt g.1 (swapAt h.1 (applyWord t x)) = applyWord t x := by
        rw [hc.1,swapAt_involutive]
      exact isoA_trans A (isoA_eq A (evalWord_reidx_eq A hins x (applyWord_ins g (h :: t) x)
        e.symm))
        (insertCup A (congrArg (foldObj A) e) _ _ (oppositeCup A g h hc _) (evalWord A t x))
    else if hm : comm g.1 h.1 = true ∧ h.1 < g.1 then
      have hins : ins g (h :: t) = h :: ins g t := by simp only [ins, if_f' hc, if_t' hm]
      have ih := evalWord_ins g t x
      have h1 : reidxA A rfl (congrArg (foldObj A) (applyWord_ins g (h :: t) x))
            (evalWord A (ins g (h :: t)) x) =
          reidxA A rfl (congrArg (foldObj A) (swapAt_comm ((comm_symm g.1 h.1) ▸ hm.1) (applyWord t x)))
            (A.comp₁ (evalStep A h.1 h.2 (swapAt g.1 (applyWord t x)))
              (reidxA A rfl (congrArg (foldObj A) (applyWord_ins g t x)) (evalWord A (ins g t) x))) := by
        rw [evalWord_reidx_eq A hins x (applyWord_ins g (h :: t) x) (by
          simp only [applyWord]
          rw [applyWord_ins g t x, swapAt_comm ((comm_symm g.1 h.1) ▸ hm.1) (applyWord t x)])]
        rw [← evalStep_reidx_comp A h.1 h.2 (applyWord_ins g t x) (evalWord A (ins g t) x), reidxA_trans]
        rfl
      have e2 := isoA_reidx A rfl (congrArg (foldObj A) (swapAt_comm ((comm_symm g.1 h.1) ▸ hm.1) (applyWord t x)))
        (isoA_whiskerL₁ A (evalStep A h.1 h.2 (swapAt g.1 (applyWord t x))) ih)
      have h3 : reidxA A rfl (congrArg (foldObj A) (swapAt_comm ((comm_symm g.1 h.1) ▸ hm.1) (applyWord t x)))
            (A.comp₁ (evalStep A h.1 h.2 (swapAt g.1 (applyWord t x)))
              (A.comp₁ (evalStep A g.1 g.2 (applyWord t x)) (evalWord A t x))) =
          A.comp₁
            (reidxA A rfl (congrArg (foldObj A) (swapAt_comm ((comm_symm g.1 h.1) ▸ hm.1) (applyWord t x)))
              (A.comp₁ (evalStep A h.1 h.2 (swapAt g.1 (applyWord t x))) (evalStep A g.1 g.2 (applyWord t x))))
            (evalWord A t x) :=
        reidxA_comp_assoc A _ _ _ _
      have e4 := isoA_whiskerR₁ A
        (evalStep_comm A ((comm_symm g.1 h.1) ▸ hm.1) h.2 g.2 (applyWord t x))
        (evalWord A t x)
      have h5 : A.comp₁
            (A.comp₁ (evalStep A g.1 g.2 (swapAt h.1 (applyWord t x))) (evalStep A h.1 h.2 (applyWord t x)))
            (evalWord A t x) =
          A.comp₁ (evalStep A g.1 g.2 (applyWord (h :: t) x)) (evalWord A (h :: t) x) :=
        A.hom2Cat.assoc₁ _ _ _
      exact isoA_trans A (isoA_eq A h1)
        (isoA_trans A e2 (isoA_trans A (isoA_eq A h3) (isoA_trans A e4 (isoA_eq A h5))))
    else
      have hins : ins g (h :: t) = g :: h :: t := by simp only [ins, if_f' hc, if_f' hm]
      exact isoA_eq A (evalWord_reidx_eq A hins x (applyWord_ins g (h :: t) x) rfl)

/-- `evalWord (appNF u w) x ≅ evalWord u (applyWord w x) ∘ evalWord w x`. -/
def evalWord_appNF : ∀ (u w : List Step) (x : List A.Obj),
    IsoA A
      (reidxA A rfl (congrArg (foldObj A) (applyWord_appNF u w x)) (evalWord A (appNF u w) x))
      (A.comp₁ (evalWord A u (applyWord w x)) (evalWord A w x))
  | [], w, x => isoA_eq A (A.hom2Cat.id_comp₁ _).symm
  | g :: u, w, x => by
    have ih := evalWord_appNF u w x
    have e1 := isoA_reidx A rfl (congrArg (foldObj A) (congrArg (swapAt g.1) (applyWord_appNF u w x)))
      (evalWord_ins A g (appNF u w) x)
    have h1 : reidxA A rfl (congrArg (foldObj A) (congrArg (swapAt g.1) (applyWord_appNF u w x)))
        (reidxA A rfl (congrArg (foldObj A) (applyWord_ins g (appNF u w) x)) (evalWord A (ins g (appNF u w)) x)) =
        reidxA A rfl (congrArg (foldObj A) (applyWord_appNF (g :: u) w x)) (evalWord A (appNF (g :: u) w) x) := by
      rw [reidxA_trans]; rfl
    have h2 : reidxA A rfl (congrArg (foldObj A) (congrArg (swapAt g.1) (applyWord_appNF u w x)))
        (A.comp₁ (evalStep A g.1 g.2 (applyWord (appNF u w) x)) (evalWord A (appNF u w) x)) =
        A.comp₁ (evalStep A g.1 g.2 (applyWord u (applyWord w x)))
          (reidxA A rfl (congrArg (foldObj A) (applyWord_appNF u w x)) (evalWord A (appNF u w) x)) :=
      evalStep_reidx_comp A g.1 g.2 (applyWord_appNF u w x) (evalWord A (appNF u w) x)
    have e3 := isoA_whiskerL₁ A (evalStep A g.1 g.2 (applyWord u (applyWord w x))) ih
    have h4 : A.comp₁ (evalStep A g.1 g.2 (applyWord u (applyWord w x)))
        (A.comp₁ (evalWord A u (applyWord w x)) (evalWord A w x)) =
        A.comp₁ (evalWord A (g :: u) (applyWord w x)) (evalWord A w x) :=
      (A.hom2Cat.assoc₁ _ _ _).symm
    exact isoA_trans A (isoA_eq A h1.symm)
      (isoA_trans A e1 (isoA_trans A (isoA_eq A h2) (isoA_trans A e3 (isoA_eq A h4))))

/-- **Choice-free compositor for `evalB`:** `evalB (b₂.comp b₁) ≅ evalB b₂ ∘ evalB b₁`. -/
def evalB_comp {x y z : List A.Obj} (b₂ : Braid y z) (b₁ : Braid x y) :
    IsoA A (evalB A (b₂.comp b₁)) (A.comp₁ (evalB A b₂) (evalB A b₁)) := by
  cases b₁ with | mk w1 nf1 v1 t1 =>
  cases b₂ with | mk w2 nf2 v2 t2 =>
  cases t1; cases t2
  let b₁' : Braid x (applyWord w1 x) := ⟨w1, nf1, v1, rfl⟩
  let b₂' : Braid (applyWord w1 x) (applyWord w2 (applyWord w1 x)) := ⟨w2, nf2, v2, rfl⟩
  have e := evalWord_appNF A w2 w1 x
  have hL : evalB A (b₂'.comp b₁') =
      reidxA A rfl (congrArg (foldObj A) (applyWord_appNF w2 w1 x)) (evalWord A (appNF w2 w1) x) :=
    evalB_eq_reidxA A (b₂'.comp b₁')
  exact isoA_trans A (isoA_eq A hL) e

private theorem evalStep_reidx_idx {k₁ k₂ : Nat} (hk : k₁ = k₂) (s : Bool) (y : List A.Obj) :
    evalStep A k₁ s y =
      reidxA A rfl (congrArg (foldObj A) (congrArg (fun k => swapAt k y) hk.symm))
        (evalStep A k₂ s y) := by
  cases hk; rfl

private theorem evalStep_reidx_list (k : Nat) (s : Bool) {y₁ y₂ : List A.Obj} (hy : y₁ = y₂) :
    evalStep A k s y₁ =
      reidxA A (congrArg (foldObj A) hy.symm)
               (congrArg (foldObj A) (congrArg (swapAt k) hy.symm))
               (evalStep A k s y₂) := by
  cases hy; rfl

/-- Strict left-whiskering for `evalStep`. -/
theorem evalStep_append_left (a : List A.Obj) (i : Nat) (s : Bool) (x : List A.Obj) (hx : x ≠ []) :
    evalStep A (a.length + i) s (a ++ x) =
      reidxA A (foldObj_append A a x).symm
               ((foldObj_append A a (swapAt i x)).symm.trans (congrArg (foldObj A) (swapAt_append_left a i x)).symm)
               (A.whiskerL (foldObj A a) (evalStep A i s x)) := by
  induction a with
  | nil =>
    dsimp only [List.length_nil, List.nil_append]
    rw [evalStep_reidx_idx A (Nat.zero_add i) s x]
    change reidxA A rfl _ (evalStep A i s x) =
      reidxA A (foldObj_append A [] x).symm _ (A.whiskerL A.unit (evalStep A i s x))
    rw [whiskerL_unit A]; erw [reidxA_trans]
  | cons u a ih =>
    have hne : a ++ x ≠ [] := fun h => hx (List.append_eq_nil_iff.mp h).2
    have hc := evalStep_cons A (a.length + i) s u (a ++ x) hne
    dsimp only [List.length_cons, List.cons_append]
    rw [evalStep_reidx_idx A (Nat.succ_add a.length i) s (u :: (a ++ x)), hc, ih,
        reidxA_whiskerL A u, whiskerL_tensor A]
    erw [reidxA_trans, reidxA_trans, reidxA_trans]; rfl

/-- Strict left-whiskering for `evalB`! -/
theorem evalB_whiskerL (a : List A.Obj) {x y : List A.Obj} (b : Braid x y) :
    evalB A (Braid.whiskerL a b) =
      reidxA A (foldObj_append A a x).symm (foldObj_append A a y).symm
        (A.whiskerL (foldObj A a) (evalB A b)) := by
  cases b with | mk bw bnf bv bt =>
  cases bt
  cases x with
  | nil =>
    have hw : bw = [] := by
      cases bw with
      | nil => rfl
      | cons g t => exact False.elim (Nat.not_lt_zero _ (bv g (List.mem_cons_self ..)))
    subst hw
    rw [evalB_eq_reidxA A]
    have h1 : reidxA A (foldObj_append A a []).symm (foldObj_append A a []).symm
        (A.whiskerL (foldObj A a) (A.id₁ (foldObj A []))) = A.id₁ (foldObj A (a ++ [])) := by
      rw [wL_id A, reidxA_id]
    exact h1.symm
  | cons u x' =>
    have hne : ∀ (w : List Step), applyWord w (u :: x') ≠ [] := by
      intro w h; have hlen := applyWord_length w (u :: x'); rw [h] at hlen; exact Nat.noConfusion hlen
    have hword : ∀ (w : List Step),
        evalWord A (shiftWord a.length w) (a ++ (u :: x')) =
        reidxA A (foldObj_append A a (u :: x')).symm
                 ((foldObj_append A a (applyWord w (u :: x'))).symm.trans
                   (congrArg (foldObj A) (applyWord_shift a w (u :: x'))).symm)
                 (A.whiskerL (foldObj A a) (evalWord A w (u :: x'))) := by
      intro w
      induction w with
      | nil =>
        change A.id₁ (foldObj A (a ++ u :: x')) =
          reidxA A _ _ (A.whiskerL (foldObj A a) (A.id₁ (foldObj A (u :: x'))))
        rw [wL_id A, reidxA_id]
      | cons g w ihw =>
        simp only [shiftWord_cons, evalWord, shiftStep]
        rw [ihw, evalStep_reidx_list A (a.length + g.1) g.2 (applyWord_shift a w (u :: x')),
            evalStep_append_left A a g.1 g.2 (applyWord w (u :: x')) (hne w)]
        erw [reidxA_trans, reidxA_comp]
        rw [← wL_comp A]; rfl
    rw [evalB_eq_reidxA A, evalB_eq_reidxA A]
    dsimp only [Braid.whiskerL]
    rw [hword bw]; erw [reidxA_trans]; rfl

/-- Strict right-whiskering for `evalStep`. -/
theorem evalStep_append_right (i : Nat) (s : Bool) (x a : List A.Obj) (hi : i + 1 < x.length) :
    evalStep A i s (x ++ a) =
      reidxA A (foldObj_append A x a).symm
               ((foldObj_append A (swapAt i x) a).symm.trans (congrArg (foldObj A) (swapAt_append_right x a hi)).symm)
               (A.whiskerR (evalStep A i s x) (foldObj A a)) := by
  induction i generalizing x with
  | zero =>
    cases x with
    | nil => simp at hi
    | cons u t =>
      cases t with
      | nil => simp at hi
      | cons v t' =>
        have hstep : ∀ (f : A.Hom (A.tensor u v) (A.tensor v u)),
            reidxA A (A.G.assoc₁ u v (foldObj A (t' ++ a))) (A.G.assoc₁ v u (foldObj A (t' ++ a)))
              (A.whiskerR f (foldObj A (t' ++ a))) =
            reidxA A (foldObj_append A (u :: v :: t') a).symm (foldObj_append A (v :: u :: t') a).symm
              (A.whiskerR (reidxA A (A.G.assoc₁ u v (foldObj A t')) (A.G.assoc₁ v u (foldObj A t'))
                (A.whiskerR f (foldObj A t'))) (foldObj A a)) := by
          intro f
          rw [reidxA_whiskerR A _ _ (foldObj A a)]
          have h1 : A.whiskerR (A.whiskerR f (foldObj A t')) (foldObj A a) =
              reidxA A (A.G.assoc₁ (A.tensor u v) (foldObj A t') (foldObj A a)).symm
                       (A.G.assoc₁ (A.tensor v u) (foldObj A t') (foldObj A a)).symm
                       (A.whiskerR f (A.tensor (foldObj A t') (foldObj A a))) := by
            have h := whiskerR_tensor A f (foldObj A t') (foldObj A a)
            have h' := congrArg (reidxA A (A.G.assoc₁ _ _ _).symm (A.G.assoc₁ _ _ _).symm) h
            rw [reidxA_trans] at h'
            exact h'.symm
          rw [h1]
          have hgen : ∀ {z : A.Obj} (hz : z = A.tensor (foldObj A t') (foldObj A a))
              (hL : A.tensor (A.tensor u (A.tensor v (foldObj A t'))) (foldObj A a) = A.tensor u (A.tensor v z))
              (hR : A.tensor (A.tensor v (A.tensor u (foldObj A t'))) (foldObj A a) = A.tensor v (A.tensor u z)),
              reidxA A (A.G.assoc₁ u v z) (A.G.assoc₁ v u z) (A.whiskerR f z) =
              reidxA A hL hR
                (reidxA A (congrArg (fun w => A.tensor w (foldObj A a)) (A.G.assoc₁ u v (foldObj A t')))
                          (congrArg (fun w => A.tensor w (foldObj A a)) (A.G.assoc₁ v u (foldObj A t')))
                  (reidxA A (A.G.assoc₁ (A.tensor u v) (foldObj A t') (foldObj A a)).symm
                            (A.G.assoc₁ (A.tensor v u) (foldObj A t') (foldObj A a)).symm
                    (A.whiskerR f (A.tensor (foldObj A t') (foldObj A a))))) := by
            intro _ hz hL hR; cases hz; rw [reidxA_trans, reidxA_trans]
          exact hgen (foldObj_append A t' a) (foldObj_append A (u :: v :: t') a).symm (foldObj_append A (v :: u :: t') a).symm
        cases s with
        | false => exact hstep (A.R u v)
        | true => exact hstep (A.S v u)
  | succ i ih =>
    cases x with
    | nil => simp at hi
    | cons u t =>
      cases t with
      | nil => simp at hi
      | cons v t' =>
        have hi' : i + 1 < (v :: t').length := by simp at hi ⊢; omega
        change A.whiskerL u (evalStep A i s ((v :: t') ++ a)) = _
        rw [ih (v :: t') hi', reidxA_whiskerL A u, whiskerL_whiskerR_eq A]
        erw [reidxA_trans]; rfl

/-- Strict right-whiskering for `evalB`! -/
theorem evalB_whiskerR {x y : List A.Obj} (b : Braid x y) (a : List A.Obj) :
    evalB A (Braid.whiskerR b a) =
      reidxA A (foldObj_append A x a).symm (foldObj_append A y a).symm
        (A.whiskerR (evalB A b) (foldObj A a)) := by
  cases b with | mk bw bnf bv bt =>
  cases bt
  have hword : ∀ (w : List Step) (hw : Below (x.length - 1) w),
      evalWord A w (x ++ a) =
      reidxA A (foldObj_append A x a).symm
               ((foldObj_append A (applyWord w x) a).symm.trans
                 (congrArg (foldObj A) (applyWord_right w x a hw)).symm)
               (A.whiskerR (evalWord A w x) (foldObj A a)) := by
    intro w hw
    induction w with
    | nil =>
      change A.id₁ (foldObj A (x ++ a)) = reidxA A _ _ (A.whiskerR (A.id₁ (foldObj A x)) (foldObj A a))
      rw [wR_id A, reidxA_id]
    | cons g w ihw =>
      have hg : g.1 < x.length - 1 := hw g (List.mem_cons_self ..)
      have hw' : Below (x.length - 1) w := fun k hk => hw k (List.mem_cons_of_mem _ hk)
      have hgi : g.1 + 1 < (applyWord w x).length := by rw [applyWord_length]; omega
      simp only [evalWord]
      rw [ihw hw', evalStep_reidx_list A g.1 g.2 (applyWord_right w x a hw'),
          evalStep_append_right A g.1 g.2 (applyWord w x) a hgi]
      erw [reidxA_trans, reidxA_comp]
      rw [← wR_comp A]; rfl
  rw [evalB_eq_reidxA A, evalB_eq_reidxA A]
  dsimp only [Braid.whiskerR]
  rw [hword bw bv]; erw [reidxA_trans]; rfl

end EvalCoh
end TriDHTT.CransPowers.Adjoint.FreeBraid
