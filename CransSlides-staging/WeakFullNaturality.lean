import WeakFullSharp

/-!
# Modification naturality of the associator and unitor comparisons

`Comparison` carries invertible 2-cells `a x y z`, `lu x` and `ru x`. For a
monoidal pseudofunctor these are the components of *modifications*, so they
must commute with every 1-cell in each variable. This file adds those five
equations and proves them for both directions of `full_sharp_resolution`.

For a modification `m : θ ⇛ η` and a 1-cell `f : p ⟶ q` the law is

  `(1_{G f} * m_p) ∘ θ_f = η_f ∘ (m_q * 1_{F f})`.

* For `a`, the route `θ` is `t (x ⊗ y) z ∘ (t x y ⊗ F z)` and `η` is
  `t x (y ⊗ z) ∘ (F x ⊗ t y z)`. There is one equation per variable.
* For `lu`, the route `θ` is `t 1 x ∘ (e ⊗ F x)` and `η` is the identity.
* For `ru`, the route `θ` is `t x 1 ∘ (F x ⊗ e)` and `η` is the identity.

The naturality cells of the routes are pasted from `l`, `r` and the Gray
interchanger of the target, with no further choice. All equations are written
in `Wire.Packed`. A packed composite with incompatible boundaries is empty, so
the section on non-vacuity shows that for an arbitrary `Comparison` both sides of each
equation are singletons on one common boundary. Each equation is therefore
equivalent to an equation between two honest 2-cells of the target.
-/

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
open Bridge Wire.Packed
set_option autoImplicit false

/-! ## Boundaries of packed cells -/
namespace Boundary

section Arrows
variable {M : GrayMonoid}

/-- A 1-cell with its endpoints packed away. -/
inductive Arr (M : GrayMonoid) : Type
  | of {x y : M.Obj} (f : M.Hom x y)

/-- Sets of 1-cells. All those used below are singletons `arr f`. -/
abbrev Arrs (M : GrayMonoid) := Arr M → Prop

def arr {x y : M.Obj} (f : M.Hom x y) : Arrs M := fun z => z = .of f

def comp (P Q : Arrs M) : Arrs M := fun z =>
  ∃ (x y w : M.Obj) (g : M.Hom y w) (f : M.Hom x y),
    P (.of g) ∧ Q (.of f) ∧ z = .of (M.comp₁ g f)

theorem arr_inj {x y x' y' : M.Obj} {f : M.Hom x y} {g : M.Hom x' y'}
    (h : arr f = arr g) : Arr.of f = Arr.of g := by
  have k : arr g (.of f) := h ▸ (show arr f (.of f) from rfl)
  exact k

theorem arr_comp {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) :
    arr (M.comp₁ g f) = comp (arr g) (arr f) := by
  funext b; apply propext; constructor
  · intro h; exact ⟨_, _, _, g, f, rfl, rfl, h⟩
  · rintro ⟨_, _, _, _, _, hg, hf, h⟩
    unfold arr at hg hf; cases hg; cases hf; exact h

theorem comp_assoc (P Q R : Arrs M) :
    comp (comp P Q) R = comp P (comp Q R) := by
  funext b; apply propext; constructor
  · rintro ⟨_, _, _, _, r, ⟨_, _, _, p, q, hp, hq, he⟩, hr, rfl⟩
    cases he
    exact ⟨_, _, _, p, _, hp, ⟨_, _, _, q, r, hq, hr, rfl⟩,
      congrArg Arr.of (M.hom2Cat.assoc₁ p q r)⟩
  · rintro ⟨_, _, _, p, _, hp, ⟨_, _, _, q, r, hq, hr, he⟩, rfl⟩
    cases he
    exact ⟨_, _, _, _, r, ⟨_, _, _, p, q, hp, hq, rfl⟩, hr,
      congrArg Arr.of (M.hom2Cat.assoc₁ p q r).symm⟩

theorem cast_comp {x y z : M.Obj} (e : y = z) (f : M.Hom x y) :
    arr (M.comp₁ (M.eqToHom₁ e) f) = arr f := by
  cases e; exact congrArg arr (M.hom2Cat.id_comp₁ f)

theorem comp_cast {x y z : M.Obj} (g : M.Hom y z) (e : x = y) :
    arr (M.comp₁ g (M.eqToHom₁ e)) = arr g := by
  cases e; exact congrArg arr (M.hom2Cat.comp₁_id g)

theorem comp_comp_cast {w x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) (e : w = x) :
    arr (M.comp₁ g (M.comp₁ f (M.eqToHom₁ e))) = comp (arr g) (arr f) := by
  rw [arr_comp, comp_cast]

theorem comp_id {x y a : M.Obj} (g : M.Hom x y) (e : a = x) :
    comp (arr g) (arr (M.id₁ a)) = arr g := by
  cases e; exact (arr_comp _ _).symm.trans (congrArg arr (M.hom2Cat.comp₁_id g))

theorem id_comp {x y a : M.Obj} (g : M.Hom x y) (e : a = y) :
    comp (arr (M.id₁ a)) (arr g) = arr g := by
  cases e; exact (arr_comp _ _).symm.trans (congrArg arr (M.hom2Cat.id_comp₁ g))

theorem arr_eqToHom {x y : M.Obj} (e : x = y) : arr (M.eqToHom₁ e) = arr (M.id₁ y) := by
  cases e; rfl

theorem arr_LL (a b : M.Obj) {x y : M.Obj} (f : M.Hom x y) :
    arr (M.whiskerL a (M.whiskerL b f)) = arr (M.whiskerL (M.tensor a b) f) :=
  ((cast_comp _ _).symm.trans
    ((congrArg arr (M.G.comp_whiskerL₂ a b f)).trans (comp_cast _ _))).symm

theorem arr_RR {x y : M.Obj} (f : M.Hom x y) (a b : M.Obj) :
    arr (M.whiskerR (M.whiskerR f a) b) = arr (M.whiskerR f (M.tensor a b)) :=
  (cast_comp _ _).symm.trans
    ((congrArg arr (M.G.whiskerR_comp₂ f a b)).trans (comp_cast _ _))

theorem arr_RL (a : M.Obj) {x y : M.Obj} (f : M.Hom x y) (b : M.Obj) :
    arr (M.whiskerR (M.whiskerL a f) b) = arr (M.whiskerL a (M.whiskerR f b)) :=
  (cast_comp _ _).symm.trans
    ((congrArg arr (M.G.whisker_mid₂ a f b)).trans (comp_cast _ _))

theorem arr_unitL {x y : M.Obj} (f : M.Hom x y) : arr (M.whiskerL M.unit f) = arr f :=
  (cast_comp _ _).symm.trans
    ((congrArg arr (M.G.id_whiskerL₂ f)).trans (comp_cast _ _))

theorem arr_unitR {x y : M.Obj} (f : M.Hom x y) : arr (M.whiskerR f M.unit) = arr f :=
  (cast_comp _ _).symm.trans
    ((congrArg arr (M.G.whiskerR_id₂ f)).trans (comp_cast _ _))

theorem arr_Lcomp (a : M.Obj) {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) :
    arr (M.whiskerL a (M.comp₁ g f)) = comp (arr (M.whiskerL a g)) (arr (M.whiskerL a f)) :=
  (congrArg arr (M.G.whiskerL₂_comp a g f)).trans (arr_comp _ _)

theorem arr_Rcomp {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) (c : M.Obj) :
    arr (M.whiskerR (M.comp₁ g f) c) = comp (arr (M.whiskerR g c)) (arr (M.whiskerR f c)) :=
  (congrArg arr (M.G.whiskerR₂_comp g f c)).trans (arr_comp _ _)

/-- Forgetting endpoints is compatible with any pseudofunctor. -/
theorem arr_map {N : GrayMonoid} (F : Pseudofunctor M.homBicat N.homBicat)
    {x y x' y' : M.Obj} {f : M.Hom x y} {g : M.Hom x' y'} (h : arr f = arr g) :
    arr (M := N) (F.mapHom f) = arr (M := N) (F.mapHom g) := by
  have k := arr_inj h
  cases k; rfl
end Arrows

section Cells
variable {B : Braided}

/-- `P` is a singleton 2-cell between the packed 1-cells `s` and `t`, whose
endpoints are the objects `x` and `y`. -/
def Cell (P : SetC B) (x y : B.Obj) (s t : Arrs B.toGrayMonoid) : Prop :=
  ∃ (f g : B.Hom x y) (u : B.Hom2 f g), arr f = s ∧ arr g = t ∧ P = pack u

namespace Cell
variable {P Q : SetC B} {x y z : B.Obj} {s t r s' t' : Arrs B.toGrayMonoid}

theorem ofPack {f g : B.Hom x y} (u : B.Hom2 f g) : Cell (pack u) x y (arr f) (arr g) :=
  ⟨f, g, u, rfl, rfl, rfl⟩

theorem ofI (f : B.Hom x y) : Cell (I f) x y (arr f) (arr f) := ofPack _

theorem cast {x' y' : B.Obj} (h : Cell P x y s t) (hx : x = x') (hy : y = y') :
    Cell P x' y' s t := by cases hx; cases hy; exact h

theorem bound (h : Cell P x y s t) (hs : s = s') (ht : t = t') : Cell P x y s' t' := by
  cases hs; cases ht; exact h

theorem vert (h : Cell P x y t r) (k : Cell Q x y s t) : Cell (V P Q) x y s r := by
  obtain ⟨g, k', u, hg, rfl, rfl⟩ := h
  obtain ⟨f, g', v, rfl, hg', rfl⟩ := k
  cases arr_inj (hg.trans hg'.symm)
  exact ⟨f, k', B.vcomp u v, rfl, rfl, (pv u v).symm⟩

theorem horiz (h : Cell P y z s t) (k : Cell Q x y s' t') :
    Cell (H P Q) x z (comp s s') (comp t t') := by
  obtain ⟨i, j, u, rfl, rfl, rfl⟩ := h
  obtain ⟨f, g, v, rfl, rfl, rfl⟩ := k
  exact ⟨_, _, B.hcomp u v, arr_comp i f, arr_comp j g, (ph u v).symm⟩

theorem left (a : B.Obj) {f g : B.Hom x y} (u : B.Hom2 f g) :
    Cell (L a (pack u)) (B.tensor a x) (B.tensor a y)
      (arr (B.whiskerL a f)) (arr (B.whiskerL a g)) :=
  ⟨_, _, B.whiskerL2 a u, rfl, rfl, (pl a u).symm⟩

theorem right (c : B.Obj) {f g : B.Hom x y} (u : B.Hom2 f g) :
    Cell (Rop c (pack u)) (B.tensor x c) (B.tensor y c)
      (arr (B.whiskerR f c)) (arr (B.whiskerR g c)) :=
  ⟨_, _, B.whiskerR2 u c, rfl, rfl, (pr u c).symm⟩
end Cell

/-- Both sides of a packed equation are 2-cells with one common boundary.
The packed equation then says exactly that these two 2-cells agree. -/
def Meaningful (P Q : SetC B) : Prop :=
  ∃ (x y : B.Obj) (f g : B.Hom x y) (u v : B.Hom2 f g),
    P = pack u ∧ Q = pack v ∧ (P = Q ↔ u = v)

/-- An inhabited singleton. -/
def Singleton (P : SetC B) : Prop := ∃ b, P b ∧ ∀ c, P c → c = b

theorem Meaningful.ofCells {P Q : SetC B} {x y : B.Obj} {s t : Arrs B.toGrayMonoid}
    (h : Cell P x y s t) (k : Cell Q x y s t) : Meaningful P Q := by
  obtain ⟨f, g, u, hf, hg, rfl⟩ := h
  obtain ⟨f', g', v, hf', hg', rfl⟩ := k
  cases arr_inj (hf.trans hf'.symm)
  cases arr_inj (hg.trans hg'.symm)
  exact ⟨x, y, f, g, u, v, rfl, rfl, inj, congrArg pack⟩

theorem Meaningful.left {P Q : SetC B} (h : Meaningful P Q) : Singleton P := by
  obtain ⟨_, _, _, _, u, _, rfl, _, _⟩ := h
  exact ⟨.of u, rfl, fun _ e => e⟩

theorem Meaningful.right {P Q : SetC B} (h : Meaningful P Q) : Singleton Q := by
  obtain ⟨_, _, _, _, _, v, _, rfl, _⟩ := h
  exact ⟨.of v, rfl, fun _ e => e⟩

/-- The empty set, which is the value of an ill-typed packed composite, is
never a cell. The equations below are not of that kind. -/
theorem empty_ne_pack {x y : B.Obj} {f g : B.Hom x y} (u : B.Hom2 f g) :
    (fun _ => False) ≠ (pack u : SetC B) := by
  intro h
  have k : pack u (.of u) := rfl
  rw [← h] at k
  exact k
end Cells
end Boundary

/-! ## The routes and their naturality cells -/
section Routes
variable {A B : Braided} (E : Comparison A B)

/-- Naturality in `x` of `t (x ⊗ y) z ∘ (t x y ⊗ F z)`. -/
def aSrc₁ {x x' : A.Obj} (u : A.Hom x x') (y z : A.Obj) : SetC B :=
  V (H (pack (E.r (A.whiskerR u y) z).hom) (I (B.whiskerR (E.t x y) (E.F.mapObj z))))
    (H (I (E.t (A.tensor x' y) z)) (Rop (E.F.mapObj z) (pack (E.r u y).hom)))

/-- Naturality in `x` of `t x (y ⊗ z) ∘ (F x ⊗ t y z)`. -/
def aTgt₁ {x x' : A.Obj} (u : A.Hom x x') (y z : A.Obj) : SetC B :=
  V (H (pack (E.r u (A.tensor y z)).hom) (I (B.whiskerL (E.F.mapObj x) (E.t y z))))
    (H (I (E.t x' (A.tensor y z))) (pack (B.G.interInv (E.F.mapHom u) (E.t y z))))

/-- Naturality in `y` of `t (x ⊗ y) z ∘ (t x y ⊗ F z)`. -/
def aSrc₂ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') (z : A.Obj) : SetC B :=
  V (H (pack (E.r (A.whiskerL x v) z).hom) (I (B.whiskerR (E.t x y) (E.F.mapObj z))))
    (H (I (E.t (A.tensor x y') z)) (Rop (E.F.mapObj z) (pack (E.l x v).hom)))

/-- Naturality in `y` of `t x (y ⊗ z) ∘ (F x ⊗ t y z)`. -/
def aTgt₂ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') (z : A.Obj) : SetC B :=
  V (H (pack (E.l x (A.whiskerR v z)).hom) (I (B.whiskerL (E.F.mapObj x) (E.t y z))))
    (H (I (E.t x (A.tensor y' z))) (L (E.F.mapObj x) (pack (E.r v z).hom)))

/-- Naturality in `z` of `t (x ⊗ y) z ∘ (t x y ⊗ F z)`. -/
def aSrc₃ (x y : A.Obj) {z z' : A.Obj} (w : A.Hom z z') : SetC B :=
  V (H (pack (E.l (A.tensor x y) w).hom) (I (B.whiskerR (E.t x y) (E.F.mapObj z))))
    (H (I (E.t (A.tensor x y) z')) (pack (B.inter (E.t x y) (E.F.mapHom w))))

/-- Naturality in `z` of `t x (y ⊗ z) ∘ (F x ⊗ t y z)`. -/
def aTgt₃ (x y : A.Obj) {z z' : A.Obj} (w : A.Hom z z') : SetC B :=
  V (H (pack (E.l x (A.whiskerL y w)).hom) (I (B.whiskerL (E.F.mapObj x) (E.t y z))))
    (H (I (E.t x (A.tensor y z'))) (L (E.F.mapObj x) (pack (E.l y w).hom)))

/-- Naturality of `t 1 x ∘ (e ⊗ F x)`. -/
def luSrc {x x' : A.Obj} (f : A.Hom x x') : SetC B :=
  V (H (pack (E.l A.unit f).hom) (I (B.whiskerR E.e (E.F.mapObj x))))
    (H (I (E.t A.unit x')) (pack (B.inter E.e (E.F.mapHom f))))

/-- Naturality of `t x 1 ∘ (F x ⊗ e)`. -/
def ruSrc {x x' : A.Obj} (f : A.Hom x x') : SetC B :=
  V (H (pack (E.r f A.unit).hom) (I (B.whiskerL (E.F.mapObj x) E.e)))
    (H (I (E.t x' A.unit)) (pack (B.G.interInv (E.F.mapHom f) E.e)))
end Routes

/-- **Full braided monoidal biequivalence with natural constraints.** Extends
`FullBraidedMonoidalBiequiv` by the statement that `a`, `lu` and `ru` are
modifications: they commute with the 1-cells of the source in every variable. -/
structure NaturalFullBiequiv (A B : FullBraided) extends FullBraidedMonoidalBiequiv A B where
  /-- Naturality of `a` in the first variable. -/
  a_nat₁ : ∀ {x x' : A.Obj} (u : A.Hom x x') (y z : A.Obj),
    V (H (I (homEquiv.toFun.mapHom (A.whiskerR (A.whiskerR u y) z))) (pack (a x y z).hom))
      (aSrc₁ toComparison u y z) =
    V (aTgt₁ toComparison u y z)
      (H (pack (a x' y z).hom)
        (I (B.whiskerR (B.whiskerR (homEquiv.toFun.mapHom u) (homEquiv.toFun.mapObj y))
          (homEquiv.toFun.mapObj z))))
  /-- Naturality of `a` in the second variable. -/
  a_nat₂ : ∀ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') (z : A.Obj),
    V (H (I (homEquiv.toFun.mapHom (A.whiskerR (A.whiskerL x v) z))) (pack (a x y z).hom))
      (aSrc₂ toComparison x v z) =
    V (aTgt₂ toComparison x v z)
      (H (pack (a x y' z).hom)
        (I (B.whiskerR (B.whiskerL (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapHom v))
          (homEquiv.toFun.mapObj z))))
  /-- Naturality of `a` in the third variable. -/
  a_nat₃ : ∀ (x y : A.Obj) {z z' : A.Obj} (w : A.Hom z z'),
    V (H (I (homEquiv.toFun.mapHom (A.whiskerL (A.tensor x y) w))) (pack (a x y z).hom))
      (aSrc₃ toComparison x y w) =
    V (aTgt₃ toComparison x y w)
      (H (pack (a x y z').hom)
        (I (B.whiskerL (B.tensor (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y))
          (homEquiv.toFun.mapHom w))))
  /-- Naturality of `lu`. The target route is the identity, so `η_f` is `1_{F f}`. -/
  lu_nat : ∀ {x x' : A.Obj} (f : A.Hom x x'),
    V (H (I (homEquiv.toFun.mapHom (A.whiskerL A.unit f))) (pack (lu x).hom))
      (luSrc toComparison f) =
    V (I (homEquiv.toFun.mapHom f))
      (H (pack (lu x').hom) (I (B.whiskerL B.unit (homEquiv.toFun.mapHom f))))
  /-- Naturality of `ru`. The target route is the identity, so `η_f` is `1_{F f}`. -/
  ru_nat : ∀ {x x' : A.Obj} (f : A.Hom x x'),
    V (H (I (homEquiv.toFun.mapHom (A.whiskerR f A.unit))) (pack (ru x).hom))
      (ruSrc toComparison f) =
    V (I (homEquiv.toFun.mapHom f))
      (H (pack (ru x').hom) (I (B.whiskerR (homEquiv.toFun.mapHom f) B.unit)))

/-! ## Non-vacuity

For every comparison whatsoever, and for every choice of 1-cell and objects,
the two sides of each equation are cells on one common boundary. -/
section Inhabited
open Boundary
variable {A B : Braided} (E : Comparison A B)

theorem cell_r {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj) :
    Cell (pack (E.r u y).hom) (B.tensor (E.F.mapObj x) (E.F.mapObj y))
      (E.F.mapObj (A.tensor x' y))
      (comp (arr (E.t x' y)) (arr (B.whiskerR (E.F.mapHom u) (E.F.mapObj y))))
      (comp (arr (M := B.toGrayMonoid) (E.F.mapHom (A.whiskerR u y))) (arr (E.t x y))) :=
  (Cell.ofPack _).bound (arr_comp _ _) (arr_comp _ _)

theorem cell_l (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') :
    Cell (pack (E.l x v).hom) (B.tensor (E.F.mapObj x) (E.F.mapObj y))
      (E.F.mapObj (A.tensor x y'))
      (comp (arr (E.t x y')) (arr (B.whiskerL (E.F.mapObj x) (E.F.mapHom v))))
      (comp (arr (M := B.toGrayMonoid) (E.F.mapHom (A.whiskerL x v))) (arr (E.t x y))) :=
  (Cell.ofPack _).bound (arr_comp _ _) (arr_comp _ _)

theorem cell_a (x y z : A.Obj) :
    Cell (pack (E.a x y z).hom)
      (B.tensor (B.tensor (E.F.mapObj x) (E.F.mapObj y)) (E.F.mapObj z))
      (E.F.mapObj (A.tensor (A.tensor x y) z))
      (comp (arr (E.t (A.tensor x y) z)) (arr (B.whiskerR (E.t x y) (E.F.mapObj z))))
      (comp (arr (E.t x (A.tensor y z))) (arr (B.whiskerL (E.F.mapObj x) (E.t y z)))) :=
  (Cell.ofPack _).bound (arr_comp _ _)
    ((cast_comp _ _).trans (comp_comp_cast _ _ _))

theorem cell_lu (x : A.Obj) :
    Cell (pack (E.lu x).hom) (B.tensor B.unit (E.F.mapObj x)) (E.F.mapObj (A.tensor A.unit x))
      (comp (arr (E.t A.unit x)) (arr (B.whiskerR E.e (E.F.mapObj x))))
      (arr (B.id₁ (E.F.mapObj x))) :=
  (Cell.ofPack _).bound (arr_comp _ _) ((cast_comp _ _).trans (arr_eqToHom _))

theorem cell_ru (x : A.Obj) :
    Cell (pack (E.ru x).hom) (B.tensor (E.F.mapObj x) B.unit) (E.F.mapObj (A.tensor x A.unit))
      (comp (arr (E.t x A.unit)) (arr (B.whiskerL (E.F.mapObj x) E.e)))
      (arr (B.id₁ (E.F.mapObj x))) :=
  (Cell.ofPack _).bound (arr_comp _ _) ((cast_comp _ _).trans (arr_eqToHom _))

theorem cell_inter {a b c d : B.Obj} (f : B.Hom a b) (g : B.Hom c d) :
    Cell (pack (B.inter f g)) (B.tensor a c) (B.tensor b d)
      (comp (arr (B.whiskerR f d)) (arr (B.whiskerL a g)))
      (comp (arr (B.whiskerL b g)) (arr (B.whiskerR f c))) :=
  (Cell.ofPack _).bound (arr_comp _ _) (arr_comp _ _)

theorem cell_interInv {a b c d : B.Obj} (f : B.Hom a b) (g : B.Hom c d) :
    Cell (pack (B.G.interInv f g)) (B.tensor a c) (B.tensor b d)
      (comp (arr (B.whiskerL b g)) (arr (B.whiskerR f c)))
      (comp (arr (B.whiskerR f d)) (arr (B.whiskerL a g))) :=
  (Cell.ofPack (B := B) (B.interInv f g)).bound (arr_comp _ _) (arr_comp _ _)

/-- The route cells have the boundary of a naturality cell: from `θ_q ∘ F f`
to `G f ∘ θ_p`. -/
theorem cell_aSrc₁ {x x' : A.Obj} (u : A.Hom x x') (y z : A.Obj) :
    Cell (aSrc₁ E u y z) (B.tensor (B.tensor (E.F.mapObj x) (E.F.mapObj y)) (E.F.mapObj z))
      (E.F.mapObj (A.tensor (A.tensor x' y) z))
      (comp (comp (arr (E.t (A.tensor x' y) z)) (arr (B.whiskerR (E.t x' y) (E.F.mapObj z))))
        (arr (B.whiskerR (B.whiskerR (E.F.mapHom u) (E.F.mapObj y)) (E.F.mapObj z))))
      (comp (arr (M := B.toGrayMonoid) (E.F.mapHom (A.whiskerR (A.whiskerR u y) z)))
        (comp (arr (E.t (A.tensor x y) z)) (arr (B.whiskerR (E.t x y) (E.F.mapObj z))))) := by
  have k := ((cell_r E (A.whiskerR u y) z).horiz
      (Cell.ofI (B.whiskerR (E.t x y) (E.F.mapObj z)))).vert
    (((Cell.ofI (E.t (A.tensor x' y) z)).horiz
      (Cell.right (E.F.mapObj z) (E.r u y).hom)).bound rfl (by rw [arr_Rcomp, comp_assoc]))
  exact k.bound (by rw [arr_Rcomp, comp_assoc]) (comp_assoc _ _ _)

theorem cell_aTgt₁ {x x' : A.Obj} (u : A.Hom x x') (y z : A.Obj) :
    Cell (aTgt₁ E u y z) (B.tensor (E.F.mapObj x) (B.tensor (E.F.mapObj y) (E.F.mapObj z)))
      (E.F.mapObj (A.tensor x' (A.tensor y z)))
      (comp (comp (arr (E.t x' (A.tensor y z))) (arr (B.whiskerL (E.F.mapObj x') (E.t y z))))
        (arr (B.whiskerR (E.F.mapHom u) (B.tensor (E.F.mapObj y) (E.F.mapObj z)))))
      (comp (arr (M := B.toGrayMonoid) (E.F.mapHom (A.whiskerR u (A.tensor y z))))
        (comp (arr (E.t x (A.tensor y z))) (arr (B.whiskerL (E.F.mapObj x) (E.t y z))))) := by
  have k := ((cell_r E u (A.tensor y z)).horiz
      (Cell.ofI (B.whiskerL (E.F.mapObj x) (E.t y z)))).vert
    (((Cell.ofI (E.t x' (A.tensor y z))).horiz
      (cell_interInv (E.F.mapHom u) (E.t y z))).bound rfl (comp_assoc _ _ _).symm)
  exact k.bound (comp_assoc _ _ _).symm (comp_assoc _ _ _)

theorem cell_aSrc₂ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') (z : A.Obj) :
    Cell (aSrc₂ E x v z) (B.tensor (B.tensor (E.F.mapObj x) (E.F.mapObj y)) (E.F.mapObj z))
      (E.F.mapObj (A.tensor (A.tensor x y') z))
      (comp (comp (arr (E.t (A.tensor x y') z)) (arr (B.whiskerR (E.t x y') (E.F.mapObj z))))
        (arr (B.whiskerR (B.whiskerL (E.F.mapObj x) (E.F.mapHom v)) (E.F.mapObj z))))
      (comp (arr (M := B.toGrayMonoid) (E.F.mapHom (A.whiskerR (A.whiskerL x v) z)))
        (comp (arr (E.t (A.tensor x y) z)) (arr (B.whiskerR (E.t x y) (E.F.mapObj z))))) := by
  have k := ((cell_r E (A.whiskerL x v) z).horiz
      (Cell.ofI (B.whiskerR (E.t x y) (E.F.mapObj z)))).vert
    (((Cell.ofI (E.t (A.tensor x y') z)).horiz
      (Cell.right (E.F.mapObj z) (E.l x v).hom)).bound rfl (by rw [arr_Rcomp, comp_assoc]))
  exact k.bound (by rw [arr_Rcomp, comp_assoc]) (comp_assoc _ _ _)

theorem cell_aTgt₂ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') (z : A.Obj) :
    Cell (aTgt₂ E x v z) (B.tensor (E.F.mapObj x) (B.tensor (E.F.mapObj y) (E.F.mapObj z)))
      (E.F.mapObj (A.tensor x (A.tensor y' z)))
      (comp (comp (arr (E.t x (A.tensor y' z))) (arr (B.whiskerL (E.F.mapObj x) (E.t y' z))))
        (arr (B.whiskerL (E.F.mapObj x) (B.whiskerR (E.F.mapHom v) (E.F.mapObj z)))))
      (comp (arr (M := B.toGrayMonoid) (E.F.mapHom (A.whiskerL x (A.whiskerR v z))))
        (comp (arr (E.t x (A.tensor y z))) (arr (B.whiskerL (E.F.mapObj x) (E.t y z))))) := by
  have k := ((cell_l E x (A.whiskerR v z)).horiz
      (Cell.ofI (B.whiskerL (E.F.mapObj x) (E.t y z)))).vert
    (((Cell.ofI (E.t x (A.tensor y' z))).horiz
      (Cell.left (E.F.mapObj x) (E.r v z).hom)).bound rfl (by rw [arr_Lcomp, comp_assoc]))
  exact k.bound (by rw [arr_Lcomp, comp_assoc]) (comp_assoc _ _ _)

theorem cell_aSrc₃ (x y : A.Obj) {z z' : A.Obj} (w : A.Hom z z') :
    Cell (aSrc₃ E x y w) (B.tensor (B.tensor (E.F.mapObj x) (E.F.mapObj y)) (E.F.mapObj z))
      (E.F.mapObj (A.tensor (A.tensor x y) z'))
      (comp (comp (arr (E.t (A.tensor x y) z')) (arr (B.whiskerR (E.t x y) (E.F.mapObj z'))))
        (arr (B.whiskerL (B.tensor (E.F.mapObj x) (E.F.mapObj y)) (E.F.mapHom w))))
      (comp (arr (M := B.toGrayMonoid) (E.F.mapHom (A.whiskerL (A.tensor x y) w)))
        (comp (arr (E.t (A.tensor x y) z)) (arr (B.whiskerR (E.t x y) (E.F.mapObj z))))) := by
  have k := ((cell_l E (A.tensor x y) w).horiz
      (Cell.ofI (B.whiskerR (E.t x y) (E.F.mapObj z)))).vert
    (((Cell.ofI (E.t (A.tensor x y) z')).horiz
      (cell_inter (E.t x y) (E.F.mapHom w))).bound rfl (comp_assoc _ _ _).symm)
  exact k.bound (comp_assoc _ _ _).symm (comp_assoc _ _ _)

theorem cell_aTgt₃ (x y : A.Obj) {z z' : A.Obj} (w : A.Hom z z') :
    Cell (aTgt₃ E x y w) (B.tensor (E.F.mapObj x) (B.tensor (E.F.mapObj y) (E.F.mapObj z)))
      (E.F.mapObj (A.tensor x (A.tensor y z')))
      (comp (comp (arr (E.t x (A.tensor y z'))) (arr (B.whiskerL (E.F.mapObj x) (E.t y z'))))
        (arr (B.whiskerL (E.F.mapObj x) (B.whiskerL (E.F.mapObj y) (E.F.mapHom w)))))
      (comp (arr (M := B.toGrayMonoid) (E.F.mapHom (A.whiskerL x (A.whiskerL y w))))
        (comp (arr (E.t x (A.tensor y z))) (arr (B.whiskerL (E.F.mapObj x) (E.t y z))))) := by
  have k := ((cell_l E x (A.whiskerL y w)).horiz
      (Cell.ofI (B.whiskerL (E.F.mapObj x) (E.t y z)))).vert
    (((Cell.ofI (E.t x (A.tensor y z'))).horiz
      (Cell.left (E.F.mapObj x) (E.l y w).hom)).bound rfl (by rw [arr_Lcomp, comp_assoc]))
  exact k.bound (by rw [arr_Lcomp, comp_assoc]) (comp_assoc _ _ _)

theorem cell_luSrc {x x' : A.Obj} (f : A.Hom x x') :
    Cell (luSrc E f) (B.tensor B.unit (E.F.mapObj x)) (E.F.mapObj (A.tensor A.unit x'))
      (comp (comp (arr (E.t A.unit x')) (arr (B.whiskerR E.e (E.F.mapObj x'))))
        (arr (B.whiskerL B.unit (E.F.mapHom f))))
      (comp (arr (M := B.toGrayMonoid) (E.F.mapHom (A.whiskerL A.unit f)))
        (comp (arr (E.t A.unit x)) (arr (B.whiskerR E.e (E.F.mapObj x))))) := by
  have k := ((cell_l E A.unit f).horiz (Cell.ofI (B.whiskerR E.e (E.F.mapObj x)))).vert
    (((Cell.ofI (E.t A.unit x')).horiz
      (cell_inter E.e (E.F.mapHom f))).bound rfl (comp_assoc _ _ _).symm)
  exact k.bound (comp_assoc _ _ _).symm (comp_assoc _ _ _)

theorem cell_ruSrc {x x' : A.Obj} (f : A.Hom x x') :
    Cell (ruSrc E f) (B.tensor (E.F.mapObj x) B.unit) (E.F.mapObj (A.tensor x' A.unit))
      (comp (comp (arr (E.t x' A.unit)) (arr (B.whiskerL (E.F.mapObj x') E.e)))
        (arr (B.whiskerR (E.F.mapHom f) B.unit)))
      (comp (arr (M := B.toGrayMonoid) (E.F.mapHom (A.whiskerR f A.unit)))
        (comp (arr (E.t x A.unit)) (arr (B.whiskerL (E.F.mapObj x) E.e)))) := by
  have k := ((cell_r E f A.unit).horiz (Cell.ofI (B.whiskerL (E.F.mapObj x) E.e))).vert
    (((Cell.ofI (E.t x' A.unit)).horiz
      (cell_interInv (E.F.mapHom f) E.e)).bound rfl (comp_assoc _ _ _).symm)
  exact k.bound (comp_assoc _ _ _).symm (comp_assoc _ _ _)

/-- The equation `a_nat₁` compares two cells on one boundary, for every comparison. -/
theorem a_nat₁_meaningful {x x' : A.Obj} (u : A.Hom x x') (y z : A.Obj) :
    Meaningful
      (V (H (I (E.F.mapHom (A.whiskerR (A.whiskerR u y) z))) (pack (E.a x y z).hom))
        (aSrc₁ E u y z))
      (V (aTgt₁ E u y z)
        (H (pack (E.a x' y z).hom)
          (I (B.whiskerR (B.whiskerR (E.F.mapHom u) (E.F.mapObj y)) (E.F.mapObj z))))) := by
  have hL := ((Cell.ofI (B := B) (E.F.mapHom (A.whiskerR (A.whiskerR u y) z))).horiz
      (cell_a E x y z)).vert (cell_aSrc₁ E u y z)
  have hR := (cell_aTgt₁ E u y z).vert
    ((((cell_a E x' y z).horiz (Cell.ofI (B.whiskerR (B.whiskerR (E.F.mapHom u)
      (E.F.mapObj y)) (E.F.mapObj z)))).cast (B.G.assoc₁ _ _ _)
        (congrArg E.F.mapObj (A.G.assoc₁ x' y z))).bound rfl (by rw [arr_RR]))
  exact Meaningful.ofCells hL ((hR.cast (B.G.assoc₁ _ _ _).symm
    (congrArg E.F.mapObj (A.G.assoc₁ x' y z)).symm).bound rfl
      (by rw [arr_map E.F (arr_RR u y z)]))

/-- The equation `a_nat₂` compares two cells on one boundary, for every comparison. -/
theorem a_nat₂_meaningful (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') (z : A.Obj) :
    Meaningful
      (V (H (I (E.F.mapHom (A.whiskerR (A.whiskerL x v) z))) (pack (E.a x y z).hom))
        (aSrc₂ E x v z))
      (V (aTgt₂ E x v z)
        (H (pack (E.a x y' z).hom)
          (I (B.whiskerR (B.whiskerL (E.F.mapObj x) (E.F.mapHom v)) (E.F.mapObj z))))) := by
  have hL := ((Cell.ofI (B := B) (E.F.mapHom (A.whiskerR (A.whiskerL x v) z))).horiz
      (cell_a E x y z)).vert (cell_aSrc₂ E x v z)
  have hR := (cell_aTgt₂ E x v z).vert
    ((((cell_a E x y' z).horiz (Cell.ofI (B.whiskerR (B.whiskerL (E.F.mapObj x)
      (E.F.mapHom v)) (E.F.mapObj z)))).cast (B.G.assoc₁ _ _ _)
        (congrArg E.F.mapObj (A.G.assoc₁ x y' z))).bound rfl (by rw [arr_RL]))
  exact Meaningful.ofCells hL ((hR.cast (B.G.assoc₁ _ _ _).symm
    (congrArg E.F.mapObj (A.G.assoc₁ x y' z)).symm).bound rfl
      (by rw [arr_map E.F (arr_RL x v z)]))

/-- The equation `a_nat₃` compares two cells on one boundary, for every comparison. -/
theorem a_nat₃_meaningful (x y : A.Obj) {z z' : A.Obj} (w : A.Hom z z') :
    Meaningful
      (V (H (I (E.F.mapHom (A.whiskerL (A.tensor x y) w))) (pack (E.a x y z).hom))
        (aSrc₃ E x y w))
      (V (aTgt₃ E x y w)
        (H (pack (E.a x y z').hom)
          (I (B.whiskerL (B.tensor (E.F.mapObj x) (E.F.mapObj y)) (E.F.mapHom w))))) := by
  have hL := ((Cell.ofI (B := B) (E.F.mapHom (A.whiskerL (A.tensor x y) w))).horiz
      (cell_a E x y z)).vert (cell_aSrc₃ E x y w)
  have hR := (cell_aTgt₃ E x y w).vert
    ((((cell_a E x y z').horiz (Cell.ofI (B.whiskerL (B.tensor (E.F.mapObj x)
      (E.F.mapObj y)) (E.F.mapHom w)))).cast (B.G.assoc₁ _ _ _)
        (congrArg E.F.mapObj (A.G.assoc₁ x y z'))).bound rfl (by rw [arr_LL]))
  exact Meaningful.ofCells hL ((hR.cast (B.G.assoc₁ _ _ _).symm
    (congrArg E.F.mapObj (A.G.assoc₁ x y z')).symm).bound rfl
      (by rw [arr_map E.F (arr_LL x y w)]))

/-- The equation `lu_nat` compares two cells on one boundary, for every comparison. -/
theorem lu_nat_meaningful {x x' : A.Obj} (f : A.Hom x x') :
    Meaningful
      (V (H (I (E.F.mapHom (A.whiskerL A.unit f))) (pack (E.lu x).hom)) (luSrc E f))
      (V (I (E.F.mapHom f))
        (H (pack (E.lu x').hom) (I (B.whiskerL B.unit (E.F.mapHom f))))) := by
  have hL := (((Cell.ofI (B := B) (E.F.mapHom (A.whiskerL A.unit f))).horiz
      (cell_lu E x)).vert (cell_luSrc E f)).bound rfl
        (comp_id _ (congrArg E.F.mapObj (A.G.id_comp₁ x)).symm)
  have hR := (Cell.ofI (B := B) (E.F.mapHom f)).vert
    ((((cell_lu E x').horiz (Cell.ofI (B.whiskerL B.unit (E.F.mapHom f)))).cast
      (B.G.id_comp₁ _) (congrArg E.F.mapObj (A.G.id_comp₁ x'))).bound rfl
        ((id_comp _ (B.G.id_comp₁ _).symm).trans (arr_unitL _)))
  exact Meaningful.ofCells hL ((hR.cast (B.G.id_comp₁ _).symm
    (congrArg E.F.mapObj (A.G.id_comp₁ x')).symm).bound rfl
      (arr_map E.F (arr_unitL f)).symm)

/-- The equation `ru_nat` compares two cells on one boundary, for every comparison. -/
theorem ru_nat_meaningful {x x' : A.Obj} (f : A.Hom x x') :
    Meaningful
      (V (H (I (E.F.mapHom (A.whiskerR f A.unit))) (pack (E.ru x).hom)) (ruSrc E f))
      (V (I (E.F.mapHom f))
        (H (pack (E.ru x').hom) (I (B.whiskerR (E.F.mapHom f) B.unit)))) := by
  have hL := (((Cell.ofI (B := B) (E.F.mapHom (A.whiskerR f A.unit))).horiz
      (cell_ru E x)).vert (cell_ruSrc E f)).bound rfl
        (comp_id _ (congrArg E.F.mapObj (A.G.comp₁_id x)).symm)
  have hR := (Cell.ofI (B := B) (E.F.mapHom f)).vert
    ((((cell_ru E x').horiz (Cell.ofI (B.whiskerR (E.F.mapHom f) B.unit))).cast
      (B.G.comp₁_id _) (congrArg E.F.mapObj (A.G.comp₁_id x'))).bound rfl
        ((id_comp _ (B.G.comp₁_id _).symm).trans (arr_unitR _)))
  exact Meaningful.ofCells hL ((hR.cast (B.G.comp₁_id _).symm
    (congrArg E.F.mapObj (A.G.comp₁_id x')).symm).bound rfl
      (arr_map E.F (arr_unitR f)).symm)
end Inhabited

/-- Both sides of all five equations are inhabited singletons, for an arbitrary
comparison and arbitrary inputs. -/
theorem naturality_inhabited {A B : Braided} (E : Comparison A B) :
    (∀ {x x' : A.Obj} (u : A.Hom x x') (y z : A.Obj),
      Boundary.Singleton (V (H (I (E.F.mapHom (A.whiskerR (A.whiskerR u y) z)))
        (pack (E.a x y z).hom)) (aSrc₁ E u y z)) ∧
      Boundary.Singleton (V (aTgt₁ E u y z) (H (pack (E.a x' y z).hom)
        (I (B.whiskerR (B.whiskerR (E.F.mapHom u) (E.F.mapObj y)) (E.F.mapObj z)))))) ∧
    (∀ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') (z : A.Obj),
      Boundary.Singleton (V (H (I (E.F.mapHom (A.whiskerR (A.whiskerL x v) z)))
        (pack (E.a x y z).hom)) (aSrc₂ E x v z)) ∧
      Boundary.Singleton (V (aTgt₂ E x v z) (H (pack (E.a x y' z).hom)
        (I (B.whiskerR (B.whiskerL (E.F.mapObj x) (E.F.mapHom v)) (E.F.mapObj z)))))) ∧
    (∀ (x y : A.Obj) {z z' : A.Obj} (w : A.Hom z z'),
      Boundary.Singleton (V (H (I (E.F.mapHom (A.whiskerL (A.tensor x y) w)))
        (pack (E.a x y z).hom)) (aSrc₃ E x y w)) ∧
      Boundary.Singleton (V (aTgt₃ E x y w) (H (pack (E.a x y z').hom)
        (I (B.whiskerL (B.tensor (E.F.mapObj x) (E.F.mapObj y)) (E.F.mapHom w)))))) ∧
    (∀ {x x' : A.Obj} (f : A.Hom x x'),
      Boundary.Singleton (V (H (I (E.F.mapHom (A.whiskerL A.unit f)))
        (pack (E.lu x).hom)) (luSrc E f)) ∧
      Boundary.Singleton (V (I (E.F.mapHom f)) (H (pack (E.lu x').hom)
        (I (B.whiskerL B.unit (E.F.mapHom f)))))) ∧
    (∀ {x x' : A.Obj} (f : A.Hom x x'),
      Boundary.Singleton (V (H (I (E.F.mapHom (A.whiskerR f A.unit)))
        (pack (E.ru x).hom)) (ruSrc E f)) ∧
      Boundary.Singleton (V (I (E.F.mapHom f)) (H (pack (E.ru x').hom)
        (I (B.whiskerR (E.F.mapHom f) B.unit))))) :=
  ⟨fun u y z => ⟨(a_nat₁_meaningful E u y z).left, (a_nat₁_meaningful E u y z).right⟩,
   fun x _ _ v z => ⟨(a_nat₂_meaningful E x v z).left, (a_nat₂_meaningful E x v z).right⟩,
   fun x y _ _ w => ⟨(a_nat₃_meaningful E x y w).left, (a_nat₃_meaningful E x y w).right⟩,
   fun f => ⟨(lu_nat_meaningful E f).left, (lu_nat_meaningful E f).right⟩,
   fun f => ⟨(ru_nat_meaningful E f).left, (ru_nat_meaningful E f).right⟩⟩

/-! ## Interchangers against a path arrow -/
section PathInterchange
open Slide
variable {A : Braided}

theorem inter_pathL {a b c d : A.Obj} (e : a = b) (v : A.Hom c d) :
    pack (A.inter (A.eqToHom₁ e) v) = I (A.whiskerL a v) := by
  cases e; exact unit_l a v

theorem inter_pathR {a b c d : A.Obj} (u : A.Hom a b) (e : c = d) :
    pack (A.inter u (A.eqToHom₁ e)) = I (A.whiskerR u c) := by
  cases e; exact unit_r u c

theorem plain_interL {a b c d : A.Obj} (e : a = b) (v : A.Hom c d) :
    Plain (A.inter (A.eqToHom₁ e) v) := plainAny (inter_pathL e v)

theorem plain_interInvR {a b c d : A.Obj} (u : A.Hom a b) (e : c = d) :
    Plain (A := A) (A.G.interInv u (A.eqToHom₁ e)) :=
  plainInv ⟨A.G.inter u (A.eqToHom₁ e), A.G.interInv u (A.eqToHom₁ e),
    A.G.inter_inv_comp _ _, A.G.inter_comp_inv _ _⟩ (plainAny (inter_pathR u e))
end PathInterchange

/-! ## Evaluation

Every cell in the five equations is a transport along an equality of 1-cells.
Two such cells with one boundary agree. -/
section Evaluation
open Slide Boundary
variable {A : Braided}

/-- All members of the set are transports along equalities of 1-cells. -/
structure AllPlain (S : SetC A) : Prop where
  plain : ∀ {x y : A.Obj} {f g : A.Hom x y} (u : A.Hom2 f g), S (.of u) → Plain u

namespace AllPlain
theorem ofPack {x y : A.Obj} {f g : A.Hom x y} {u : A.Hom2 f g} (h : Plain u) :
    AllPlain (pack u) := by
  constructor
  intro _ _ _ _ v hv
  change Wire.Packed.Box.of (A := A) v = Wire.Packed.Box.of u at hv
  cases hv; exact h

theorem ofI {x y : A.Obj} (f : A.Hom x y) : AllPlain (I f) := ofPack (plainId f)

theorem ofV {P Q : SetC A} (h : AllPlain P) (k : AllPlain Q) : AllPlain (V P Q) := by
  constructor
  rintro _ _ _ _ _ ⟨_, _, _, _, _, _, _, hu, hv, hw⟩
  cases hw; exact plainV (h.plain _ hu) (k.plain _ hv)

theorem ofH {P Q : SetC A} (h : AllPlain P) (k : AllPlain Q) : AllPlain (H P Q) := by
  constructor
  rintro _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, hu, hv, hw⟩
  cases hw; exact plainH (h.plain _ hu) (k.plain _ hv)

theorem ofL (a : A.Obj) {P : SetC A} (h : AllPlain P) : AllPlain (L a P) := by
  constructor
  rintro _ _ _ _ _ ⟨_, _, _, _, _, hu, hw⟩
  cases hw
  obtain ⟨e, he⟩ := h.plain _ hu
  cases e; cases he
  exact ⟨rfl, A.G.whiskerL₃_id _ _⟩

theorem ofR (a : A.Obj) {P : SetC A} (h : AllPlain P) : AllPlain (Rop a P) := by
  constructor
  rintro _ _ _ _ _ ⟨_, _, _, _, _, hu, hw⟩
  cases hw
  obtain ⟨e, he⟩ := h.plain _ hu
  cases e; cases he
  exact ⟨rfl, A.G.whiskerR₃_id _ _⟩

/-- Two plain cells on one boundary agree. -/
theorem eq {P Q : SetC A} (m : Meaningful P Q) (h : AllPlain P) (k : AllPlain Q) : P = Q := by
  obtain ⟨_, _, _, _, u, v, rfl, rfl, hm⟩ := m
  exact hm.mpr (Plain.eq (h.plain u rfl) (k.plain v rfl))
end AllPlain

variable (A) in
theorem eval_a (x y z : List A.Obj) : AllPlain (pack ((evaluation A).a x y z).hom) :=
  .ofPack (plainEq _)
variable (A) in
theorem eval_lu (x : List A.Obj) : AllPlain (pack ((evaluation A).lu x).hom) :=
  .ofPack (plainEq _)
variable (A) in
theorem eval_ru (x : List A.Obj) : AllPlain (pack ((evaluation A).ru x).hom) :=
  .ofPack (plainEq _)
theorem eval_r {x x' : List A.Obj} (u : (braided A).Hom x x') (y : List A.Obj) :
    AllPlain (pack ((evaluation A).r u y).hom) := .ofPack (Slide.flatR u y)
theorem eval_l (x : List A.Obj) {y y' : List A.Obj} (v : (braided A).Hom y y') :
    AllPlain (pack ((evaluation A).l x v).hom) := .ofPack (Slide.flatL x v)

variable (A)

theorem eval_a_nat₁ {x x' : (braided A).Obj} (u : (braided A).Hom x x')
    (y z : (braided A).Obj) :
    let E := evaluation A
    V (H (I (E.F.mapHom ((braided A).whiskerR ((braided A).whiskerR u y) z)))
        (pack (E.a x y z).hom)) (aSrc₁ E u y z) =
    V (aTgt₁ E u y z) (H (pack (E.a x' y z).hom)
      (I (A.whiskerR (A.whiskerR (E.F.mapHom u) (E.F.mapObj y)) (E.F.mapObj z)))) :=
  AllPlain.eq (a_nat₁_meaningful (evaluation A) u y z)
    (.ofV (.ofH (.ofI _) (eval_a A x y z))
      (.ofV (.ofH (eval_r _ _) (.ofI _)) (.ofH (.ofI _) (.ofR _ (eval_r _ _)))))
    (.ofV (.ofV (.ofH (eval_r _ _) (.ofI _))
        (.ofH (.ofI _) (.ofPack (plain_interInvR _ _))))
      (.ofH (eval_a A x' y z) (.ofI _)))

theorem eval_a_nat₂ (x : (braided A).Obj) {y y' : (braided A).Obj}
    (v : (braided A).Hom y y') (z : (braided A).Obj) :
    let E := evaluation A
    V (H (I (E.F.mapHom ((braided A).whiskerR ((braided A).whiskerL x v) z)))
        (pack (E.a x y z).hom)) (aSrc₂ E x v z) =
    V (aTgt₂ E x v z) (H (pack (E.a x y' z).hom)
      (I (A.whiskerR (A.whiskerL (E.F.mapObj x) (E.F.mapHom v)) (E.F.mapObj z)))) :=
  AllPlain.eq (a_nat₂_meaningful (evaluation A) x v z)
    (.ofV (.ofH (.ofI _) (eval_a A x y z))
      (.ofV (.ofH (eval_r _ _) (.ofI _)) (.ofH (.ofI _) (.ofR _ (eval_l _ _)))))
    (.ofV (.ofV (.ofH (eval_l _ _) (.ofI _)) (.ofH (.ofI _) (.ofL _ (eval_r _ _))))
      (.ofH (eval_a A x y' z) (.ofI _)))

theorem eval_a_nat₃ (x y : (braided A).Obj) {z z' : (braided A).Obj}
    (w : (braided A).Hom z z') :
    let E := evaluation A
    V (H (I (E.F.mapHom ((braided A).whiskerL ((braided A).tensor x y) w)))
        (pack (E.a x y z).hom)) (aSrc₃ E x y w) =
    V (aTgt₃ E x y w) (H (pack (E.a x y z').hom)
      (I (A.whiskerL (A.tensor (E.F.mapObj x) (E.F.mapObj y)) (E.F.mapHom w)))) :=
  AllPlain.eq (a_nat₃_meaningful (evaluation A) x y w)
    (.ofV (.ofH (.ofI _) (eval_a A x y z))
      (.ofV (.ofH (eval_l _ _) (.ofI _))
        (.ofH (.ofI _) (.ofPack (plain_interL _ _)))))
    (.ofV (.ofV (.ofH (eval_l _ _) (.ofI _)) (.ofH (.ofI _) (.ofL _ (eval_l _ _))))
      (.ofH (eval_a A x y z') (.ofI _)))

theorem eval_lu_nat {x x' : (braided A).Obj} (f : (braided A).Hom x x') :
    let E := evaluation A
    V (H (I (E.F.mapHom ((braided A).whiskerL (braided A).unit f))) (pack (E.lu x).hom))
        (luSrc E f) =
    V (I (E.F.mapHom f)) (H (pack (E.lu x').hom) (I (A.whiskerL A.unit (E.F.mapHom f)))) :=
  AllPlain.eq (lu_nat_meaningful (evaluation A) f)
    (.ofV (.ofH (.ofI _) (eval_lu A x))
      (.ofV (.ofH (eval_l _ _) (.ofI _))
        (.ofH (.ofI _) (.ofPack (plain_interL rfl _)))))
    (.ofV (.ofI _) (.ofH (eval_lu A x') (.ofI _)))

theorem eval_ru_nat {x x' : (braided A).Obj} (f : (braided A).Hom x x') :
    let E := evaluation A
    V (H (I (E.F.mapHom ((braided A).whiskerR f (braided A).unit))) (pack (E.ru x).hom))
        (ruSrc E f) =
    V (I (E.F.mapHom f)) (H (pack (E.ru x').hom) (I (A.whiskerR (E.F.mapHom f) A.unit))) :=
  AllPlain.eq (ru_nat_meaningful (evaluation A) f)
    (.ofV (.ofH (.ofI _) (eval_ru A x))
      (.ofV (.ofH (eval_r _ _) (.ofI _))
        (.ofH (.ofI _) (.ofPack (plain_interInvR _ rfl)))))
    (.ofV (.ofI _) (.ofH (eval_ru A x') (.ofI _)))
end Evaluation

/-! ## Inclusion

A 2-cell of `braided A` is a 2-cell of `A` between the evaluated words. Every
cell in the five equations is flat, meaning that it is a transport in `A`. -/
section Inclusion
open Slide Boundary FreeBraid Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
variable {A : Braided}

/-- All members of the set are transports in the underlying braided object. -/
structure AllFlat (S : SetC (braided A)) : Prop where
  flat : ∀ {x y : List A.Obj} {p q : (braided A).Hom x y} (u : (braided A).Hom2 p q),
    S (.of u) → Plain (A := A) u

namespace AllFlat
theorem ofPack {x y : List A.Obj} {p q : (braided A).Hom x y} {u : (braided A).Hom2 p q}
    (h : Plain (A := A) u) : AllFlat (pack (A := braided A) u) := by
  constructor
  intro _ _ _ _ v hv
  change Wire.Packed.Box.of (A := braided A) v = Wire.Packed.Box.of u at hv
  cases hv; exact h

theorem ofI {x y : List A.Obj} (p : (braided A).Hom x y) : AllFlat (I (A := braided A) p) :=
  ofPack (plainId (A := A) _)

theorem ofV {P Q : SetC (braided A)} (h : AllFlat P) (k : AllFlat Q) :
    AllFlat (V (A := braided A) P Q) := by
  constructor
  rintro _ _ _ _ _ ⟨_, _, _, _, _, _, _, hu, hv, hw⟩
  cases hw; exact plainV (A := A) (h.flat _ hu) (k.flat _ hv)

theorem ofL (i : List A.Obj) {P : SetC (braided A)} (h : AllFlat P) :
    AllFlat (L (A := braided A) i P) := by
  constructor
  rintro _ _ _ _ _ ⟨_, _, _, _, _, hu, hw⟩
  cases hw; exact Include.leftFlat i (h.flat _ hu)

theorem ofR (i : List A.Obj) {P : SetC (braided A)} (h : AllFlat P) :
    AllFlat (Rop (A := braided A) i P) := by
  constructor
  rintro _ _ _ _ _ ⟨_, _, _, _, _, hu, hw⟩
  cases hw; exact Include.rightFlat i (h.flat _ hu)

/-- Horizontal composites need the compositor to be plain at both ends, which
is part of `IsPlainAt.ofH`. -/
theorem ofAt {x y : List A.Obj} {p q : (braided A).Hom x y} {S : SetC (braided A)}
    (h : IsPlainAt p q S) : AllFlat S := by
  obtain ⟨u, rfl, hu⟩ := h; exact ofPack hu

/-- Two flat cells on one boundary agree. -/
theorem eq {P Q : SetC (braided A)} (m : Meaningful (B := braided A) P Q)
    (h : AllFlat P) (k : AllFlat Q) : P = Q := by
  obtain ⟨_, _, _, _, u, v, rfl, rfl, hm⟩ := m
  exact hm.mpr (Plain.eq (A := A) (h.flat u rfl) (k.flat v rfl))
end AllFlat

/-! ### Flatness of the constraint cells -/

theorem flat_pathCmp {x y : List A.Obj} {p q : Hom1 A x y}
    (P : Include.PathView (A := A) p) (Q : Include.PathView (A := A) q)
    (hP : Plain (A := A) P.cell.hom) (hQ : Plain (A := A) Q.cell.hom) :
    Plain (A := A) (Include.pathCmp P Q).hom :=
  plainV (A := A) (plainV (A := A) (plainInv Q.cell hQ) (plainEq _)) hP

theorem flat_viewComp {x y z : List A.Obj} {p : Hom1 A y z} {q : Hom1 A x y}
    (P : Include.PathView (A := A) p) (Q : Include.PathView (A := A) q)
    (hc : Clean p q) (hP : Plain (A := A) P.cell.hom) (hQ : Plain (A := A) Q.cell.hom) :
    Plain (A := A) (Include.viewComp P Q).cell.hom :=
  plainV (A := A) (plainH (A := A) hP hQ) hc

theorem flat_viewCast {x y : List A.Obj} (e : x = y) :
    Plain (A := A) (Include.viewCast (A := A) e).cell.hom := by
  cases e; exact plainId _

theorem flat_reidx {a a' b b' : A.Obj} (ha : a = a') (hb : b = b')
    {f g : A.Hom a b} (e : IsoA A f g) (h : Plain (A := A) e.hom) :
    Plain (A := A) (isoA_reidx A ha hb e).hom := by
  cases ha; cases hb; exact h

theorem flat_viewL (i : List A.Obj) {x y : List A.Obj} (e : foldObj A x = foldObj A y) :
    Plain (A := A) (Include.viewL i (Include.viewLift (A := A) e)).cell.hom := by
  refine plainV (A := A) (flat_reidx _ _ _ ?_) (plainEq _)
  have k : ∀ {f g : A.Hom (foldObj A x) (foldObj A y)} (h : f = g),
      Plain (A := A) (A.whiskerL2 (foldObj A i) (A.eqToHom₂ h)) := by
    intro f g h; cases h; exact ⟨rfl, A.G.whiskerL₃_id _ _⟩
  exact k _

theorem flat_viewR {x y : List A.Obj} (e : foldObj A x = foldObj A y) (i : List A.Obj) :
    Plain (A := A) (Include.viewR (Include.viewLift (A := A) e) i).cell.hom := by
  refine plainV (A := A) (flat_reidx _ _ _ ?_) (plainEq _)
  have k : ∀ {f g : A.Hom (foldObj A x) (foldObj A y)} (h : f = g),
      Plain (A := A) (A.whiskerR2 (A.eqToHom₂ h) (foldObj A i)) := by
    intro f g h; cases h; exact ⟨rfl, A.G.whiskerR₃_id _ _⟩
  exact k _

theorem clean_castL {x y z : List A.Obj} (e : y = z) (p : Hom1 A x y) :
    Clean ((monoid A).eqToHom₁ e) p := by
  cases e; exact clean_idL p

theorem flat_lu (x : A.Obj) : Plain (A := A) ((Include.inclusion A).lu x).hom :=
  flat_pathCmp _ _
    (flat_viewComp _ _ (cleanL _ _) (plainEq _) (flat_viewR _ _))
    (flat_viewComp _ _ (clean_castL _ _) (flat_viewCast _) (flat_viewCast _))

theorem flat_ru (x : A.Obj) : Plain (A := A) ((Include.inclusion A).ru x).hom :=
  flat_pathCmp _ _
    (flat_viewComp _ _ (cleanL _ _) (plainEq _) (flat_viewL _ _))
    (flat_viewComp _ _ (clean_castL _ _) (flat_viewCast _) (flat_viewCast _))

/-- The free interchanger of a path arrow against any single arrow is flat. -/
theorem flat_inter {x y z w : List A.Obj} (e : foldObj A x = foldObj A y)
    (v : A.Hom (foldObj A z) (foldObj A w)) :
    Plain (A := A) (freeInter (lift (A := A) (i := x) (j := y) (A.eqToHom₁ e))
      (lift (A := A) (i := z) (j := w) v)) := by
  rw [Cubical.inter]
  unfold conj
  refine plainV (A := A) (plainInv _ (Include.quickL ⟨_, rfl⟩))
    (plainV (A := A) ?_ (Include.quickL ⟨_, rfl⟩))
  refine plainAny (d := A.whiskerL (foldObj A x) v) ?_
  rw [readCross, value, value]
  exact inter_pathL e v

theorem flat_interInv {x y z w : List A.Obj} (u : A.Hom (foldObj A x) (foldObj A y))
    (e : foldObj A z = foldObj A w) :
    Plain (A := A) (freeInterInv (lift (A := A) (i := x) (j := y) u)
      (lift (A := A) (i := z) (j := w) (A.eqToHom₁ e))) := by
  rw [Cubical.interInv]
  unfold conj
  refine plainV (A := A) (plainInv _ (Include.quickL ⟨_, rfl⟩))
    (plainV (A := A) ?_ (Include.quickL ⟨_, rfl⟩))
  obtain ⟨d, hd⟩ := plain_interInvR u e
  refine plainAny (d := A.comp₁ (A.whiskerL (foldObj A y) (A.eqToHom₁ e))
    (A.whiskerR u (foldObj A z))) ?_
  rw [readUncross, value, value]
  exact (congrArg (pack (A := A)) hd).trans (identity d)

/-- Composition on the left of a single arrow. -/
theorem flatHl {x y z : List A.Obj} {p : Hom1 A y z} {q q' : Hom1 A x y}
    {S : SetC (braided A)} (hp : Include.Short p) (h : IsPlainAt (A := A) q q' S) :
    AllFlat (H (A := braided A) (I (A := braided A) (x := y) (y := z) p) S) :=
  .ofAt (.ofH (.ofI _) h (Include.quickL hp) (Include.quickL hp))

/-- Composition on the right of a single arrow. -/
theorem flatHr {x y z : List A.Obj} {p p' : Hom1 A y z} {q : Hom1 A x y}
    {S : SetC (braided A)} (hq : Include.Short q) (h : IsPlainAt (A := A) p p' S) :
    AllFlat (H (A := braided A) S (I (A := braided A) (x := x) (y := y) q)) :=
  .ofAt (.ofH h (.ofI _) (Include.quickR hq) (Include.quickR hq))

variable (A)

theorem incl_a_nat₁ {x x' : A.Obj} (u : A.Hom x x') (y z : A.Obj) :
    let E := Include.inclusion A
    V (A := braided A) (H (I (E.F.mapHom (A.whiskerR (A.whiskerR u y) z)))
        (pack (E.a x y z).hom)) (aSrc₁ E u y z) =
    V (aTgt₁ E u y z) (H (pack (E.a x' y z).hom)
      (I ((braided A).whiskerR ((braided A).whiskerR (E.F.mapHom u) (E.F.mapObj y))
        (E.F.mapObj z)))) :=
  AllFlat.eq (a_nat₁_meaningful (Include.inclusion A) u y z)
    (.ofV (flatHl ⟨_, rfl⟩ (.ofPack _ (plain_incl_a x y z)))
      (.ofV (flatHr ⟨_, rfl⟩ (.ofPack _ (Include.rFlat _ _))) (flatHl ⟨_, rfl⟩ (.ofR _ (.ofPack _ (Include.rFlat _ _))))))
    (.ofV (.ofV (flatHr ⟨_, rfl⟩ (.ofPack _ (Include.rFlat _ _)))
        (flatHl ⟨_, rfl⟩ (.ofPack _ (flat_interInv _ _))))
      (flatHr ⟨_, rfl⟩ (.ofPack _ (plain_incl_a x' y z))))

theorem incl_a_nat₂ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') (z : A.Obj) :
    let E := Include.inclusion A
    V (A := braided A) (H (I (E.F.mapHom (A.whiskerR (A.whiskerL x v) z)))
        (pack (E.a x y z).hom)) (aSrc₂ E x v z) =
    V (aTgt₂ E x v z) (H (pack (E.a x y' z).hom)
      (I ((braided A).whiskerR ((braided A).whiskerL (E.F.mapObj x) (E.F.mapHom v))
        (E.F.mapObj z)))) :=
  AllFlat.eq (a_nat₂_meaningful (Include.inclusion A) x v z)
    (.ofV (flatHl ⟨_, rfl⟩ (.ofPack _ (plain_incl_a x y z)))
      (.ofV (flatHr ⟨_, rfl⟩ (.ofPack _ (Include.rFlat _ _))) (flatHl ⟨_, rfl⟩ (.ofR _ (.ofPack _ (Include.lFlat _ _))))))
    (.ofV (.ofV (flatHr ⟨_, rfl⟩ (.ofPack _ (Include.lFlat _ _))) (flatHl ⟨_, rfl⟩ (.ofL _ (.ofPack _ (Include.rFlat _ _)))))
      (flatHr ⟨_, rfl⟩ (.ofPack _ (plain_incl_a x y' z))))

theorem incl_a_nat₃ (x y : A.Obj) {z z' : A.Obj} (w : A.Hom z z') :
    let E := Include.inclusion A
    V (A := braided A) (H (I (E.F.mapHom (A.whiskerL (A.tensor x y) w)))
        (pack (E.a x y z).hom)) (aSrc₃ E x y w) =
    V (aTgt₃ E x y w) (H (pack (E.a x y z').hom)
      (I ((braided A).whiskerL ((braided A).tensor (E.F.mapObj x) (E.F.mapObj y))
        (E.F.mapHom w)))) :=
  AllFlat.eq (a_nat₃_meaningful (Include.inclusion A) x y w)
    (.ofV (flatHl ⟨_, rfl⟩ (.ofPack _ (plain_incl_a x y z)))
      (.ofV (flatHr ⟨_, rfl⟩ (.ofPack _ (Include.lFlat _ _)))
        (flatHl ⟨_, rfl⟩ (.ofPack _ (flat_inter _ _)))))
    (.ofV (.ofV (flatHr ⟨_, rfl⟩ (.ofPack _ (Include.lFlat _ _))) (flatHl ⟨_, rfl⟩ (.ofL _ (.ofPack _ (Include.lFlat _ _)))))
      (flatHr ⟨_, rfl⟩ (.ofPack _ (plain_incl_a x y z'))))

theorem incl_lu_nat {x x' : A.Obj} (f : A.Hom x x') :
    let E := Include.inclusion A
    V (A := braided A) (H (I (E.F.mapHom (A.whiskerL A.unit f))) (pack (E.lu x).hom))
        (luSrc E f) =
    V (I (A := braided A) (E.F.mapHom f)) (H (pack (E.lu x').hom)
      (I (A := braided A) ((braided A).whiskerL (braided A).unit (E.F.mapHom f)))) :=
  AllFlat.eq (lu_nat_meaningful (Include.inclusion A) f)
    (.ofV (flatHl ⟨_, rfl⟩ (.ofPack _ (flat_lu x)))
      (.ofV (flatHr ⟨_, rfl⟩ (.ofPack _ (Include.lFlat _ _)))
        (flatHl ⟨_, rfl⟩ (.ofPack _ (flat_inter _ _)))))
    (.ofV (.ofI _) (flatHr ⟨_, rfl⟩ (.ofPack _ (flat_lu x'))))

theorem incl_ru_nat {x x' : A.Obj} (f : A.Hom x x') :
    let E := Include.inclusion A
    V (A := braided A) (H (I (E.F.mapHom (A.whiskerR f A.unit))) (pack (E.ru x).hom))
        (ruSrc E f) =
    V (I (A := braided A) (E.F.mapHom f)) (H (pack (E.ru x').hom)
      (I (A := braided A) ((braided A).whiskerR (E.F.mapHom f) (braided A).unit))) :=
  AllFlat.eq (ru_nat_meaningful (Include.inclusion A) f)
    (.ofV (flatHl ⟨_, rfl⟩ (.ofPack _ (flat_ru x)))
      (.ofV (flatHr ⟨_, rfl⟩ (.ofPack _ (Include.rFlat _ _)))
        (flatHl ⟨_, rfl⟩ (.ofPack _ (flat_interInv _ _)))))
    (.ofV (.ofI _) (flatHr ⟨_, rfl⟩ (.ofPack _ (flat_ru x'))))
end Inclusion

/-! ## Headline statements -/

/-- Evaluation out of the sharp model, with natural constraints. -/
def naturalEvaluation (A : FullBraided) :
    NaturalFullBiequiv (fullSharp A).toFullBraided A where
  toFullBraidedMonoidalBiequiv := fullEvaluation A
  a_nat₁ := eval_a_nat₁ A.toBraided
  a_nat₂ x _ _ v z := eval_a_nat₂ A.toBraided x v z
  a_nat₃ x y _ _ w := eval_a_nat₃ A.toBraided x y w
  lu_nat := eval_lu_nat A.toBraided
  ru_nat := eval_ru_nat A.toBraided

/-- Inclusion into the sharp model, with natural constraints. -/
def naturalInclusion (A : FullBraided) :
    NaturalFullBiequiv A (fullSharp A).toFullBraided where
  toFullBraidedMonoidalBiequiv := fullInclusion A
  a_nat₁ := incl_a_nat₁ A.toBraided
  a_nat₂ x _ _ v z := incl_a_nat₂ A.toBraided x v z
  a_nat₃ x y _ _ w := incl_a_nat₃ A.toBraided x y w
  lu_nat := incl_lu_nat A.toBraided
  ru_nat := incl_ru_nat A.toBraided

/-- `FullTwoSided` with natural constraints in both directions. -/
structure NaturalTwoSided (D : FullBraided) (C : FullCrans4Tas) where
  out : NaturalFullBiequiv C.toFullBraided D
  into : NaturalFullBiequiv D C.toFullBraided
  out_eq : out.toComparison.F = into.toComparison.inv
  into_eq : into.toComparison.F = out.toComparison.inv

/-- Forget the naturality of the constraints. -/
def NaturalTwoSided.toFullTwoSided {D : FullBraided} {C : FullCrans4Tas}
    (h : NaturalTwoSided D C) : FullTwoSided D C where
  out := h.out.toFullBraidedMonoidalBiequiv
  into := h.into.toFullBraidedMonoidalBiequiv
  out_eq := h.out_eq
  into_eq := h.into_eq

def naturalBothWays (A : FullBraided) : NaturalTwoSided A (fullSharp A) where
  out := naturalEvaluation A
  into := naturalInclusion A
  out_eq := rfl
  into_eq := rfl

/-- The natural statement refines the existing one: same model, same two
comparisons. -/
theorem naturalBothWays_refines (A : FullBraided) :
    (naturalBothWays A).toFullTwoSided = fullBothWays A := rfl

/-- Two-sided sharp resolution whose associator and unitor comparisons are
modifications. -/
def natural_sharp_resolution (A : FullBraided) :
    Σ C : FullCrans4Tas, NaturalTwoSided A C :=
  ⟨fullSharp A, naturalBothWays A⟩

#print axioms a_nat₁_meaningful
#print axioms a_nat₂_meaningful
#print axioms a_nat₃_meaningful
#print axioms lu_nat_meaningful
#print axioms ru_nat_meaningful
#print axioms naturality_inhabited
#print axioms naturalEvaluation
#print axioms naturalInclusion
#print axioms naturalBothWays
#print axioms naturalBothWays_refines
#print axioms natural_sharp_resolution

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
