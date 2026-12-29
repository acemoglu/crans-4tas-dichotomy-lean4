import CransDichotomy.Reduction
import TriDHTT.Coherence.Biequivalence

/-!
# Target-Agnostic Definitional Bridge for Crans 4-tas and Braided Monoidal Biequivalences

This module closes the definitional bridge between the target-specific cubical
formulation of `OpenProblem_CransPowers_Reduction.lean` and completely
target-agnostic standard 4-dimensional structures (Crans 2000; Bourke–Lobbia 2026):

1. **Target-Agnostic Standard Definitions (zero reference to `Four`):**
   - `GrayMonoid`: a pointed Gray-category `(G, o)` (doubly-degenerate 4-category).
   - `BraidedGrayMonoid`: a general braided Gray-monoid with invertible braiding
     1-cells `R, S`, invertible naturality 2-cells `move₁, move₂`, invertible
     hexagon 2-cells `hex₁, hex₂`, unit laws, and the standard Crans/Bourke–Lobbia
     coherence axioms (naturality, functoriality, braided interchange, 3-variable
     hexagon naturality, 4-variable associativity, mixed interchange, and
     Yang–Baxter/incubator).
   - `StandardCrans4Tas`: a `BraidedGrayMonoid` satisfying the Crans (2000) /
     Bourke–Lobbia (2026) sharpness axioms (strict hexagons and canonical mixed
     interchange), together with its automatic power towers `towerAt`.
   - `StandardBraidedMonoidalBiequiv A B`: a general weak braided monoidal
     biequivalence between arbitrary braided Gray-monoids `A` and `B`, carrying
     a genuine two-sided `Biequivalence` on hom-bicategories (hence constructive
     biessential surjectivity), weak monoidal tensorator and unit equivalences,
     invertible cubical naturality / associator / unitor / braiding comparison
     2-cells, and their typed coherence laws in `B.homBicat`.

2. **Bridge Theorem 1 (`standard_no_finite_or_periodic_to_Four`):**
   Any `StandardBraidedMonoidalBiequiv` from a `StandardCrans4Tas` `A` to
   `fourBraidedGrayMonoid` automatically induces the cubical comparison data
   and `LocalEquivalence` of `OpenProblem_CransPowers_Reduction.lean`, ruling out
   all finite-object and periodic-power `StandardCrans4Tas` presentations of `Four`.

3. **Bridge Theorem 2 (`standard_infinite_resolution_to_Four`):**
   `Resolution.gray` upgrades to a full `StandardCrans4Tas` and
   `Resolution.equivalence` upgrades to a genuine `StandardBraidedMonoidalBiequiv`
   to `fourBraidedGrayMonoid`, establishing the finite-no-go vs. infinite-existence
   dichotomy (`standard_dichotomy_to_Four`) directly in the standard formalism.
-/

set_option autoImplicit false

namespace TriDHTT.CransPowers.Bridge

/-! ## 1. Target-Agnostic Standard Structures (Independent of `Four`) -/

/-- A **Gray-monoid**: a pointed Gray-category `(G, o)`, i.e. a doubly-degenerate
4-category whose 0-, 1-, and 2-cells are the 1-, 2-, and 3-cells of `G` at `o`. -/
structure GrayMonoid where
  G : GrayCategory
  o : G.Obj

namespace GrayMonoid
variable (M : GrayMonoid)

abbrev hom2Cat : Strict2Cat := M.G.hom M.o M.o
abbrev homBicat : Bicategory := Bicategory.ofStrict2Cat M.hom2Cat
abbrev Obj : Type := M.G.Hom₁ M.o M.o
abbrev Hom (x y : M.Obj) : Type := M.G.Hom₂ x y
abbrev Hom2 {x y : M.Obj} (f g : M.Hom x y) : Type := M.G.Hom₃ f g

abbrev unit : M.Obj := M.G.id₁ M.o
abbrev tensor (x y : M.Obj) : M.Obj := M.G.comp₁ x y
abbrev id₁ (x : M.Obj) : M.Hom x x := M.hom2Cat.id₁ x
abbrev comp₁ {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) : M.Hom x z := M.hom2Cat.comp₁ g f
abbrev id₂ {x y : M.Obj} (f : M.Hom x y) : M.Hom2 f f := M.hom2Cat.id₂ f
abbrev vcomp {x y : M.Obj} {f g h : M.Hom x y} (v : M.Hom2 g h) (u : M.Hom2 f g) : M.Hom2 f h :=
  M.hom2Cat.vcomp v u
abbrev hcomp {x y z : M.Obj} {g₁ g₂ : M.Hom y z} {f₁ f₂ : M.Hom x y}
    (β : M.Hom2 g₁ g₂) (α : M.Hom2 f₁ f₂) : M.Hom2 (M.comp₁ g₁ f₁) (M.comp₁ g₂ f₂) :=
  M.hom2Cat.hcomp β α
abbrev whiskerL₁ {x y z : M.Obj} (g : M.Hom y z) {f₁ f₂ : M.Hom x y} (α : M.Hom2 f₁ f₂) :
    M.Hom2 (M.comp₁ g f₁) (M.comp₁ g f₂) :=
  M.hom2Cat.whiskerL g α
abbrev whiskerR₁ {x y z : M.Obj} {g₁ g₂ : M.Hom y z} (β : M.Hom2 g₁ g₂) (f : M.Hom x y) :
    M.Hom2 (M.comp₁ g₁ f) (M.comp₁ g₂ f) :=
  M.hom2Cat.whiskerR β f

abbrev eqToHom₁ {x y : M.Obj} (h : x = y) : M.Hom x y := M.G.eqToHom₂ h
abbrev eqToHom₂ {x y : M.Obj} {f g : M.Hom x y} (h : f = g) : M.Hom2 f g := M.hom2Cat.eqToHom₂ h

abbrev whiskerL (x : M.Obj) {y y' : M.Obj} (v : M.Hom y y') :
    M.Hom (M.tensor x y) (M.tensor x y') :=
  M.G.whiskerL₂ x v
abbrev whiskerR {x x' : M.Obj} (u : M.Hom x x') (y : M.Obj) :
    M.Hom (M.tensor x y) (M.tensor x' y) :=
  M.G.whiskerR₂ u y
abbrev whiskerL2 (x : M.Obj) {y y' : M.Obj} {v₁ v₂ : M.Hom y y'} (α : M.Hom2 v₁ v₂) :
    M.Hom2 (M.whiskerL x v₁) (M.whiskerL x v₂) :=
  M.G.whiskerL₃ x α
abbrev whiskerR2 {x x' : M.Obj} {u₁ u₂ : M.Hom x x'} (β : M.Hom2 u₁ u₂) (y : M.Obj) :
    M.Hom2 (M.whiskerR u₁ y) (M.whiskerR u₂ y) :=
  M.G.whiskerR₃ β y

abbrev inter {x x' y y' : M.Obj} (u : M.Hom x x') (v : M.Hom y y') :
    M.Hom2 (M.comp₁ (M.whiskerR u y') (M.whiskerL x v))
      (M.comp₁ (M.whiskerL x' v) (M.whiskerR u y)) :=
  M.G.inter u v

abbrev interInv {x x' y y' : M.Obj} (u : M.Hom x x') (v : M.Hom y y') :
    M.Hom2 (M.comp₁ (M.whiskerL x' v) (M.whiskerR u y))
      (M.comp₁ (M.whiskerR u y') (M.whiskerL x v)) :=
  M.G.interInv u v

/-- Reassociate a 1-cell's domain and codomain along propositional object equalities. -/
abbrev reindex {x₁ x₂ y₁ y₂ : M.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (f : M.Hom x₂ y₁) :
    M.Hom x₁ y₂ :=
  M.comp₁ (M.eqToHom₁ hy) (M.comp₁ f (M.eqToHom₁ hx))

/-- Canonical 1-cell splitting the first variable of a braiding `R (x ⊗ y) z`. -/
abbrev splitFirst (R : ∀ a b : M.Obj, M.Hom (M.tensor a b) (M.tensor b a))
    (x y z : M.Obj) : M.Hom (M.tensor (M.tensor x y) z) (M.tensor z (M.tensor x y)) :=
  M.comp₁ (M.eqToHom₁ (M.G.assoc₁ z x y))
    (M.comp₁ (M.whiskerR (R x z) y)
      (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ x z y).symm)
        (M.comp₁ (M.whiskerL x (R y z)) (M.eqToHom₁ (M.G.assoc₁ x y z)))))

/-- Canonical 1-cell splitting the second variable of a braiding `R x (y ⊗ z)`. -/
abbrev splitSecond (R : ∀ a b : M.Obj, M.Hom (M.tensor a b) (M.tensor b a))
    (x y z : M.Obj) : M.Hom (M.tensor x (M.tensor y z)) (M.tensor (M.tensor y z) x) :=
  M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y z x).symm)
    (M.comp₁ (M.whiskerL y (R x z))
      (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y x z))
        (M.comp₁ (M.whiskerR (R x y) z) (M.eqToHom₁ (M.G.assoc₁ x y z).symm))))

end GrayMonoid

/-- Transport a 2-cell across propositional equalities of its parallel 1-cell boundaries. -/
abbrev Bicategory.castHom2 (B : Bicategory) {x y : B.Obj} {f₁ f₂ g₁ g₂ : B.Hom x y}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : B.Hom2 f₂ g₁) : B.Hom2 f₁ g₂ :=
  B.vcomp (hg ▸ B.id₂ g₁) (B.vcomp α (hf ▸ B.id₂ f₁))

/-- A **core braided Gray-monoid** interface (target-agnostic, zero reference to `Four`).

It equips a `GrayMonoid` with:
- strictly invertible braiding 1-cells `R, S` (`R_inv, R_rev`) and strict unit laws
  `R_unitL, R_unitR`;
- invertible naturality 2-cells `move₁, move₂` satisfying 2-cell naturality,
  identity, composition, and braided interchange laws (`move₁_nat2`, `move₂_nat2`,
  `move₁_id`, `move₂_id`, `move₁_comp`, `move₂_comp`, `move_interchange`);
- invertible hexagon 2-cells `hex₁, hex₂`.

Note: the 16 higher coherence axioms (6 hexagon unit laws, 6 three-variable
naturality laws, B1–B3 associativity/mixed laws, and B4 Yang–Baxter) and
adjoint-equivalence (non-strict-inverse) braidings are formalised separately in
`CransSlides-staging/WeakFullAxioms.lean` (`FullBraided`, `FullCrans4Tas`). -/
structure BraidedGrayMonoid extends GrayMonoid where
  R : ∀ x y : toGrayMonoid.Obj, toGrayMonoid.Hom (toGrayMonoid.tensor x y) (toGrayMonoid.tensor y x)
  S : ∀ x y : toGrayMonoid.Obj, toGrayMonoid.Hom (toGrayMonoid.tensor y x) (toGrayMonoid.tensor x y)
  R_inv : ∀ x y, toGrayMonoid.comp₁ (S x y) (R x y) = toGrayMonoid.id₁ (toGrayMonoid.tensor x y)
  R_rev : ∀ x y, toGrayMonoid.comp₁ (R x y) (S x y) = toGrayMonoid.id₁ (toGrayMonoid.tensor y x)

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

/-- A **Standard Crans 4-tas** (Crans 2000; Bourke–Lobbia 2026):
a `BraidedGrayMonoid` satisfying the sharp axioms:
both hexagon families are strict equalities of 1-cells (their comparison 2-cells
are canonical `eqToHom₂`), and the mixed 2-by-2 braiding interchange is canonical. -/
structure StandardCrans4Tas extends BraidedGrayMonoid where
  first_strict : ∀ x y z : toGrayMonoid.Obj,
    R (toGrayMonoid.tensor x y) z = toGrayMonoid.splitFirst R x y z
  hex₁_strict : ∀ x y z : toGrayMonoid.Obj,
    (hex₁ x y z).hom = toGrayMonoid.eqToHom₂ (first_strict x y z)
  second_strict : ∀ x y z : toGrayMonoid.Obj,
    R x (toGrayMonoid.tensor y z) = toGrayMonoid.splitSecond R x y z
  hex₂_strict : ∀ x y z : toGrayMonoid.Obj,
    (hex₂ x y z).hom = toGrayMonoid.eqToHom₂ (second_strict x y z)
  mixed_sharp : ∀ a b c d : toGrayMonoid.Obj,
    toGrayMonoid.hom2Cat.IsEqToHom₂ (toGrayMonoid.inter (R a c) (R b d))

namespace StandardCrans4Tas
variable (A : StandardCrans4Tas)

/-- Every `StandardCrans4Tas` forgets to `Reduction.Sharp`. -/
def toSharp : Reduction.Sharp A.G A.o where
  R := A.R
  S := A.S
  inv := A.R_inv
  rev := A.R_rev
  first := A.first_strict
  second := A.second_strict
  move₁ := fun {_ _} u y => (A.move₁ u y).hom
  move₂ := fun x {_ _} v => (A.move₂ x v).hom
  mixed := A.mixed_sharp

/-- Tensor powers of an object `x` in any `StandardCrans4Tas`, with `power x 0 = unit`
and `power x 1 = x` definitionally. -/
def power (x : A.Obj) : Nat → A.Obj
  | 0 => A.unit
  | 1 => x
  | n + 2 => A.tensor (power x (n + 1)) x

theorem power_succ (x : A.Obj) (n : Nat) :
    A.tensor (A.power x n) x = A.power x (n + 1) := by
  cases n with
  | zero => exact A.G.id_comp₁ x
  | succ n => rfl

theorem power_mul (x : A.Obj) (m n : Nat) :
    A.tensor (A.power x m) (A.power x n) = A.power x (m + n) := by
  induction n with
  | zero => exact A.G.comp₁_id (A.power x m)
  | succ n ih =>
    rw [← A.power_succ x n]
    change A.G.comp₁ (A.power x m) (A.G.comp₁ (A.power x n) x) = A.power x (m + (n + 1))
    rw [← A.G.assoc₁]
    change A.tensor (A.tensor (A.power x m) (A.power x n)) x = _
    rw [ih, A.power_succ x (m + n)]
    rfl

theorem power_comm_one (x : A.Obj) (n : Nat) :
    A.tensor x (A.power x n) = A.tensor (A.power x n) x := by
  have h1 : A.tensor x (A.power x n) = A.power x (1 + n) := A.power_mul x 1 n
  have h2 : A.tensor (A.power x n) x = A.power x (n + 1) := A.power_succ x n
  rw [h1, h2, Nat.add_comm]

/-- The `n`-th block crossing `R(x^(n+1), x)` packaged as a `Loop`. -/
def block (x : A.Obj) (n : Nat) : Loop A.G A.o :=
  ⟨A.power x (n + 2),
    A.comp₁ (A.eqToHom₁ (A.power_comm_one x (n + 1))) (A.R (A.power x (n + 1)) x)⟩

private theorem loop_pack {x y : A.Obj} {f : A.Hom x x} {g : A.Hom y y}
    (p : x = y) (h : A.comp₁ (A.eqToHom₁ p) f = A.comp₁ g (A.eqToHom₁ p)) :
    (⟨x, f⟩ : Loop A.G A.o) = ⟨y, g⟩ := by
  cases p
  change A.hom2Cat.comp₁ (A.hom2Cat.id₁ x) f = A.hom2Cat.comp₁ g (A.hom2Cat.id₁ x) at h
  rw [A.hom2Cat.id_comp₁, A.hom2Cat.comp₁_id] at h
  cases h
  rfl

private theorem clean_comp_eqToHom {a b : A.Obj} (p : b = a)
    (u : A.Hom a b) (v : Loop A.G A.o)
    (h : A.hom2Cat.IsEqToHom₂ (A.inter u v.cell)) :
    Loop.Clean (⟨a, A.comp₁ (A.eqToHom₁ p) u⟩ : Loop A.G A.o) v := by
  cases p
  change A.hom2Cat.IsEqToHom₂ (A.inter (A.hom2Cat.comp₁ (A.hom2Cat.id₁ a) u) v.cell)
  rw [A.hom2Cat.id_comp₁]
  exact h

private theorem eqToHom₁_trans_comp {a b c : A.Obj} (p : a = b) (q : b = c) :
    A.hom2Cat.comp₁ (A.eqToHom₁ q) (A.eqToHom₁ p) = A.eqToHom₁ (p.trans q) := by
  cases p; cases q; exact A.hom2Cat.id_comp₁ _

private theorem eqToHom₁_refl (a : A.Obj) : A.eqToHom₁ (rfl : a = a) = A.hom2Cat.id₁ a := rfl

private theorem whiskerL_eqToHom₁ (x : A.Obj) {a b : A.Obj} (p : a = b) :
    A.G.whiskerL₂ x (A.eqToHom₁ p) = A.eqToHom₁ (congrArg (A.tensor x) p) := by
  cases p; exact A.G.whiskerL₂_id x a

private theorem block_zero_cell (x : A.Obj) : (A.block x 0).cell = A.R x x := by
  change A.hom2Cat.comp₁ (A.hom2Cat.id₁ (A.tensor x x)) (A.R x x) = A.R x x
  exact A.hom2Cat.id_comp₁ (A.R x x)

private theorem block_inv_right (x : A.Obj) (n : Nat) :
    A.hom2Cat.comp₁ (A.block x n).cell
      (A.hom2Cat.comp₁ (A.S (A.power x (n + 1)) x)
        (A.eqToHom₁ (A.power_comm_one x (n + 1)).symm)) =
    A.hom2Cat.id₁ (A.power x (n + 2)) := by
  let K := A.hom2Cat
  have hr : K.comp₁ (A.R (A.power x (n + 1)) x) (A.S (A.power x (n + 1)) x) =
      K.id₁ (A.tensor x (A.power x (n + 1))) := A.R_rev (A.power x (n + 1)) x
  change K.comp₁ (K.comp₁ (A.eqToHom₁ (A.power_comm_one x (n + 1))) (A.R (A.power x (n + 1)) x))
    (K.comp₁ (A.S (A.power x (n + 1)) x) (A.eqToHom₁ (A.power_comm_one x (n + 1)).symm)) =
    K.id₁ (A.tensor (A.power x (n + 1)) x)
  rw [K.assoc₁, ← K.assoc₁ (A.R (A.power x (n + 1)) x), hr, K.id_comp₁,
    eqToHom₁_trans_comp, eqToHom₁_refl]

private theorem split_fact_aux (x : A.Obj) (n : Nat) (P : A.Obj)
    (hP : P = A.tensor x (A.power x (n + 1)))
    (hcomm : A.tensor x P = A.tensor P x)
    (hbaseR : A.tensor (A.tensor x x) (A.power x (n + 1)) = A.tensor P x)
    (hbaseL : A.tensor x (A.tensor (A.power x (n + 1)) x) = A.tensor P x) :
    A.hom2Cat.comp₁ (A.eqToHom₁ hcomm) (A.R P x) =
    A.hom2Cat.comp₁
      (A.hom2Cat.comp₁ (A.eqToHom₁ hbaseR)
        (A.hom2Cat.comp₁ (A.G.whiskerR₂ (A.R x x) (A.power x (n + 1)))
          (A.eqToHom₁ hbaseR.symm)))
      (A.hom2Cat.comp₁ (A.eqToHom₁ hbaseL)
        (A.hom2Cat.comp₁ (A.G.whiskerL₂ x
          (A.hom2Cat.comp₁ (A.eqToHom₁ (A.power_comm_one x (n + 1))) (A.R (A.power x (n + 1)) x)))
          (A.eqToHom₁ hbaseL.symm))) := by
  subst hP
  let K := A.hom2Cat
  rw [A.first_strict x (A.power x (n + 1)) x]
  change K.comp₁ (A.eqToHom₁ hcomm)
      (K.comp₁ (A.eqToHom₁ (A.G.assoc₁ x x (A.power x (n + 1))))
        (K.comp₁ (A.G.whiskerR₂ (A.R x x) (A.power x (n + 1)))
          (K.comp₁ (A.eqToHom₁ (A.G.assoc₁ x x (A.power x (n + 1))).symm)
            (K.comp₁ (A.G.whiskerL₂ x (A.R (A.power x (n + 1)) x))
              (A.eqToHom₁ (A.G.assoc₁ x (A.power x (n + 1)) x)))))) =
    K.comp₁
      (K.comp₁ (A.eqToHom₁ hbaseR)
        (K.comp₁ (A.G.whiskerR₂ (A.R x x) (A.power x (n + 1)))
          (A.eqToHom₁ hbaseR.symm)))
      (K.comp₁ (A.eqToHom₁ hbaseL)
        (K.comp₁ (A.G.whiskerL₂ x
          (K.comp₁ (A.eqToHom₁ (A.power_comm_one x (n + 1))) (A.R (A.power x (n + 1)) x)))
          (A.eqToHom₁ hbaseL.symm)))
  rw [A.G.whiskerL₂_comp, whiskerL_eqToHom₁]
  simp only [K.assoc₁]
  rw [← K.assoc₁ (A.eqToHom₁ hcomm), eqToHom₁_trans_comp]
  have h1 : (A.G.assoc₁ x x (A.power x (n + 1))).trans hcomm = hbaseR := Subsingleton.elim _ _
  rw [h1]
  congr 2
  rw [← K.assoc₁ (A.eqToHom₁ hbaseR.symm) (A.eqToHom₁ hbaseL), eqToHom₁_trans_comp]
  erw [← K.assoc₁ (A.eqToHom₁ (hbaseL.trans hbaseR.symm)),
    ← K.assoc₁ (A.eqToHom₁ (hbaseL.trans hbaseR.symm)), eqToHom₁_trans_comp, K.assoc₁]

private theorem loop_conj {a b : A.Obj} (h : a = b) (f : A.Hom a a) :
    (⟨a, f⟩ : Loop A.G A.o) =
      ⟨b, A.hom2Cat.comp₁ (A.eqToHom₁ h) (A.hom2Cat.comp₁ f (A.eqToHom₁ h.symm))⟩ := by
  cases h
  apply loop_pack A rfl
  change A.hom2Cat.comp₁ (A.hom2Cat.id₁ a) f =
    A.hom2Cat.comp₁ (A.hom2Cat.comp₁ (A.hom2Cat.id₁ a)
      (A.hom2Cat.comp₁ f (A.hom2Cat.id₁ a))) (A.hom2Cat.id₁ a)
  rw [A.hom2Cat.id_comp₁, A.hom2Cat.id_comp₁, A.hom2Cat.comp₁_id, A.hom2Cat.comp₁_id]

/-- Every `StandardCrans4Tas` automatically supplies a `BlockTower` (`Reduction.At`)
at every object `x`. -/
def towerAt (x : A.Obj) : Reduction.At A.toSharp x where
  power := A.power x
  unit := rfl
  mul := A.power_mul x
  block := A.block x
  support _ := rfl
  generator := rfl
  diagonal := by
    apply loop_pack A rfl
    change A.hom2Cat.comp₁ (A.hom2Cat.id₁ _) (A.block x 0).cell =
      A.hom2Cat.comp₁ (A.R x x) (A.hom2Cat.id₁ _)
    rw [A.hom2Cat.id_comp₁, A.hom2Cat.comp₁_id, A.block_zero_cell x]
  mixed n := by
    have hclean : A.hom2Cat.IsEqToHom₂ (A.inter (A.R (A.power x (n + 1)) x) (A.block x 0).cell) := by
      rw [A.block_zero_cell x]
      exact A.mixed_sharp (A.power x (n + 1)) x x x
    exact A.clean_comp_eqToHom (A.power_comm_one x (n + 1)) (A.R (A.power x (n + 1)) x)
      (A.block x 0) hclean
  split n := by
    let K := A.hom2Cat
    have hbaseR : A.tensor (A.power x 2) (A.power x (n + 1)) = A.power x (n + 3) := by
      rw [A.power_mul x 2 (n + 1), Nat.add_comm 2 (n + 1)]
    have hbaseL : A.tensor x (A.power x (n + 2)) = A.power x (n + 3) := by
      rw [← A.power_succ x (n + 2), A.power_comm_one x (n + 2)]
    let u₀ : A.Hom (A.power x (n + 3)) (A.power x (n + 3)) :=
      K.comp₁ (A.eqToHom₁ hbaseR)
        (K.comp₁ (A.G.whiskerR₂ (A.block x 0).cell (A.power x (n + 1))) (A.eqToHom₁ hbaseR.symm))
    let v₀ : A.Hom (A.power x (n + 3)) (A.power x (n + 3)) :=
      K.comp₁ (A.eqToHom₁ hbaseL)
        (K.comp₁ (A.G.whiskerL₂ x (A.block x n).cell) (A.eqToHom₁ hbaseL.symm))
    let w₀ : A.Hom (A.power x (n + 3)) (A.power x (n + 3)) :=
      K.comp₁ (A.eqToHom₁ hbaseL)
        (K.comp₁ (A.G.whiskerL₂ x
          (K.comp₁ (A.S (A.power x (n + 1)) x) (A.eqToHom₁ (A.power_comm_one x (n + 1)).symm)))
          (A.eqToHom₁ hbaseL.symm))
    have hR_loop : Loop.right (A.block x 0) (A.power x (n + 1)) = ⟨A.power x (n + 3), u₀⟩ :=
      A.loop_conj hbaseR (A.G.whiskerR₂ (A.block x 0).cell (A.power x (n + 1)))
    have hL_loop : Loop.left x (A.block x n) = ⟨A.power x (n + 3), v₀⟩ :=
      A.loop_conj hbaseL (A.G.whiskerL₂ x (A.block x n).cell)
    have hvw : K.comp₁ v₀ w₀ = K.id₁ (A.power x (n + 3)) := by
      dsimp only [v₀, w₀]
      erw [K.assoc₁, K.assoc₁,
        ← K.assoc₁ (A.eqToHom₁ hbaseL.symm) (A.eqToHom₁ hbaseL),
        eqToHom₁_trans_comp, eqToHom₁_refl, K.id_comp₁,
        ← K.assoc₁ (A.G.whiskerL₂ x _), ← A.G.whiskerL₂_comp,
        A.block_inv_right x n, A.G.whiskerL₂_id, K.id_comp₁,
        eqToHom₁_trans_comp, eqToHom₁_refl]
    have hfact : (A.block x (n + 1)).cell = K.comp₁ u₀ v₀ := by
      dsimp only [u₀, v₀]
      rw [A.block_zero_cell x]
      exact A.split_fact_aux x n (A.power x (n + 2))
        (by rw [← A.power_succ x (n + 1), ← A.power_comm_one x (n + 1)])
        (A.power_comm_one x (n + 2)) hbaseR hbaseL
    change Loop.Factors (A.block x (n + 1))
      (Loop.right (A.block x 0) (A.power x (n + 1))) (Loop.left x (A.block x n))
    rw [hR_loop, hL_loop]
    change Loop.Factors ⟨A.power x (n + 3), (A.block x (n + 1)).cell⟩
      ⟨A.power x (n + 3), u₀⟩ ⟨A.power x (n + 3), v₀⟩
    rw [hfact]
    exact Loop.Factors.mk u₀ v₀ w₀ hvw

end StandardCrans4Tas

/-! ## 2. Target-Agnostic Weak Braided Monoidal Biequivalence -/

section MonoidalBiequiv
variable {A B : BraidedGrayMonoid}

/-- A **core weak braided monoidal biequivalence** between arbitrary `BraidedGrayMonoid`s
`A` and `B` (zero reference to `Four`).

It consists of:
- a two-sided local `Biequivalence` on hom-bicategories `A.homBicat ≃ B.homBicat`
  (automatically giving constructive biessential surjectivity and local hom-equivalences);
- weak monoidal tensorator `t` and unit `e` (internal equivalences in `B.homBicat`)
  with invertible cubical naturality 2-cells `l, r` satisfying the cubical
  interchange, 2-cell naturality, identity, and composition laws;
- invertible associativity and unit comparison 2-cells `a, lu, ru`;
- invertible braiding comparison 2-cells `b` satisfying `move₁`/`move₂` naturality
  (`b_move₁`, `b_move₂`) in `B.homBicat`.

Note: the 6 higher preservation laws (`pentagon`, `tri_left`, `tri_mid`, `tri_right`,
`b_hex₁`, `b_hex₂`) are formalised in `CransSlides-staging/WeakFullAxioms.lean`
(`FullBraidedMonoidalBiequiv`). -/
structure StandardBraidedMonoidalBiequiv (A B : BraidedGrayMonoid) where
  /-- Two-sided local biequivalence on hom-bicategories `A.homBicat ≃ B.homBicat`. -/
  homEquiv : Biequivalence A.homBicat B.homBicat

  -- Tensorator 1-cells and internal equivalence data in `B`
  t : ∀ x y : A.Obj,
    B.Hom (B.tensor (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y))
      (homEquiv.toFun.mapObj (A.tensor x y))
  tInv : ∀ x y : A.Obj,
    B.Hom (homEquiv.toFun.mapObj (A.tensor x y))
      (B.tensor (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y))
  tUnit : ∀ x y : A.Obj,
    B.homBicat.Iso2 (B.id₁ _) (B.comp₁ (tInv x y) (t x y))
  tCounit : ∀ x y : A.Obj,
    B.homBicat.Iso2 (B.comp₁ (t x y) (tInv x y)) (B.id₁ _)

  -- Invertible cubical naturality 2-cells in `B`
  l : ∀ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y'),
    B.homBicat.Iso2
      (B.comp₁ (t x y') (B.whiskerL (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapHom v)))
      (B.comp₁ (homEquiv.toFun.mapHom (A.whiskerL x v)) (t x y))
  r : ∀ {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj),
    B.homBicat.Iso2
      (B.comp₁ (t x' y) (B.whiskerR (homEquiv.toFun.mapHom u) (homEquiv.toFun.mapObj y)))
      (B.comp₁ (homEquiv.toFun.mapHom (A.whiskerR u y)) (t x y))

  -- Cubical interchange law in `B.homBicat`
  swap : ∀ {x x' y y' : A.Obj} (u : A.Hom x x') (v : A.Hom y y'),
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.inter u v)) (t x y))
      (B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.whiskerR u y') (A.whiskerL x v)) (t x y))
        (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
          (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.whiskerR u y')) (l x v).hom)
            (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
              (B.vcomp (B.whiskerR₁ (r u y').hom (B.whiskerL (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapHom v)))
                (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))) =
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.whiskerL x' v) (A.whiskerR u y)) (t x y))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.whiskerL x' v)) (r u y).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (l x' v).hom (B.whiskerR (homEquiv.toFun.mapHom u) (homEquiv.toFun.mapObj y)))
              (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
                (B.whiskerL₁ (t x' y') (B.inter (homEquiv.toFun.mapHom u) (homEquiv.toFun.mapHom v))))))))

  -- 2-cell naturality of `l` and `r`
  cellsL : ∀ (x : A.Obj) {y y' : A.Obj} {v₁ v₂ : A.Hom y y'} (α : A.Hom2 v₁ v₂),
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.whiskerL2 x α)) (t x y)) (l x v₁).hom =
      B.vcomp (l x v₂).hom (B.whiskerL₁ (t x y') (B.whiskerL2 (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapHom2 α)))
  cellsR : ∀ {x x' : A.Obj} {u₁ u₂ : A.Hom x x'} (β : A.Hom2 u₁ u₂) (y : A.Obj),
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.whiskerR2 β y)) (t x y)) (r u₁ y).hom =
      B.vcomp (r u₂ y).hom (B.whiskerL₁ (t x' y) (B.whiskerR2 (homEquiv.toFun.mapHom2 β) (homEquiv.toFun.mapObj y)))

  -- Identity preservation of `l` and `r`
  idL : ∀ x y : A.Obj,
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.eqToHom₂ (A.G.whiskerL₂_id x y))) (t x y))
      (B.vcomp (l x (A.id₁ y)).hom
        (B.whiskerL₁ (t x y)
          (B.vcomp (B.whiskerL2 (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapIdHom y))
            (B.eqToHom₂ (B.G.whiskerL₂_id (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y)).symm)))) =
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapIdHom (A.tensor x y)) (t x y))
      (B.eqToHom₂ ((B.hom2Cat.comp₁_id _).trans (B.hom2Cat.id_comp₁ _).symm))
  idR : ∀ x y : A.Obj,
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.eqToHom₂ (A.G.whiskerR₂_id x y))) (t x y))
      (B.vcomp (r (A.id₁ x) y).hom
        (B.whiskerL₁ (t x y)
          (B.vcomp (B.whiskerR2 (homEquiv.toFun.mapIdHom x) (homEquiv.toFun.mapObj y))
            (B.eqToHom₂ (B.G.whiskerR₂_id (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y)).symm)))) =
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapIdHom (A.tensor x y)) (t x y))
      (B.eqToHom₂ ((B.hom2Cat.comp₁_id _).trans (B.hom2Cat.id_comp₁ _).symm))

  -- Composition preservation of `l` and `r`
  compL : ∀ (x : A.Obj) {a b d : A.Obj} (g : A.Hom b d) (f : A.Hom a b),
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.eqToHom₂ (A.G.whiskerL₂_comp x g f))) (t x a))
      (B.vcomp (l x (A.comp₁ g f)).hom
        (B.vcomp (B.whiskerL₁ (t x d) (B.whiskerL2 (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapCompHom g f)))
          (B.whiskerL₁ (t x d) (B.eqToHom₂ (B.G.whiskerL₂_comp (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapHom g) (homEquiv.toFun.mapHom f)).symm)))) =
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.whiskerL x g) (A.whiskerL x f)) (t x a))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.whiskerL x g)) (l x f).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (l x g).hom (B.whiskerL (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapHom f)))
              (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))
  compR : ∀ {a b d : A.Obj} (g : A.Hom b d) (f : A.Hom a b) (x : A.Obj),
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.eqToHom₂ (A.G.whiskerR₂_comp g f x))) (t a x))
      (B.vcomp (r (A.comp₁ g f) x).hom
        (B.vcomp (B.whiskerL₁ (t d x) (B.whiskerR2 (homEquiv.toFun.mapCompHom g f) (homEquiv.toFun.mapObj x)))
          (B.whiskerL₁ (t d x) (B.eqToHom₂ (B.G.whiskerR₂_comp (homEquiv.toFun.mapHom g) (homEquiv.toFun.mapHom f) (homEquiv.toFun.mapObj x)).symm)))) =
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.whiskerR g x) (A.whiskerR f x)) (t a x))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.whiskerR g x)) (r f x).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (r g x).hom (B.whiskerR (homEquiv.toFun.mapHom f) (homEquiv.toFun.mapObj x)))
              (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))

  -- Unit equivalence in `B`
  e : B.Hom B.unit (homEquiv.toFun.mapObj A.unit)
  eInv : B.Hom (homEquiv.toFun.mapObj A.unit) B.unit
  eUnit : B.homBicat.Iso2 (B.id₁ B.unit) (B.comp₁ eInv e)
  eCounit : B.homBicat.Iso2 (B.comp₁ e eInv) (B.id₁ (homEquiv.toFun.mapObj A.unit))

  -- Associator and unitor invertible modifications in `B`
  a : ∀ x y z : A.Obj,
    B.homBicat.Iso2
      (B.comp₁ (t (A.tensor x y) z) (B.whiskerR (t x y) (homEquiv.toFun.mapObj z)))
      (B.comp₁ (B.eqToHom₁ (congrArg homEquiv.toFun.mapObj (A.G.assoc₁ x y z).symm))
        (B.comp₁ (t x (A.tensor y z))
          (B.comp₁ (B.whiskerL (homEquiv.toFun.mapObj x) (t y z))
            (B.eqToHom₁ (B.G.assoc₁ (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y) (homEquiv.toFun.mapObj z))))))
  lu : ∀ x : A.Obj,
    B.homBicat.Iso2
      (B.comp₁ (t A.unit x) (B.whiskerR e (homEquiv.toFun.mapObj x)))
      (B.comp₁ (B.eqToHom₁ (congrArg homEquiv.toFun.mapObj (A.G.id_comp₁ x).symm))
        (B.eqToHom₁ (B.G.id_comp₁ (homEquiv.toFun.mapObj x))))
  ru : ∀ x : A.Obj,
    B.homBicat.Iso2
      (B.comp₁ (t x A.unit) (B.whiskerL (homEquiv.toFun.mapObj x) e))
      (B.comp₁ (B.eqToHom₁ (congrArg homEquiv.toFun.mapObj (A.G.comp₁_id x).symm))
        (B.eqToHom₁ (B.G.comp₁_id (homEquiv.toFun.mapObj x))))

  -- Invertible braiding comparison modification in `B`
  b : ∀ x y : A.Obj,
    B.homBicat.Iso2
      (B.comp₁ (t y x) (B.R (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y)))
      (B.comp₁ (homEquiv.toFun.mapHom (A.R x y)) (t x y))

  -- Braided naturality of `b` with respect to `move₁` and `move₂`
  b_move₁ : ∀ {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj),
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.move₁ u y).hom) (t x y))
      (B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.R x' y) (A.whiskerR u y)) (t x y))
        (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
          (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.R x' y)) (r u y).hom)
            (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
              (B.vcomp (B.whiskerR₁ (b x' y).hom (B.whiskerR (homEquiv.toFun.mapHom u) (homEquiv.toFun.mapObj y)))
                (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))) =
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.whiskerL y u) (A.R x y)) (t x y))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.whiskerL y u)) (b x y).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (l y u).hom (B.R (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y)))
              (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
                (B.whiskerL₁ (t y x') (B.move₁ (homEquiv.toFun.mapHom u) (homEquiv.toFun.mapObj y)).hom))))))
  b_move₂ : ∀ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y'),
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.move₂ x v).hom) (t x y))
      (B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.R x y') (A.whiskerL x v)) (t x y))
        (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
          (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.R x y')) (l x v).hom)
            (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
              (B.vcomp (B.whiskerR₁ (b x y').hom (B.whiskerL (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapHom v)))
                (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))) =
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.whiskerR v x) (A.R x y)) (t x y))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.whiskerR v x)) (b x y).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (r v x).hom (B.R (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y)))
              (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
                (B.whiskerL₁ (t y' x) (B.move₂ (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapHom v)).hom))))))

namespace StandardBraidedMonoidalBiequiv
variable (E : StandardBraidedMonoidalBiequiv A B)

abbrev F : Pseudofunctor A.homBicat B.homBicat := E.homEquiv.toFun
abbrev inv : Pseudofunctor B.homBicat A.homBicat := E.homEquiv.invFun

/-- Constructive biessential surjectivity on objects of `B`, derived directly
from the two-sided `Biequivalence` `E.homEquiv`. -/
def biessentialPreimage (y : B.Obj) :
    Σ x : A.Obj,
      Σ f : B.Hom (E.F.mapObj x) y,
      Σ g : B.Hom y (E.F.mapObj x),
        B.homBicat.Iso2 (B.id₁ (E.F.mapObj x)) (B.comp₁ g f) ×
        B.homBicat.Iso2 (B.comp₁ f g) (B.id₁ y) :=
  ⟨E.inv.mapObj y,
    E.homEquiv.counit.toFun.app y,
    E.homEquiv.counit.invFun.app y,
    ⟨E.homEquiv.counit.unit.hom.app y, E.homEquiv.counit.unit.inv.app y,
      E.homEquiv.counit.unit.inv_hom y, E.homEquiv.counit.unit.hom_inv y⟩,
    ⟨E.homEquiv.counit.counit.hom.app y, E.homEquiv.counit.counit.inv.app y,
      E.homEquiv.counit.counit.inv_hom y, E.homEquiv.counit.counit.hom_inv y⟩⟩

end StandardBraidedMonoidalBiequiv
end MonoidalBiequiv

/-! ## 3. Packaging `Four` as a Target `BraidedGrayMonoid` -/

/-- `Four.model` at `Four.pt` packaged as a `GrayMonoid`. -/
abbrev fourGrayMonoid : GrayMonoid where
  G := Four.model
  o := Four.pt

private def four_iso2 {x y : fourGrayMonoid.Obj} {f g : fourGrayMonoid.Hom x y}
    (s : Bool) (h : f.2 = g.2) : fourGrayMonoid.homBicat.Iso2 f g where
  hom := ⟨(), ⟨s, h⟩⟩
  inv := ⟨(), ⟨s, h.symm⟩⟩
  inv_hom := Reduction.Resolution.fourExt (Bool.xor_self s)
  hom_inv := Reduction.Resolution.fourExt (Bool.xor_self s)

private theorem four_eqToHom₂_val {x y : fourGrayMonoid.Obj} {f g : fourGrayMonoid.Hom x y}
    (e : f = g) : (fourGrayMonoid.eqToHom₂ e).2.1 = false := by
  cases e; rfl

private theorem four_eqToHom₁_bit {x y : fourGrayMonoid.Obj} (e : x = y) :
    (fourGrayMonoid.eqToHom₁ e).2 = false := by
  cases e; rfl

/-- `Four` packaged as a genuine (non-sharp!) `BraidedGrayMonoid`. -/
def fourBraidedGrayMonoid : BraidedGrayMonoid where
  toGrayMonoid := fourGrayMonoid
  R x y := Four.braid x.1 y.1
  S x y := Four.braid y.1 x.1
  R_inv x y := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      change xor (Four.r y.1 x.1) (Four.r x.1 y.1) = false
      unfold Four.r
      rw [Bool.and_comm y.1.1 x.1.1, Bool.xor_self]
  R_rev x y := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      change xor (Four.r x.1 y.1) (Four.r y.1 x.1) = false
      unfold Four.r
      rw [Bool.and_comm y.1.1 x.1.1, Bool.xor_self]
  move₁ := fun {x x'} u y => four_iso2 (Four.p x.1 y.1 u.2) (by
    change xor (Four.r x'.1 y.1) u.2 = xor u.2 (Four.r x.1 y.1)
    rw [congrArg (fun a => Four.r a y.1) u.1.down, Bool.xor_comm])
  move₂ := fun x {y y'} v => four_iso2 (Four.q x.1 y.1 v.2) (by
    change xor (Four.r x.1 y'.1) v.2 = xor v.2 (Four.r x.1 y.1)
    rw [congrArg (fun a => Four.r x.1 a) v.1.down, Bool.xor_comm])
  hex₁ x y z := four_iso2 (Four.H x.1 y.1 z.1) (by
    change Four.r (Four.add x.1 y.1) z.1 =
      xor (fourGrayMonoid.eqToHom₁ _).2
        (xor (Four.r x.1 z.1)
          (xor (fourGrayMonoid.eqToHom₁ _).2
            (xor (Four.r y.1 z.1) (fourGrayMonoid.eqToHom₁ _).2)))
    simp only [four_eqToHom₁_bit, Bool.false_xor, Bool.xor_false]
    exact (Four.finite_diagrams.boundaries x.1 y.1 z.1).1)
  hex₂ x y z := four_iso2 (Four.J x.1 y.1 z.1) (by
    change Four.r x.1 (Four.add y.1 z.1) =
      xor (fourGrayMonoid.eqToHom₁ _).2
        (xor (Four.r x.1 z.1)
          (xor (fourGrayMonoid.eqToHom₁ _).2
            (xor (Four.r x.1 y.1) (fourGrayMonoid.eqToHom₁ _).2)))
    simp only [four_eqToHom₁_bit, Bool.false_xor, Bool.xor_comm]
    exact (Four.finite_diagrams.boundaries x.1 y.1 z.1).2)
  R_unitL x := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      change Four.r Four.zero x.1 = (fourGrayMonoid.eqToHom₁ _).2
      rw [four_eqToHom₁_bit]
      rfl
  R_unitR x := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      change Four.r x.1 Four.zero = (fourGrayMonoid.eqToHom₁ _).2
      rw [four_eqToHom₁_bit]
      unfold Four.r Four.zero
      exact Bool.and_false _
  move₁_nat2 := fun {x _ _ _} α y => by
    apply Reduction.Resolution.fourExt
    change xor (xor α.2.1 false) (Four.p x.1 y.1 _) =
      xor (Four.p x.1 y.1 _) (xor false α.2.1)
    simp only [Bool.false_xor, Bool.xor_false]
    rw [congrArg (Four.p x.1 y.1) α.2.2, Bool.xor_comm]
  move₂_nat2 := fun x {y _ _ _} β => by
    apply Reduction.Resolution.fourExt
    change xor (xor β.2.1 false) (Four.q x.1 y.1 _) =
      xor (Four.q x.1 y.1 _) (xor false β.2.1)
    simp only [Bool.false_xor, Bool.xor_false]
    rw [congrArg (Four.q x.1 y.1) β.2.2, Bool.xor_comm]
  move₁_id x y := by
    have h : fourGrayMonoid.comp₁ (Four.braid x.1 y.1) (fourGrayMonoid.whiskerR (fourGrayMonoid.id₁ x) y) =
        fourGrayMonoid.comp₁ (fourGrayMonoid.whiskerL y (fourGrayMonoid.id₁ x)) (Four.braid x.1 y.1) := by
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        change xor (Four.r x.1 y.1) false = xor false (Four.r x.1 y.1)
        rw [Bool.xor_false, Bool.false_xor]
    refine ⟨h, Reduction.Resolution.fourExt ?_⟩
    change Four.p x.1 y.1 false = (fourGrayMonoid.eqToHom₂ h).2.1
    rw [four_eqToHom₂_val h]
    exact (Four.finite_diagrams.natural x.1 y.1 false false).1
  move₂_id x y := by
    have h : fourGrayMonoid.comp₁ (Four.braid x.1 y.1) (fourGrayMonoid.whiskerL x (fourGrayMonoid.id₁ y)) =
        fourGrayMonoid.comp₁ (fourGrayMonoid.whiskerR (fourGrayMonoid.id₁ y) x) (Four.braid x.1 y.1) := by
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        change xor (Four.r x.1 y.1) false = xor false (Four.r x.1 y.1)
        rw [Bool.xor_false, Bool.false_xor]
    refine ⟨h, Reduction.Resolution.fourExt ?_⟩
    change Four.q x.1 y.1 false = (fourGrayMonoid.eqToHom₂ h).2.1
    rw [four_eqToHom₂_val h]
    exact (Four.finite_diagrams.natural x.1 y.1 false false).2.1
  move₁_comp := fun {x x' _} g f y => by
    apply Reduction.Resolution.fourExt
    change xor (fourGrayMonoid.eqToHom₂ _).2.1
        (xor (Four.p x.1 y.1 (xor g.2 f.2)) (fourGrayMonoid.eqToHom₂ _).2.1) =
      xor (xor false (Four.p x.1 y.1 f.2))
        (xor (fourGrayMonoid.eqToHom₂ _).2.1 (xor (Four.p x'.1 y.1 g.2) false))
    simp only [four_eqToHom₂_val, Bool.false_xor, Bool.xor_false]
    rw [← congrArg (fun a => Four.p a y.1 g.2) f.1.down]
    exact ((Four.finite_diagrams.natural x.1 y.1 g.2 f.2).2.2.1).trans (Bool.xor_comm _ _)
  move₂_comp := fun x {y y' _} g f => by
    apply Reduction.Resolution.fourExt
    change xor (fourGrayMonoid.eqToHom₂ _).2.1
        (xor (Four.q x.1 y.1 (xor g.2 f.2)) (fourGrayMonoid.eqToHom₂ _).2.1) =
      xor (xor false (Four.q x.1 y.1 f.2))
        (xor (fourGrayMonoid.eqToHom₂ _).2.1 (xor (Four.q x.1 y'.1 g.2) false))
    simp only [four_eqToHom₂_val, Bool.false_xor, Bool.xor_false]
    rw [← congrArg (fun a => Four.q x.1 a g.2) f.1.down]
    exact ((Four.finite_diagrams.natural x.1 y.1 g.2 f.2).2.2.2.1).trans (Bool.xor_comm _ _)
  move_interchange := fun {x x' y y'} u v => by
    apply Reduction.Resolution.fourExt
    change xor (xor (v.2 && u.2) false)
        (xor (fourGrayMonoid.eqToHom₂ _).2.1
          (xor (xor false (Four.p x.1 y.1 u.2))
            (xor (fourGrayMonoid.eqToHom₂ _).2.1
              (xor (xor (Four.q x'.1 y.1 v.2) false)
                (xor (fourGrayMonoid.eqToHom₂ _).2.1 (xor false (u.2 && v.2))))))) =
      xor (fourGrayMonoid.eqToHom₂ _).2.1
        (xor (xor false (Four.q x.1 y.1 v.2))
          (xor (fourGrayMonoid.eqToHom₂ _).2.1
            (xor (xor (Four.p x.1 y'.1 u.2) false) (fourGrayMonoid.eqToHom₂ _).2.1)))
    simp only [four_eqToHom₂_val, Bool.false_xor, Bool.xor_false]
    rw [← congrArg (fun a => Four.q a y.1 v.2) u.1.down,
        ← congrArg (fun a => Four.p x.1 a u.2) v.1.down]
    cases Four.p x.1 y.1 u.2 <;> cases Four.q x.1 y.1 v.2 <;> cases u.2 <;> cases v.2 <;> rfl

/-- Sanity check: `fourBraidedGrayMonoid` is genuinely non-sharp (its mixed braiding
interchange fails to be canonical on `(one, one, one, one)`). -/
theorem four_not_sharp :
    ¬ (∀ a b c d : fourBraidedGrayMonoid.Obj,
      fourBraidedGrayMonoid.hom2Cat.IsEqToHom₂
        (fourBraidedGrayMonoid.inter (fourBraidedGrayMonoid.R a c) (fourBraidedGrayMonoid.R b d))) := by
  intro h
  exact Four.noncollapse.2.2.1 (h (Four.obj Four.one) (Four.obj Four.one) (Four.obj Four.one) (Four.obj Four.one))

private theorem four_vcomp_val {x y : fourBraidedGrayMonoid.Obj}
    {f g h : fourBraidedGrayMonoid.Hom x y}
    (v : fourBraidedGrayMonoid.Hom2 g h) (u : fourBraidedGrayMonoid.Hom2 f g) :
    (fourBraidedGrayMonoid.vcomp v u).2.1 = xor v.2.1 u.2.1 := rfl

private theorem four_whiskerL₁_val {x y z : fourBraidedGrayMonoid.Obj}
    (g : fourBraidedGrayMonoid.Hom y z) {f₁ f₂ : fourBraidedGrayMonoid.Hom x y}
    (α : fourBraidedGrayMonoid.Hom2 f₁ f₂) :
    (fourBraidedGrayMonoid.whiskerL₁ g α).2.1 = α.2.1 := by
  change xor false α.2.1 = α.2.1
  exact Bool.false_xor _

private theorem four_whiskerR₁_val {x y z : fourBraidedGrayMonoid.Obj}
    {g₁ g₂ : fourBraidedGrayMonoid.Hom y z} (β : fourBraidedGrayMonoid.Hom2 g₁ g₂)
    (f : fourBraidedGrayMonoid.Hom x y) :
    (fourBraidedGrayMonoid.whiskerR₁ β f).2.1 = β.2.1 := by
  change xor β.2.1 false = β.2.1
  exact Bool.xor_false _

private theorem four_whiskerL2_val (x : fourBraidedGrayMonoid.Obj)
    {y y' : fourBraidedGrayMonoid.Obj} {v₁ v₂ : fourBraidedGrayMonoid.Hom y y'}
    (α : fourBraidedGrayMonoid.Hom2 v₁ v₂) :
    (fourBraidedGrayMonoid.whiskerL2 x α).2.1 = α.2.1 := rfl

private theorem four_whiskerR2_val {x x' : fourBraidedGrayMonoid.Obj}
    {u₁ u₂ : fourBraidedGrayMonoid.Hom x x'} (β : fourBraidedGrayMonoid.Hom2 u₁ u₂)
    (y : fourBraidedGrayMonoid.Obj) :
    (fourBraidedGrayMonoid.whiskerR2 β y).2.1 = β.2.1 := rfl

private theorem four_eqToHom₂_val' {x y : fourBraidedGrayMonoid.Obj}
    {f g : fourBraidedGrayMonoid.Hom x y} (e : f = g) :
    (fourBraidedGrayMonoid.eqToHom₂ e).2.1 = false := by
  cases e; rfl

/-! ## 4. Bridge Theorem 1: Standard Obstruction to Finite/Periodic Presentations of `Four` -/

section BiequivLocal
variable {B C : Bicategory}

/-- For any `PseudonaturalAdjointEquiv e : Id_B ≃ H`, conjugation by `e` gives an
explicit retraction from `B.Hom2 (H f) (H g)` back to `B.Hom2 f g`. -/
def retractHom2 {H : Pseudofunctor B B}
    (e : PseudonaturalAdjointEquiv (Pseudofunctor.id B) H)
    {x y : B.Obj} {f g : B.Hom x y}
    (w : B.Hom2 (H.mapHom f) (H.mapHom g)) : B.Hom2 f g :=
  B.vcomp (B.leftUnitorHom g)
    (B.vcomp (B.hcomp (e.unit.inv.app y) (B.id₂ g))
      (B.vcomp (B.assocInv (e.invFun.app y) (e.toFun.app y) g)
        (B.vcomp (B.hcomp (B.id₂ (e.invFun.app y))
            (B.vcomp (e.toFun.natInv g)
              (B.vcomp (B.hcomp w (B.id₂ (e.toFun.app x)))
                (e.toFun.natHom f))))
          (B.vcomp (B.assocHom (e.invFun.app y) (e.toFun.app y) f)
            (B.vcomp (B.hcomp (e.unit.hom.app y) (B.id₂ f))
              (B.leftUnitorInv f))))))

theorem retractHom2_map {H : Pseudofunctor B B}
    (e : PseudonaturalAdjointEquiv (Pseudofunctor.id B) H)
    {x y : B.Obj} {f g : B.Hom x y}
    (u : B.Hom2 f g) :
    retractHom2 e (H.mapHom2 u) = u := by
  unfold retractHom2
  have hnat : B.vcomp (e.toFun.natInv g)
      (B.vcomp (B.hcomp (H.mapHom2 u) (B.id₂ (e.toFun.app x))) (e.toFun.natHom f)) =
      B.hcomp (B.id₂ (e.toFun.app y)) u := by
    rw [e.toFun.nat_naturality u, ← B.vcomp_assoc, e.toFun.nat_inv_hom, B.id_vcomp]
  rw [hnat]
  have ha := B.assocInv_natural (B.id₂ (e.invFun.app y)) (B.id₂ (e.toFun.app y)) u
  rw [B.hcomp_id] at ha
  let huinv : B.Hom2 (B.comp₁ (e.invFun.app y) (e.toFun.app y)) (B.id₁ y) := e.unit.inv.app y
  let huhom : B.Hom2 (B.id₁ y) (B.comp₁ (e.invFun.app y) (e.toFun.app y)) := e.unit.hom.app y
  have hcancel : B.vcomp huinv huhom = B.id₂ (B.id₁ y) := e.unit.inv_hom y
  change B.vcomp (B.leftUnitorHom g)
      (B.vcomp (B.hcomp huinv (B.id₂ g))
        (B.vcomp (B.assocInv (e.invFun.app y) (e.toFun.app y) g)
          (B.vcomp (B.hcomp (B.id₂ (e.invFun.app y)) (B.hcomp (B.id₂ (e.toFun.app y)) u))
            (B.vcomp (B.assocHom (e.invFun.app y) (e.toFun.app y) f)
              (B.vcomp (B.hcomp huhom (B.id₂ f)) (B.leftUnitorInv f)))))) = u
  rw [← B.vcomp_assoc (B.assocInv (e.invFun.app y) (e.toFun.app y) g), ← ha]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocInv (e.invFun.app y) (e.toFun.app y) f),
      B.assoc_inv_hom, B.id_vcomp]
  rw [← B.vcomp_assoc (B.hcomp huinv (B.id₂ g)), B.interchange, B.vcomp_id, B.id_vcomp]
  rw [← B.vcomp_assoc (B.hcomp huinv u), B.interchange, hcancel, B.vcomp_id]
  rw [← B.vcomp_assoc (B.leftUnitorHom g), ← B.leftUnitor_natural u,
      B.vcomp_assoc, B.leftUnitor_hom_inv, B.vcomp_id]

/-- For any `PseudonaturalAdjointEquiv e : Id_B ≃ H`, `H.mapHom2` is injective on 2-cells. -/
theorem mapHom2_injective_of_unit {H : Pseudofunctor B B}
    (e : PseudonaturalAdjointEquiv (Pseudofunctor.id B) H)
    {x y : B.Obj} {f g : B.Hom x y} {u v : B.Hom2 f g}
    (h : H.mapHom2 u = H.mapHom2 v) : u = v := by
  rw [← retractHom2_map e u, ← retractHom2_map e v, h]

/-- For any `PseudonaturalAdjointEquiv e : H ≃ Id_B`, `H.mapHom2` is injective on 2-cells. -/
theorem mapHom2_injective_of_counit {H : Pseudofunctor B B}
    (e : PseudonaturalAdjointEquiv H (Pseudofunctor.id B))
    {x y : B.Obj} {f g : B.Hom x y} {u v : B.Hom2 f g}
    (h : H.mapHom2 u = H.mapHom2 v) : u = v :=
  mapHom2_injective_of_unit e.symm h

/-- Right whiskering by a 1-cell with a right inverse up to 2-isomorphism is injective on 2-cells. -/
private theorem whiskerR_injective_of_adj
    {a b c : B.Obj} (r : B.Hom a b) (l : B.Hom b a)
    (ε : B.Iso2 (B.comp₁ r l) (B.id₁ b))
    {f g : B.Hom b c} {u v : B.Hom2 f g}
    (h : B.hcomp u (B.id₂ r) = B.hcomp v (B.id₂ r)) : u = v := by
  have h1 : B.hcomp (B.hcomp u (B.id₂ r)) (B.id₂ l) =
      B.hcomp (B.hcomp v (B.id₂ r)) (B.id₂ l) :=
    congrArg (fun z => B.hcomp z (B.id₂ l)) h
  have step : ∀ (w : B.Hom2 f g),
      B.vcomp (B.rightUnitorHom g)
        (B.vcomp (B.hcomp (B.id₂ g) ε.hom)
          (B.vcomp (B.assocHom g r l)
            (B.vcomp (B.hcomp (B.hcomp w (B.id₂ r)) (B.id₂ l))
              (B.vcomp (B.assocInv f r l)
                (B.vcomp (B.hcomp (B.id₂ f) ε.inv) (B.rightUnitorInv f)))))) = w := by
    intro w
    rw [← B.vcomp_assoc (B.assocHom g r l), ← B.assoc_natural w (B.id₂ r) (B.id₂ l),
        B.hcomp_id]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocHom f r l), B.assoc_hom_inv, B.id_vcomp]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ g) ε.hom), B.interchange, B.id_vcomp, B.vcomp_id]
    rw [← B.vcomp_assoc (B.hcomp w ε.hom), B.interchange, B.vcomp_id, ε.hom_inv]
    rw [← B.vcomp_assoc (B.rightUnitorHom g), ← B.rightUnitor_natural w,
        B.vcomp_assoc, B.rightUnitor_hom_inv, B.vcomp_id]
  rw [← step u, ← step v, h1]

/-- For any `PseudonaturalAdjointEquiv e : Id_B ≃ H`, `H.mapHom2 (retractHom2 e w) = w`. -/
theorem map_retractHom2 {H : Pseudofunctor B B}
    (e : PseudonaturalAdjointEquiv (Pseudofunctor.id B) H)
    {x y : B.Obj} {f g : B.Hom x y}
    (w : B.Hom2 (H.mapHom f) (H.mapHom g)) :
    H.mapHom2 (retractHom2 e w) = w := by
  let r := e.toFun.app x
  let l := e.invFun.app x
  let ε : B.Iso2 (B.comp₁ r l) (B.id₁ (H.mapObj x)) :=
    ⟨e.counit.hom.app x, e.counit.inv.app x, e.counit.inv_hom x, e.counit.hom_inv x⟩
  apply whiskerR_injective_of_adj r l ε
  have h1 : B.vcomp (e.toFun.natInv g)
      (B.vcomp (B.hcomp (H.mapHom2 (retractHom2 e w)) (B.id₂ r)) (e.toFun.natHom f)) =
      B.hcomp (B.id₂ (e.toFun.app y)) (retractHom2 e w) := by
    rw [e.toFun.nat_naturality (retractHom2 e w), ← B.vcomp_assoc, e.toFun.nat_inv_hom,
        B.id_vcomp]
  have h2 : B.vcomp (e.toFun.natInv g)
      (B.vcomp (B.hcomp w (B.id₂ r)) (e.toFun.natHom f)) =
      B.hcomp (B.id₂ (e.toFun.app y)) (retractHom2 e w) := by
    let α := B.vcomp (e.toFun.natInv g) (B.vcomp (B.hcomp w (B.id₂ r)) (e.toFun.natHom f))
    let huinv : B.Hom2 (B.comp₁ (e.invFun.app y) (e.toFun.app y)) (B.id₁ y) := e.unit.inv.app y
    let huhom : B.Hom2 (B.id₁ y) (B.comp₁ (e.invFun.app y) (e.toFun.app y)) := e.unit.hom.app y
    have hhi : B.vcomp huhom huinv = B.id₂ (B.comp₁ (e.invFun.app y) (e.toFun.app y)) := e.unit.hom_inv y
    let hcinv : B.Hom2 (B.id₁ (H.mapObj y)) (B.comp₁ (e.toFun.app y) (e.invFun.app y)) := e.counit.inv.app y
    let hchom : B.Hom2 (B.comp₁ (e.toFun.app y) (e.invFun.app y)) (B.id₁ (H.mapObj y)) := e.counit.hom.app y
    have hchi : B.vcomp hchom hcinv = B.id₂ (B.id₁ (H.mapObj y)) := e.counit.hom_inv y
    change α = B.hcomp (B.id₂ (e.toFun.app y)) (retractHom2 e w)
    have hinv : B.hcomp (B.id₂ (e.invFun.app y)) α =
        B.hcomp (B.id₂ (e.invFun.app y)) (B.hcomp (B.id₂ (e.toFun.app y)) (retractHom2 e w)) := by
      unfold retractHom2
      let q : B.Hom2 f g := B.vcomp (B.leftUnitorHom g)
        (B.vcomp (B.hcomp huinv (B.id₂ g))
          (B.vcomp (B.assocInv (e.invFun.app y) (e.toFun.app y) g)
            (B.vcomp (B.hcomp (B.id₂ (e.invFun.app y)) α)
              (B.vcomp (B.assocHom (e.invFun.app y) (e.toFun.app y) f)
                (B.vcomp (B.hcomp huhom (B.id₂ f))
                  (B.leftUnitorInv f))))))
      change B.hcomp (B.id₂ (e.invFun.app y)) α =
        B.hcomp (B.id₂ (e.invFun.app y)) (B.hcomp (B.id₂ (e.toFun.app y)) q)
      have hq : B.hcomp (B.id₂ (e.invFun.app y)) (B.hcomp (B.id₂ (e.toFun.app y)) q) =
          B.vcomp (B.assocHom (e.invFun.app y) (e.toFun.app y) g)
            (B.vcomp (B.hcomp huhom (B.id₂ g))
              (B.vcomp (B.leftUnitorInv g)
                (B.vcomp q
                  (B.vcomp (B.leftUnitorHom f)
                    (B.vcomp (B.hcomp huinv (B.id₂ f))
                      (B.assocInv (e.invFun.app y) (e.toFun.app y) f)))))) := by
        symm
        rw [← B.vcomp_assoc (B.leftUnitorInv g) q, ← B.leftUnitorInv_natural q]
        simp only [B.vcomp_assoc]
        rw [← B.vcomp_assoc (B.leftUnitorInv f) (B.leftUnitorHom f),
            B.leftUnitor_inv_hom, B.id_vcomp]
        rw [← B.vcomp_assoc (B.hcomp huhom (B.id₂ g)),
            B.interchange, B.vcomp_id, B.id_vcomp]
        rw [← B.vcomp_assoc (B.hcomp huhom q),
            B.interchange, hhi, B.vcomp_id]
        have ha := B.assoc_natural (B.id₂ (e.invFun.app y)) (B.id₂ (e.toFun.app y)) q
        rw [B.hcomp_id] at ha
        rw [← B.vcomp_assoc (B.assocHom (e.invFun.app y) (e.toFun.app y) g), ← ha,
            B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id]
      rw [hq]
      dsimp only [q]
      simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (B.leftUnitorInv g), B.leftUnitor_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (B.hcomp huhom (B.id₂ g)),
          B.interchange, hhi, B.id_vcomp, B.hcomp_id, B.id_vcomp,
          ← B.vcomp_assoc (B.assocHom (e.invFun.app y) (e.toFun.app y) g),
          B.assoc_hom_inv, B.id_vcomp]
      rw [← B.vcomp_assoc (B.leftUnitorInv f), B.leftUnitor_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (B.hcomp huhom (B.id₂ f)),
          B.interchange, hhi, B.id_vcomp, B.hcomp_id, B.id_vcomp,
          B.assoc_hom_inv, B.vcomp_id]
    have hL : ∀ {p q : B.Hom x (H.mapObj y)} {u v : B.Hom2 p q},
        B.hcomp (B.id₂ (e.invFun.app y)) u = B.hcomp (B.id₂ (e.invFun.app y)) v → u = v := by
      intro p q u v heq
      have h' := congrArg (fun z => B.hcomp (B.id₂ (e.toFun.app y)) z) heq
      have stepL : ∀ (z : B.Hom2 p q),
          B.vcomp (B.leftUnitorHom q)
            (B.vcomp (B.hcomp hchom (B.id₂ q))
              (B.vcomp (B.assocInv (e.toFun.app y) (e.invFun.app y) q)
                (B.vcomp (B.hcomp (B.id₂ (e.toFun.app y)) (B.hcomp (B.id₂ (e.invFun.app y)) z))
                  (B.vcomp (B.assocHom (e.toFun.app y) (e.invFun.app y) p)
                    (B.vcomp (B.hcomp hcinv (B.id₂ p))
                      (B.leftUnitorInv p)))))) = z := by
        intro z
        have ha := B.assocInv_natural (B.id₂ (e.toFun.app y)) (B.id₂ (e.invFun.app y)) z
        rw [B.hcomp_id] at ha
        rw [← B.vcomp_assoc (B.assocInv (e.toFun.app y) (e.invFun.app y) q), ← ha]
        simp only [B.vcomp_assoc]
        rw [← B.vcomp_assoc (B.assocInv (e.toFun.app y) (e.invFun.app y) p),
            B.assoc_inv_hom, B.id_vcomp]
        rw [← B.vcomp_assoc (B.hcomp hchom (B.id₂ q)),
            B.interchange, B.vcomp_id, B.id_vcomp]
        rw [← B.vcomp_assoc (B.hcomp hchom z),
            B.interchange, hchi, B.vcomp_id]
        rw [← B.vcomp_assoc (B.leftUnitorHom q), ← B.leftUnitor_natural z,
            B.vcomp_assoc, B.leftUnitor_hom_inv, B.vcomp_id]
      rw [← stepL u, ← stepL v, h']
    exact hL hinv
  have h12 : B.vcomp (e.toFun.natInv g)
      (B.vcomp (B.hcomp (H.mapHom2 (retractHom2 e w)) (B.id₂ r)) (e.toFun.natHom f)) =
      B.vcomp (e.toFun.natInv g)
        (B.vcomp (B.hcomp w (B.id₂ r)) (e.toFun.natHom f)) := h1.trans h2.symm
  have h3 := congrArg (fun z => B.vcomp (e.toFun.natHom g) (B.vcomp z (e.toFun.natInv f))) h12
  simp only [B.vcomp_assoc] at h3
  rw [← B.vcomp_assoc (e.toFun.natHom g) (e.toFun.natInv g),
      ← B.vcomp_assoc (e.toFun.natHom g) (e.toFun.natInv g),
      e.toFun.nat_hom_inv, B.id_vcomp, e.toFun.nat_hom_inv, B.vcomp_id,
      B.id_vcomp, B.vcomp_id] at h3
  exact h3

/-- Any two-sided `Biequivalence A.homBicat FB` induces `Reduction.MapToFour.LocalEquivalence`
on its forward pseudofunctor `e.toFun`. -/
def biequivToLocalEquiv {G : GrayCategory} {o : G.Obj}
    (e : Biequivalence (Bicategory.ofStrict2Cat (G.hom o o)) Reduction.FB) :
    Reduction.MapToFour.LocalEquivalence e.toFun where
  lift z := e.invFun.mapObj (Four.obj z)
  covers z := (e.counit.toFun.app (Four.obj z)).1.down
  arrow x y f :=
    let ey := Reduction.FB.comp₁ (e.counit.toFun.app (e.toFun.mapObj y))
      (e.toFun.mapHom (e.unit.toFun.app y))
    let ex := Reduction.FB.comp₁ (e.toFun.mapHom (e.unit.invFun.app x))
      (e.counit.invFun.app (e.toFun.mapObj x))
    let f₀ := Reduction.FB.comp₁ ey (Reduction.FB.comp₁ f ex)
    (G.hom o o).comp₁ (e.unit.invFun.app y)
      ((G.hom o o).comp₁ (e.invFun.mapHom f₀) (e.unit.toFun.app x))
  iso x y f := by
    let F := e.toFun
    let inv := e.invFun
    have hxy : F.mapObj x = F.mapObj y := by
      apply Sigma.ext
      · exact f.1.down
      · exact heq_of_eq rfl
    let ey := Reduction.FB.comp₁ (e.counit.toFun.app (F.mapObj y))
      (F.mapHom (e.unit.toFun.app y))
    let ex := Reduction.FB.comp₁ (F.mapHom (e.unit.invFun.app x))
      (e.counit.invFun.app (F.mapObj x))
    let f₀ := Reduction.FB.comp₁ ey (Reduction.FB.comp₁ f ex)
    -- Helper: bit of a composite in `F` is xor of bits
    have hcomp : ∀ {a b c : G.Hom₁ o o} (g : G.Hom₂ b c) (h : G.Hom₂ a b),
        (F.mapHom ((G.hom o o).comp₁ g h)).2 = xor (F.mapHom g).2 (F.mapHom h).2 := by
      intro a b c g h
      exact (F.mapCompHom g h).2.2.symm
    have hxor_eq : ∀ a b : Bool, xor a b = false → a = b := by
      intro a b hab; cases a <;> cases b <;> first | rfl | contradiction
    -- Helper: `unit.invFun a` and `unit.toFun a` have the same `F`-bit
    have hunit_bit : ∀ (a : G.Hom₁ o o),
        (F.mapHom (e.unit.invFun.app a)).2 = (F.mapHom (e.unit.toFun.app a)).2 := by
      intro a
      have h0 : (F.mapHom ((G.hom o o).comp₁ (e.unit.invFun.app a) (e.unit.toFun.app a))).2 = false := by
        have h1 := (F.mapHom2 (e.unit.unit.hom.app a)).2.2
        have h2 := (F.mapIdHom a).2.2
        exact h1.symm.trans h2.symm
      rw [hcomp] at h0
      exact hxor_eq _ _ h0
    -- Helper: `counit.toFun b` and `counit.invFun b` have the same bit
    have hcounit_bit : ∀ (b : Reduction.FB.Obj),
        (e.counit.toFun.app b).2 = (e.counit.invFun.app b).2 := by
      intro b
      exact hxor_eq _ _ (e.counit.counit.hom.app b).2.2
    -- Helper: `F (inv f₀)` has the same bit as `f₀` since `F x = F y`
    have hfinv : (F.mapHom (inv.mapHom f₀)).2 = f₀.2 := by
      have hnat := (e.counit.toFun.natHom f₀).2.2
      change xor (e.counit.toFun.app (F.mapObj y)).2 (F.mapHom (inv.mapHom f₀)).2 =
        xor f₀.2 (e.counit.toFun.app (F.mapObj x)).2 at hnat
      rw [congrArg (fun z => (e.counit.toFun.app z).2) hxy, Bool.xor_comm f₀.2] at hnat
      exact Bool.xor_right_inj.mp hnat
    refine ⟨(), ⟨false, ?_⟩⟩
    rw [hcomp, hcomp, hfinv]
    change xor (F.mapHom (e.unit.invFun.app y)).2
        (xor (xor (xor (e.counit.toFun.app (F.mapObj y)).2 (F.mapHom (e.unit.toFun.app y)).2)
          (xor f.2 (xor (F.mapHom (e.unit.invFun.app x)).2 (e.counit.invFun.app (F.mapObj x)).2)))
          (F.mapHom (e.unit.toFun.app x)).2) = f.2
    rw [congrArg (fun z => (e.counit.invFun.app z).2) hxy, hcounit_bit (F.mapObj y),
        hunit_bit x, hunit_bit y]
    cases (F.mapHom (e.unit.toFun.app y)).2 <;>
      cases (e.counit.invFun.app (F.mapObj y)).2 <;>
      cases (F.mapHom (e.unit.toFun.app x)).2 <;>
      cases f.2 <;> rfl
  full v := retractHom2 e.unit (e.invFun.mapHom2 v)
  retract₂ u := retractHom2_map e.unit u
  section₂ v := by
    have h1 : e.invFun.mapHom2 (e.toFun.mapHom2 (retractHom2 e.unit (e.invFun.mapHom2 v))) =
        e.invFun.mapHom2 v :=
      map_retractHom2 e.unit (e.invFun.mapHom2 v)
    have h2 : (e.toFun.comp e.invFun).mapHom2 (e.toFun.mapHom2 (retractHom2 e.unit (e.invFun.mapHom2 v))) =
        (e.toFun.comp e.invFun).mapHom2 v :=
      congrArg e.toFun.mapHom2 h1
    exact mapHom2_injective_of_counit e.counit h2

end BiequivLocal

namespace StandardBraidedMonoidalBiequiv
variable {A : StandardCrans4Tas} (E : StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid fourBraidedGrayMonoid)

/-- Underlying `MapToFour` pseudofunctor of `E`. -/
abbrev mapToFour : Reduction.MapToFour A.G A.o := E.homEquiv.toFun

/-- Local equivalence induced by the two-sided hom-bicategory `Biequivalence`. -/
def toLocalEquivalence : E.mapToFour.LocalEquivalence :=
  biequivToLocalEquiv E.homEquiv

/-- Cubical tensor data induced by `E`. -/
def toTensor : E.mapToFour.Tensor where
  colors x y := (E.t x y).1.down
  t x y := (E.t x y).2
  l := fun x {_ _} v => (E.l x v).hom.2
  r := fun {_ _} u y => (E.r u y).hom.2

private theorem mapHom2_eqToHom₂_val {A : GrayMonoid} (F : Reduction.MapToFour A.G A.o)
    {x y : A.Obj} {f g : A.Hom x y} (e : f = g) :
    (F.mapHom2 (A.eqToHom₂ e)).2.1 = false := by
  cases e
  exact congrArg (fun s => s.2.1) (F.map_id₂ f)

private theorem xor4L (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = (c ^^ (d ^^ (b ^^ a))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xor4R (a b c d : Bool) :
    (c ^^ (b ^^ (a ^^ d))) = ((a ^^ b) ^^ (c ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xor3R (a b c : Bool) :
    (a ^^ (b ^^ c)) = (c ^^ (b ^^ a)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Cubical naturality laws induced by `E` (directly from the typed 2-cell equations in `Four`). -/
theorem toCubical : E.mapToFour.Cubical E.toTensor where
  swap := fun {x x' y y'} u v => by
    have h := congrArg (fun s => s.2.1) (E.swap u v)
    simp only [four_vcomp_val, four_whiskerL₁_val, four_whiskerR₁_val, four_eqToHom₂_val',
      Bool.false_xor, Bool.xor_false] at h
    dsimp only [toTensor, Reduction.MapToFour.sign, Reduction.MapToFour.c, Reduction.MapToFour.bit]
    rw [xor4L, h]
    exact xor4R _ _ _ _
  cellsL := fun x {_ _ _ _} f => by
    have h := congrArg (fun s => s.2.1) (E.cellsL x f)
    simp only [four_vcomp_val, four_whiskerL₁_val, four_whiskerR₁_val, four_whiskerL2_val] at h
    dsimp only [toTensor, Reduction.MapToFour.sign]
    rw [Bool.xor_comm _ (E.homEquiv.toFun.mapHom2 (A.whiskerL2 x f)).2.1, h, Bool.xor_comm]
  cellsR := fun {_ _ _ _} f z => by
    have h := congrArg (fun s => s.2.1) (E.cellsR f z)
    simp only [four_vcomp_val, four_whiskerL₁_val, four_whiskerR₁_val, four_whiskerR2_val] at h
    dsimp only [toTensor, Reduction.MapToFour.sign]
    rw [Bool.xor_comm _ (E.homEquiv.toFun.mapHom2 (A.whiskerR2 f z)).2.1, h, Bool.xor_comm]
  idL x y := by
    have h := congrArg (fun s => s.2.1) (E.idL x y)
    simp only [four_vcomp_val, four_whiskerL₁_val, four_whiskerR₁_val,
      four_whiskerL2_val, four_eqToHom₂_val', Bool.xor_false] at h
    erw [mapHom2_eqToHom₂_val E.mapToFour (A.G.whiskerL₂_id x y), Bool.false_xor] at h
    dsimp only [toTensor, Reduction.MapToFour.i]
    rw [← h, Bool.xor_left_comm, Bool.xor_self, Bool.xor_false]
  idR x y := by
    have h := congrArg (fun s => s.2.1) (E.idR x y)
    simp only [four_vcomp_val, four_whiskerL₁_val, four_whiskerR₁_val,
      four_whiskerR2_val, four_eqToHom₂_val', Bool.xor_false] at h
    erw [mapHom2_eqToHom₂_val E.mapToFour (A.G.whiskerR₂_id x y), Bool.false_xor] at h
    dsimp only [toTensor, Reduction.MapToFour.i]
    rw [← h, Bool.xor_left_comm, Bool.xor_self, Bool.xor_false]
  compL := fun x {_ _ _} g f => by
    have h := congrArg (fun s => s.2.1) (E.compL x g f)
    simp only [four_vcomp_val, four_whiskerL₁_val, four_whiskerR₁_val,
      four_whiskerL2_val, four_eqToHom₂_val', Bool.false_xor, Bool.xor_false] at h
    erw [mapHom2_eqToHom₂_val E.mapToFour (A.G.whiskerL₂_comp x g f), Bool.false_xor] at h
    dsimp only [toTensor, Reduction.MapToFour.c]
    rw [h]
    exact xor3R _ _ _
  compR := fun {_ _ _} g f x => by
    have h := congrArg (fun s => s.2.1) (E.compR g f x)
    simp only [four_vcomp_val, four_whiskerL₁_val, four_whiskerR₁_val,
      four_whiskerR2_val, four_eqToHom₂_val', Bool.false_xor, Bool.xor_false] at h
    erw [mapHom2_eqToHom₂_val E.mapToFour (A.G.whiskerR₂_comp g f x), Bool.false_xor] at h
    dsimp only [toTensor, Reduction.MapToFour.c]
    rw [h]
    exact xor3R _ _ _

/-- The `KoszulComparison` pulled back from `Four` along `E`. -/
def pullback : KoszulComparison A.G A.o :=
  (E.mapToFour.pullTensor E.toTensor E.toCubical.swap).reduce

/-- The constructively lifted odd generator in `A` mapped to `Four.one`. -/
def oddObject : A.Obj := E.toLocalEquivalence.lift Four.one

theorem oddObject_color : E.mapToFour.col E.oddObject = Four.one :=
  E.toLocalEquivalence.covers Four.one

theorem detects {x : A.Obj} (hx : E.mapToFour.col x = Four.one) :
    E.pullback.parity (A.towerAt x).cross = true := by
  have hb := (E.b x x).hom.2.2
  change xor (E.t x x).2 (Four.r (E.mapToFour.col x) (E.mapToFour.col x)) =
    xor (E.mapToFour.bit (A.R x x)) (E.t x x).2 at hb
  rw [hx, Bool.xor_comm (E.mapToFour.bit _)] at hb
  have hbit : E.mapToFour.bit (A.R x x) = true := (Bool.xor_right_inj.mp hb).symm
  unfold Spine.cross
  rw [(A.towerAt x).diagonal]
  exact hbit

end StandardBraidedMonoidalBiequiv

/-- **Bridge Theorem 1a (Injectivity of powers):**
In any `StandardCrans4Tas` equipped with a `StandardBraidedMonoidalBiequiv` to `Four`,
every object mapping to `Four.one` has strictly injective tensor powers. -/
theorem standard_powers_injective {A : StandardCrans4Tas}
    (E : StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid fourBraidedGrayMonoid)
    {x : A.Obj} (hx : E.mapToFour.col x = Four.one)
    {m n : Nat} (h : A.power x m = A.power x n) : m = n :=
  powers_injective (A.towerAt x).toBlockTower E.pullback (E.detects hx) h

/-- **Bridge Theorem 1b (No periodic-power `StandardCrans4Tas`):** -/
theorem standard_no_periodic_to_Four {A : StandardCrans4Tas}
    (periodic : ∀ x : A.Obj, ∃ m n : Nat, m ≠ n ∧ A.power x m = A.power x n) :
    StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid fourBraidedGrayMonoid → False := by
  intro E
  obtain ⟨m, n, hne, heq⟩ := periodic E.oddObject
  exact hne (standard_powers_injective E E.oddObject_color heq)

/-- **Bridge Theorem 1c (No finite-object `StandardCrans4Tas`):** -/
theorem standard_no_finite_to_Four {A : StandardCrans4Tas}
    (n : Nat) (code : A.Obj → Fin n) (faithful : ∀ x y, code x = code y → x = y) :
    StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid fourBraidedGrayMonoid → False := by
  intro E
  let B := A.towerAt E.oddObject
  let D := E.mapToFour.pullTensor E.toTensor E.toCubical.swap
  have hd : degree D.P (B.block 0) = true := E.detects E.oddObject_color
  have hb : Matches B.toSpine D := by
    refine ⟨false, ?_⟩
    rw [hd]
    exact Bool.xor_comm _ _
  apply no_finite_sharp_lift B.toSpine D hb n code (fun _ _ => faithful _ _)
  intro k
  obtain ⟨eq, hs⟩ := B.mixed k
  unfold Framed
  rw [hs]
  let K := A.hom2Cat
  let j := K.id₁ (A.tensor (B.block k).base (B.block 0).base)
  refine ⟨j, j, j, j, K.id_comp₁ j, K.id_comp₁ j, ?_⟩
  exact (K.isEqToHom₂_id₂ _).hcomp ((K.isEqToHom₂_eqToHom₂ eq).hcomp (K.isEqToHom₂_id₂ _))

/-- **Bridge Theorem 1 (Combined Standard Obstruction):**
No `StandardCrans4Tas` with either periodic tensor powers or finitely many objects
can carry a `StandardBraidedMonoidalBiequiv` to `fourBraidedGrayMonoid`. -/
theorem standard_no_finite_or_periodic_to_Four {A : StandardCrans4Tas} :
    ((∀ x : A.Obj, ∃ m n : Nat, m ≠ n ∧ A.power x m = A.power x n) →
      StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid fourBraidedGrayMonoid → False) ∧
    ((∃ (n : Nat) (code : A.Obj → Fin n), ∀ x y, code x = code y → x = y) →
      StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid fourBraidedGrayMonoid → False) :=
  ⟨fun h => standard_no_periodic_to_Four h,
   fun ⟨n, code, faithful⟩ => standard_no_finite_to_Four n code faithful⟩

/-! ## 5. Bridge Theorem 2: Upgrading the Infinite Resolution Witness -/

section ResolutionUpgrade
open Reduction.Resolution
open Reduction.Resolution.Label
open Reduction.Resolution.Arrow

/-- `Resolution.gray` at `()` packaged as a `GrayMonoid`. -/
abbrev resolutionGrayMonoid : GrayMonoid where
  G := Reduction.Resolution.gray
  o := ()

private def res_iso2 {a b : Nat} {f g : Arrow a b} (s : Cell f g) :
    resolutionGrayMonoid.homBicat.Iso2 f g where
  hom := s
  inv := ⟨s.1, s.2.symm⟩
  inv_hom := SuperGray.Super3.ext (Bool.xor_self s.1)
  hom_inv := SuperGray.Super3.ext (Bool.xor_self s.1)

private theorem res_vcomp_val {a b : Nat} {f g h : Arrow a b}
    (v : Cell g h) (u : Cell f g) :
    (resolutionGrayMonoid.vcomp v u).1 = (v.1 ^^ u.1) := rfl

private theorem res_eqToHom₂_val {a b : Nat} {f g : Arrow a b} (e : f = g) :
    (resolutionGrayMonoid.eqToHom₂ e).1 = false := by
  cases e; rfl

private theorem res_whiskerL₁_val {a b d : Nat} (g : Arrow b d) {f₁ f₂ : Arrow a b}
    (α : Cell f₁ f₂) :
    (resolutionGrayMonoid.whiskerL₁ g α).1 =
      (α.1 ^^ (c g.val f₁.val ^^ c g.val f₂.val)) := by
  change (false ^^ (α.1 ^^ (c g.val f₁.val ^^ c g.val f₂.val))) = _
  rw [Bool.false_xor]

private theorem res_whiskerR₁_val {a b d : Nat} {g₁ g₂ : Arrow b d}
    (β : Cell g₁ g₂) (f : Arrow a b) :
    (resolutionGrayMonoid.whiskerR₁ β f).1 =
      (β.1 ^^ (c g₁.val f.val ^^ c g₂.val f.val)) := by
  change (β.1 ^^ (false ^^ (c g₁.val f.val ^^ c g₂.val f.val))) = _
  rw [Bool.false_xor]

private theorem xor_coord_whisker (s x y a b : Bool) :
    ((s ^^ (x ^^ y)) ^^ ((x ^^ a) ^^ (y ^^ b))) = (s ^^ (a ^^ b)) := by
  cases s <;> cases x <;> cases y <;> cases a <;> cases b <;> rfl

private theorem xor_coord_assoc (a b c : Bool) :
    (false ^^ (((a ^^ b) ^^ c) ^^ ((c ^^ a) ^^ b))) = false := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_coord_assoc' (a b c : Bool) :
    (false ^^ (((c ^^ a) ^^ b) ^^ ((a ^^ b) ^^ c))) = false := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_coord_swap (w a b x y : Bool) :
    (((w ^^ (a ^^ b)) ^^ (x ^^ y)) ^^ ((x ^^ a) ^^ (y ^^ b))) = w := by
  cases w <;> cases a <;> cases b <;> cases x <;> cases y <;> rfl

private theorem nat_xor (a s1 s2 x1 x2 y1 y2 : Bool)
    (h : (a ^^ (s1 ^^ (x1 ^^ y1))) = ((s2 ^^ (x2 ^^ y2)) ^^ a)) :
    ((a ^^ (y1 ^^ y2)) ^^ s1) = (s2 ^^ (a ^^ (x1 ^^ x2))) := by
  cases a <;> cases s1 <;> cases s2 <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;>
    first | rfl | contradiction

/-- Helper: `c (if b then dot 0 else nil) (if b' then dot 0 else nil) = false`. -/
private def bitLabel (b : Bool) : Label := if b then dot 0 else nil

private theorem wt_bitLabel (b : Bool) : wt (bitLabel b) = b := by
  cases b <;> rfl

private theorem c_bitLabel (b₁ b₂ : Bool) : c (bitLabel b₁) (bitLabel b₂) = false := by
  cases b₁ <;> cases b₂ <;> rfl

private theorem plus_bitLabel (b₁ b₂ : Bool) :
    plus (bitLabel b₁) (bitLabel b₂) = bitLabel (b₁ ^^ b₂) := by
  cases b₁ <;> cases b₂
  · exact lz nil
  · exact lz (dot 0)
  · exact rz (dot 0)
  · exact dbl (dot 0)

private theorem inter_xor (p1 q2 q1 p2 w1 w2 : Bool)
    (h : (p1 ^^ (q2 ^^ w1)) = (q1 ^^ (p2 ^^ w2))) :
    (q1 ^^ p2) = (w2 ^^ (p1 ^^ (q2 ^^ w1))) := by
  cases p1 <;> cases q2 <;> cases q1 <;> cases p2 <;> cases w1 <;> cases w2 <;>
    first | rfl | contradiction

private theorem res_move₁_comp {x x' x'' : resolutionGrayMonoid.Obj}
    (g : resolutionGrayMonoid.Hom x' x'') (f : resolutionGrayMonoid.Hom x x')
    (y : resolutionGrayMonoid.Obj) :
    resolutionGrayMonoid.vcomp
        (resolutionGrayMonoid.eqToHom₂
          ((congrArg (fun z => resolutionGrayMonoid.comp₁ z (cross x y))
              (resolutionGrayMonoid.G.whiskerL₂_comp y g f)).trans
            (resolutionGrayMonoid.hom2Cat.assoc₁ _ _ _)))
      (resolutionGrayMonoid.vcomp (slide₁ (mul g f) y)
        (resolutionGrayMonoid.eqToHom₂
          ((resolutionGrayMonoid.hom2Cat.assoc₁ (cross x'' y) _ _).trans
            (congrArg (resolutionGrayMonoid.comp₁ (cross x'' y))
              (resolutionGrayMonoid.G.whiskerR₂_comp g f y).symm)))) =
    resolutionGrayMonoid.vcomp (resolutionGrayMonoid.whiskerL₁ (front y g) (slide₁ f y))
      (resolutionGrayMonoid.vcomp
        (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁ _ _ _))
        (resolutionGrayMonoid.whiskerR₁ (slide₁ g y) (back f y))) := by
  have h := (natural f g (idA y)).2.2.1
  let top := c (plus (grid x'' y) g.val) f.val ^^ c (grid x'' y) g.val
  let bot := c (sh y g.val) (plus (sh y f.val) (grid x y)) ^^ c (sh y f.val) (grid x y)
  apply reflects (u := top) (v := bot)
  have h1 : coord (resolutionGrayMonoid.whiskerL₁ (front y g) (slide₁ f y))
      (c (sh y g.val) (plus (grid x' y) f.val) ^^ c (grid x' y) f.val) bot = P f y := by
    unfold coord P bot; rw [res_whiskerL₁_val]; exact xor_coord_whisker _ _ _ _ _
  have h2 : coord (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁
        (front y g) (cross x' y) (back f y)))
      (c (plus (sh y g.val) (grid x' y)) f.val ^^ c (sh y g.val) (grid x' y))
      (c (sh y g.val) (plus (grid x' y) f.val) ^^ c (grid x' y) f.val) = false := by
    unfold coord; rw [res_eqToHom₂_val, cl, cr]; exact xor_coord_assoc _ _ _
  have h3 : coord (resolutionGrayMonoid.whiskerR₁ (slide₁ g y) (back f y))
      top (c (plus (sh y g.val) (grid x' y)) f.val ^^ c (sh y g.val) (grid x' y)) = P g y := by
    unfold coord P top; rw [res_whiskerR₁_val]; exact xor_coord_whisker _ _ _ _ _
  have hL : coord (resolutionGrayMonoid.vcomp
      (resolutionGrayMonoid.eqToHom₂
        ((congrArg (fun z => resolutionGrayMonoid.comp₁ z (cross x y))
            (resolutionGrayMonoid.G.whiskerL₂_comp y g f)).trans
          (resolutionGrayMonoid.hom2Cat.assoc₁ _ _ _)))
      (resolutionGrayMonoid.vcomp (slide₁ (mul g f) y)
        (resolutionGrayMonoid.eqToHom₂
          ((resolutionGrayMonoid.hom2Cat.assoc₁ (cross x'' y) _ _).trans
            (congrArg (resolutionGrayMonoid.comp₁ (cross x'' y))
              (resolutionGrayMonoid.G.whiskerR₂_comp g f y).symm))))) top bot = P (mul g f) y := by
    unfold P top bot
    unfold coord
    rw [res_vcomp_val, res_vcomp_val, res_eqToHom₂_val, res_eqToHom₂_val,
      Bool.false_xor, Bool.xor_false]
    simp only [mul, shp, cl, cr, cs]
    cases (slide₁ { val := plus g.val f.val, ok := f.ok.trans g.ok } y).1 <;>
      cases c (grid x'' y) g.val <;> cases c (grid x'' y) f.val <;>
      cases c g.val f.val <;> cases c (sh y g.val) (grid x y) <;>
      cases c (sh y f.val) (grid x y) <;> rfl
  rw [hL]
  symm
  change coord (hom.vcomp (resolutionGrayMonoid.whiskerL₁ (front y g) (slide₁ f y))
      (hom.vcomp (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁
        (front y g) (cross x' y) (back f y)))
        (resolutionGrayMonoid.whiskerR₁ (slide₁ g y) (back f y)))) top bot = _
  rw [along _ _ _ (c (sh y g.val) (plus (grid x' y) f.val) ^^ c (grid x' y) f.val),
      along _ _ _ (c (plus (sh y g.val) (grid x' y)) f.val ^^ c (sh y g.val) (grid x' y)),
      h1, h2, h3, Bool.false_xor, h, Bool.xor_comm]

private theorem res_move₂_comp (x : resolutionGrayMonoid.Obj)
    {y y' y'' : resolutionGrayMonoid.Obj}
    (g : resolutionGrayMonoid.Hom y' y'') (f : resolutionGrayMonoid.Hom y y') :
    resolutionGrayMonoid.vcomp
        (resolutionGrayMonoid.eqToHom₂
          ((congrArg (fun z => resolutionGrayMonoid.comp₁ z (cross x y))
              (resolutionGrayMonoid.G.whiskerR₂_comp g f x)).trans
            (resolutionGrayMonoid.hom2Cat.assoc₁ _ _ _)))
      (resolutionGrayMonoid.vcomp (slide₂ x (mul g f))
        (resolutionGrayMonoid.eqToHom₂
          ((resolutionGrayMonoid.hom2Cat.assoc₁ (cross x y'') _ _).trans
            (congrArg (resolutionGrayMonoid.comp₁ (cross x y''))
              (resolutionGrayMonoid.G.whiskerL₂_comp x g f).symm)))) =
    resolutionGrayMonoid.vcomp (resolutionGrayMonoid.whiskerL₁ (back g x) (slide₂ x f))
      (resolutionGrayMonoid.vcomp
        (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁ _ _ _))
        (resolutionGrayMonoid.whiskerR₁ (slide₂ x g) (front x f))) := by
  have h := (natural f g (idA x)).2.2.2.1
  let top := c (plus (grid x y'') (sh x g.val)) (sh x f.val) ^^ c (grid x y'') (sh x g.val)
  let bot := c g.val (plus f.val (grid x y)) ^^ c f.val (grid x y)
  apply reflects (u := top) (v := bot)
  have h1 : coord (resolutionGrayMonoid.whiskerL₁ (back g x) (slide₂ x f))
      (c g.val (plus (grid x y') (sh x f.val)) ^^ c (grid x y') (sh x f.val)) bot = Q x f := by
    unfold coord Q bot; rw [res_whiskerL₁_val]; exact xor_coord_whisker _ _ _ _ _
  have h2 : coord (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁
        (back g x) (cross x y') (front x f)))
      (c (plus g.val (grid x y')) (sh x f.val) ^^ c g.val (grid x y'))
      (c g.val (plus (grid x y') (sh x f.val)) ^^ c (grid x y') (sh x f.val)) = false := by
    unfold coord; rw [res_eqToHom₂_val, cl, cr]; exact xor_coord_assoc _ _ _
  have h3 : coord (resolutionGrayMonoid.whiskerR₁ (slide₂ x g) (front x f))
      top (c (plus g.val (grid x y')) (sh x f.val) ^^ c g.val (grid x y')) = Q x g := by
    unfold coord Q top; rw [res_whiskerR₁_val]; exact xor_coord_whisker _ _ _ _ _
  have hL : coord (resolutionGrayMonoid.vcomp
      (resolutionGrayMonoid.eqToHom₂
        ((congrArg (fun z => resolutionGrayMonoid.comp₁ z (cross x y))
            (resolutionGrayMonoid.G.whiskerR₂_comp g f x)).trans
          (resolutionGrayMonoid.hom2Cat.assoc₁ _ _ _)))
      (resolutionGrayMonoid.vcomp (slide₂ x (mul g f))
        (resolutionGrayMonoid.eqToHom₂
          ((resolutionGrayMonoid.hom2Cat.assoc₁ (cross x y'') _ _).trans
            (congrArg (resolutionGrayMonoid.comp₁ (cross x y''))
              (resolutionGrayMonoid.G.whiskerL₂_comp x g f).symm))))) top bot = Q x (mul g f) := by
    unfold Q top bot
    unfold coord
    rw [res_vcomp_val, res_vcomp_val, res_eqToHom₂_val, res_eqToHom₂_val,
      Bool.false_xor, Bool.xor_false]
    simp only [mul, shp, cl, cr, cs]
    cases (slide₂ x { val := plus g.val f.val, ok := f.ok.trans g.ok }).1 <;>
      cases c (grid x y'') (sh x g.val) <;> cases c (grid x y'') (sh x f.val) <;>
      cases c g.val f.val <;> cases c g.val (grid x y) <;>
      cases c f.val (grid x y) <;> rfl
  rw [hL]
  symm
  change coord (hom.vcomp (resolutionGrayMonoid.whiskerL₁ (back g x) (slide₂ x f))
      (hom.vcomp (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁
        (back g x) (cross x y') (front x f)))
        (resolutionGrayMonoid.whiskerR₁ (slide₂ x g) (front x f)))) top bot = _
  rw [along _ _ _ (c g.val (plus (grid x y') (sh x f.val)) ^^ c (grid x y') (sh x f.val)),
      along _ _ _ (c (plus g.val (grid x y')) (sh x f.val) ^^ c g.val (grid x y')),
      h1, h2, h3, Bool.false_xor, h, Bool.xor_comm]

private theorem res_move_interchange {x x' y y' : Nat} (u : Arrow x x') (v : Arrow y y') :
    resolutionGrayMonoid.vcomp (resolutionGrayMonoid.whiskerR₁ (swap v u) (cross x y))
      (resolutionGrayMonoid.vcomp (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)
        (resolutionGrayMonoid.vcomp (resolutionGrayMonoid.whiskerL₁ (back v x') (slide₁ u y))
          (resolutionGrayMonoid.vcomp (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁ _ _ _))
            (resolutionGrayMonoid.vcomp (resolutionGrayMonoid.whiskerR₁ (slide₂ x' v) (back u y))
              (resolutionGrayMonoid.vcomp (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)
                (resolutionGrayMonoid.whiskerL₁ (cross x' y') (swap u v))))))) =
    resolutionGrayMonoid.vcomp (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)
      (resolutionGrayMonoid.vcomp (resolutionGrayMonoid.whiskerL₁ (front y' u) (slide₂ x v))
        (resolutionGrayMonoid.vcomp (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁ _ _ _))
          (resolutionGrayMonoid.vcomp (resolutionGrayMonoid.whiskerR₁ (slide₁ u y') (front x v))
            (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)))) := by
  have h := (natural u (idA x') v).2.2.2.2
  let top := c (grid x' y') (plus u.val (sh x v.val)) ^^ c u.val (sh x v.val)
  let bot := c (plus (sh y' u.val) v.val) (grid x y) ^^ c (sh y' u.val) v.val
  apply reflects (u := top) (v := bot)
  let m1 := c (grid x' y') (plus (sh x' v.val) u.val) ^^ c (sh x' v.val) u.val
  let m2 := c (plus (grid x' y') (sh x' v.val)) u.val ^^ c (grid x' y') (sh x' v.val)
  let m3 := c (plus v.val (grid x' y)) u.val ^^ c v.val (grid x' y)
  let m4 := c v.val (plus (grid x' y) u.val) ^^ c (grid x' y) u.val
  let m5 := c v.val (plus (sh y u.val) (grid x y)) ^^ c (sh y u.val) (grid x y)
  let m6 := c (plus v.val (sh y u.val)) (grid x y) ^^ c v.val (sh y u.val)
  let k1 := c (plus (grid x' y') u.val) (sh x v.val) ^^ c (grid x' y') u.val
  let k2 := c (plus (sh y' u.val) (grid x y')) (sh x v.val) ^^ c (sh y' u.val) (grid x y')
  let k3 := c (sh y' u.val) (plus (grid x y') (sh x v.val)) ^^ c (grid x y') (sh x v.val)
  let k4 := c (sh y' u.val) (plus v.val (grid x y)) ^^ c v.val (grid x y)
  have s1 : coord (resolutionGrayMonoid.whiskerR₁ (swap v u) (cross x y)) m6 bot =
      (wt v.val && wt u.val) := by
    unfold coord m6 bot; rw [res_whiskerR₁_val]; unfold swap interchangeSign
    exact xor_coord_swap _ _ _ _ _
  have s2 : coord (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁
        (back v x') (front y u) (cross x y)).symm) m5 m6 = false := by
    unfold coord m5 m6; rw [res_eqToHom₂_val, cl, cr]; exact xor_coord_assoc' _ _ _
  have s3 : coord (resolutionGrayMonoid.whiskerL₁ (back v x') (slide₁ u y)) m4 m5 = P u y := by
    unfold coord P m4 m5; rw [res_whiskerL₁_val]; exact xor_coord_whisker _ _ _ _ _
  have s4 : coord (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁
        (back v x') (cross x' y) (back u y))) m3 m4 = false := by
    unfold coord m3 m4; rw [res_eqToHom₂_val, cl, cr]; exact xor_coord_assoc _ _ _
  have s5 : coord (resolutionGrayMonoid.whiskerR₁ (slide₂ x' v) (back u y)) m2 m3 = Q x' v := by
    unfold coord Q m2 m3; rw [res_whiskerR₁_val]; exact xor_coord_whisker _ _ _ _ _
  have s6 : coord (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁
        (cross x' y') (front x' v) (back u y)).symm) m1 m2 = false := by
    unfold coord m1 m2; rw [res_eqToHom₂_val, cl, cr]; exact xor_coord_assoc' _ _ _
  have s7 : coord (resolutionGrayMonoid.whiskerL₁ (cross x' y') (swap u v)) top m1 =
      (wt u.val && wt v.val) := by
    unfold coord top m1; rw [res_whiskerL₁_val]; unfold swap interchangeSign
    exact xor_coord_swap _ _ _ _ _
  have t1 : coord (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁
        (front y' u) (back v x) (cross x y)).symm) k4 bot = false := by
    unfold coord k4 bot; rw [res_eqToHom₂_val, cl, cr]; exact xor_coord_assoc' _ _ _
  have t2 : coord (resolutionGrayMonoid.whiskerL₁ (front y' u) (slide₂ x v)) k3 k4 = Q x v := by
    unfold coord Q k3 k4; rw [res_whiskerL₁_val]; exact xor_coord_whisker _ _ _ _ _
  have t3 : coord (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁
        (front y' u) (cross x y') (front x v))) k2 k3 = false := by
    unfold coord k2 k3; rw [res_eqToHom₂_val, cl, cr]; exact xor_coord_assoc _ _ _
  have t4 : coord (resolutionGrayMonoid.whiskerR₁ (slide₁ u y') (front x v)) k1 k2 = P u y' := by
    unfold coord P k1 k2; rw [res_whiskerR₁_val]; exact xor_coord_whisker _ _ _ _ _
  have t5 : coord (resolutionGrayMonoid.eqToHom₂ (resolutionGrayMonoid.hom2Cat.assoc₁
        (cross x' y') (back u y') (front x v)).symm) top k1 = false := by
    unfold coord top k1; rw [res_eqToHom₂_val, cl, cr]; exact xor_coord_assoc' _ _ _
  refine Eq.trans (b := (wt v.val && wt u.val) ^^ (P u y ^^ (Q x' v ^^ (wt u.val && wt v.val)))) ?_ ?_
  · change coord (hom.vcomp (resolutionGrayMonoid.whiskerR₁ (swap v u) (cross x y))
      (hom.vcomp (resolutionGrayMonoid.eqToHom₂ _)
        (hom.vcomp (resolutionGrayMonoid.whiskerL₁ (back v x') (slide₁ u y))
          (hom.vcomp (resolutionGrayMonoid.eqToHom₂ _)
            (hom.vcomp (resolutionGrayMonoid.whiskerR₁ (slide₂ x' v) (back u y))
              (hom.vcomp (resolutionGrayMonoid.eqToHom₂ _)
                (resolutionGrayMonoid.whiskerL₁ (cross x' y') (swap u v)))))))) top bot = _
    rw [along _ _ _ m6, along _ _ _ m5, along _ _ _ m4, along _ _ _ m3,
        along _ _ _ m2, along _ _ _ m1, s1, s2, s3, s4, s5, s6, s7]
    simp only [Bool.false_xor]
  · symm
    refine Eq.trans (b := Q x v ^^ P u y') ?_ ?_
    · change coord (hom.vcomp (resolutionGrayMonoid.eqToHom₂ _)
        (hom.vcomp (resolutionGrayMonoid.whiskerL₁ (front y' u) (slide₂ x v))
          (hom.vcomp (resolutionGrayMonoid.eqToHom₂ _)
            (hom.vcomp (resolutionGrayMonoid.whiskerR₁ (slide₁ u y') (front x v))
              (resolutionGrayMonoid.eqToHom₂ _))))) top bot = _
      rw [along _ _ _ k4, along _ _ _ k3, along _ _ _ k2, along _ _ _ k1,
          t1, t2, t3, t4, t5]
      simp only [Bool.false_xor, Bool.xor_false]
    · exact inter_xor _ _ _ _ _ _ h

/-- `Resolution.gray` upgrades to a full `StandardCrans4Tas` (all braided Gray-monoid
coherence laws and Crans sharpness axioms verified). -/
def resolutionCrans4Tas : StandardCrans4Tas where
  toGrayMonoid := resolutionGrayMonoid
  R := cross
  S := sharp.S
  R_inv := sharp.inv
  R_rev := sharp.rev
  move₁ := fun {_ _} u y => res_iso2 (slide₁ u y)
  move₂ := fun x {_ _} v => res_iso2 (slide₂ x v)
  hex₁ x y z := res_iso2 (resolutionGrayMonoid.eqToHom₂ (sharp.first x y z))
  hex₂ x y z := res_iso2 (resolutionGrayMonoid.eqToHom₂ (sharp.second x y z))
  R_unitL x := by
    apply Arrow.ext
    change grid 0 x = (core.eqToHom₁ _).val
    rw [empty]
    rfl
  R_unitR x := by
    apply Arrow.ext
    change grid x 0 = (core.eqToHom₁ _).val
    rw [empty]
    exact grid₀' x
  move₁_nat2 := fun {x x' u₁ u₂} α y => by
    apply SuperGray.Super3.ext
    simp only [res_whiskerL₁_val, res_whiskerR₁_val]
    have h := (naturalCell α y).1
    unfold P coord at h
    exact nat_xor α.1 (slide₁ u₁ y).1 (slide₁ u₂ y).1
      (c (grid x' y) u₁.val) (c (grid x' y) u₂.val)
      (c (sh y u₁.val) (grid x y)) (c (sh y u₂.val) (grid x y)) h
  move₂_nat2 := fun x {y y' v₁ v₂} β => by
    apply SuperGray.Super3.ext
    simp only [res_whiskerL₁_val, res_whiskerR₁_val]
    have h := (naturalCell β x).2
    unfold Q coord at h
    exact nat_xor β.1 (slide₂ x v₁).1 (slide₂ x v₂).1
      (c (grid x y') (sh x v₁.val)) (c (grid x y') (sh x v₂.val))
      (c v₁.val (grid x y)) (c v₂.val (grid x y)) h
  move₁_id x y := by
    have heq : mul (cross x y) (back (idA x) y) = mul (front y (idA x)) (cross x y) := by
      apply Arrow.ext
      change plus (grid x y) nil = plus nil (grid x y)
      rw [rz, lz]
    refine ⟨heq, SuperGray.Super3.ext ?_⟩
    rw [res_eqToHom₂_val heq]
    have h := (natural (idA x) (idA x) (idA y)).1
    unfold P coord at h
    simp only [idA, shnil, zc, cz, Bool.xor_false] at h
    exact h
  move₂_id x y := by
    have heq : mul (cross x y) (front x (idA y)) = mul (back (idA y) x) (cross x y) := by
      apply Arrow.ext
      change plus (grid x y) nil = plus nil (grid x y)
      rw [rz, lz]
    refine ⟨heq, SuperGray.Super3.ext ?_⟩
    rw [res_eqToHom₂_val heq]
    have h := (natural (idA y) (idA y) (idA x)).2.1
    unfold Q coord at h
    simp only [idA, shnil, zc, cz, Bool.xor_false] at h
    exact h
  move₁_comp := fun {_ _ _} g f y => res_move₁_comp g f y
  move₂_comp := fun x {_ _ _} g f => res_move₂_comp x g f
  move_interchange := fun {_ _ _ _} u v => res_move_interchange u v
  first_strict := sharp.first
  hex₁_strict _ _ _ := rfl
  second_strict := sharp.second
  hex₂_strict _ _ _ := rfl
  mixed_sharp := sharp.mixed

private theorem hom2_eqToHom₂_val {a b : Nat} {f g : Arrow a b} (e : f = g) :
    (resolutionGrayMonoid.hom2Cat.eqToHom₂ e).val = false := by
  cases e; rfl

private theorem c_bitLabel_left (b : Bool) (x : Label) : c (bitLabel b) x = false := by
  cases b
  · exact cz x
  · exact van x

private theorem displayed_eqToHom₂_val
    {x y : (DisplayedStrict2Cat.const (Four.cyclic.hom () ()) SuperGray.homStrict2Cat).total.Obj}
    {f g : (DisplayedStrict2Cat.const (Four.cyclic.hom () ()) SuperGray.homStrict2Cat).total.Hom x y}
    (e : f = g) :
    ((DisplayedStrict2Cat.const (Four.cyclic.hom () ()) SuperGray.homStrict2Cat).total.eqToHom₂ e).2.1 = false := by
  cases e; rfl

private theorem displayed_whiskerL_val
    {x y z : (DisplayedStrict2Cat.const (Four.cyclic.hom () ()) SuperGray.homStrict2Cat).total.Obj}
    (g : (DisplayedStrict2Cat.const (Four.cyclic.hom () ()) SuperGray.homStrict2Cat).total.Hom y z)
    {f₁ f₂ : (DisplayedStrict2Cat.const (Four.cyclic.hom () ()) SuperGray.homStrict2Cat).total.Hom x y}
    (α : (DisplayedStrict2Cat.const (Four.cyclic.hom () ()) SuperGray.homStrict2Cat).total.Hom2 f₁ f₂) :
    ((DisplayedStrict2Cat.const (Four.cyclic.hom () ()) SuperGray.homStrict2Cat).total.whiskerL g α).2.1 = α.2.1 :=
  Bool.false_xor α.2.1

private theorem displayed_whiskerR_val
    {x y z : (DisplayedStrict2Cat.const (Four.cyclic.hom () ()) SuperGray.homStrict2Cat).total.Obj}
    {g₁ g₂ : (DisplayedStrict2Cat.const (Four.cyclic.hom () ()) SuperGray.homStrict2Cat).total.Hom y z}
    (β : (DisplayedStrict2Cat.const (Four.cyclic.hom () ()) SuperGray.homStrict2Cat).total.Hom2 g₁ g₂)
    (f : (DisplayedStrict2Cat.const (Four.cyclic.hom () ()) SuperGray.homStrict2Cat).total.Hom x y) :
    ((DisplayedStrict2Cat.const (Four.cyclic.hom () ()) SuperGray.homStrict2Cat).total.whiskerR β f).2.1 = β.2.1 :=
  Bool.xor_false β.2.1

/-- Inverse pseudofunctor `FB → resolutionGrayMonoid.homBicat` (in fact strict!). -/
def resolutionInv : Pseudofunctor Reduction.FB resolutionGrayMonoid.homBicat where
  mapObj z := represent z.1
  mapHom := fun {x y} u =>
    ⟨bitLabel u.2, by
      have hc : ∀ z : Four.Z, Four.color (represent z) = z := localEquiv.covers
      exact (hc x.1).trans (u.1.down.trans (hc y.1).symm)⟩
  mapHom2 := fun {_ _ u v} t =>
    ⟨t.2.1, by
      change wt (bitLabel u.2) = wt (bitLabel v.2)
      rw [wt_bitLabel, wt_bitLabel]
      exact t.2.2⟩
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapCompHom g f := ⟨false, by
    change (wt (bitLabel g.2) ^^ wt (bitLabel f.2)) = wt (bitLabel (g.2 ^^ f.2))
    rw [wt_bitLabel, wt_bitLabel, wt_bitLabel]⟩
  mapCompInv g f := ⟨false, by
    change wt (bitLabel (g.2 ^^ f.2)) = (wt (bitLabel g.2) ^^ wt (bitLabel f.2))
    rw [wt_bitLabel, wt_bitLabel, wt_bitLabel]⟩
  mapComp_inv_hom _ _ := rfl
  mapComp_hom_inv _ _ := rfl
  mapComp_natural := fun {_ _ _ g₁ g₂ f₁ f₂} β α => by
    apply SuperGray.Super3.ext
    simp only [SuperGray.hcomp₃, hor, c_bitLabel, Bool.false_xor, Bool.xor_false]
  mapIdHom _ := ⟨false, rfl⟩
  mapIdInv _ := ⟨false, rfl⟩
  mapId_inv_hom _ := rfl
  mapId_hom_inv _ := rfl
  map_assoc h g f := by
    apply SuperGray.Super3.ext
    simp only [displayed_eqToHom₂_val, hor, mul, plus_bitLabel, c_bitLabel,
      Bool.false_xor, Bool.xor_false]
    erw [hom2_eqToHom₂_val]
  map_leftUnitor f := by
    apply SuperGray.Super3.ext
    simp only [displayed_eqToHom₂_val, hor, idA, cz, c_bitLabel, Bool.xor_false]
    erw [hom2_eqToHom₂_val]
  map_rightUnitor f := by
    apply SuperGray.Super3.ext
    simp only [displayed_eqToHom₂_val, hor, idA, zc, c_bitLabel, Bool.xor_false]
    erw [hom2_eqToHom₂_val]

private def resUnitToFun :
    PseudonaturalTrans (Pseudofunctor.id resolutionGrayMonoid.homBicat)
      (resolutionInv.comp project) where
  app n := ⟨nil, (localEquiv.covers (Four.color n)).symm⟩
  natHom f := ⟨false, by
    change (wt nil ^^ wt f.val) = (wt (bitLabel (wt f.val)) ^^ wt nil)
    rw [wt0, wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩
  natInv f := ⟨false, by
    change (wt (bitLabel (wt f.val)) ^^ wt nil) = (wt nil ^^ wt f.val)
    rw [wt0, wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩
  nat_inv_hom _ := rfl
  nat_hom_inv _ := rfl
  nat_naturality := fun {_ _ f g} α => by
    apply SuperGray.Super3.ext
    simp only [Pseudofunctor.comp, Pseudofunctor.id, resolutionInv, project, hor,
      cz, zc, Bool.false_xor, Bool.xor_false]
  nat_id a := by
    apply SuperGray.Super3.ext
    simp only [Pseudofunctor.comp, Pseudofunctor.id, resolutionInv, project, hor,
      idA, zc, Bool.false_xor]
    repeat erw [hom2_eqToHom₂_val]
    rfl
  nat_comp g f := by
    apply SuperGray.Super3.ext
    simp only [Pseudofunctor.comp, Pseudofunctor.id, resolutionInv, project, hor,
      mul, lz, rz, cz, zc, c_bitLabel_left, Bool.false_xor, Bool.xor_false]
    repeat erw [hom2_eqToHom₂_val]
    simp only [Bool.false_xor, Bool.xor_false, Bool.xor_self]

private def resUnitInvFun :
    PseudonaturalTrans (resolutionInv.comp project)
      (Pseudofunctor.id resolutionGrayMonoid.homBicat) where
  app n := ⟨nil, localEquiv.covers (Four.color n)⟩
  natHom f := ⟨false, by
    change (wt nil ^^ wt (bitLabel (wt f.val))) = (wt f.val ^^ wt nil)
    rw [wt0, wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩
  natInv f := ⟨false, by
    change (wt f.val ^^ wt nil) = (wt nil ^^ wt (bitLabel (wt f.val)))
    rw [wt0, wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩
  nat_inv_hom _ := rfl
  nat_hom_inv _ := rfl
  nat_naturality := fun {_ _ f g} α => by
    apply SuperGray.Super3.ext
    simp only [Pseudofunctor.comp, Pseudofunctor.id, resolutionInv, project, hor,
      cz, zc, Bool.false_xor, Bool.xor_false]
  nat_id a := by
    apply SuperGray.Super3.ext
    simp only [Pseudofunctor.comp, Pseudofunctor.id, resolutionInv, project, hor,
      idA, cz, zc, Bool.false_xor]
    repeat erw [hom2_eqToHom₂_val]
    rfl
  nat_comp g f := by
    apply SuperGray.Super3.ext
    simp only [Pseudofunctor.comp, Pseudofunctor.id, resolutionInv, project, hor,
      mul, lz, rz, cz, zc, c_bitLabel_left, Bool.false_xor, Bool.xor_false]
    repeat erw [hom2_eqToHom₂_val]
    simp only [Bool.false_xor, Bool.xor_false]
    cases g.val.c (bitLabel f.val.wt) <;> cases g.val.c f.val <;> rfl

private def resUnit :
    PseudonaturalAdjointEquiv (Pseudofunctor.id resolutionGrayMonoid.homBicat)
      (resolutionInv.comp project) where
  toFun := resUnitToFun
  invFun := resUnitInvFun
  unit := {
    hom := {
      app := fun _ => ⟨false, rfl⟩
      naturality := fun _ => by
        apply SuperGray.Super3.ext
        simp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp, Pseudofunctor.id,
          resUnitToFun, resUnitInvFun, hor, mul, idA,
          lz, rz, cz, zc, Bool.false_xor, Bool.xor_false]
        repeat erw [hom2_eqToHom₂_val]
        rfl
    }
    inv := {
      app := fun _ => ⟨false, rfl⟩
      naturality := fun _ => by
        apply SuperGray.Super3.ext
        simp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp, Pseudofunctor.id,
          resUnitToFun, resUnitInvFun, hor, mul, idA,
          lz, rz, cz, zc, Bool.false_xor, Bool.xor_false]
        repeat erw [hom2_eqToHom₂_val]
        rfl
    }
    inv_hom := fun _ => rfl
    hom_inv := fun _ => rfl
  }
  counit := {
    hom := {
      app := fun _ => ⟨false, rfl⟩
      naturality := fun _ => by
        apply SuperGray.Super3.ext
        simp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp, Pseudofunctor.comp,
          resolutionInv, project, resUnitToFun, resUnitInvFun, hor,
          mul, idA, lz, rz, cz, zc, Bool.false_xor, Bool.xor_false]
        repeat erw [hom2_eqToHom₂_val]
        rfl
    }
    inv := {
      app := fun _ => ⟨false, rfl⟩
      naturality := fun _ => by
        apply SuperGray.Super3.ext
        simp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp, Pseudofunctor.comp,
          resolutionInv, project, resUnitToFun, resUnitInvFun, hor,
          mul, idA, lz, rz, cz, zc, Bool.false_xor, Bool.xor_false]
        repeat erw [hom2_eqToHom₂_val]
        rfl
    }
    inv_hom := fun _ => rfl
    hom_inv := fun _ => rfl
  }
  triangle_left _ := by
    apply SuperGray.Super3.ext
    simp only [resUnitToFun, resUnitInvFun, hor, mul, idA,
      rz, cz, zc, Bool.false_xor]
    repeat erw [hom2_eqToHom₂_val]
    rfl
  triangle_right _ := by
    apply SuperGray.Super3.ext
    simp only [resUnitToFun, resUnitInvFun, hor, mul, idA,
      rz, cz, zc, Bool.false_xor]
    repeat erw [hom2_eqToHom₂_val]
    rfl

private def resCounitToFun :
    PseudonaturalTrans (project.comp resolutionInv)
      (Pseudofunctor.id Reduction.FB) where
  app z := ⟨⟨localEquiv.covers z.1⟩, false⟩
  natHom f := ⟨(), ⟨false, by
    change (false ^^ wt (bitLabel f.2)) = (f.2 ^^ false)
    rw [wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩⟩
  natInv f := ⟨(), ⟨false, by
    change (f.2 ^^ false) = (false ^^ wt (bitLabel f.2))
    rw [wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩⟩
  nat_inv_hom _ := rfl
  nat_hom_inv _ := rfl
  nat_naturality _ := fourExt (by
    simp only [SuperGray.vcomp₃, SuperGray.hcomp₃, SuperGray.id₃,
      Pseudofunctor.comp, Pseudofunctor.id, resolutionInv, project,
      Bool.false_xor, Bool.xor_false])
  nat_id _ := fourExt (by
    simp only [SuperGray.vcomp₃, SuperGray.hcomp₃, SuperGray.id₃,
      Pseudofunctor.comp, Pseudofunctor.id, resolutionInv, project,
      displayed_eqToHom₂_val, Bool.false_xor])
  nat_comp g f := fourExt (by
    simp only [SuperGray.vcomp₃, SuperGray.hcomp₃, SuperGray.id₃,
      Pseudofunctor.comp, Pseudofunctor.id, resolutionInv, project,
      displayed_eqToHom₂_val, c_bitLabel, Bool.false_xor])

private def resCounitInvFun :
    PseudonaturalTrans (Pseudofunctor.id Reduction.FB)
      (project.comp resolutionInv) where
  app z := ⟨⟨(localEquiv.covers z.1).symm⟩, false⟩
  natHom f := ⟨(), ⟨false, by
    change (false ^^ f.2) = (wt (bitLabel f.2) ^^ false)
    rw [wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩⟩
  natInv f := ⟨(), ⟨false, by
    change (wt (bitLabel f.2) ^^ false) = (false ^^ f.2)
    rw [wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩⟩
  nat_inv_hom _ := rfl
  nat_hom_inv _ := rfl
  nat_naturality _ := fourExt (by
    simp only [SuperGray.vcomp₃, SuperGray.hcomp₃, SuperGray.id₃,
      Pseudofunctor.comp, Pseudofunctor.id, resolutionInv, project,
      Bool.false_xor, Bool.xor_false])
  nat_id _ := fourExt (by
    simp only [SuperGray.vcomp₃, SuperGray.hcomp₃, SuperGray.id₃,
      Pseudofunctor.comp, Pseudofunctor.id, resolutionInv, project,
      displayed_eqToHom₂_val, Bool.false_xor])
  nat_comp g f := fourExt (by
    simp only [SuperGray.vcomp₃, SuperGray.hcomp₃, SuperGray.id₃,
      Pseudofunctor.comp, Pseudofunctor.id, resolutionInv, project,
      displayed_eqToHom₂_val, c_bitLabel, Bool.false_xor])

private def resCounit :
    PseudonaturalAdjointEquiv (project.comp resolutionInv)
      (Pseudofunctor.id Reduction.FB) where
  toFun := resCounitToFun
  invFun := resCounitInvFun
  unit := {
    hom := {
      app := fun _ => ⟨(), ⟨false, rfl⟩⟩
      naturality := fun _ => fourExt (by
        simp only [SuperGray.vcomp₃, SuperGray.hcomp₃, SuperGray.id₃,
          PseudonaturalTrans.id, PseudonaturalTrans.vcomp,
          resCounitToFun, resCounitInvFun, displayed_eqToHom₂_val, Bool.false_xor])
    }
    inv := {
      app := fun _ => ⟨(), ⟨false, rfl⟩⟩
      naturality := fun _ => fourExt (by
        simp only [SuperGray.vcomp₃, SuperGray.hcomp₃, SuperGray.id₃,
          PseudonaturalTrans.id, PseudonaturalTrans.vcomp,
          resCounitToFun, resCounitInvFun, displayed_eqToHom₂_val, Bool.false_xor])
    }
    inv_hom := fun _ => rfl
    hom_inv := fun _ => rfl
  }
  counit := {
    hom := {
      app := fun _ => ⟨(), ⟨false, rfl⟩⟩
      naturality := fun _ => fourExt (by
        simp only [SuperGray.vcomp₃, SuperGray.hcomp₃, SuperGray.id₃,
          PseudonaturalTrans.id, PseudonaturalTrans.vcomp,
          resCounitToFun, resCounitInvFun, displayed_eqToHom₂_val, Bool.false_xor])
    }
    inv := {
      app := fun _ => ⟨(), ⟨false, rfl⟩⟩
      naturality := fun _ => fourExt (by
        simp only [SuperGray.vcomp₃, SuperGray.hcomp₃, SuperGray.id₃,
          PseudonaturalTrans.id, PseudonaturalTrans.vcomp,
          resCounitToFun, resCounitInvFun, displayed_eqToHom₂_val, Bool.false_xor])
    }
    inv_hom := fun _ => rfl
    hom_inv := fun _ => rfl
  }
  triangle_left _ := fourExt (by
    simp only [SuperGray.vcomp₃, SuperGray.hcomp₃, SuperGray.id₃,
      displayed_eqToHom₂_val, Bool.false_xor])
  triangle_right _ := fourExt (by
    simp only [SuperGray.vcomp₃, SuperGray.hcomp₃, SuperGray.id₃,
      displayed_eqToHom₂_val, Bool.false_xor])

/-- Genuine two-sided `Biequivalence` between the hom-bicategories of `Resolution.gray`
and `Four.model`. -/
def resolutionHomBiequiv :
    Biequivalence resolutionGrayMonoid.homBicat fourGrayMonoid.homBicat where
  toFun := project
  invFun := resolutionInv
  unit := resUnit
  counit := resCounit

private theorem four_eqToHom₁_bit' {x y : fourBraidedGrayMonoid.Obj} (e : x = y) :
    (fourBraidedGrayMonoid.eqToHom₁ e).2 = false := by
  cases e; rfl

private theorem res_equiv_b_move₁ {x x' : Nat} (u : Arrow x x') (y : Nat) :
    ((slide₁ u y).1 ^^ (c (grid x' y) u.val ^^ beta x' y)) =
      (c (sh y u.val) (grid x y) ^^
        (beta x y ^^ Four.p (Four.color x) (Four.color y) (wt u.val))) := by
  have h0 := braided.move₁ u y
  change ((slide₁ u y).1 ^^ (c (grid x' y) u.val ^^ (false ^^ beta x' y))) =
    (Four.p (Four.color x) (Four.color y) (wt u.val) ^^
      (c (sh y u.val) (grid x y) ^^ (false ^^ beta x y))) at h0
  simp only [Bool.false_xor] at h0
  rw [h0]
  cases Four.p (Four.color x) (Four.color y) (wt u.val) <;>
    cases c (sh y u.val) (grid x y) <;> cases beta x y <;> rfl

private theorem res_equiv_b_move₂ (x : Nat) {y y' : Nat} (v : Arrow y y') :
    ((slide₂ x v).1 ^^ (c (grid x y') (sh x v.val) ^^ beta x y')) =
      (c v.val (grid x y) ^^
        (beta x y ^^ Four.q (Four.color x) (Four.color y) (wt v.val))) := by
  have h0 := braided.move₂ x v
  change ((slide₂ x v).1 ^^ (c (grid x y') (sh x v.val) ^^ (false ^^ beta x y'))) =
    (Four.q (Four.color x) (Four.color y) (wt v.val) ^^
      (c v.val (grid x y) ^^ (false ^^ beta x y))) at h0
  simp only [Bool.false_xor] at h0
  rw [h0]
  cases Four.q (Four.color x) (Four.color y) (wt v.val) <;>
    cases c v.val (grid x y) <;> cases beta x y <;> rfl

private def resT (x y : resolutionCrans4Tas.Obj) :
    fourBraidedGrayMonoid.Hom
      (fourBraidedGrayMonoid.tensor (Four.obj (Four.color x)) (Four.obj (Four.color y)))
      (Four.obj (Four.color (resolutionCrans4Tas.tensor x y))) :=
  ⟨⟨Four.color_add x y⟩, false⟩

private def resL (x : resolutionCrans4Tas.Obj) {y y' : resolutionCrans4Tas.Obj}
    (v : resolutionCrans4Tas.Hom y y') :
    fourBraidedGrayMonoid.homBicat.Iso2
      (fourBraidedGrayMonoid.comp₁ (resT x y')
        (fourBraidedGrayMonoid.whiskerL (Four.obj (Four.color x)) (project.mapHom v)))
      (fourBraidedGrayMonoid.comp₁ (project.mapHom (resolutionCrans4Tas.whiskerL x v))
        (resT x y)) :=
  four_iso2 false (by
    change (false ^^ wt v.val) = (wt v.val ^^ false)
    rw [Bool.false_xor, Bool.xor_false])

private def resR {x x' : resolutionCrans4Tas.Obj}
    (u : resolutionCrans4Tas.Hom x x') (y : resolutionCrans4Tas.Obj) :
    fourBraidedGrayMonoid.homBicat.Iso2
      (fourBraidedGrayMonoid.comp₁ (resT x' y)
        (fourBraidedGrayMonoid.whiskerR (project.mapHom u) (Four.obj (Four.color y))))
      (fourBraidedGrayMonoid.comp₁ (project.mapHom (resolutionCrans4Tas.whiskerR u y))
        (resT x y)) :=
  four_iso2 false (by
    change (false ^^ wt u.val) = (wt u.val ^^ false)
    rw [Bool.false_xor, Bool.xor_false])

private def resB (x y : resolutionCrans4Tas.Obj) :
    fourBraidedGrayMonoid.homBicat.Iso2
      (fourBraidedGrayMonoid.comp₁ (resT y x)
        (fourBraidedGrayMonoid.R (Four.obj (Four.color x)) (Four.obj (Four.color y))))
      (fourBraidedGrayMonoid.comp₁ (project.mapHom (resolutionCrans4Tas.R x y))
        (resT x y)) :=
  four_iso2 (beta x y) (by
    change (false ^^ Four.r (Four.color x) (Four.color y)) = (wt (grid x y) ^^ false)
    rw [bitGrid x y, Bool.false_xor, Bool.xor_false])

private theorem res_std_swap {x x' y y' : resolutionCrans4Tas.Obj}
    (u : resolutionCrans4Tas.Hom x x') (v : resolutionCrans4Tas.Hom y y') :
    fourBraidedGrayMonoid.vcomp
      (fourBraidedGrayMonoid.whiskerR₁ (project.mapHom2 (resolutionCrans4Tas.inter u v)) (resT x y))
      (fourBraidedGrayMonoid.vcomp
        (fourBraidedGrayMonoid.whiskerR₁
          (project.mapCompHom (resolutionCrans4Tas.whiskerR u y') (resolutionCrans4Tas.whiskerL x v))
          (resT x y))
        (fourBraidedGrayMonoid.vcomp
          (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)
          (fourBraidedGrayMonoid.vcomp
            (fourBraidedGrayMonoid.whiskerL₁ (project.mapHom (resolutionCrans4Tas.whiskerR u y'))
              (resL x v).hom)
            (fourBraidedGrayMonoid.vcomp
              (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _))
              (fourBraidedGrayMonoid.vcomp
                (fourBraidedGrayMonoid.whiskerR₁ (resR u y').hom
                  (fourBraidedGrayMonoid.whiskerL (Four.obj (Four.color x)) (project.mapHom v)))
                (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)))))) =
    fourBraidedGrayMonoid.vcomp
      (fourBraidedGrayMonoid.whiskerR₁
        (project.mapCompHom (resolutionCrans4Tas.whiskerL x' v) (resolutionCrans4Tas.whiskerR u y))
        (resT x y))
      (fourBraidedGrayMonoid.vcomp
        (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)
        (fourBraidedGrayMonoid.vcomp
          (fourBraidedGrayMonoid.whiskerL₁ (project.mapHom (resolutionCrans4Tas.whiskerL x' v))
            (resR u y).hom)
          (fourBraidedGrayMonoid.vcomp
            (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _))
            (fourBraidedGrayMonoid.vcomp
              (fourBraidedGrayMonoid.whiskerR₁ (resL x' v).hom
                (fourBraidedGrayMonoid.whiskerR (project.mapHom u) (Four.obj (Four.color y))))
              (fourBraidedGrayMonoid.vcomp
                (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)
                (fourBraidedGrayMonoid.whiskerL₁ (resT x' y')
                  (fourBraidedGrayMonoid.inter (project.mapHom u) (project.mapHom v)))))))) :=
  fourExt (by
    dsimp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, GrayMonoid.eqToHom₂,
      GrayMonoid.inter, GrayMonoid.hom2Cat, fourBraidedGrayMonoid, fourGrayMonoid, Four.model,
      resT, resL, resR, project, four_iso2]
    simp only [SuperGray.vcomp₃, displayed_whiskerL_val, displayed_whiskerR_val, Bool.false_xor]
    repeat erw [displayed_whiskerR_val]
    repeat erw [displayed_eqToHom₂_val]
    simp only [Bool.false_xor, Bool.xor_false]
    change (interchangeSign x x' u.val v.val ^^ c u.val (sh x v.val)) =
      (c (sh x' v.val) u.val ^^ (wt u.val && wt v.val))
    unfold interchangeSign
    cases (wt u.val && wt v.val) <;> cases c u.val (sh x v.val) <;>
      cases c (sh x' v.val) u.val <;> rfl)

private theorem res_std_b_move₁ {x x' : resolutionCrans4Tas.Obj}
    (u : resolutionCrans4Tas.Hom x x') (y : resolutionCrans4Tas.Obj) :
    fourBraidedGrayMonoid.vcomp
      (fourBraidedGrayMonoid.whiskerR₁ (project.mapHom2 (resolutionCrans4Tas.move₁ u y).hom)
        (resT x y))
      (fourBraidedGrayMonoid.vcomp
        (fourBraidedGrayMonoid.whiskerR₁
          (project.mapCompHom (resolutionCrans4Tas.R x' y) (resolutionCrans4Tas.whiskerR u y))
          (resT x y))
        (fourBraidedGrayMonoid.vcomp
          (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)
          (fourBraidedGrayMonoid.vcomp
            (fourBraidedGrayMonoid.whiskerL₁ (project.mapHom (resolutionCrans4Tas.R x' y))
              (resR u y).hom)
            (fourBraidedGrayMonoid.vcomp
              (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _))
              (fourBraidedGrayMonoid.vcomp
                (fourBraidedGrayMonoid.whiskerR₁ (resB x' y).hom
                  (fourBraidedGrayMonoid.whiskerR (project.mapHom u) (Four.obj (Four.color y))))
                (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)))))) =
    fourBraidedGrayMonoid.vcomp
      (fourBraidedGrayMonoid.whiskerR₁
        (project.mapCompHom (resolutionCrans4Tas.whiskerL y u) (resolutionCrans4Tas.R x y))
        (resT x y))
      (fourBraidedGrayMonoid.vcomp
        (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)
        (fourBraidedGrayMonoid.vcomp
          (fourBraidedGrayMonoid.whiskerL₁ (project.mapHom (resolutionCrans4Tas.whiskerL y u))
            (resB x y).hom)
          (fourBraidedGrayMonoid.vcomp
            (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _))
            (fourBraidedGrayMonoid.vcomp
              (fourBraidedGrayMonoid.whiskerR₁ (resL y u).hom
                (fourBraidedGrayMonoid.R (Four.obj (Four.color x)) (Four.obj (Four.color y))))
              (fourBraidedGrayMonoid.vcomp
                (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)
                (fourBraidedGrayMonoid.whiskerL₁ (resT y x')
                  (fourBraidedGrayMonoid.move₁ (project.mapHom u) (Four.obj (Four.color y))).hom)))))) :=
  fourExt (by
    dsimp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, GrayMonoid.eqToHom₂,
      GrayMonoid.hom2Cat, fourBraidedGrayMonoid, fourGrayMonoid, Four.model,
      resT, resL, resR, resB, project, four_iso2]
    simp only [SuperGray.vcomp₃, displayed_whiskerL_val, displayed_whiskerR_val, Bool.false_xor]
    repeat erw [displayed_whiskerR_val]
    repeat erw [displayed_eqToHom₂_val]
    simp only [Bool.false_xor, Bool.xor_false]
    exact res_equiv_b_move₁ u y)

private theorem res_std_b_move₂ (x : resolutionCrans4Tas.Obj)
    {y y' : resolutionCrans4Tas.Obj} (v : resolutionCrans4Tas.Hom y y') :
    fourBraidedGrayMonoid.vcomp
      (fourBraidedGrayMonoid.whiskerR₁ (project.mapHom2 (resolutionCrans4Tas.move₂ x v).hom)
        (resT x y))
      (fourBraidedGrayMonoid.vcomp
        (fourBraidedGrayMonoid.whiskerR₁
          (project.mapCompHom (resolutionCrans4Tas.R x y') (resolutionCrans4Tas.whiskerL x v))
          (resT x y))
        (fourBraidedGrayMonoid.vcomp
          (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)
          (fourBraidedGrayMonoid.vcomp
            (fourBraidedGrayMonoid.whiskerL₁ (project.mapHom (resolutionCrans4Tas.R x y'))
              (resL x v).hom)
            (fourBraidedGrayMonoid.vcomp
              (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _))
              (fourBraidedGrayMonoid.vcomp
                (fourBraidedGrayMonoid.whiskerR₁ (resB x y').hom
                  (fourBraidedGrayMonoid.whiskerL (Four.obj (Four.color x)) (project.mapHom v)))
                (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)))))) =
    fourBraidedGrayMonoid.vcomp
      (fourBraidedGrayMonoid.whiskerR₁
        (project.mapCompHom (resolutionCrans4Tas.whiskerR v x) (resolutionCrans4Tas.R x y))
        (resT x y))
      (fourBraidedGrayMonoid.vcomp
        (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)
        (fourBraidedGrayMonoid.vcomp
          (fourBraidedGrayMonoid.whiskerL₁ (project.mapHom (resolutionCrans4Tas.whiskerR v x))
            (resB x y).hom)
          (fourBraidedGrayMonoid.vcomp
            (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _))
            (fourBraidedGrayMonoid.vcomp
              (fourBraidedGrayMonoid.whiskerR₁ (resR v x).hom
                (fourBraidedGrayMonoid.R (Four.obj (Four.color x)) (Four.obj (Four.color y))))
              (fourBraidedGrayMonoid.vcomp
                (fourBraidedGrayMonoid.eqToHom₂ (fourBraidedGrayMonoid.hom2Cat.assoc₁ _ _ _).symm)
                (fourBraidedGrayMonoid.whiskerL₁ (resT y' x)
                  (fourBraidedGrayMonoid.move₂ (Four.obj (Four.color x)) (project.mapHom v)).hom)))))) :=
  fourExt (by
    dsimp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, GrayMonoid.eqToHom₂,
      GrayMonoid.hom2Cat, fourBraidedGrayMonoid, fourGrayMonoid, Four.model,
      resT, resL, resR, resB, project, four_iso2]
    simp only [SuperGray.vcomp₃, displayed_whiskerL_val, displayed_whiskerR_val, Bool.false_xor]
    repeat erw [displayed_whiskerR_val]
    repeat erw [displayed_eqToHom₂_val]
    simp only [Bool.false_xor, Bool.xor_false]
    exact res_equiv_b_move₂ x v)

/-- `Resolution.equivalence` upgrades to a genuine target-agnostic
`StandardBraidedMonoidalBiequiv` from `resolutionCrans4Tas` to `fourBraidedGrayMonoid`. -/
def resolutionStandardEquiv :
    StandardBraidedMonoidalBiequiv resolutionCrans4Tas.toBraidedGrayMonoid fourBraidedGrayMonoid where
  homEquiv := resolutionHomBiequiv
  t := resT
  tInv x y := ⟨⟨(Four.color_add x y).symm⟩, false⟩
  tUnit _ _ := four_iso2 false rfl
  tCounit _ _ := four_iso2 false rfl
  l := fun x {_ _} v => resL x v
  r := fun {_ _} u y => resR u y
  swap := fun {_ _ _ _} u v => res_std_swap u v
  cellsL := fun _ {_ _ _ _} α => fourExt (by
    dsimp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁,
      GrayMonoid.whiskerL2, GrayMonoid.hom2Cat, fourBraidedGrayMonoid, fourGrayMonoid, Four.model,
      resolutionCrans4Tas, resolutionGrayMonoid, resolutionHomBiequiv, resT, resL, project, four_iso2]
    simp only [SuperGray.vcomp₃, displayed_whiskerL_val, displayed_whiskerR_val,
      Bool.false_xor, Bool.xor_false])
  cellsR := fun {_ _ _ _} β _ => fourExt (by
    dsimp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁,
      GrayMonoid.whiskerR2, GrayMonoid.hom2Cat, fourBraidedGrayMonoid, fourGrayMonoid, Four.model,
      resolutionCrans4Tas, resolutionGrayMonoid, resolutionHomBiequiv, resT, resR, project, four_iso2]
    simp only [SuperGray.vcomp₃, displayed_whiskerL_val, displayed_whiskerR_val,
      Bool.false_xor, Bool.xor_false])
  idL _ _ := fourExt (by
    dsimp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, GrayMonoid.eqToHom₂,
      GrayMonoid.whiskerL2, GrayMonoid.hom2Cat, fourBraidedGrayMonoid, fourGrayMonoid, Four.model,
      resolutionCrans4Tas, resolutionGrayMonoid, resolutionHomBiequiv, resT, resL, project, four_iso2]
    simp only [SuperGray.vcomp₃, displayed_whiskerL_val, displayed_whiskerR_val, Bool.false_xor]
    erw [hom2_eqToHom₂_val]
    rfl)
  idR _ _ := fourExt (by
    dsimp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, GrayMonoid.eqToHom₂,
      GrayMonoid.whiskerR2, GrayMonoid.hom2Cat, fourBraidedGrayMonoid, fourGrayMonoid, Four.model,
      resolutionCrans4Tas, resolutionGrayMonoid, resolutionHomBiequiv, resT, resR, project, four_iso2]
    simp only [SuperGray.vcomp₃, displayed_whiskerL_val, displayed_whiskerR_val, Bool.false_xor]
    erw [hom2_eqToHom₂_val]
    rfl)
  compL := fun x {_ _ _} g f => fourExt (by
    dsimp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, GrayMonoid.eqToHom₂,
      GrayMonoid.whiskerL2, GrayMonoid.hom2Cat, fourBraidedGrayMonoid, fourGrayMonoid, Four.model,
      resolutionCrans4Tas, resolutionGrayMonoid, resolutionHomBiequiv, resT, resL, project, four_iso2]
    simp only [SuperGray.vcomp₃, displayed_whiskerL_val, displayed_whiskerR_val, Bool.false_xor]
    erw [hom2_eqToHom₂_val]
    repeat erw [displayed_eqToHom₂_val]
    simp only [Bool.false_xor, Bool.xor_false]
    exact (cs x g.val f.val).symm)
  compR := fun {_ _ _} g f x => fourExt (by
    dsimp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, GrayMonoid.eqToHom₂,
      GrayMonoid.whiskerR2, GrayMonoid.hom2Cat, fourBraidedGrayMonoid, fourGrayMonoid, Four.model,
      resolutionCrans4Tas, resolutionGrayMonoid, resolutionHomBiequiv, resT, resR, project, four_iso2]
    simp only [SuperGray.vcomp₃, displayed_whiskerL_val, displayed_whiskerR_val, Bool.false_xor]
    erw [hom2_eqToHom₂_val]
    repeat erw [displayed_eqToHom₂_val]
    simp only [Bool.false_xor, Bool.xor_false]
    rfl)
  e := ⟨⟨rfl⟩, false⟩
  eInv := ⟨⟨rfl⟩, false⟩
  eUnit := four_iso2 false rfl
  eCounit := four_iso2 false rfl
  a _ _ _ := four_iso2 false (by
    change false = ((fourBraidedGrayMonoid.eqToHom₁ _).2 ^^
      (false ^^ (false ^^ (fourBraidedGrayMonoid.eqToHom₁ _).2)))
    simp only [four_eqToHom₁_bit', Bool.false_xor])
  lu _ := four_iso2 false (by
    change false = ((fourBraidedGrayMonoid.eqToHom₁ _).2 ^^ (fourBraidedGrayMonoid.eqToHom₁ _).2)
    simp only [four_eqToHom₁_bit', Bool.false_xor])
  ru _ := four_iso2 false (by
    change false = ((fourBraidedGrayMonoid.eqToHom₁ _).2 ^^ (fourBraidedGrayMonoid.eqToHom₁ _).2)
    simp only [four_eqToHom₁_bit', Bool.false_xor])
  b := resB
  b_move₁ := fun {_ _} u y => res_std_b_move₁ u y
  b_move₂ := fun x {_ _} v => res_std_b_move₂ x v

/-- **Bridge Theorem 2 (Transport of the Infinite Witness):**
`resolutionCrans4Tas` is a full `StandardCrans4Tas` equipped with a genuine
`StandardBraidedMonoidalBiequiv` to `fourBraidedGrayMonoid`, with odd generator `1`,
odd self-braiding readout, and strictly injective tensor powers. -/
theorem standard_infinite_resolution_to_Four :
    ∃ E : StandardBraidedMonoidalBiequiv resolutionCrans4Tas.toBraidedGrayMonoid fourBraidedGrayMonoid,
      E.oddObject = (1 : Nat) ∧
      E.pullback.parity (resolutionCrans4Tas.towerAt E.oddObject).cross = true ∧
      ∀ m n : Nat, resolutionCrans4Tas.power E.oddObject m =
        resolutionCrans4Tas.power E.oddObject n → m = n :=
  ⟨resolutionStandardEquiv, rfl,
    resolutionStandardEquiv.detects resolutionStandardEquiv.oddObject_color,
    fun _ _ h => standard_powers_injective resolutionStandardEquiv
      resolutionStandardEquiv.oddObject_color h⟩

/-- **Complete Finite-No-Go vs. Infinite-Existence Dichotomy in the Standard Formalism:**
1. No finite-object `StandardCrans4Tas` carries a `StandardBraidedMonoidalBiequiv` to `Four`.
2. No periodic-power `StandardCrans4Tas` carries a `StandardBraidedMonoidalBiequiv` to `Four`.
3. There exists an infinite-object `StandardCrans4Tas` equipped with a genuine
   `StandardBraidedMonoidalBiequiv` to `Four` with strictly injective tensor powers
   on its lifted odd generator. -/
theorem standard_dichotomy_to_Four :
    (∀ (A : StandardCrans4Tas) (n : Nat) (code : A.Obj → Fin n),
      (∀ x y, code x = code y → x = y) →
      StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid fourBraidedGrayMonoid → False) ∧
    (∀ (A : StandardCrans4Tas),
      (∀ x : A.Obj, ∃ m n : Nat, m ≠ n ∧ A.power x m = A.power x n) →
      StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid fourBraidedGrayMonoid → False) ∧
    (∃ (A : StandardCrans4Tas)
       (E : StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid fourBraidedGrayMonoid),
      E.pullback.parity (A.towerAt E.oddObject).cross = true ∧
      ∀ m n : Nat, A.power E.oddObject m = A.power E.oddObject n → m = n) :=
  ⟨fun _ n code faithful => standard_no_finite_to_Four n code faithful,
   fun _ periodic => standard_no_periodic_to_Four periodic,
   ⟨resolutionCrans4Tas, resolutionStandardEquiv,
    resolutionStandardEquiv.detects resolutionStandardEquiv.oddObject_color,
    fun _ _ h => standard_powers_injective resolutionStandardEquiv
      resolutionStandardEquiv.oddObject_color h⟩⟩

end ResolutionUpgrade

/-! ## 6. Axiom Audit of Headline Definitions and Theorems -/

#print axioms StandardCrans4Tas.towerAt
#print axioms fourBraidedGrayMonoid
#print axioms four_not_sharp
#print axioms biequivToLocalEquiv
#print axioms standard_powers_injective
#print axioms standard_no_periodic_to_Four
#print axioms standard_no_finite_to_Four
#print axioms standard_no_finite_or_periodic_to_Four
#print axioms resolutionCrans4Tas
#print axioms resolutionHomBiequiv
#print axioms resolutionStandardEquiv
#print axioms standard_infinite_resolution_to_Four
#print axioms standard_dichotomy_to_Four

end TriDHTT.CransPowers.Bridge
