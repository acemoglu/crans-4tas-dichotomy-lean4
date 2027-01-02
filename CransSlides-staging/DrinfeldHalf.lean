import DrinfeldTactic

/-!
# Half-braidings on an object of a Gray-monoid

Let `M` be a Gray-monoid and `x` an object. A *half-braiding* on `x`
(Baez–Neuchl 1996, §3; Crans 1998, §4) is a family of adjoint equivalences
`R y : x ⊗ y ⟶ y ⊗ x`, pseudonatural in `y`, with an invertible modification

  `hex y z : R (y ⊗ z) ⇛ (y ⊗ R z) ∘ (R y ⊗ z)`.

The orientation of every cell is the one of `Adjoint.Braided` and `FullBraided`,
so that the braiding `R x y` of a braided Gray-monoid is a half-braiding on `x`
in its second variable. The family is normalized at the unit object.

A 1-cell of the centre is a 1-cell `f : x ⟶ y` of `M` with an invertible
modification `cell z : R_y z ∘ (f ⊗ z) ⇛ (z ⊗ f) ∘ R_x z` that satisfies the
modification law in `z` and the law for a tensor product `z ⊗ w`. The law at the
unit object is a consequence and is proved below as `Mor.unit`.

Equations between composites whose typed form needs casts are written in
`Raw.SetC M`, where a cell is replaced by the singleton of its boxed form.
-/
namespace TriDHTT.CransPowers.Adjoint.Drinfeld
open Bridge Transport Transport.Pasting Transport.NormCoh
open Transport.Raw (SetC Box V H L pack I inj pv ph pl)
open Ctx (arr)
set_option autoImplicit false

variable {M : GrayMonoid}

/-- The 1-cell `(y ⊗ R z) ∘ (R y ⊗ z)`. For `R = R_x` this is `splitSecond`. -/
abbrev split {x : M.Obj} (R : ∀ y : M.Obj, M.Hom (M.tensor x y) (M.tensor y x)) (y z : M.Obj) :
    M.Hom (M.tensor x (M.tensor y z)) (M.tensor (M.tensor y z) x) :=
  M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y z x).symm)
    (M.comp₁ (M.whiskerL y (R z))
      (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y x z))
        (M.comp₁ (M.whiskerR (R y) z) (M.eqToHom₁ (M.G.assoc₁ x y z).symm))))

/-- **Half-braiding** on the object `x`. -/
structure HalfBraiding (M : GrayMonoid) (x : M.Obj) where
  R : ∀ y : M.Obj, M.Hom (M.tensor x y) (M.tensor y x)
  S : ∀ y : M.Obj, M.Hom (M.tensor y x) (M.tensor x y)
  cup : ∀ y, M.hom2Cat.Iso2 (M.id₁ (M.tensor x y)) (M.comp₁ (S y) (R y))
  capInv : ∀ y, M.hom2Cat.Iso2 (M.id₁ (M.tensor y x)) (M.comp₁ (R y) (S y))
  triangleR : ∀ y, Zigzag M (R y) (S y) (cup y) (capInv y)
  triangleS : ∀ y, Zigzag M (S y) (R y) (capInv y) (cup y)
  move : ∀ {y y' : M.Obj} (v : M.Hom y y'),
    M.homBicat.Iso2 (M.comp₁ (R y') (M.whiskerL x v)) (M.comp₁ (M.whiskerR v x) (R y))
  hex : ∀ y z : M.Obj, M.homBicat.Iso2 (R (M.tensor y z)) (split R y z)
  /-- Normalization at the unit object. -/
  R_unit : R M.unit = M.eqToHom₁ ((M.G.comp₁_id x).trans (M.G.id_comp₁ x).symm)
  /-- Naturality of `move` on 2-cells. -/
  move_nat2 : ∀ {y y' : M.Obj} {v₁ v₂ : M.Hom y y'} (β : M.Hom2 v₁ v₂),
    M.vcomp (M.whiskerR₁ (M.whiskerR2 β x) (R y)) (move v₁).hom =
      M.vcomp (move v₂).hom (M.whiskerL₁ (R y') (M.whiskerL2 x β))
  move_id : ∀ y : M.Obj, M.hom2Cat.IsEqToHom₂ (move (M.id₁ y)).hom
  move_comp : ∀ {y y' y'' : M.Obj} (g : M.Hom y' y'') (f : M.Hom y y'),
    pack (move (M.comp₁ g f)).hom =
      V (H (I (M.whiskerR g x)) (pack (move f).hom)) (H (pack (move g).hom) (I (M.whiskerL x f)))
  /-- Normalization of `hex` at the unit object. -/
  hex_unitL : ∀ z : M.Obj, M.hom2Cat.IsEqToHom₂ (hex M.unit z).hom
  hex_unitR : ∀ y : M.Obj, M.hom2Cat.IsEqToHom₂ (hex y M.unit).hom
  /-- Naturality of `hex` in the first variable. -/
  hex_nat₁ : ∀ {y y' : M.Obj} (v : M.Hom y y') (z : M.Obj),
    V (H (I (M.whiskerR (M.whiskerR v z) x)) (pack (hex y z).hom))
      (pack (move (M.whiskerR v z)).hom) =
    V (H (pack (M.interInv v (R z))) (I (M.whiskerR (R y) z)))
      (V (H (I (M.whiskerL y' (R z))) (Rop z (pack (move v).hom)))
        (H (pack (hex y' z).hom) (I (M.whiskerL x (M.whiskerR v z)))))
  /-- Naturality of `hex` in the second variable. -/
  hex_nat₂ : ∀ (y : M.Obj) {z z' : M.Obj} (w : M.Hom z z'),
    V (H (I (M.whiskerR (M.whiskerL y w) x)) (pack (hex y z).hom))
      (pack (move (M.whiskerL y w)).hom) =
    V (H (L y (pack (move w).hom)) (I (M.whiskerR (R y) z)))
      (V (H (I (M.whiskerL y (R z'))) (pack (M.inter (R y) w)))
        (H (pack (hex y z').hom) (I (M.whiskerL x (M.whiskerL y w)))))
  /-- Associativity of `hex` for three objects. -/
  hex_assoc : ∀ b c d : M.Obj,
    V (H (I (M.whiskerL (M.tensor b c) (R d))) (Rop d (pack (hex b c).hom)))
      (pack (hex (M.tensor b c) d).hom) =
    V (H (L b (pack (hex c d).hom)) (I (M.whiskerR (R b) (M.tensor c d))))
      (pack (hex b (M.tensor c d)).hom)

/-- An object of the centre: an object of `M` with a half-braiding. -/
structure Obj (M : GrayMonoid) where
  obj : M.Obj
  half : HalfBraiding M obj


/-! ## Equality of half-braidings

Two objects of the centre are equal as soon as their data agree after packing. -/
section Ext

theorem arr_of {x y x' y' : M.Obj} {f : M.Hom x y} {g : M.Hom x' y'} (hx : x = x') (hy : y' = y)
    (e : f = M.comp₁ (M.eqToHom₁ hy) (M.comp₁ g (M.eqToHom₁ hx))) : arr f = arr g := by
  cases hx; cases hy
  rw [e, Ctx.arr_comp, Ctx.arr_comp]
  exact (Ctx.arr_id_comp' g _).trans (Ctx.arr_comp_id g)

theorem iso_ext {y z : M.Obj} {f g : M.Hom y z} {i j : M.homBicat.Iso2 f g} (e : i.hom = j.hom) :
    i = j := by
  obtain ⟨u, v, p, q⟩ := i
  obtain ⟨u', v', p', q'⟩ := j
  change u = u' at e; subst e
  have k : v = v' := inv_unique (M := M) p q'
  subst k; rfl
theorem isoK_ext {y z : M.Obj} {f g : M.Hom y z} {i j : M.hom2Cat.Iso2 f g} (e : i.hom = j.hom) :
    i = j := by
  obtain ⟨u, v, p, q⟩ := i
  obtain ⟨u', v', p', q'⟩ := j
  change u = u' at e; subst e
  have k : v = v' := inv_unique (M := M) p q'
  subst k; rfl

theorem Obj.ext_pack {X Y : Obj M} (hx : X.obj = Y.obj)
    (hR : ∀ y, arr (X.half.R y) = arr (Y.half.R y)) (hS : ∀ y, arr (X.half.S y) = arr (Y.half.S y))
    (hcup : ∀ y, pack (A := M) (X.half.cup y).hom = pack (Y.half.cup y).hom)
    (hcap : ∀ y, pack (A := M) (X.half.capInv y).hom = pack (Y.half.capInv y).hom)
    (hmove : ∀ {y y' : M.Obj} (v : M.Hom y y'),
      pack (A := M) (X.half.move v).hom = pack (Y.half.move v).hom)
    (hhex : ∀ y z, pack (A := M) (X.half.hex y z).hom = pack (Y.half.hex y z).hom) : X = Y := by
  obtain ⟨x, R, S, cup, cap, t₁, t₂, move, hex, _, _, _, _, _, _, _, _, _⟩ := X
  obtain ⟨y, R', S', cup', cap', t₁', t₂', move', hex', _, _, _, _, _, _, _, _, _⟩ := Y
  change x = y at hx; subst hx
  obtain rfl : R = R' := funext fun y => arr_inj (hR y)
  obtain rfl : S = S' := funext fun y => arr_inj (hS y)
  obtain rfl : cup = cup' := funext fun y => isoK_ext (inj (A := M) (hcup y))
  obtain rfl : cap = cap' := funext fun y => isoK_ext (inj (A := M) (hcap y))
  obtain rfl : hex = hex' := funext fun y => funext fun z => iso_ext (inj (A := M) (hhex y z))
  obtain rfl : @move = @move' := by
    funext y y' v; exact iso_ext (inj (A := M) (hmove v))
  rfl
end Ext

/-! ## Rules for the normal form of pastings -/
section Rules
variable {x : M.Obj} (h : HalfBraiding M x)

theorem pack_of_plain {y z : M.Obj} {f g : M.Hom y z} {u : M.Hom2 f g}
    (e : M.hom2Cat.IsEqToHom₂ u) : pack u = I f := by
  obtain ⟨e, rfl⟩ := e; exact pack_eq_I e

theorem plain_of_pack {y z : M.Obj} {f g p : M.Hom y z} {u : M.Hom2 f g}
    (e : pack u = I p) : M.hom2Cat.IsEqToHom₂ u := Raw.pure e


theorem cell_cases {y z y' z' : M.Obj} {v : M.Hom y z} {v' : M.Hom y' z'}
    (p : arr v = arr v') (Q : ∀ {y z : M.Obj}, M.Hom y z → M.Hom y' z' → Prop)
    (q : Q v' v') : Q v v' := by
  have k : (arr v').mem (.of v) := p ▸ (show (arr v).mem (.of v) from rfl)
  cases (show Arr.of v = Arr.of v' from k); exact q

theorem move_congr {y z y' z' : M.Obj} {v : M.Hom y z} {v' : M.Hom y' z'} (p : arr v = arr v') :
    pack (A := M) (h.move v).hom = pack (h.move v').hom :=
  cell_cases p (fun v v' => pack (A := M) (h.move v).hom = pack (h.move v').hom) rfl
theorem move_congr' {y z y' z' : M.Obj} {v : M.Hom y z} {v' : M.Hom y' z'} (p : arr v = arr v') :
    pack (A := M) (h.move v).inv = pack (h.move v').inv :=
  cell_cases p (fun v v' => pack (A := M) (h.move v).inv = pack (h.move v').inv) rfl

/-- The inverse of a plain cell is plain. -/
theorem inv_plain {y z : M.Obj} {f g : M.Hom y z} (i : M.homBicat.Iso2 f g)
    (e : pack (A := M) i.hom = I f) : pack (A := M) i.inv = I f := inv_flat i.inv_hom e

theorem arr_R_unit : arr (h.R M.unit) = arr (M.id₁ (M.tensor x M.unit)) := by
  rw [h.R_unit]; exact Ctx.arr_cast _
theorem hex_unL (z : M.Obj) : pack (A := M) (h.hex M.unit z).hom =
    pack (M.id₂ (h.R (M.tensor M.unit z))) := pack_of_plain (h.hex_unitL z)
theorem hex_unL' (z : M.Obj) : pack (A := M) (h.hex M.unit z).inv =
    pack (M.id₂ (h.R (M.tensor M.unit z))) := inv_plain _ (hex_unL h z)
theorem hex_unR (y : M.Obj) : pack (A := M) (h.hex y M.unit).hom =
    pack (M.id₂ (h.R (M.tensor y M.unit))) := pack_of_plain (h.hex_unitR y)
theorem hex_unR' (y : M.Obj) : pack (A := M) (h.hex y M.unit).inv =
    pack (M.id₂ (h.R (M.tensor y M.unit))) := inv_plain _ (hex_unR h y)

theorem move_one (y : M.Obj) :
    pack (A := M) (h.move (M.id₁ y)).hom = pack (M.id₂ (M.comp₁ (h.R y) (M.whiskerL x (M.id₁ y)))) :=
  pack_of_plain (h.move_id y)
theorem move_one' (y : M.Obj) :
    pack (A := M) (h.move (M.id₁ y)).inv = pack (M.id₂ (M.comp₁ (h.R y) (M.whiskerL x (M.id₁ y)))) :=
  inv_plain _ (move_one h y)
theorem move_cast {y z : M.Obj} (e : y = z) :
    pack (A := M) (h.move (M.eqToHom₁ e)).hom =
      pack (M.id₂ (M.comp₁ (h.R z) (M.whiskerL x (M.eqToHom₁ e)))) := by
  cases e; exact move_one h y
theorem move_cast' {y z : M.Obj} (e : y = z) :
    pack (A := M) (h.move (M.eqToHom₁ e)).inv =
      pack (M.id₂ (M.comp₁ (h.R z) (M.whiskerL x (M.eqToHom₁ e)))) := by
  cases e; exact move_one' h y
end Rules

/-! ## Assembling invertible 2-cells -/
section Assemble
variable {w x y v : M.Obj}

/-- Invertible 2-cells of `M`. -/
abbrev Iso {x y : M.Obj} (f g : M.Hom x y) := M.homBicat.Iso2 f g

/-- A cell of `hom2Cat` as a cell of `homBicat`. -/
def ofK {f g : M.Hom x y} (u : M.hom2Cat.Iso2 f g) : Iso f g := ⟨u.hom, u.inv, u.inv_hom, u.hom_inv⟩
def toK {f g : M.Hom x y} (u : Iso f g) : M.hom2Cat.Iso2 f g := ⟨u.hom, u.inv, u.inv_hom, u.hom_inv⟩

def eqI {f g : M.Hom x y} (e : f = g) : Iso f g where
  hom := M.eqToHom₂ e
  inv := M.eqToHom₂ e.symm
  inv_hom := by cases e; exact M.hom2Cat.id_vcomp _
  hom_inv := by cases e; exact M.hom2Cat.id_vcomp _

/-- An invertible cell from two composites that are identities. -/
def mkI {f g : M.Hom x y} (u : M.Hom2 f g) (t : M.Hom2 g f) (p : M.vcomp t u = M.id₂ f)
    (q : M.vcomp u t = M.id₂ g) : Iso f g := ⟨u, t, p, q⟩

/-- First `u`, then `t`. -/
def tr {f g h : M.Hom x y} (u : Iso f g) (t : Iso g h) : Iso f h :=
  mkI (M.vcomp t.hom u.hom) (M.vcomp u.inv t.inv) (by slide) (by slide)

def sy {f g : M.Hom x y} (u : Iso f g) : Iso g f := ⟨u.inv, u.hom, u.hom_inv, u.inv_hom⟩

def oL (a : M.Obj) {f g : M.Hom x y} (u : Iso f g) : Iso (M.whiskerL a f) (M.whiskerL a g) :=
  mkI (M.whiskerL2 a u.hom) (M.whiskerL2 a u.inv) (by slide) (by slide)

def oR {f g : M.Hom x y} (u : Iso f g) (a : M.Obj) : Iso (M.whiskerR f a) (M.whiskerR g a) :=
  mkI (M.whiskerR2 u.hom a) (M.whiskerR2 u.inv a) (by slide) (by slide)

/-- The Gray interchanger as an invertible cell. -/
def it {a b c d : M.Obj} (f : M.Hom a b) (g : M.Hom c d) :
    Iso (M.comp₁ (M.whiskerR f d) (M.whiskerL a g)) (M.comp₁ (M.whiskerL b g) (M.whiskerR f c)) :=
  ⟨M.inter f g, M.interInv f g, M.G.inter_inv_comp f g, M.G.inter_comp_inv f g⟩

/-- One layer: `u` with the 1-cell `p` after it and `q` before it. -/
def lay {s : M.Hom w v} (p : M.Hom y v) {f g : M.Hom x y} (u : Iso f g) (q : M.Hom w x)
    (e : s = M.comp₁ p (M.comp₁ f q)) : Iso s (M.comp₁ p (M.comp₁ g q)) :=
  mkI (M.vcomp (M.hcomp (M.id₂ p) (M.hcomp u.hom (M.id₂ q))) (M.eqToHom₂ e))
    (M.vcomp (M.eqToHom₂ e.symm) (M.hcomp (M.id₂ p) (M.hcomp u.inv (M.id₂ q))))
    (by subst e; slide) (by subst e; slide)

theorem W_lay (l : Ctx M) {s : M.Hom w v} (p : M.Hom y v) {f g : M.Hom x y} (u : Iso f g)
    (q : M.Hom w x) (e : s = M.comp₁ p (M.comp₁ f q)) (r : Ctx M) :
    W l (pack (lay p u q e).hom) r = W (l ⋄ arr p) (pack u.hom) (arr q ⋄ r) := by
  subst e; slide using lay, mkI
theorem W_lay' (l : Ctx M) {s : M.Hom w v} (p : M.Hom y v) {f g : M.Hom x y} (u : Iso f g)
    (q : M.Hom w x) (e : s = M.comp₁ p (M.comp₁ f q)) (r : Ctx M) :
    W l (pack (lay p u q e).inv) r = W (l ⋄ arr p) (pack u.inv) (arr q ⋄ r) := by
  subst e; slide using lay, mkI

/-- One layer of a typed pasting: `u` with the 1-cell `p` after it and `q` before it. -/
abbrev ly {s : M.Hom w v} (p : M.Hom y v) {f g : M.Hom x y} (u : M.Hom2 f g) (q : M.Hom w x)
    (e : s = M.comp₁ p (M.comp₁ f q)) : M.Hom2 s (M.comp₁ p (M.comp₁ g q)) :=
  M.vcomp (M.hcomp (M.id₂ p) (M.hcomp u (M.id₂ q))) (M.eqToHom₂ e)
end Assemble

/-- Naturality of the interchanger, in the form used by `dslide`. -/
theorem inter_nat {x y z w : M.Obj} {f f' : M.Hom x y} {g g' : M.Hom z w} (s : M.Hom2 f f')
    (t : M.Hom2 g g') : M.vcomp (M.hcomp (M.whiskerL2 y t) (M.whiskerR2 s z)) (M.inter f g) =
      M.vcomp (M.inter f' g') (M.hcomp (M.whiskerR2 s w) (M.whiskerL2 x t)) :=
  M.G.inter_natural s t
theorem interInv_nat {x y z w : M.Obj} {f f' : M.Hom x y} {g g' : M.Hom z w} (s : M.Hom2 f f')
    (t : M.Hom2 g g') : M.vcomp (M.hcomp (M.whiskerR2 s w) (M.whiskerL2 x t)) (M.interInv f g) =
      M.vcomp (M.interInv f' g') (M.hcomp (M.whiskerL2 y t) (M.whiskerR2 s z)) :=
  M.G.interInv_natural s t

section Two
variable {x : M.Obj} (h : HalfBraiding M x) {y y' y'' : M.Obj} (g : M.Hom y' y'') (f : M.Hom y y')

theorem mv₁ : M.comp₁ (h.R y'') (M.whiskerL x (M.comp₁ g f)) = M.comp₁ (M.id₁ _)
    (M.comp₁ (M.comp₁ (h.R y'') (M.whiskerL x g)) (M.whiskerL x f)) := by path_eq
theorem mv₂ : M.comp₁ (M.id₁ _)
      (M.comp₁ (M.comp₁ (M.whiskerR g x) (h.R y')) (M.whiskerL x f)) = M.comp₁ (M.whiskerR g x)
    (M.comp₁ (M.comp₁ (h.R y') (M.whiskerL x f)) (M.id₁ _)) := by path_eq
theorem mv₃ : M.comp₁ (M.whiskerR g x) (M.comp₁ (M.comp₁ (M.whiskerR f x) (h.R y)) (M.id₁ _)) =
    M.comp₁ (M.whiskerR (M.comp₁ g f) x) (h.R y) := by path_eq

theorem move_two : pack (A := M) (h.move (M.comp₁ g f)).hom =
    pack (M.vcomp (M.eqToHom₂ (mv₃ h g f))
      (M.vcomp (M.hcomp (M.id₂ (M.whiskerR g x)) (M.hcomp (h.move f).hom (M.id₂ (M.id₁ _))))
        (M.vcomp (M.eqToHom₂ (mv₂ h g f))
          (M.vcomp (M.hcomp (M.id₂ (M.id₁ _)) (M.hcomp (h.move g).hom (M.id₂ (M.whiskerL x f))))
            (M.eqToHom₂ (mv₁ h g f)))))) := by
  refine (h.move_comp g f).trans ?_
  slide

theorem move_two' : pack (A := M) (h.move (M.comp₁ g f)).inv =
    pack (M.vcomp (M.eqToHom₂ (mv₁ h g f).symm)
      (M.vcomp (M.hcomp (M.id₂ (M.id₁ _)) (M.hcomp (h.move g).inv (M.id₂ (M.whiskerL x f))))
        (M.vcomp (M.eqToHom₂ (mv₂ h g f).symm)
          (M.vcomp (M.hcomp (M.id₂ (M.whiskerR g x)) (M.hcomp (h.move f).inv (M.id₂ (M.id₁ _))))
            (M.eqToHom₂ (mv₃ h g f).symm))))) := by
  refine pack_inv (M := M) (move_two h g f) (h.move (M.comp₁ g f)).inv_hom ?_
  slide
end Two

/-! ## Typed forms of the laws

The packed laws of `HalfBraiding` are equations between singletons. Here they are
restated between 2-cells on one typed boundary, which allows them to be whiskered
by objects. -/
namespace HalfBraiding
variable {x : M.Obj} (h : HalfBraiding M x)

theorem triR (y : M.Obj) : M.hcomp (h.capInv y).hom (M.id₂ (h.R y)) =
    M.vcomp (M.eqToHom₂ (M.hom2Cat.assoc₁ (h.R y) (h.S y) (h.R y)).symm)
      (M.vcomp (M.hcomp (M.id₂ (h.R y)) (h.cup y).hom)
        (M.eqToHom₂ ((M.hom2Cat.id_comp₁ (h.R y)).trans (M.hom2Cat.comp₁_id (h.R y)).symm))) :=
  h.triangleR y
theorem triS (y : M.Obj) : M.hcomp (h.cup y).hom (M.id₂ (h.S y)) =
    M.vcomp (M.eqToHom₂ (M.hom2Cat.assoc₁ (h.S y) (h.R y) (h.S y)).symm)
      (M.vcomp (M.hcomp (M.id₂ (h.S y)) (h.capInv y).hom)
        (M.eqToHom₂ ((M.hom2Cat.id_comp₁ (h.S y)).trans (M.hom2Cat.comp₁_id (h.S y)).symm))) :=
  h.triangleS y
theorem nat2T {y y' : M.Obj} {v₁ v₂ : M.Hom y y'} (β : M.Hom2 v₁ v₂) :
    M.vcomp (M.hcomp (M.whiskerR2 β x) (M.id₂ (h.R y))) (h.move v₁).hom =
      M.vcomp (h.move v₂).hom (M.hcomp (M.id₂ (h.R y')) (M.whiskerL2 x β)) := h.move_nat2 β

theorem nat₁T {y y' : M.Obj} (v : M.Hom y y') (z : M.Obj) :
    M.vcomp (ly (M.whiskerR (M.whiskerR v z) x) (h.hex y z).hom (M.id₁ _) (by path_eq))
      (h.move (M.whiskerR v z)).hom =
    M.vcomp (M.eqToHom₂ (by path_eq))
      (M.vcomp (ly (M.eqToHom₁ (M.G.assoc₁ y' z x).symm) (M.interInv v (h.R z))
          (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y x z))
            (M.comp₁ (M.whiskerR (h.R y) z) (M.eqToHom₁ (M.G.assoc₁ x y z).symm))) (by path_eq))
        (M.vcomp (ly (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y' z x).symm)
              (M.comp₁ (M.whiskerL y' (h.R z)) (M.eqToHom₁ (M.G.assoc₁ y' x z))))
            (M.whiskerR2 (h.move v).hom z) (M.eqToHom₁ (M.G.assoc₁ x y z).symm) (by path_eq))
          (ly (M.id₁ _) (h.hex y' z).hom (M.whiskerL x (M.whiskerR v z)) (by path_eq)))) := by
  slide [h.hex_nat₁ v z]

theorem nat₂T (y : M.Obj) {z z' : M.Obj} (w : M.Hom z z') :
    M.vcomp (ly (M.whiskerR (M.whiskerL y w) x) (h.hex y z).hom (M.id₁ _) (by path_eq))
      (h.move (M.whiskerL y w)).hom =
    M.vcomp (M.eqToHom₂ (by path_eq))
      (M.vcomp (ly (M.eqToHom₁ (M.G.assoc₁ y z' x).symm) (M.whiskerL2 y (h.move w).hom)
          (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y x z))
            (M.comp₁ (M.whiskerR (h.R y) z) (M.eqToHom₁ (M.G.assoc₁ x y z).symm))) (by path_eq))
        (M.vcomp (ly (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y z' x).symm)
              (M.comp₁ (M.whiskerL y (h.R z')) (M.eqToHom₁ (M.G.assoc₁ y x z'))))
            (M.inter (h.R y) w) (M.eqToHom₁ (M.G.assoc₁ x y z).symm) (by path_eq))
          (ly (M.id₁ _) (h.hex y z').hom (M.whiskerL x (M.whiskerL y w)) (by path_eq)))) := by
  slide [h.hex_nat₂ y w]

theorem ob₁ (b c d x : M.Obj) :
    M.tensor b (M.tensor (M.tensor c d) x) = M.tensor (M.tensor (M.tensor b c) d) x := by
  rw [tensor_assoc, tensor_assoc, tensor_assoc]
theorem ob₂ (b c d x : M.Obj) :
    M.tensor x (M.tensor (M.tensor b c) d) = M.tensor x (M.tensor b (M.tensor c d)) := by
  rw [tensor_assoc]
theorem ob₃ (b c d x : M.Obj) :
    M.tensor (M.tensor b (M.tensor c d)) x = M.tensor (M.tensor (M.tensor b c) d) x := by
  rw [tensor_assoc b c d]

theorem assocT (b c d : M.Obj) :
    M.vcomp (ly (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ (M.tensor b c) d x).symm)
          (M.comp₁ (M.whiskerL (M.tensor b c) (h.R d)) (M.eqToHom₁ (M.G.assoc₁ (M.tensor b c) x d))))
        (M.whiskerR2 (h.hex b c).hom d) (M.eqToHom₁ (M.G.assoc₁ x (M.tensor b c) d).symm)
        (by path_eq))
      (h.hex (M.tensor b c) d).hom =
    M.vcomp (M.eqToHom₂ (by dpath_eq))
      (M.vcomp (ly (M.eqToHom₁ (ob₁ b c d x)) (M.whiskerL2 b (h.hex c d).hom)
          (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ b x (M.tensor c d)))
            (M.comp₁ (M.whiskerR (h.R b) (M.tensor c d))
              (M.eqToHom₁ ((ob₂ b c d x).trans (M.G.assoc₁ x b (M.tensor c d)).symm))))
          (by dpath_eq))
        (ly (M.eqToHom₁ (ob₃ b c d x)) (h.hex b (M.tensor c d)).hom
          (M.eqToHom₁ (ob₂ b c d x)) (by dpath_eq))) := by
  dslide [h.hex_assoc b c d]
end HalfBraiding
end TriDHTT.CransPowers.Adjoint.Drinfeld
