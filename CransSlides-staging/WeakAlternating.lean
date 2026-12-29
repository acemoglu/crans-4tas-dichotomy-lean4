import WeakAssociativity
namespace TriDHTT.CransPowers.Adjoint.FreeAlt

open Bridge FreeBraid
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB

set_option autoImplicit false

/-! ## 1. Alternating 1-Cells `FreeAlt A x y` & Strict Monoidal / Sharp 1-Cell Laws -/

/-- Representative-preserving 1-cells on `List A.Obj`:
alternating RAAG braids and unquotiented arrows of `A`. -/
inductive Hom1 (A : Braided) : List A.Obj → List A.Obj → Type
  | pure {x y : List A.Obj} (b : Braid x y) : Hom1 A x y
  | step {x y z w : List A.Obj} (b : Braid z w) (u : A.Hom (foldObj A y) (foldObj A z))
      (rest : Hom1 A x y) : Hom1 A x w

section OneCell
variable (A : Braided)

def id1 (x : List A.Obj) : Hom1 A x x :=
  .pure (Braid.id x)

def comp1 {x y z : List A.Obj} : Hom1 A y z → Hom1 A x y → Hom1 A x z
  | .pure b₂, .pure b₁ => .pure (b₂.comp b₁)
  | .pure b₂, .step b₁ u rest => .step (b₂.comp b₁) u rest
  | .step b₂ u rest₂, f₁ => .step b₂ u (comp1 rest₂ f₁)

theorem id_comp1 {x y : List A.Obj} (f : Hom1 A x y) : comp1 A (id1 A y) f = f := by
  cases f with
  | pure b => exact congrArg Hom1.pure (Braid.id_comp b)
  | step b u rest =>
    change Hom1.step (Braid.comp (Braid.id _) b) u rest = Hom1.step b u rest
    rw [Braid.id_comp]

theorem comp1_id {x y : List A.Obj} (f : Hom1 A x y) : comp1 A f (id1 A x) = f := by
  induction f with
  | pure b => exact congrArg Hom1.pure (Braid.comp_id b)
  | step b u rest ih =>
    change Hom1.step b u (comp1 A rest (id1 A _)) = Hom1.step b u rest
    rw [ih]

theorem assoc1 {w x y z : List A.Obj} (h : Hom1 A y z) (g : Hom1 A x y) (f : Hom1 A w x) :
    comp1 A (comp1 A h g) f = comp1 A h (comp1 A g f) := by
  induction h with
  | pure b₃ =>
    cases g with
    | pure b₂ =>
      cases f with
      | pure b₁ => exact congrArg Hom1.pure (Braid.assoc b₃ b₂ b₁)
      | step b₁ u rest =>
        change Hom1.step ((b₃.comp b₂).comp b₁) u rest = Hom1.step (b₃.comp (b₂.comp b₁)) u rest
        rw [Braid.assoc]
    | step b₂ u rest₂ =>
      change Hom1.step (b₃.comp b₂) u (comp1 A rest₂ f) = Hom1.step (b₃.comp b₂) u (comp1 A rest₂ f)
      rfl
  | step b₃ u rest₃ ih =>
    change Hom1.step b₃ u (comp1 A (comp1 A rest₃ g) f) = Hom1.step b₃ u (comp1 A rest₃ (comp1 A g f))
    rw [ih]

/-- Left whiskering on `Hom1 A` by a word `a : List A.Obj`. -/
def whiskerL1 (a : List A.Obj) {x y : List A.Obj} : Hom1 A x y → Hom1 A (a ++ x) (a ++ y)
  | .pure b => .pure (Braid.whiskerL a b)
  | .step b u rest =>
    .step (Braid.whiskerL a b)
      (reidxA A (foldObj_append A a _).symm (foldObj_append A a _).symm (A.whiskerL (foldObj A a) u))
      (whiskerL1 a rest)

/-- Right whiskering on `Hom1 A` by a word `a : List A.Obj`. -/
def whiskerR1 {x y : List A.Obj} : Hom1 A x y → (a : List A.Obj) → Hom1 A (x ++ a) (y ++ a)
  | .pure b, a => .pure (Braid.whiskerR b a)
  | .step b u rest, a =>
    .step (Braid.whiskerR b a)
      (reidxA A (foldObj_append A _ a).symm (foldObj_append A _ a).symm (A.whiskerR u (foldObj A a)))
      (whiskerR1 rest a)

theorem braid_whiskerL_id {α : Type} (a x : List α) :
    Braid.whiskerL a (Braid.id x) = Braid.id (a ++ x) :=
  Braid.ext rfl

theorem braid_whiskerL_comp {α : Type} (a : List α) {x y z : List α}
    (b₂ : Braid y z) (b₁ : Braid x y) :
    Braid.whiskerL a (b₂.comp b₁) = (Braid.whiskerL a b₂).comp (Braid.whiskerL a b₁) := by
  apply Braid.ext
  change shiftWord a.length (appNF b₂.word b₁.word) =
    appNF (shiftWord a.length b₂.word) (shiftWord a.length b₁.word)
  exact (appNF_shift a.length b₂.word b₁.word).symm

theorem braid_whiskerR_id {α : Type} (x a : List α) :
    Braid.whiskerR (Braid.id x) a = Braid.id (x ++ a) :=
  Braid.ext rfl

theorem braid_whiskerR_comp {α : Type} {x y z : List α}
    (b₂ : Braid y z) (b₁ : Braid x y) (a : List α) :
    Braid.whiskerR (b₂.comp b₁) a = (Braid.whiskerR b₂ a).comp (Braid.whiskerR b₁ a) :=
  Braid.ext rfl

theorem whiskerL1_id (a x : List A.Obj) : whiskerL1 A a (id1 A x) = id1 A (a ++ x) :=
  congrArg Hom1.pure (braid_whiskerL_id a x)

theorem whiskerL1_comp (a : List A.Obj) {x y z : List A.Obj} (g : Hom1 A y z) (f : Hom1 A x y) :
    whiskerL1 A a (comp1 A g f) = comp1 A (whiskerL1 A a g) (whiskerL1 A a f) := by
  induction g with
  | pure b₂ =>
    cases f with
    | pure b₁ => exact congrArg Hom1.pure (braid_whiskerL_comp a b₂ b₁)
    | step b₁ u rest =>
      change Hom1.step (Braid.whiskerL a (b₂.comp b₁)) _ _ =
             Hom1.step ((Braid.whiskerL a b₂).comp (Braid.whiskerL a b₁)) _ _
      rw [braid_whiskerL_comp]
  | step b₂ u rest₂ ih =>
    change Hom1.step _ _ (whiskerL1 A a (comp1 A rest₂ f)) =
           Hom1.step _ _ (comp1 A (whiskerL1 A a rest₂) (whiskerL1 A a f))
    rw [ih]

theorem whiskerR1_id (x a : List A.Obj) : whiskerR1 A (id1 A x) a = id1 A (x ++ a) :=
  congrArg Hom1.pure (braid_whiskerR_id x a)

theorem whiskerR1_comp {x y z : List A.Obj} (g : Hom1 A y z) (f : Hom1 A x y) (a : List A.Obj) :
    whiskerR1 A (comp1 A g f) a = comp1 A (whiskerR1 A g a) (whiskerR1 A f a) := by
  induction g with
  | pure b₂ =>
    cases f with
    | pure b₁ => exact congrArg Hom1.pure (braid_whiskerR_comp b₂ b₁ a)
    | step b₁ u rest => rfl
  | step b₂ u rest₂ ih =>
    change Hom1.step _ _ (whiskerR1 A (comp1 A rest₂ f) a) =
           Hom1.step _ _ (comp1 A (whiskerR1 A rest₂ a) (whiskerR1 A f a))
    rw [ih]

/-- Reindexing `Hom1 A` along word equalities. -/
def reidx1 {x x' y y' : List A.Obj} (hx : x = x') (hy : y = y') (f : Hom1 A x y) : Hom1 A x' y' :=
  hx ▸ hy ▸ f

/-- Braiding 1-cells `R` and `S` in `Hom1 A`. -/
def freeR (x y : List A.Obj) : Hom1 A (x ++ y) (y ++ x) := .pure (Braid.R x y)
def freeS (x y : List A.Obj) : Hom1 A (y ++ x) (x ++ y) := .pure (Braid.S x y)

theorem freeR_inv (x y : List A.Obj) : comp1 A (freeS A x y) (freeR A x y) = id1 A (x ++ y) :=
  congrArg Hom1.pure (Braid.R_inv x y)

theorem freeR_rev (x y : List A.Obj) : comp1 A (freeR A x y) (freeS A x y) = id1 A (y ++ x) :=
  congrArg Hom1.pure (Braid.R_rev x y)

/-! ## 2. Zero-Axiom Evaluation `eval` & Its Strict Whiskering / Choice-Free Compositor -/

/-- **Zero-axiom, choice-free evaluation** of any `Hom1 A x y` into `A.Hom (foldObj A x) (foldObj A y)`. -/
def eval {x y : List A.Obj} : Hom1 A x y → A.Hom (foldObj A x) (foldObj A y)
  | .pure b => evalB A b
  | .step b u rest => A.comp₁ (evalB A b) (A.comp₁ u (eval rest))

theorem eval_reidx1 {x x' y y' : List A.Obj} (hx : x = x') (hy : y = y') (f : Hom1 A x y) :
    eval A (reidx1 A hx hy f) = reidxA A (congrArg (foldObj A) hx) (congrArg (foldObj A) hy) (eval A f) := by
  cases hx; cases hy; rfl

/-- **Choice-free compositor for `eval`:** `eval (comp1 g f) ≅ eval g ∘ eval f`. -/
def eval_comp {x y z : List A.Obj} : (g : Hom1 A y z) → (f : Hom1 A x y) →
    IsoA A (eval A (comp1 A g f)) (A.comp₁ (eval A g) (eval A f))
  | .pure b₂, .pure b₁ => evalB_comp A b₂ b₁
  | .pure b₂, .step b₁ u rest =>
    isoA_trans A
      (isoA_whiskerR₁ A (evalB_comp A b₂ b₁) (A.comp₁ u (eval A rest)))
      (isoA_eq A (A.hom2Cat.assoc₁ (evalB A b₂) (evalB A b₁) (A.comp₁ u (eval A rest))))
  | .step b₂ u rest₂, f₁ =>
    isoA_trans A
      (isoA_whiskerL₁ A (evalB A b₂) (isoA_whiskerL₁ A u (eval_comp rest₂ f₁)))
      (isoA_eq A (by
        have h1 := A.hom2Cat.assoc₁ u (eval A rest₂) (eval A f₁)
        have h2 := A.hom2Cat.assoc₁ (evalB A b₂) (A.comp₁ u (eval A rest₂)) (eval A f₁)
        exact (congrArg (A.comp₁ (evalB A b₂)) h1.symm).trans h2.symm))

/-- **Strict left-whiskering for `eval`:** `eval (whiskerL1 a f) = reidxA (A.whiskerL (foldObj A a) (eval f))`! -/
theorem eval_whiskerL (a : List A.Obj) {x y : List A.Obj} : (f : Hom1 A x y) →
    eval A (whiskerL1 A a f) =
      reidxA A (foldObj_append A a x).symm (foldObj_append A a y).symm
        (A.whiskerL (foldObj A a) (eval A f))
  | .pure b => evalB_whiskerL A a b
  | .step b u rest => by
    change A.comp₁ (evalB A (Braid.whiskerL a b))
      (A.comp₁ (reidxA A (foldObj_append A a _).symm (foldObj_append A a _).symm (A.whiskerL (foldObj A a) u))
        (eval A (whiskerL1 A a rest))) = _
    rw [evalB_whiskerL A a b, eval_whiskerL a rest, reidxA_comp, reidxA_comp]
    have h1 : A.comp₁ (A.whiskerL (foldObj A a) (evalB A b))
        (A.comp₁ (A.whiskerL (foldObj A a) u) (A.whiskerL (foldObj A a) (eval A rest))) =
        A.whiskerL (foldObj A a) (A.comp₁ (evalB A b) (A.comp₁ u (eval A rest))) := by
      change (A.G.hom A.o A.o).comp₁ (A.G.whiskerL₂ (foldObj A a) (evalB A b))
        ((A.G.hom A.o A.o).comp₁ (A.G.whiskerL₂ (foldObj A a) u) (A.G.whiskerL₂ (foldObj A a) (eval A rest))) = _
      rw [← A.G.whiskerL₂_comp, ← A.G.whiskerL₂_comp]
    exact congrArg (reidxA A _ _) h1

/-- **Strict right-whiskering for `eval`:** `eval (whiskerR1 f a) = reidxA (A.whiskerR (eval f) (foldObj A a))`! -/
theorem eval_whiskerR {x y : List A.Obj} : (f : Hom1 A x y) → (a : List A.Obj) →
    eval A (whiskerR1 A f a) =
      reidxA A (foldObj_append A x a).symm (foldObj_append A y a).symm
        (A.whiskerR (eval A f) (foldObj A a))
  | .pure b, a => evalB_whiskerR A b a
  | .step b u rest, a => by
    change A.comp₁ (evalB A (Braid.whiskerR b a))
      (A.comp₁ (reidxA A (foldObj_append A _ a).symm (foldObj_append A _ a).symm (A.whiskerR u (foldObj A a)))
        (eval A (whiskerR1 A rest a))) = _
    rw [evalB_whiskerR A b a, eval_whiskerR rest a, reidxA_comp, reidxA_comp]
    have h1 : A.comp₁ (A.whiskerR (evalB A b) (foldObj A a))
        (A.comp₁ (A.whiskerR u (foldObj A a)) (A.whiskerR (eval A rest) (foldObj A a))) =
        A.whiskerR (A.comp₁ (evalB A b) (A.comp₁ u (eval A rest))) (foldObj A a) := by
      change (A.G.hom A.o A.o).comp₁ (A.G.whiskerR₂ (evalB A b) (foldObj A a))
        ((A.G.hom A.o A.o).comp₁ (A.G.whiskerR₂ u (foldObj A a)) (A.G.whiskerR₂ (eval A rest) (foldObj A a))) = _
      rw [← A.G.whiskerR₂_comp, ← A.G.whiskerR₂_comp]
    exact congrArg (reidxA A _ _) h1

section
variable {A}
/-- Horizontal composition on `A.Hom2 (eval A p) (eval A q)` conjugated by `eval_comp`. -/
def freeHcomp {x y z : List A.Obj} {g g' : Hom1 A y z} {f f' : Hom1 A x y}
    (v : A.Hom2 (eval A g) (eval A g')) (u : A.Hom2 (eval A f) (eval A f')) :
    A.Hom2 (eval A (comp1 A g f)) (eval A (comp1 A g' f')) :=
  A.vcomp (eval_comp A g' f').inv (A.vcomp (A.hcomp v u) (eval_comp A g f).hom)

private def reidxHom2 {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {f g : A.Hom x₁ y₁} (u : A.Hom2 f g) :
    A.Hom2 (reidxA A hx hy f) (reidxA A hx hy g) := by
  cases hx; cases hy; exact u

/-- Left whiskering on 2-cells in `FreeAlt(A)`. -/
def freeWhiskerL2 (a : List A.Obj) {x y : List A.Obj} {p q : Hom1 A x y}
    (u : A.Hom2 (eval A p) (eval A q)) :
    A.Hom2 (eval A (whiskerL1 A a p)) (eval A (whiskerL1 A a q)) :=
  A.vcomp (A.hom2Cat.eqToHom₂ (eval_whiskerL A a q).symm)
    (A.vcomp (reidxHom2 (foldObj_append A a x).symm (foldObj_append A a y).symm
      (A.whiskerL2 (foldObj A a) u))
      (A.hom2Cat.eqToHom₂ (eval_whiskerL A a p)))

/-- Right whiskering on 2-cells in `FreeAlt(A)`. -/
def freeWhiskerR2 {x y : List A.Obj} {p q : Hom1 A x y}
    (u : A.Hom2 (eval A p) (eval A q)) (a : List A.Obj) :
    A.Hom2 (eval A (whiskerR1 A p a)) (eval A (whiskerR1 A q a)) :=
  A.vcomp (A.hom2Cat.eqToHom₂ (eval_whiskerR A q a).symm)
    (A.vcomp (reidxHom2 (foldObj_append A x a).symm (foldObj_append A y a).symm
      (A.whiskerR2 u (foldObj A a)))
      (A.hom2Cat.eqToHom₂ (eval_whiskerR A p a)))

def freeInter {g g' d e : List A.Obj} (β : Hom1 A g g') (α : Hom1 A d e) :
    A.Hom2 (eval A (comp1 A (whiskerR1 A β e) (whiskerL1 A g α)))
           (eval A (comp1 A (whiskerL1 A g' α) (whiskerR1 A β d))) :=
  let srcEq : A.comp₁ (eval A (whiskerR1 A β e)) (eval A (whiskerL1 A g α)) =
      reidxA A (foldObj_append A g d).symm (foldObj_append A g' e).symm
        (A.comp₁ (A.whiskerR (eval A β) (foldObj A e)) (A.whiskerL (foldObj A g) (eval A α))) := by
    rw [eval_whiskerR, eval_whiskerL, reidxA_comp]
  let tgtEq : A.comp₁ (eval A (whiskerL1 A g' α)) (eval A (whiskerR1 A β d)) =
      reidxA A (foldObj_append A g d).symm (foldObj_append A g' e).symm
        (A.comp₁ (A.whiskerL (foldObj A g') (eval A α)) (A.whiskerR (eval A β) (foldObj A d))) := by
    rw [eval_whiskerL, eval_whiskerR, reidxA_comp]
  A.vcomp (eval_comp A (whiskerL1 A g' α) (whiskerR1 A β d)).inv
    (A.vcomp (A.hom2Cat.eqToHom₂ tgtEq.symm)
      (A.vcomp (reidxHom2 (foldObj_append A g d).symm (foldObj_append A g' e).symm
        (A.inter (eval A β) (eval A α)))
        (A.vcomp (A.hom2Cat.eqToHom₂ srcEq)
          (eval_comp A (whiskerR1 A β e) (whiskerL1 A g α)).hom)))

/-- Inverse Gray interchanger in `FreeAlt(A)`. -/
def freeInterInv {g g' d e : List A.Obj} (β : Hom1 A g g') (α : Hom1 A d e) :
    A.Hom2 (eval A (comp1 A (whiskerL1 A g' α) (whiskerR1 A β d)))
           (eval A (comp1 A (whiskerR1 A β e) (whiskerL1 A g α))) :=
  let srcEq : A.comp₁ (eval A (whiskerR1 A β e)) (eval A (whiskerL1 A g α)) =
      reidxA A (foldObj_append A g d).symm (foldObj_append A g' e).symm
        (A.comp₁ (A.whiskerR (eval A β) (foldObj A e)) (A.whiskerL (foldObj A g) (eval A α))) := by
    rw [eval_whiskerR, eval_whiskerL, reidxA_comp]
  let tgtEq : A.comp₁ (eval A (whiskerL1 A g' α)) (eval A (whiskerR1 A β d)) =
      reidxA A (foldObj_append A g d).symm (foldObj_append A g' e).symm
        (A.comp₁ (A.whiskerL (foldObj A g') (eval A α)) (A.whiskerR (eval A β) (foldObj A d))) := by
    rw [eval_whiskerL, eval_whiskerR, reidxA_comp]
  A.vcomp (eval_comp A (whiskerR1 A β e) (whiskerL1 A g α)).inv
    (A.vcomp (A.hom2Cat.eqToHom₂ srcEq.symm)
      (A.vcomp (reidxHom2 (foldObj_append A g d).symm (foldObj_append A g' e).symm
        (A.G.interInv (eval A β) (eval A α)))
        (A.vcomp (A.hom2Cat.eqToHom₂ tgtEq)
          (eval_comp A (whiskerL1 A g' α) (whiskerR1 A β d)).hom)))

end
section BraidedConstruction
variable {A}

private def isoA_whiskerL (a : A.Obj) {x y : A.Obj} {f g : A.Hom x y} (e : IsoA A f g) :
    IsoA A (A.whiskerL a f) (A.whiskerL a g) where
  hom := A.whiskerL2 a e.hom
  inv := A.whiskerL2 a e.inv
  inv_hom := by
    change (A.G.hom A.o A.o).vcomp (A.G.whiskerL₃ a e.inv) (A.G.whiskerL₃ a e.hom) = _
    rw [← A.G.whiskerL₃_vcomp, e.inv_hom, A.G.whiskerL₃_id]
  hom_inv := by
    change (A.G.hom A.o A.o).vcomp (A.G.whiskerL₃ a e.hom) (A.G.whiskerL₃ a e.inv) = _
    rw [← A.G.whiskerL₃_vcomp, e.hom_inv, A.G.whiskerL₃_id]

private def isoA_whiskerR {x y : A.Obj} {f g : A.Hom x y} (e : IsoA A f g) (a : A.Obj) :
    IsoA A (A.whiskerR f a) (A.whiskerR g a) where
  hom := A.whiskerR2 e.hom a
  inv := A.whiskerR2 e.inv a
  inv_hom := by
    change (A.G.hom A.o A.o).vcomp (A.G.whiskerR₃ e.inv a) (A.G.whiskerR₃ e.hom a) = _
    rw [← A.G.whiskerR₃_vcomp, e.inv_hom, A.G.whiskerR₃_id]
  hom_inv := by
    change (A.G.hom A.o A.o).vcomp (A.G.whiskerR₃ e.hom a) (A.G.whiskerR₃ e.inv a) = _
    rw [← A.G.whiskerR₃_vcomp, e.hom_inv, A.G.whiskerR₃_id]

private def reidxB {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (p : Braid x₁ y₁) : Braid x₂ y₂ :=
  hx ▸ hy ▸ p

private theorem evalB_reidxB {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (p : Braid x₁ y₁) :
    evalB A (reidxB hx hy p) = reidxA A (congrArg (foldObj A) hx) (congrArg (foldObj A) hy) (evalB A p) := by
  cases hx; cases hy; rfl

private theorem eqToHom₁_eq_reidxA {x y : A.Obj} (h : x = y) :
    A.hom2Cat.eqToHom₁ h = reidxA A rfl h (A.id₁ x) := by
  cases h; rfl

/-- Choice-free 2-cell isomorphism on singleton-times-singleton braiding `Braid.R [a] [b]`. -/
private def evalR_singleton (a b : A.Obj) :
    IsoA A (evalB A (Braid.R [a] [b]))
      (reidxA A (foldObj_append A [a] [b]).symm (foldObj_append A [b] [a]).symm
        (A.R (foldObj A [a]) (foldObj A [b]))) := by
  apply isoA_eq A
  have h1 : evalB A (Braid.R [a] [b]) =
      reidxA A rfl rfl (evalWord A [(0, false)] [a, b]) := evalB_eq_reidxA A (Braid.R [a] [b])
  rw [h1]
  have hcid : A.comp₁ (reidxA A (A.G.assoc₁ a b A.unit) (A.G.assoc₁ b a A.unit) (A.whiskerR (A.R a b) A.unit))
      (A.id₁ (foldObj A [a, b])) =
      reidxA A (A.G.assoc₁ a b A.unit) (A.G.assoc₁ b a A.unit) (A.whiskerR (A.R a b) A.unit) :=
    (A.G.hom A.o A.o).comp₁_id _
  change A.comp₁ (reidxA A (A.G.assoc₁ a b A.unit) (A.G.assoc₁ b a A.unit) (A.whiskerR (A.R a b) A.unit))
    (A.id₁ (foldObj A [a, b])) = _
  rw [hcid]
  have hwr : A.whiskerR (A.R a b) A.unit =
      reidxA A (A.G.comp₁_id (A.tensor a b)).symm (A.G.comp₁_id (A.tensor b a)).symm (A.R a b) := by
    have h := A.G.whiskerR_id₂ (A.R a b)
    have hsub : ∀ {a₁ a₂ b₁ b₂ : A.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂) (f : A.Hom a₁ b₁) (g : A.Hom a₂ b₂),
        A.comp₁ (A.hom2Cat.eqToHom₁ hb) f = A.comp₁ g (A.hom2Cat.eqToHom₁ ha) →
        f = reidxA A ha.symm hb.symm g := by
      intro a₁ _ b₁ _ ha hb f g heq; cases ha; cases hb
      have h1 : A.comp₁ (A.id₁ b₁) f = f := A.hom2Cat.id_comp₁ f
      have h2 : A.comp₁ g (A.id₁ a₁) = g := A.hom2Cat.comp₁_id g
      exact h1.symm.trans (heq.trans h2)
    exact hsub _ _ _ _ h
  rw [hwr, reidxA_trans]
  have hr : A.R (foldObj A [a]) (foldObj A [b]) =
      reidxA A ((congrArg (A.tensor a) (A.G.comp₁_id b).symm).trans
                  (congrArg (fun z => A.tensor z (foldObj A [b])) (A.G.comp₁_id a).symm))
               ((congrArg (A.tensor b) (A.G.comp₁_id a).symm).trans
                  (congrArg (fun z => A.tensor z (foldObj A [a])) (A.G.comp₁_id b).symm)) (A.R a b) := by
    have hsub : ∀ {a₁ a₂ b₁ b₂ : A.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂),
        A.R a₂ b₂ = reidxA A ((congrArg (A.tensor a₁) hb).trans (congrArg (fun z => A.tensor z b₂) ha))
                             ((congrArg (A.tensor b₁) ha).trans (congrArg (fun z => A.tensor z a₂) hb))
                             (A.R a₁ b₁) := by
      intro _ _ _ _ ha hb; cases ha; cases hb; rfl
    exact hsub (A.G.comp₁_id a).symm (A.G.comp₁_id b).symm
  rw [hr]; erw [reidxA_trans]; rfl

/-- Helper: `Braid.R [a] y` evaluates to `A.R (foldObj A [a]) (foldObj A y)` up to 2-cell iso. -/
private def evalR_left1 (a : A.Obj) : (y : List A.Obj) →
    IsoA A (evalB A (Braid.R [a] y))
      (reidxA A (foldObj_append A [a] y).symm (foldObj_append A y [a]).symm
        (A.R (foldObj A [a]) (foldObj A y)))
  | [] => by
    apply isoA_eq A
    have h1 : evalB A (Braid.R [a] []) = reidxA A rfl (congrArg (foldObj A) (List.append_nil [a]).symm) (A.id₁ (foldObj A [a])) :=
      evalB_eq_reidxA A (Braid.R [a] [])
    rw [h1]
    have hru : A.R (foldObj A [a]) A.unit =
        A.hom2Cat.eqToHom₁ ((A.G.comp₁_id (foldObj A [a])).trans (A.G.id_comp₁ (foldObj A [a])).symm) :=
      A.R_unitR (foldObj A [a])
    change reidxA A rfl _ (A.id₁ (foldObj A [a])) = reidxA A _ _ (A.R (foldObj A [a]) A.unit)
    rw [hru, eqToHom₁_eq_reidxA]
    have hsub : ∀ {p q r s : A.Obj} (hps : p = s) (hqr : q = r) (hpq' : q = p) (hrs : r = s),
        reidxA A rfl hps (A.id₁ p) = reidxA A hpq' hrs (reidxA A rfl hqr (A.id₁ q)) := by
      intro _ _ _ _ hps hqr hpq' hrs; cases hpq'; cases hps; cases hrs; rfl
    exact hsub _ _ _ _
  | b :: y' => by
    have ih := evalR_left1 a y'
    have h2nd : Braid.R [a] (b :: y') =
        reidxB (List.append_assoc [a] [b] y') (List.append_assoc [b] y' [a]).symm
          ((Braid.whiskerL [b] (Braid.R [a] y')).comp
            (reidxB (List.append_assoc [a] [b] y').symm (List.append_assoc [b] [a] y').symm
              (Braid.whiskerR (Braid.R [a] [b]) y'))) := by
      have h := Braid.second_strict [a] [b] y'
      have hsub : ∀ {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₂ = x₁) (hy : y₂ = y₁) (p : Braid x₁ y₁) (q : Braid x₂ y₂),
          p.word = q.word → p = reidxB hx hy q := by
        intro _ _ _ _ hx hy p q hw; cases hx; cases hy; exact Braid.ext hw
      apply hsub (List.append_assoc [a] [b] y') (List.append_assoc [b] y' [a]).symm
      have hw : ∀ {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (p : Braid x₁ y₁),
          (reidxB hx hy p).word = p.word := by intro _ _ _ _ hx hy p; cases hx; cases hy; rfl
      have h' := congrArg Braid.word h
      change (Braid.R [a] (b :: y')).word = appNF (Braid.whiskerL [b] (Braid.R [a] y')).word (reidxB _ _ _).word
      rw [hw]
      exact h'
    have hstep1 : evalB A (Braid.R [a] (b :: y')) =
        reidxA A (congrArg (foldObj A) (List.append_assoc [a] [b] y'))
                 (congrArg (foldObj A) (List.append_assoc [b] y' [a]).symm)
          (evalB A ((Braid.whiskerL [b] (Braid.R [a] y')).comp
            (reidxB (List.append_assoc [a] [b] y').symm (List.append_assoc [b] [a] y').symm
              (Braid.whiskerR (Braid.R [a] [b]) y')))) := by
      rw [h2nd, evalB_reidxB]
    have ecomp := isoA_reidx A (congrArg (foldObj A) (List.append_assoc [a] [b] y'))
      (congrArg (foldObj A) (List.append_assoc [b] y' [a]).symm)
      (evalB_comp A (Braid.whiskerL [b] (Braid.R [a] y'))
        (reidxB (List.append_assoc [a] [b] y').symm (List.append_assoc [b] [a] y').symm
          (Braid.whiskerR (Braid.R [a] [b]) y')))
    have eL := isoA_reidx A (foldObj_append A [b] ([a] ++ y')).symm (foldObj_append A [b] (y' ++ [a])).symm
      (isoA_whiskerL (foldObj A [b]) ih)
    have eR := isoA_reidx A ((foldObj_append A ([a] ++ [b]) y').symm.trans (congrArg (foldObj A) (List.append_assoc [a] [b] y').symm))
      ((foldObj_append A ([b] ++ [a]) y').symm.trans (congrArg (foldObj A) (List.append_assoc [b] [a] y').symm))
      (isoA_whiskerR (evalR_singleton a b) (foldObj A y'))
    have hL_eq : evalB A (Braid.whiskerL [b] (Braid.R [a] y')) =
        reidxA A (foldObj_append A [b] ([a] ++ y')).symm (foldObj_append A [b] (y' ++ [a])).symm
          (A.whiskerL (foldObj A [b]) (evalB A (Braid.R [a] y'))) :=
      evalB_whiskerL A [b] (Braid.R [a] y')
    have hR_eq : evalB A (reidxB (List.append_assoc [a] [b] y').symm (List.append_assoc [b] [a] y').symm
          (Braid.whiskerR (Braid.R [a] [b]) y')) =
        reidxA A ((foldObj_append A ([a] ++ [b]) y').symm.trans (congrArg (foldObj A) (List.append_assoc [a] [b] y').symm))
                 ((foldObj_append A ([b] ++ [a]) y').symm.trans (congrArg (foldObj A) (List.append_assoc [b] [a] y').symm))
          (A.whiskerR (evalB A (Braid.R [a] [b])) (foldObj A y')) := by
      rw [evalB_reidxB, evalB_whiskerR, reidxA_trans]
    -- Combine `eL` and `eR` via `isoA_hcomp` and `A.hex₂`!
    have eLR : IsoA A
        (A.comp₁ (evalB A (Braid.whiskerL [b] (Braid.R [a] y')))
          (evalB A (reidxB (List.append_assoc [a] [b] y').symm (List.append_assoc [b] [a] y').symm
            (Braid.whiskerR (Braid.R [a] [b]) y'))))
        (A.comp₁
          (reidxA A (foldObj_append A [b] ([a] ++ y')).symm (foldObj_append A [b] (y' ++ [a])).symm
            (A.whiskerL (foldObj A [b]) (reidxA A (foldObj_append A [a] y').symm (foldObj_append A y' [a]).symm
              (A.R (foldObj A [a]) (foldObj A y')))))
          (reidxA A ((foldObj_append A ([a] ++ [b]) y').symm.trans (congrArg (foldObj A) (List.append_assoc [a] [b] y').symm))
                    ((foldObj_append A ([b] ++ [a]) y').symm.trans (congrArg (foldObj A) (List.append_assoc [b] [a] y').symm))
            (A.whiskerR (reidxA A (foldObj_append A [a] [b]).symm (foldObj_append A [b] [a]).symm
              (A.R (foldObj A [a]) (foldObj A [b]))) (foldObj A y')))) := by
      refine isoA_trans A (isoA_eq A (by rw [hL_eq, hR_eq])) ?_
      exact {
        hom := A.hcomp eL.hom eR.hom
        inv := A.hcomp eL.inv eR.inv
        inv_hom := by
          change A.hom2Cat.vcomp (A.hom2Cat.hcomp eL.inv eR.inv) (A.hom2Cat.hcomp eL.hom eR.hom) = _
          rw [A.hom2Cat.interchange, eL.inv_hom, eR.inv_hom, A.hom2Cat.hcomp_id]
        hom_inv := by
          change A.hom2Cat.vcomp (A.hom2Cat.hcomp eL.hom eR.hom) (A.hom2Cat.hcomp eL.inv eR.inv) = _
          rw [A.hom2Cat.interchange, eL.hom_inv, eR.hom_inv, A.hom2Cat.hcomp_id]
      }
    -- Simplify the target of `eLR` to match `A.hex₂ (foldObj A [a]) (foldObj A [b]) (foldObj A y')`
    have hhex_src : reidxA A (congrArg (foldObj A) (List.append_assoc [a] [b] y'))
        (congrArg (foldObj A) (List.append_assoc [b] y' [a]).symm)
        (A.comp₁
          (reidxA A (foldObj_append A [b] ([a] ++ y')).symm (foldObj_append A [b] (y' ++ [a])).symm
            (A.whiskerL (foldObj A [b]) (reidxA A (foldObj_append A [a] y').symm (foldObj_append A y' [a]).symm
              (A.R (foldObj A [a]) (foldObj A y')))))
          (reidxA A ((foldObj_append A ([a] ++ [b]) y').symm.trans (congrArg (foldObj A) (List.append_assoc [a] [b] y').symm))
                    ((foldObj_append A ([b] ++ [a]) y').symm.trans (congrArg (foldObj A) (List.append_assoc [b] [a] y').symm))
            (A.whiskerR (reidxA A (foldObj_append A [a] [b]).symm (foldObj_append A [b] [a]).symm
              (A.R (foldObj A [a]) (foldObj A [b]))) (foldObj A y')))) =
        reidxA A ((congrArg (A.tensor (foldObj A [a])) (foldObj_append A [b] y')).symm.trans (foldObj_append A [a] (b :: y')).symm)
                 ((congrArg (fun z => A.tensor z (foldObj A [a])) (foldObj_append A [b] y')).symm.trans (foldObj_append A (b :: y') [a]).symm)
          (A.splitSecond A.R (foldObj A [a]) (foldObj A [b]) (foldObj A y')) := by
      unfold GrayMonoid.splitSecond GrayMonoid.eqToHom₁
      rw [reidxA_whiskerL, reidxA_whiskerR, reidxA_trans, reidxA_trans]
      have hmid2 : ∀ {p₀ p₁ p₂ p₃ q₁ q₂ q₃ r₀ r₁ r₂ r₃ : A.Obj}
          (hp : p₁ = p₂) (hp2 : p₂ = p₃) (hq₁ : q₁ = q₃) (hq₂ : q₂ = q₃) (hr : r₁ = r₂) (hr2 : r₂ = r₃)
          (g : A.Hom q₁ r₁) (f : A.Hom p₁ q₂)
          (hp' : p₀ = p₁) (hq' : q₂ = q₁) (hr' : r₁ = r₀) (hp3 : p₀ = p₃) (hr3 : r₀ = r₃),
          reidxA A hp2 hr2 (A.comp₁ (reidxA A hq₁ hr g) (reidxA A hp hq₂ f)) =
          reidxA A hp3 hr3 (A.comp₁ (A.hom2Cat.eqToHom₁ hr')
            (A.comp₁ g (A.comp₁ (A.hom2Cat.eqToHom₁ hq') (A.comp₁ f (A.hom2Cat.eqToHom₁ hp'))))) := by
        intro _ _ _ _ _ _ _ _ _ _ _ hp hp2 hq₁ hq₂ hr hr2 g f hp' hq' hr' hp3 hr3
        cases hp; cases hp2; cases hq₁; cases hq₂; cases hr; cases hr2; cases hp'; cases hr'
        change (A.G.hom A.o A.o).comp₁ g f =
          (A.G.hom A.o A.o).comp₁ ((A.G.hom A.o A.o).id₁ _)
            ((A.G.hom A.o A.o).comp₁ g ((A.G.hom A.o A.o).comp₁ ((A.G.hom A.o A.o).id₁ _) ((A.G.hom A.o A.o).comp₁ f ((A.G.hom A.o A.o).id₁ _))))
        rw [(A.G.hom A.o A.o).id_comp₁, (A.G.hom A.o A.o).id_comp₁, (A.G.hom A.o A.o).comp₁_id]
      change reidxA A _ _ (A.comp₁ (reidxA A _ _ _) (reidxA A _ _ _)) =
        reidxA A _ _ (A.comp₁ (A.hom2Cat.eqToHom₁ _)
          (A.comp₁ _ (A.comp₁ (A.hom2Cat.eqToHom₁ _) (A.comp₁ _ (A.hom2Cat.eqToHom₁ _)))))
      exact hmid2 _ _ _ _ _ _ _ _ _ _ _ _ _
    have hhex_tgt : reidxA A ((congrArg (A.tensor (foldObj A [a])) (foldObj_append A [b] y')).symm.trans (foldObj_append A [a] (b :: y')).symm)
        ((congrArg (fun z => A.tensor z (foldObj A [a])) (foldObj_append A [b] y')).symm.trans (foldObj_append A (b :: y') [a]).symm)
        (A.R (foldObj A [a]) (A.tensor (foldObj A [b]) (foldObj A y'))) =
        reidxA A (foldObj_append A [a] (b :: y')).symm (foldObj_append A (b :: y') [a]).symm
          (A.R (foldObj A [a]) (foldObj A (b :: y'))) := by
      have hsub : ∀ {w₁ w₂ : A.Obj} (hw : w₁ = w₂),
          A.R (foldObj A [a]) w₂ =
          reidxA A (congrArg (A.tensor (foldObj A [a])) hw) (congrArg (fun z => A.tensor z (foldObj A [a])) hw)
            (A.R (foldObj A [a]) w₁) := by
        intro _ _ hw; cases hw; rfl
      erw [hsub (foldObj_append A [b] y').symm, reidxA_trans]
    have ehex : IsoA A (A.splitSecond A.R (foldObj A [a]) (foldObj A [b]) (foldObj A y'))
        (A.R (foldObj A [a]) (A.tensor (foldObj A [b]) (foldObj A y'))) :=
      { hom := (A.hex₂ (foldObj A [a]) (foldObj A [b]) (foldObj A y')).inv
        inv := (A.hex₂ (foldObj A [a]) (foldObj A [b]) (foldObj A y')).hom
        inv_hom := (A.hex₂ _ _ _).hom_inv
        hom_inv := (A.hex₂ _ _ _).inv_hom }
    exact isoA_trans A (isoA_eq A hstep1)
      (isoA_trans A ecomp
        (isoA_trans A (isoA_reidx A _ _ eLR)
          (isoA_trans A (isoA_eq A hhex_src)
            (isoA_trans A (isoA_reidx A _ _ ehex) (isoA_eq A hhex_tgt)))))

/-- **Choice-free 2-cell isomorphism `evalR_iso x y`:**
`evalB A (Braid.R x y) ≅ reidxA (A.R (foldObj A x) (foldObj A y))` for ALL `x y : List A.Obj`! -/
def evalR_iso : (x y : List A.Obj) →
    IsoA A (evalB A (Braid.R x y))
      (reidxA A (foldObj_append A x y).symm (foldObj_append A y x).symm
        (A.R (foldObj A x) (foldObj A y)))
  | [], y => by
    apply isoA_eq A
    have h1 : evalB A (Braid.R [] y) = reidxA A rfl (congrArg (foldObj A) (List.append_nil y).symm) (A.id₁ (foldObj A y)) :=
      evalB_eq_reidxA A (Braid.R [] y)
    rw [h1]
    have hlu : A.R A.unit (foldObj A y) =
        A.hom2Cat.eqToHom₁ ((A.G.id_comp₁ (foldObj A y)).trans (A.G.comp₁_id (foldObj A y)).symm) :=
      A.R_unitL (foldObj A y)
    change reidxA A rfl _ (A.id₁ (foldObj A y)) = reidxA A _ _ (A.R A.unit (foldObj A y))
    rw [hlu, eqToHom₁_eq_reidxA]
    have hsub : ∀ {p q r s : A.Obj} (hps : p = s) (hqr : q = r) (hpq' : q = p) (hrs : r = s),
        reidxA A rfl hps (A.id₁ p) = reidxA A hpq' hrs (reidxA A rfl hqr (A.id₁ q)) := by
      intro _ _ _ _ hps hqr hpq' hrs; cases hpq'; cases hps; cases hrs; rfl
    exact hsub _ _ _ _
  | a :: x', y => by
    have ih := evalR_iso x' y
    have e1 := evalR_left1 a y
    have h1st : Braid.R (a :: x') y =
        reidxB (List.append_assoc [a] x' y).symm (List.append_assoc y [a] x')
          ((Braid.whiskerR (Braid.R [a] y) x').comp
            (reidxB (List.append_assoc [a] x' y) (List.append_assoc [a] y x').symm
              (Braid.whiskerL [a] (Braid.R x' y)))) := by
      have h := Braid.first_strict [a] x' y
      have hsub : ∀ {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₂ = x₁) (hy : y₂ = y₁) (p : Braid x₁ y₁) (q : Braid x₂ y₂),
          p.word = q.word → p = reidxB hx hy q := by
        intro _ _ _ _ hx hy p q hw; cases hx; cases hy; exact Braid.ext hw
      apply hsub (List.append_assoc [a] x' y).symm (List.append_assoc y [a] x')
      have hw : ∀ {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (p : Braid x₁ y₁),
          (reidxB hx hy p).word = p.word := by intro _ _ _ _ hx hy p; cases hx; cases hy; rfl
      have hwr : ∀ {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (p : Braid x₁ y₁),
          (Braid.reidx hx hy p).word = p.word := by intro _ _ _ _ hx hy p; cases hx; cases hy; rfl
      change (Braid.R (a :: x') y).word = appNF (Braid.whiskerR (Braid.R [a] y) x').word (reidxB _ _ _).word
      rw [hw]
      have h' := congrArg Braid.word h
      change (Braid.R ([a] ++ x') y).word = (Braid.reidx _ _ ((Braid.whiskerR (Braid.R [a] y) x').comp (Braid.reidx _ _ (Braid.whiskerL [a] (Braid.R x' y))))).word at h'
      rw [hwr] at h'
      change _ = appNF (Braid.whiskerR (Braid.R [a] y) x').word (Braid.reidx _ _ (Braid.whiskerL [a] (Braid.R x' y))).word at h'
      rw [hwr] at h'
      exact h'
    have hstep1 : evalB A (Braid.R (a :: x') y) =
        reidxA A (congrArg (foldObj A) (List.append_assoc [a] x' y).symm)
                 (congrArg (foldObj A) (List.append_assoc y [a] x'))
          (evalB A ((Braid.whiskerR (Braid.R [a] y) x').comp
            (reidxB (List.append_assoc [a] x' y) (List.append_assoc [a] y x').symm
              (Braid.whiskerL [a] (Braid.R x' y))))) := by
      rw [h1st, evalB_reidxB]
    have ecomp := isoA_reidx A (congrArg (foldObj A) (List.append_assoc [a] x' y).symm)
      (congrArg (foldObj A) (List.append_assoc y [a] x'))
      (evalB_comp A (Braid.whiskerR (Braid.R [a] y) x')
        (reidxB (List.append_assoc [a] x' y) (List.append_assoc [a] y x').symm
          (Braid.whiskerL [a] (Braid.R x' y))))
    have eR := isoA_reidx A (foldObj_append A ([a] ++ y) x').symm (foldObj_append A (y ++ [a]) x').symm
      (isoA_whiskerR e1 (foldObj A x'))
    have eL := isoA_reidx A ((foldObj_append A [a] (x' ++ y)).symm.trans (congrArg (foldObj A) (List.append_assoc [a] x' y)))
      ((foldObj_append A [a] (y ++ x')).symm.trans (congrArg (foldObj A) (List.append_assoc [a] y x').symm))
      (isoA_whiskerL (foldObj A [a]) ih)
    have hR_eq : evalB A (Braid.whiskerR (Braid.R [a] y) x') =
        reidxA A (foldObj_append A ([a] ++ y) x').symm (foldObj_append A (y ++ [a]) x').symm
          (A.whiskerR (evalB A (Braid.R [a] y)) (foldObj A x')) :=
      evalB_whiskerR A (Braid.R [a] y) x'
    have hL_eq : evalB A (reidxB (List.append_assoc [a] x' y) (List.append_assoc [a] y x').symm
          (Braid.whiskerL [a] (Braid.R x' y))) =
        reidxA A ((foldObj_append A [a] (x' ++ y)).symm.trans (congrArg (foldObj A) (List.append_assoc [a] x' y)))
                 ((foldObj_append A [a] (y ++ x')).symm.trans (congrArg (foldObj A) (List.append_assoc [a] y x').symm))
          (A.whiskerL (foldObj A [a]) (evalB A (Braid.R x' y))) := by
      rw [evalB_reidxB, evalB_whiskerL, reidxA_trans]
    have eRL : IsoA A
        (A.comp₁ (evalB A (Braid.whiskerR (Braid.R [a] y) x'))
          (evalB A (reidxB (List.append_assoc [a] x' y) (List.append_assoc [a] y x').symm
            (Braid.whiskerL [a] (Braid.R x' y)))))
        (A.comp₁
          (reidxA A (foldObj_append A ([a] ++ y) x').symm (foldObj_append A (y ++ [a]) x').symm
            (A.whiskerR (reidxA A (foldObj_append A [a] y).symm (foldObj_append A y [a]).symm
              (A.R (foldObj A [a]) (foldObj A y))) (foldObj A x')))
          (reidxA A ((foldObj_append A [a] (x' ++ y)).symm.trans (congrArg (foldObj A) (List.append_assoc [a] x' y)))
                    ((foldObj_append A [a] (y ++ x')).symm.trans (congrArg (foldObj A) (List.append_assoc [a] y x').symm))
            (A.whiskerL (foldObj A [a]) (reidxA A (foldObj_append A x' y).symm (foldObj_append A y x').symm
              (A.R (foldObj A x') (foldObj A y)))))) := by
      refine isoA_trans A (isoA_eq A (by rw [hR_eq, hL_eq])) ?_
      exact {
        hom := A.hcomp eR.hom eL.hom
        inv := A.hcomp eR.inv eL.inv
        inv_hom := by
          change A.hom2Cat.vcomp (A.hom2Cat.hcomp eR.inv eL.inv) (A.hom2Cat.hcomp eR.hom eL.hom) = _
          rw [A.hom2Cat.interchange, eR.inv_hom, eL.inv_hom, A.hom2Cat.hcomp_id]
        hom_inv := by
          change A.hom2Cat.vcomp (A.hom2Cat.hcomp eR.hom eL.hom) (A.hom2Cat.hcomp eR.inv eL.inv) = _
          rw [A.hom2Cat.interchange, eR.hom_inv, eL.hom_inv, A.hom2Cat.hcomp_id]
      }
    have hhex_src : reidxA A (congrArg (foldObj A) (List.append_assoc [a] x' y).symm)
        (congrArg (foldObj A) (List.append_assoc y [a] x'))
        (A.comp₁
          (reidxA A (foldObj_append A ([a] ++ y) x').symm (foldObj_append A (y ++ [a]) x').symm
            (A.whiskerR (reidxA A (foldObj_append A [a] y).symm (foldObj_append A y [a]).symm
              (A.R (foldObj A [a]) (foldObj A y))) (foldObj A x')))
          (reidxA A ((foldObj_append A [a] (x' ++ y)).symm.trans (congrArg (foldObj A) (List.append_assoc [a] x' y)))
                    ((foldObj_append A [a] (y ++ x')).symm.trans (congrArg (foldObj A) (List.append_assoc [a] y x').symm))
            (A.whiskerL (foldObj A [a]) (reidxA A (foldObj_append A x' y).symm (foldObj_append A y x').symm
              (A.R (foldObj A x') (foldObj A y)))))) =
        reidxA A ((congrArg (fun z => A.tensor z (foldObj A y)) (foldObj_append A [a] x')).symm.trans (foldObj_append A (a :: x') y).symm)
                 ((congrArg (A.tensor (foldObj A y)) (foldObj_append A [a] x')).symm.trans (foldObj_append A y (a :: x')).symm)
          (A.splitFirst A.R (foldObj A [a]) (foldObj A x') (foldObj A y)) := by
      unfold GrayMonoid.splitFirst GrayMonoid.eqToHom₁
      rw [reidxA_whiskerR, reidxA_whiskerL, reidxA_trans, reidxA_trans]
      have hmid2 : ∀ {p₀ p₁ p₂ p₃ q₁ q₂ q₃ r₀ r₁ r₂ r₃ : A.Obj}
          (hp : p₁ = p₂) (hp2 : p₂ = p₃) (hq₁ : q₁ = q₃) (hq₂ : q₂ = q₃) (hr : r₁ = r₂) (hr2 : r₂ = r₃)
          (g : A.Hom q₁ r₁) (f : A.Hom p₁ q₂)
          (hp' : p₀ = p₁) (hq' : q₂ = q₁) (hr' : r₁ = r₀) (hp3 : p₀ = p₃) (hr3 : r₀ = r₃),
          reidxA A hp2 hr2 (A.comp₁ (reidxA A hq₁ hr g) (reidxA A hp hq₂ f)) =
          reidxA A hp3 hr3 (A.comp₁ (A.hom2Cat.eqToHom₁ hr')
            (A.comp₁ g (A.comp₁ (A.hom2Cat.eqToHom₁ hq') (A.comp₁ f (A.hom2Cat.eqToHom₁ hp'))))) := by
        intro _ _ _ _ _ _ _ _ _ _ _ hp hp2 hq₁ hq₂ hr hr2 g f hp' hq' hr' hp3 hr3
        cases hp; cases hp2; cases hq₁; cases hq₂; cases hr; cases hr2; cases hp'; cases hr'
        change (A.G.hom A.o A.o).comp₁ g f =
          (A.G.hom A.o A.o).comp₁ ((A.G.hom A.o A.o).id₁ _)
            ((A.G.hom A.o A.o).comp₁ g ((A.G.hom A.o A.o).comp₁ ((A.G.hom A.o A.o).id₁ _) ((A.G.hom A.o A.o).comp₁ f ((A.G.hom A.o A.o).id₁ _))))
        rw [(A.G.hom A.o A.o).id_comp₁, (A.G.hom A.o A.o).id_comp₁, (A.G.hom A.o A.o).comp₁_id]
      change reidxA A _ _ (A.comp₁ (reidxA A _ _ _) (reidxA A _ _ _)) =
        reidxA A _ _ (A.comp₁ (A.hom2Cat.eqToHom₁ _)
          (A.comp₁ _ (A.comp₁ (A.hom2Cat.eqToHom₁ _) (A.comp₁ _ (A.hom2Cat.eqToHom₁ _)))))
      exact hmid2 _ _ _ _ _ _ _ _ _ _ _ _ _
    have hhex_tgt : reidxA A ((congrArg (fun z => A.tensor z (foldObj A y)) (foldObj_append A [a] x')).symm.trans (foldObj_append A (a :: x') y).symm)
        ((congrArg (A.tensor (foldObj A y)) (foldObj_append A [a] x')).symm.trans (foldObj_append A y (a :: x')).symm)
        (A.R (A.tensor (foldObj A [a]) (foldObj A x')) (foldObj A y)) =
        reidxA A (foldObj_append A (a :: x') y).symm (foldObj_append A y (a :: x')).symm
          (A.R (foldObj A (a :: x')) (foldObj A y)) := by
      have hsub : ∀ {w₁ w₂ : A.Obj} (hw : w₁ = w₂),
          A.R w₂ (foldObj A y) =
          reidxA A (congrArg (fun z => A.tensor z (foldObj A y)) hw) (congrArg (A.tensor (foldObj A y)) hw)
            (A.R w₁ (foldObj A y)) := by
        intro _ _ hw; cases hw; rfl
      erw [hsub (foldObj_append A [a] x').symm, reidxA_trans]
    have ehex : IsoA A (A.splitFirst A.R (foldObj A [a]) (foldObj A x') (foldObj A y))
        (A.R (A.tensor (foldObj A [a]) (foldObj A x')) (foldObj A y)) :=
      { hom := (A.hex₁ (foldObj A [a]) (foldObj A x') (foldObj A y)).inv
        inv := (A.hex₁ (foldObj A [a]) (foldObj A x') (foldObj A y)).hom
        inv_hom := (A.hex₁ _ _ _).hom_inv
        hom_inv := (A.hex₁ _ _ _).inv_hom }
    exact isoA_trans A (isoA_eq A hstep1)
      (isoA_trans A ecomp
        (isoA_trans A (isoA_reidx A _ _ eRL)
          (isoA_trans A (isoA_eq A hhex_src)
            (isoA_trans A (isoA_reidx A _ _ ehex) (isoA_eq A hhex_tgt)))))

end BraidedConstruction
end OneCell

end TriDHTT.CransPowers.Adjoint.FreeAlt
