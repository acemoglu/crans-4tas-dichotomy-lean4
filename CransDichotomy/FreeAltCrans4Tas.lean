import CransDichotomy.FreeBraidEval

/-!
# Representative-Preserving, Quotient-Free Sharp Crans 4-tas: `FreeAlt(A)`

This module constructs a **quotient-free** sharp `StandardCrans4Tas` `freeAltCrans4Tas w`
for every coherent `BraidedGrayMonoid A` with faithful Koszul readout `w : Laws A F` —
**without `Split`, without `Decidable`, and without `Classical.choice`**.

Unlike the rigid-quotient model `W(A)` (which collapses `A.Hom` modulo norm-0 2-cells
and therefore hits the `LEM` / `LPO` obstruction in `WordChoice` / `WordOddChoice`),
1-cells of `FreeAlt A` are alternating sequences of:
- pure path-graph RAAG braids `b : Braid x y` (with computable zero-axiom `evalB`), and
- unquotiented arrows `u : A.Hom (foldObj A y) (foldObj A z)`.

Every 1-cell `p : FreeAlt A x y` has a zero-axiom evaluation `eval A p : A.Hom (foldObj A x) (foldObj A y)`,
and 2-cells are **literally** `A.Hom2 (eval A p) (eval A q)`.
-/

namespace TriDHTT.CransPowers.Coherent.FreeAlt

open Bridge Check FreeBraid Mark Reduction.Resolution Label

set_option autoImplicit false

local infixr:60 " ⊕ₛ " => Bool.xor

/-! ## 1. Alternating 1-Cells `FreeAlt A x y` & Strict Monoidal / Sharp 1-Cell Laws -/

/-- Representative-preserving 1-cells on `List A.Obj`:
alternating RAAG braids and unquotiented arrows of `A`. -/
inductive Hom1 (A : BraidedGrayMonoid) : List A.Obj → List A.Obj → Type
  | pure {x y : List A.Obj} (b : Braid x y) : Hom1 A x y
  | step {x y z w : List A.Obj} (b : Braid z w) (u : A.Hom (foldObj A y) (foldObj A z))
      (rest : Hom1 A x y) : Hom1 A x w

section OneCell
variable (A : BraidedGrayMonoid)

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

/-! ## 3. Normalized `Path` Tracking & `norm F = false` for `eval_comp` -/

section PathTracking
variable {A} (F : Read A)

private theorem twice (x y : Bool) : (x ⊕ₛ x ⊕ₛ y) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

local macro "bits" : tactic => `(tactic|
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, twice, Bool.xor_self,
    Bool.xor_false, Bool.false_xor, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true])

theorem mapHom_reidxA {x x' y y' : A.Obj} (hx : x = x') (hy : y = y') (f : A.Hom x y) :
    F.mapHom (reidxA A hx hy f) = F.mapHom f := by
  cases hx; cases hy; rfl

theorem mapHom2_isoA_reidx {x x' y y' : A.Obj} (hx : x = x') (hy : y = y')
    {f g : A.Hom x y} (e : IsoA A f g) :
    (F.mapHom2 (isoA_reidx A hx hy e).hom).1 = (F.mapHom2 e.hom).1 := by
  cases hx; cases hy; rfl

theorem mapCompHom_reidxA {x x' y y' z z' : A.Obj}
    (hx : x = x') (hy : y = y') (hz : z = z') (g : A.Hom y z) (f : A.Hom x y) :
    (F.mapCompHom (reidxA A hy hz g) (reidxA A hx hy f)).1 = (F.mapCompHom g f).1 := by
  cases hx; cases hy; cases hz; rfl

theorem mapHom_comp {x y z : A.Obj} (g : A.Hom y z) (f : A.Hom x y) :
    F.mapHom (A.comp₁ g f) = (F.mapHom g ⊕ₛ F.mapHom f) :=
  (F.mapCompHom g f).2.symm

theorem mapHom_id (x : A.Obj) : F.mapHom (A.id₁ x) = false :=
  (F.mapIdHom x).2.symm

/-- `F.mapCompHom` is symmetric on strict inverses `g ∘ f = id`, `f ∘ g = id`. -/
theorem mapCompHom_inv_symm (w : Laws A F) {x y : A.Obj} (g : A.Hom y x) (f : A.Hom x y)
    (hgf : A.comp₁ g f = A.id₁ x) (hfg : A.comp₁ f g = A.id₁ y) :
    (F.mapCompHom g f).1 = (F.mapCompHom f g).1 := by
  have ha := assocSign F f g f
  rw [hfg, hgf, leftUnit w f, rightUnit w f] at ha
  simpa only [Bool.false_xor] using ha.symm

/-- Position label of a single step `(i, s)` on word `x`: `dot i` if odd, `nil` if even. -/
def stepPos (i : Nat) (s : Bool) (x : List A.Obj) : Label :=
  if F.mapHom (evalStep A i s x) then Label.dot i else Label.nil

/-- Phase of a single step `(i, s)` on word `x`. -/
def stepPhase (i : Nat) (s : Bool) (x : List A.Obj) : Bool :=
  match s with
  | false => false
  | true => (F.mapCompHom (evalStep A i false (swapAt i x)) (evalStep A i true x)).1

theorem stepDeg_inv (i : Nat) (s : Bool) (x : List A.Obj) :
    F.mapHom (evalStep A i (!s) (swapAt i x)) = F.mapHom (evalStep A i s x) := by
  have h := congrArg F.mapHom (evalStep_inv_eq A i s x)
  rw [mapHom_reidxA F, mapHom_comp F, mapHom_id F] at h
  cases h1 : F.mapHom (evalStep A i (!s) (swapAt i x)) <;>
    cases h2 : F.mapHom (evalStep A i s x) <;> simp_all

theorem stepPos_inv (i : Nat) (s : Bool) (x : List A.Obj) :
    stepPos F i (!s) (swapAt i x) = stepPos F i s x := by
  unfold stepPos; rw [stepDeg_inv F i s x]

theorem stepPos_comm_other (w : Laws A F) {i j : Nat} (hij : comm i j = true) (si : Bool) (x : List A.Obj) :
    F.mapHom (evalStep A i si (swapAt j x)) = F.mapHom (evalStep A i si x) := by
  suffices hlt : ∀ {a b : Nat}, a + 2 ≤ b → ∀ (sa : Bool) (y : List A.Obj),
      F.mapHom (evalStep A a sa (swapAt b y)) = F.mapHom (evalStep A a sa y) ∧
      F.mapHom (evalStep A b sa (swapAt a y)) = F.mapHom (evalStep A b sa y) by
    rcases (comm_iff i j).mp hij with h1 | h2
    · exact (hlt h1 si x).1
    · exact (hlt h2 si x).2
  intro a
  induction a with
  | zero =>
    intro b hab sa y
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hab)
    | succ b' =>
      cases b' with
      | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hab))
      | succ b'' =>
        cases y with
        | nil => exact ⟨rfl, rfl⟩
        | cons u t =>
          cases t with
          | nil => exact ⟨rfl, rfl⟩
          | cons v t' =>
            cases t' with
            | nil =>
              constructor
              · rfl
              · change F.mapHom (A.whiskerL v (A.id₁ _)) = F.mapHom (A.whiskerL u (A.id₁ _))
                rw [w.left, w.left, mapHom_id, mapHom_id]
            | cons z t'' =>
              constructor
              · cases sa with
                | false =>
                  change F.mapHom (reidxA A (A.G.assoc₁ u v (foldObj A (swapAt b'' (z :: t''))))
                                            (A.G.assoc₁ v u (foldObj A (swapAt b'' (z :: t''))))
                                            (A.whiskerR (A.R u v) (foldObj A (swapAt b'' (z :: t''))))) =
                         F.mapHom (reidxA A (A.G.assoc₁ u v (foldObj A (z :: t'')))
                                            (A.G.assoc₁ v u (foldObj A (z :: t'')))
                                            (A.whiskerR (A.R u v) (foldObj A (z :: t''))))
                  rw [mapHom_reidxA, mapHom_reidxA, w.right, w.right]
                | true =>
                  change F.mapHom (reidxA A (A.G.assoc₁ u v (foldObj A (swapAt b'' (z :: t''))))
                                            (A.G.assoc₁ v u (foldObj A (swapAt b'' (z :: t''))))
                                            (A.whiskerR (A.S v u) (foldObj A (swapAt b'' (z :: t''))))) =
                         F.mapHom (reidxA A (A.G.assoc₁ u v (foldObj A (z :: t'')))
                                            (A.G.assoc₁ v u (foldObj A (z :: t'')))
                                            (A.whiskerR (A.S v u) (foldObj A (z :: t''))))
                  rw [mapHom_reidxA, mapHom_reidxA, w.right, w.right]
              · change F.mapHom (A.whiskerL v (A.whiskerL u (evalStep A b'' sa (z :: t'')))) =
                       F.mapHom (A.whiskerL u (A.whiskerL v (evalStep A b'' sa (z :: t''))))
                rw [w.left, w.left, w.left, w.left]
  | succ a ih =>
    intro b hab sa y
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hab)
    | succ b' =>
      cases y with
      | nil => exact ⟨rfl, rfl⟩
      | cons u t =>
        cases t with
        | nil => exact ⟨rfl, rfl⟩
        | cons v t' =>
          have hab' := Nat.le_of_succ_le_succ hab
          have hne_b : swapAt b' (v :: t') ≠ [] := by
            intro h; have hlen := swapAt_length b' (v :: t'); rw [h] at hlen; exact Nat.noConfusion hlen
          have hne_a : swapAt a (v :: t') ≠ [] := by
            intro h; have hlen := swapAt_length a (v :: t'); rw [h] at hlen; exact Nat.noConfusion hlen
          constructor
          · change F.mapHom (evalStep A (a + 1) sa (u :: swapAt b' (v :: t'))) =
                   F.mapHom (A.whiskerL u (evalStep A a sa (v :: t')))
            rw [evalStep_cons A a sa u _ hne_b]
            erw [mapHom_reidxA, w.left, w.left]
            exact (ih hab' sa (v :: t')).1
          · change F.mapHom (evalStep A (b' + 1) sa (u :: swapAt a (v :: t'))) =
                   F.mapHom (A.whiskerL u (evalStep A b' sa (v :: t')))
            rw [evalStep_cons A b' sa u _ hne_a]
            erw [mapHom_reidxA, w.left, w.left]
            exact (ih hab' sa (v :: t')).2

theorem stepPos_comm_eq (w : Laws A F) {i j : Nat} (hij : comm i j = true) (si : Bool) (x : List A.Obj) :
    stepPos F i si (swapAt j x) = stepPos F i si x := by
  unfold stepPos; rw [stepPos_comm_other F w hij si x]

theorem stepPhase_cons (w : Laws A F) (i : Nat) (s : Bool) (u : A.Obj) (y : List A.Obj) (hy : y ≠ []) :
    stepPhase F (i + 1) s (u :: y) = stepPhase F i s y := by
  cases s with
  | false => rfl
  | true =>
    cases y with
    | nil => exact False.elim (hy rfl)
    | cons v t =>
      have hne : swapAt i (v :: t) ≠ [] := by
        intro h; have hlen := swapAt_length i (v :: t); rw [h] at hlen; exact Nat.noConfusion hlen
      unfold stepPhase
      change (F.mapCompHom (evalStep A (i + 1) false (u :: swapAt i (v :: t)))
                           (A.whiskerL u (evalStep A i true (v :: t)))).1 = _
      rw [evalStep_cons A i false u (swapAt i (v :: t)) hne]
      have hmid : ∀ {a b c c' : A.Obj} (hc : c = c') (g : A.Hom b c) (f : A.Hom a b),
          (F.mapCompHom (reidxA A rfl hc g) f).1 = (F.mapCompHom g f).1 := by
        intro _ _ _ _ hc _ _; cases hc; rfl
      erw [hmid, w.cl]

theorem stepPhase_comm_other (w : Laws A F) {i j : Nat} (hij : comm i j = true) (si : Bool) (x : List A.Obj) :
    stepPhase F i si (swapAt j x) = stepPhase F i si x := by
  cases si with
  | false => rfl
  | true =>
    suffices hlt : ∀ {a b : Nat}, a + 2 ≤ b → ∀ (y : List A.Obj),
        stepPhase F a true (swapAt b y) = stepPhase F a true y ∧
        stepPhase F b true (swapAt a y) = stepPhase F b true y by
      rcases (comm_iff i j).mp hij with h1 | h2
      · exact (hlt h1 x).1
      · exact (hlt h2 x).2
    intro a
    induction a with
    | zero =>
      intro b hab y
      cases b with
      | zero => exact False.elim (Nat.not_succ_le_zero _ hab)
      | succ b' =>
        cases b' with
        | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hab))
        | succ b'' =>
          cases y with
          | nil => exact ⟨rfl, rfl⟩
          | cons u t =>
            cases t with
            | nil => exact ⟨rfl, rfl⟩
            | cons v t' =>
              cases t' with
              | nil =>
                constructor
                · rfl
                · unfold stepPhase
                  change (F.mapCompHom (A.whiskerL v (A.id₁ _)) (A.whiskerL v (A.id₁ _))).1 =
                         (F.mapCompHom (A.whiskerL u (A.id₁ _)) (A.whiskerL u (A.id₁ _))).1
                  rw [w.cl, w.cl, leftUnit w, leftUnit w]
              | cons z t'' =>
                constructor
                · unfold stepPhase
                  change (F.mapCompHom (reidxA A _ _ (A.whiskerR (A.R v u) _))
                                       (reidxA A _ _ (A.whiskerR (A.S v u) _))).1 =
                         (F.mapCompHom (reidxA A _ _ (A.whiskerR (A.R v u) _))
                                       (reidxA A _ _ (A.whiskerR (A.S v u) _))).1
                  erw [mapCompHom_reidxA, mapCompHom_reidxA, w.cr, w.cr]
                · have hne : z :: t'' ≠ [] := List.cons_ne_nil _ _
                  change stepPhase F (b'' + 2) true (v :: u :: z :: t'') =
                         stepPhase F (b'' + 2) true (u :: v :: z :: t'')
                  rw [stepPhase_cons F w (b'' + 1) true v (u :: z :: t'') (List.cons_ne_nil _ _),
                      stepPhase_cons F w b'' true u (z :: t'') hne,
                      stepPhase_cons F w (b'' + 1) true u (v :: z :: t'') (List.cons_ne_nil _ _),
                      stepPhase_cons F w b'' true v (z :: t'') hne]
    | succ a ih =>
      intro b hab y
      cases b with
      | zero => exact False.elim (Nat.not_succ_le_zero _ hab)
      | succ b' =>
        cases y with
        | nil => exact ⟨rfl, rfl⟩
        | cons u t =>
          cases t with
          | nil => exact ⟨rfl, rfl⟩
          | cons v t' =>
            have hab' := Nat.le_of_succ_le_succ hab
            have hne_b : swapAt b' (v :: t') ≠ [] := by
              intro h; have hlen := swapAt_length b' (v :: t'); rw [h] at hlen; exact Nat.noConfusion hlen
            have hne_a : swapAt a (v :: t') ≠ [] := by
              intro h; have hlen := swapAt_length a (v :: t'); rw [h] at hlen; exact Nat.noConfusion hlen
            constructor
            · change stepPhase F (a + 1) true (u :: swapAt b' (v :: t')) = stepPhase F (a + 1) true (u :: v :: t')
              rw [stepPhase_cons F w a true u _ hne_b, stepPhase_cons F w a true u _ (List.cons_ne_nil _ _)]
              exact (ih hab' (v :: t')).1
            · change stepPhase F (b' + 1) true (u :: swapAt a (v :: t')) = stepPhase F (b' + 1) true (u :: v :: t')
              rw [stepPhase_cons F w b' true u _ hne_a, stepPhase_cons F w b' true u _ (List.cons_ne_nil _ _)]
              exact (ih hab' (v :: t')).2

/-- Position label of a raw step word `u` on `x`. -/
def wordPos : (u : List Step) → (x : List A.Obj) → Label
  | [], _ => Label.nil
  | g :: u, x => Label.plus (stepPos F g.1 g.2 (applyWord u x)) (wordPos u x)

/-- Phase of a raw step word `u` on `x`. -/
def wordPhase : (u : List Step) → (x : List A.Obj) → Bool
  | [], _ => false
  | g :: u, x =>
    stepPhase F g.1 g.2 (applyWord u x) ⊕ₛ wordPhase u x ⊕ₛ
      Label.c (stepPos F g.1 g.2 (applyWord u x)) (wordPos F u x) ⊕ₛ
      (F.mapCompHom (evalStep A g.1 g.2 (applyWord u x)) (evalWord A u x)).1

/-- Position label of a typed RAAG braid `b : Braid x y`. -/
def braidPos {x y : List A.Obj} (b : Braid x y) : Label :=
  wordPos F b.word x

/-- Phase of a typed RAAG braid `b : Braid x y`. -/
def braidPhase {x y : List A.Obj} (b : Braid x y) : Bool :=
  wordPhase F b.word x

/-- Position label of any alternating 1-cell `p : Hom1 A x y`. -/
def pos {x y : List A.Obj} : Hom1 A x y → Label
  | .pure b => braidPos F b
  | .step b _ rest => Label.plus (braidPos F b) (pos rest)

/-- Phase of any alternating 1-cell `p : Hom1 A x y`. -/
def phase {x y : List A.Obj} : Hom1 A x y → Bool
  | .pure b => braidPhase F b
  | .step b u rest =>
    braidPhase F b ⊕ₛ phase rest ⊕ₛ
      Label.c (braidPos F b) (pos F rest) ⊕ₛ
      (F.mapCompHom (evalB A b) (A.comp₁ u (eval A rest))).1 ⊕ₛ
      (F.mapCompHom u (eval A rest)).1

/-- Marked `Path` of `p : Hom1 A x y`, with `.run = eval A p` **definitionally**! -/
def toPath {x y : List A.Obj} (p : Hom1 A x y) : Path A (foldObj A x) (foldObj A y) :=
  ⟨eval A p, pos F p, phase F p⟩

/-! ### Norm-Zero Theorems for `evalStep_comm`, `evalWord_ins`, `evalB_comp`, `eval_comp` -/

theorem mapHom2_isoA_trans {x y : A.Obj} {f g h : A.Hom x y}
    (e₁ : IsoA A f g) (e₂ : IsoA A g h) :
    (F.mapHom2 (isoA_trans A e₁ e₂).hom).1 = ((F.mapHom2 e₂.hom).1 ⊕ₛ (F.mapHom2 e₁.hom).1) :=
  congrArg Subtype.val (F.map_vcomp e₂.hom e₁.hom)

theorem mapHom2_isoA_symm {x y : A.Obj} {f g : A.Hom x y} (e : IsoA A f g) :
    (F.mapHom2 (isoA_symm A e).hom).1 = (F.mapHom2 e.hom).1 := by
  have h : (F.mapHom2 (A.hom2Cat.vcomp e.inv e.hom)).1 =
      ((F.mapHom2 e.inv).1 ⊕ₛ (F.mapHom2 e.hom).1) :=
    congrArg Subtype.val (F.map_vcomp e.inv e.hom)
  rw [e.inv_hom] at h
  have hid : (F.mapHom2 (A.hom2Cat.id₂ f)).1 = false := congrArg Subtype.val (F.map_id₂ f)
  rw [hid] at h
  change (F.mapHom2 e.inv).1 = (F.mapHom2 e.hom).1
  cases h1 : (F.mapHom2 e.inv).1 <;> cases h2 : (F.mapHom2 e.hom).1 <;> simp_all

theorem mapHom2_isoA_eq {x y : A.Obj} {f g : A.Hom x y} (h : f = g) :
    (F.mapHom2 (isoA_eq A h).hom).1 = false :=
  eqSign F h

theorem mapHom2_isoA_whiskerL₁ {x y z : A.Obj} (g : A.Hom y z) {f₁ f₂ : A.Hom x y}
    (e : IsoA A f₁ f₂) :
    (F.mapHom2 (isoA_whiskerL₁ A g e).hom).1 =
      ((F.mapHom2 e.hom).1 ⊕ₛ (F.mapCompHom g f₁).1 ⊕ₛ (F.mapCompHom g f₂).1) := by
  have h := congrArg Subtype.val (F.mapComp_natural (A.id₂ g) e.hom)
  have hid : (F.mapHom2 (A.id₂ g)).1 = false := congrArg Subtype.val (F.map_id₂ g)
  change ((F.mapHom2 (isoA_whiskerL₁ A g e).hom).1 ⊕ₛ (F.mapCompHom g f₁).1) =
         ((F.mapCompHom g f₂).1 ⊕ₛ ((F.mapHom2 (A.id₂ g)).1 ⊕ₛ (F.mapHom2 e.hom).1)) at h
  rw [hid] at h
  have h2 := congrArg (fun b => b ⊕ₛ (F.mapCompHom g f₁).1) h
  have h3 : (F.mapHom2 (isoA_whiskerL₁ A g e).hom).1 =
      (((F.mapCompHom g f₂).1 ⊕ₛ (false ⊕ₛ (F.mapHom2 e.hom).1)) ⊕ₛ (F.mapCompHom g f₁).1) := by
    simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h2
  rw [h3]; bits

theorem mapHom2_isoA_whiskerR₁ {x y z : A.Obj} {g₁ g₂ : A.Hom y z} (e : IsoA A g₁ g₂)
    (f : A.Hom x y) :
    (F.mapHom2 (isoA_whiskerR₁ A e f).hom).1 =
      ((F.mapHom2 e.hom).1 ⊕ₛ (F.mapCompHom g₁ f).1 ⊕ₛ (F.mapCompHom g₂ f).1) := by
  have h := congrArg Subtype.val (F.mapComp_natural e.hom (A.id₂ f))
  have hid : (F.mapHom2 (A.id₂ f)).1 = false := congrArg Subtype.val (F.map_id₂ f)
  change ((F.mapHom2 (isoA_whiskerR₁ A e f).hom).1 ⊕ₛ (F.mapCompHom g₁ f).1) =
         ((F.mapCompHom g₂ f).1 ⊕ₛ ((F.mapHom2 e.hom).1 ⊕ₛ (F.mapHom2 (A.id₂ f)).1)) at h
  rw [hid] at h
  have h2 := congrArg (fun b => b ⊕ₛ (F.mapCompHom g₁ f).1) h
  have h3 : (F.mapHom2 (isoA_whiskerR₁ A e f).hom).1 =
      (((F.mapCompHom g₂ f).1 ⊕ₛ ((F.mapHom2 e.hom).1 ⊕ₛ false)) ⊕ₛ (F.mapCompHom g₁ f).1) := by
    simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h2
  rw [h3]; bits

theorem c_stepPos (i j : Nat) (si sj : Bool) (x y : List A.Obj) :
    Label.c (stepPos F i si x) (stepPos F j sj y) =
      ((F.mapHom (evalStep A i si x) && F.mapHom (evalStep A j sj y)) && decide (j < i)) := by
  unfold stepPos
  cases h1 : F.mapHom (evalStep A i si x) <;> cases h2 : F.mapHom (evalStep A j sj y) <;>
    simp [Label.c, Label.dot, Label.nil]

/-- Sign formula for `evalStep_comm_lt`: matches `F.mapHom a && F.mapHom b` + compositors! -/
theorem evalStep_comm_lt_sign (w : Laws A F) {a b : Nat} (hab : a + 2 ≤ b)
    (sa sb : Bool) (x : List A.Obj) :
    (F.mapHom2 (evalStep_comm_lt A hab sa sb x).hom).1 =
      ((F.mapHom (evalStep A a sa x) && F.mapHom (evalStep A b sb x)) ⊕ₛ
       (F.mapCompHom (evalStep A a sa (swapAt b x)) (evalStep A b sb x)).1 ⊕ₛ
       (F.mapCompHom (evalStep A b sb (swapAt a x)) (evalStep A a sa x)).1) := by
  induction a generalizing b x with
  | zero =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hab)
    | succ b' =>
      cases b' with
      | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hab))
      | succ b'' =>
        cases x with
        | nil =>
          have h1 : (F.mapHom2 (evalStep_comm_lt A hab sa sb []).hom).1 = false :=
            congrArg Subtype.val (F.map_id₂ _)
          have hd : (F.mapHom (evalStep A 0 sa []) && F.mapHom (evalStep A (b'' + 2) sb [])) = false := by
            rw [show F.mapHom (evalStep A 0 sa []) = false from mapHom_id F A.unit]; rfl
          have hc1 : (F.mapCompHom (evalStep A 0 sa (swapAt (b'' + 2) [])) (evalStep A (b'' + 2) sb [])).1 = false :=
            leftUnit w _
          have hc2 : (F.mapCompHom (evalStep A (b'' + 2) sb (swapAt 0 [])) (evalStep A 0 sa [])).1 = false :=
            leftUnit w _
          rw [h1, hd, hc1, hc2]; rfl
        | cons u t =>
          cases t with
          | nil =>
            have h1 : (F.mapHom2 (evalStep_comm_lt A hab sa sb [u]).hom).1 = false :=
              congrArg Subtype.val (F.map_id₂ _)
            have hd : (F.mapHom (evalStep A 0 sa [u]) && F.mapHom (evalStep A (b'' + 2) sb [u])) = false := by
              rw [show F.mapHom (evalStep A 0 sa [u]) = false from mapHom_id F (A.tensor u A.unit)]; rfl
            have hc1 : (F.mapCompHom (evalStep A 0 sa (swapAt (b'' + 2) [u])) (evalStep A (b'' + 2) sb [u])).1 = false :=
              leftUnit w _
            have hc2 : (F.mapCompHom (evalStep A (b'' + 2) sb (swapAt 0 [u])) (evalStep A 0 sa [u])).1 = false :=
              leftUnit w _
            rw [h1, hd, hc1, hc2]; rfl
          | cons v t' =>
            cases t' with
            | nil =>
              -- `[u, v]`: `evalStep (b'' + 2) sb [u, v] = A.whiskerL u (A.id₁ _)` has degree `false`
              have hdeg : (F.mapHom (evalStep A 0 sa [u, v]) && F.mapHom (evalStep A (b'' + 2) sb [u, v])) = false := by
                have h : F.mapHom (evalStep A (b'' + 2) sb [u, v]) = false := by
                  change F.mapHom (A.whiskerL u (A.id₁ _)) = false
                  rw [w.left, mapHom_id]
                rw [h, Bool.and_false]
              have hcomp1 : (F.mapCompHom (evalStep A 0 sa [u, v]) (evalStep A (b'' + 2) sb [u, v])).1 = false := by
                have h : evalStep A (b'' + 2) sb [u, v] = A.id₁ (foldObj A [u, v]) :=
                  A.G.whiskerL₂_id u (foldObj A [v])
                rw [h]; exact rightUnit w _
              have hcomp2 : (F.mapCompHom (evalStep A (b'' + 2) sb [v, u]) (evalStep A 0 sa [u, v])).1 = false := by
                have h : evalStep A (b'' + 2) sb [v, u] = A.id₁ (foldObj A [v, u]) :=
                  A.G.whiskerL₂_id v (foldObj A [u])
                rw [h]; exact leftUnit w _
              have h1 : (F.mapHom2 (evalStep_comm_lt A hab sa sb [u, v]).hom).1 = false :=
                eqSign F _
              erw [h1, hdeg, hcomp1, hcomp2]; rfl
            | cons z t'' =>
              have hstep_val : (F.mapHom2 (evalStep_comm_lt A hab sa sb (u :: v :: z :: t'')).hom).1 =
                  (F.mapHom2 (A.inter (match sa with | false => A.R u v | true => A.S v u)
                    (evalStep A b'' sb (z :: t'')))).1 := by
                erw [mapHom2_isoA_trans, mapHom2_isoA_eq, mapHom2_isoA_trans, mapHom2_isoA_reidx,
                     mapHom2_isoA_eq]
                change (false ⊕ₛ (F.mapHom2 (A.inter _ _)).1) ⊕ₛ false = _
                simp only [Bool.false_xor, Bool.xor_false]; rfl
              rw [hstep_val]
              have hsw := w.swap (match sa with | false => A.R u v | true => A.S v u) (evalStep A b'' sb (z :: t''))
              have hdeg1 : F.mapHom (evalStep A 0 sa (u :: v :: z :: t'')) =
                  F.mapHom (match sa with | false => A.R u v | true => A.S v u) := by
                cases sa <;> {
                  change F.mapHom (reidxA A _ _ (A.whiskerR _ _)) = _
                  erw [mapHom_reidxA, w.right]
                }
              have hdeg2 : F.mapHom (evalStep A (b'' + 2) sb (u :: v :: z :: t'')) =
                  F.mapHom (evalStep A b'' sb (z :: t'')) := by
                change F.mapHom (A.whiskerL u (A.whiskerL v _)) = _
                rw [w.left, w.left]
              have hc1 : (F.mapCompHom (evalStep A 0 sa (swapAt (b'' + 2) (u :: v :: z :: t'')))
                                       (evalStep A (b'' + 2) sb (u :: v :: z :: t''))).1 =
                         (F.mapCompHom (A.whiskerR (match sa with | false => A.R u v | true => A.S v u)
                                         (foldObj A (swapAt b'' (z :: t''))))
                                       (A.whiskerL (A.tensor u v) (evalStep A b'' sb (z :: t'')))).1 := by
                cases sa <;> {
                  change (F.mapCompHom (reidxA A (A.G.assoc₁ u v _) (A.G.assoc₁ v u _) (A.whiskerR _ _))
                                       (A.whiskerL u (A.whiskerL v _))).1 = _
                  rw [whiskerL_tensor A u v, mapCompHom_reidxA]
                }
              have hc2 : (F.mapCompHom (evalStep A (b'' + 2) sb (swapAt 0 (u :: v :: z :: t'')))
                                       (evalStep A 0 sa (u :: v :: z :: t''))).1 =
                         (F.mapCompHom (A.whiskerL (A.tensor v u) (evalStep A b'' sb (z :: t'')))
                                       (A.whiskerR (match sa with | false => A.R u v | true => A.S v u)
                                         (foldObj A (z :: t'')))).1 := by
                cases sa <;> {
                  change (F.mapCompHom (A.whiskerL v (A.whiskerL u _))
                                       (reidxA A (A.G.assoc₁ u v _) (A.G.assoc₁ v u _) (A.whiskerR _ _))).1 = _
                  rw [whiskerL_tensor A v u, mapCompHom_reidxA]
                }
              rw [hc1, hc2, hdeg1, hdeg2]
              have hsw' := congrArg (fun b => b ⊕ₛ
                ((F.mapCompHom (A.whiskerR (match sa with | false => A.R u v | true => A.S v u)
                    (foldObj A (swapAt b'' (z :: t''))))
                  (A.whiskerL (A.tensor u v) (evalStep A b'' sb (z :: t'')))).1 ⊕ₛ
                 (F.mapCompHom (A.whiskerL (A.tensor v u) (evalStep A b'' sb (z :: t'')))
                  (A.whiskerR (match sa with | false => A.R u v | true => A.S v u)
                    (foldObj A (z :: t'')))).1)) hsw
              simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hsw'
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hab)
    | succ b' =>
      cases x with
      | nil =>
        have h1 : (F.mapHom2 (evalStep_comm_lt A hab sa sb []).hom).1 = false :=
          congrArg Subtype.val (F.map_id₂ _)
        have hd : (F.mapHom (evalStep A (a + 1) sa []) && F.mapHom (evalStep A (b' + 1) sb [])) = false := by
          rw [show F.mapHom (evalStep A (a + 1) sa []) = false from mapHom_id F A.unit]; rfl
        have hc1 : (F.mapCompHom (evalStep A (a + 1) sa (swapAt (b' + 1) [])) (evalStep A (b' + 1) sb [])).1 = false :=
          leftUnit w _
        have hc2 : (F.mapCompHom (evalStep A (b' + 1) sb (swapAt (a + 1) [])) (evalStep A (a + 1) sa [])).1 = false :=
          leftUnit w _
        rw [h1, hd, hc1, hc2]; rfl
      | cons u t =>
        cases t with
        | nil =>
          have h1 : (F.mapHom2 (evalStep_comm_lt A hab sa sb [u]).hom).1 = false :=
            congrArg Subtype.val (F.map_id₂ _)
          have hd : (F.mapHom (evalStep A (a + 1) sa [u]) && F.mapHom (evalStep A (b' + 1) sb [u])) = false := by
            rw [show F.mapHom (evalStep A (a + 1) sa [u]) = false from mapHom_id F (A.tensor u A.unit)]; rfl
          have hc1 : (F.mapCompHom (evalStep A (a + 1) sa (swapAt (b' + 1) [u])) (evalStep A (b' + 1) sb [u])).1 = false :=
            leftUnit w _
          have hc2 : (F.mapCompHom (evalStep A (b' + 1) sb (swapAt (a + 1) [u])) (evalStep A (a + 1) sa [u])).1 = false :=
            leftUnit w _
          rw [h1, hd, hc1, hc2]; rfl
        | cons v t' =>
          have hab' := Nat.le_of_succ_le_succ hab
          have hne_b : swapAt b' (v :: t') ≠ [] := by
            intro h; have hlen := swapAt_length b' (v :: t'); rw [h] at hlen; exact Nat.noConfusion hlen
          have hne_a : swapAt a (v :: t') ≠ [] := by
            intro h; have hlen := swapAt_length a (v :: t'); rw [h] at hlen; exact Nat.noConfusion hlen
          have hstep_val : (F.mapHom2 (evalStep_comm_lt A hab sa sb (u :: v :: t')).hom).1 =
              (F.mapHom2 (A.whiskerL2 u (evalStep_comm_lt A hab' sa sb (v :: t')).hom)).1 := by
            erw [mapHom2_isoA_trans, mapHom2_isoA_eq, mapHom2_isoA_trans, mapHom2_isoA_reidx,
                 mapHom2_isoA_eq]
            change (false ⊕ₛ (F.mapHom2 (A.whiskerL2 u _)).1) ⊕ₛ false = _
            simp only [Bool.false_xor, Bool.xor_false]; rfl
          rw [hstep_val, w.wl, ih hab' (v :: t')]
          have hc1 : (F.mapCompHom (evalStep A (a + 1) sa (swapAt (b' + 1) (u :: v :: t')))
                                   (evalStep A (b' + 1) sb (u :: v :: t'))).1 =
                     (F.mapCompHom (evalStep A a sa (swapAt b' (v :: t')))
                                   (evalStep A b' sb (v :: t'))).1 := by
            change (F.mapCompHom (evalStep A (a + 1) sa (u :: swapAt b' (v :: t')))
                                 (A.whiskerL u (evalStep A b' sb (v :: t')))).1 = _
            rw [evalStep_cons A a sa u _ hne_b]
            have hmid : ∀ {p q r r' : A.Obj} (hr : r = r') (g : A.Hom q r) (f : A.Hom p q),
                (F.mapCompHom (reidxA A rfl hr g) f).1 = (F.mapCompHom g f).1 := by
              intro _ _ _ _ hr _ _; cases hr; rfl
            erw [hmid, w.cl]
          have hc2 : (F.mapCompHom (evalStep A (b' + 1) sb (swapAt (a + 1) (u :: v :: t')))
                                   (evalStep A (a + 1) sa (u :: v :: t'))).1 =
                     (F.mapCompHom (evalStep A b' sb (swapAt a (v :: t')))
                                   (evalStep A a sa (v :: t'))).1 := by
            change (F.mapCompHom (evalStep A (b' + 1) sb (u :: swapAt a (v :: t')))
                                 (A.whiskerL u (evalStep A a sa (v :: t')))).1 = _
            rw [evalStep_cons A b' sb u _ hne_a]
            have hmid : ∀ {p q r r' : A.Obj} (hr : r = r') (g : A.Hom q r) (f : A.Hom p q),
                (F.mapCompHom (reidxA A rfl hr g) f).1 = (F.mapCompHom g f).1 := by
              intro _ _ _ _ hr _ _; cases hr; rfl
            erw [hmid, w.cl]
          have hd1 : F.mapHom (evalStep A (a + 1) sa (u :: v :: t')) = F.mapHom (evalStep A a sa (v :: t')) := by
            change F.mapHom (A.whiskerL u _) = _; exact w.left u _
          have hd2 : F.mapHom (evalStep A (b' + 1) sb (u :: v :: t')) = F.mapHom (evalStep A b' sb (v :: t')) := by
            change F.mapHom (A.whiskerL u _) = _; exact w.left u _
          rw [hc1, hc2, hd1, hd2]

/-- Symmetric sign formula for `evalStep_comm`. -/
theorem evalStep_comm_sign (w : Laws A F) {i j : Nat} (hij : comm i j = true)
    (si sj : Bool) (x : List A.Obj) :
    (F.mapHom2 (evalStep_comm A hij si sj x).hom).1 =
      ((F.mapHom (evalStep A i si x) && F.mapHom (evalStep A j sj x)) ⊕ₛ
       (F.mapCompHom (evalStep A i si (swapAt j x)) (evalStep A j sj x)).1 ⊕ₛ
       (F.mapCompHom (evalStep A j sj (swapAt i x)) (evalStep A i si x)).1) := by
  unfold evalStep_comm
  split
  · exact evalStep_comm_lt_sign F w _ si sj x
  · rw [mapHom2_isoA_trans, mapHom2_isoA_eq, mapHom2_isoA_reidx, mapHom2_isoA_symm,
        evalStep_comm_lt_sign F w _ sj si x, Bool.and_comm]
    bits

/-- Position preservation for `ins`. -/
theorem wordPos_ins (w : Laws A F) (g : Step) : ∀ (u : List Step) (x : List A.Obj),
    wordPos F (ins g u) x = Label.plus (stepPos F g.1 g.2 (applyWord u x)) (wordPos F u x)
  | [], x => by simp only [ins, wordPos, applyWord, Label.rz]
  | h :: t, x => by
    simp only [ins]
    split
    · rename_i hc
      have hge : g.2 = !h.2 := by cases hg : g.2 <;> cases hh : h.2 <;> simp_all
      have hpos : stepPos F g.1 g.2 (swapAt h.1 (applyWord t x)) = stepPos F h.1 h.2 (applyWord t x) := by
        cases g with | mk ig sg =>
        cases h with | mk ih_ sh =>
        dsimp only at hc hge; rcases hc with ⟨h1, _⟩; subst h1; subst hge
        exact stepPos_inv F ig sh (applyWord t x)
      simp only [wordPos, applyWord, hpos, ← Label.assoc, Label.dbl, Label.lz]
    · split
      · rename_i _ hm
        simp only [wordPos, applyWord, wordPos_ins w g t x]
        rw [applyWord_ins g t x,
            stepPos_comm_eq F w ((comm_symm g.1 h.1) ▸ hm.1) h.2 (applyWord t x),
            stepPos_comm_eq F w hm.1 g.2 (applyWord t x),
            ← Label.assoc, ← Label.assoc, Label.comm (stepPos F h.1 h.2 _)]
      · rfl

/-- **Master norm-zero theorem for `evalWord_ins`:**
`(F.mapHom2 (evalWord_ins A g u x).hom).1 = wordPhase (ins g u) x ⊕ₛ (stepPhase g ⊕ₛ wordPhase u x ⊕ₛ c (stepPos g) (wordPos u x) ⊕ₛ mapCompHom)`! -/
theorem evalWord_ins_norm (w : Laws A F) (g : Step) : ∀ (u : List Step) (x : List A.Obj),
    (F.mapHom2 (evalWord_ins A g u x).hom).1 =
      (wordPhase F (ins g u) x ⊕ₛ
       stepPhase F g.1 g.2 (applyWord u x) ⊕ₛ wordPhase F u x ⊕ₛ
       Label.c (stepPos F g.1 g.2 (applyWord u x)) (wordPos F u x) ⊕ₛ
       (F.mapCompHom (evalStep A g.1 g.2 (applyWord u x)) (evalWord A u x)).1)
  | [], x => by
    change (F.mapHom2 (isoA_eq A _).hom).1 = _
    erw [mapHom2_isoA_eq]
    simp only [ins, wordPhase, wordPos, applyWord, Label.zc]
    bits
  | h :: t, x => by
    unfold evalWord_ins
    split
    · rename_i hc
      have hge : g.2 = !h.2 := by cases hg : g.2 <;> cases hh : h.2 <;> simp_all
      have hins : ins g (h :: t) = t := by
        simp only [ins]; split; rfl; contradiction
      rw [mapHom2_isoA_eq, hins]
      simp only [wordPhase, wordPos, applyWord, Label.cr]
      have hpos : stepPos F g.1 g.2 (swapAt h.1 (applyWord t x)) = stepPos F h.1 h.2 (applyWord t x) := by
        cases g with | mk ig sg =>
        cases h with | mk ih_ sh =>
        dsimp only at hc hge; rcases hc with ⟨h1, _⟩; subst h1; subst hge
        exact stepPos_inv F ig sh (applyWord t x)
      have hc_self : Label.c (stepPos F h.1 h.2 (applyWord t x)) (stepPos F h.1 h.2 (applyWord t x)) = false := by
        rw [c_stepPos]; simp
      have hphase_sum : (stepPhase F g.1 g.2 (swapAt h.1 (applyWord t x)) ⊕ₛ stepPhase F h.1 h.2 (applyWord t x)) =
          (F.mapCompHom (evalStep A g.1 g.2 (swapAt h.1 (applyWord t x))) (evalStep A h.1 h.2 (applyWord t x))).1 := by
        cases g with | mk ig sg =>
        cases h with | mk ih_ sh =>
        dsimp only at hc hge; rcases hc with ⟨h1, _⟩; subst h1; subst hge
        cases sh with
        | false =>
          unfold stepPhase
          simp only [Bool.not_false, Bool.xor_false]
          have hgen : ∀ {y₁ y₂ : List A.Obj} (e1 : y₂ = y₁)
              (g : A.Hom (foldObj A (swapAt ig y₁)) (foldObj A y₂)),
              A.comp₁ (reidxA A rfl (congrArg (foldObj A) e1) g)
                      (evalStep A ig false y₁) = A.id₁ (foldObj A y₁) →
              A.comp₁ (evalStep A ig false y₁)
                      (reidxA A rfl (congrArg (foldObj A) e1) g) = A.id₁ (foldObj A (swapAt ig y₁)) →
              (F.mapCompHom (evalStep A ig false y₂) g).1 =
              (F.mapCompHom g (evalStep A ig false y₁)).1 := by
            intro y₁ y₂ e1 g h1 h2
            have hsym := mapCompHom_inv_symm F w _ _ h1 h2
            cases e1
            exact hsym.symm
          have h1 : A.comp₁ (reidxA A rfl (congrArg (foldObj A) (swapAt_involutive ig (applyWord t x)))
              (evalStep A ig true (swapAt ig (applyWord t x)))) (evalStep A ig false (applyWord t x)) =
              A.id₁ (foldObj A (applyWord t x)) := by
            have h := evalStep_inv_eq A ig false (applyWord t x)
            have hc' : ∀ {p q z₁ z₂ : A.Obj} (hz : z₁ = z₂) (g : A.Hom q z₁) (f : A.Hom p q),
                A.comp₁ (reidxA A rfl hz g) f = reidxA A rfl hz (A.comp₁ g f) := by
              intro _ _ _ _ hz _ _; cases hz; rfl
            exact (hc' _ _ _).trans h
          have h2 : A.comp₁ (evalStep A ig false (applyWord t x))
              (reidxA A rfl (congrArg (foldObj A) (swapAt_involutive ig (applyWord t x)))
                (evalStep A ig true (swapAt ig (applyWord t x)))) =
              A.id₁ (foldObj A (swapAt ig (applyWord t x))) := by
            have h := evalStep_inv_eq A ig true (swapAt ig (applyWord t x))
            have hsub : ∀ {z₁ z₂ : List A.Obj} (hz : z₁ = z₂)
                (g : A.Hom (foldObj A (swapAt ig (applyWord t x))) (foldObj A z₁)),
                A.comp₁ (evalStep A ig false z₂) (reidxA A rfl (congrArg (foldObj A) hz) g) =
                reidxA A rfl (congrArg (foldObj A) (congrArg (swapAt ig) hz))
                  (A.comp₁ (evalStep A ig false z₁) g) := by
              intro _ _ hz _; cases hz; rfl
            exact (hsub (swapAt_involutive ig (applyWord t x)) _).trans h
          exact hgen (swapAt_involutive ig (applyWord t x)) (evalStep A ig true (swapAt ig (applyWord t x))) h1 h2
        | true =>
          unfold stepPhase
          simp only [Bool.not_true, Bool.false_xor]; rfl
      have hassoc := assocSign F (evalStep A g.1 g.2 (swapAt h.1 (applyWord t x)))
        (evalStep A h.1 h.2 (applyWord t x)) (evalWord A t x)
      have hid_comp : (F.mapCompHom (A.comp₁ (evalStep A g.1 g.2 (swapAt h.1 (applyWord t x)))
          (evalStep A h.1 h.2 (applyWord t x))) (evalWord A t x)).1 = false := by
        cases g with | mk ig sg =>
        cases h with | mk ih_ sh =>
        dsimp only at hc hge; rcases hc with ⟨h1, _⟩; subst h1; subst hge
        have heq := evalStep_inv_eq A ig sh (applyWord t x)
        have hcomp_id : A.comp₁ (evalStep A ig (!sh) (swapAt ig (applyWord t x)))
            (evalStep A ig sh (applyWord t x)) =
            reidxA A rfl (congrArg (foldObj A) (swapAt_involutive ig (applyWord t x)).symm)
              (A.id₁ (foldObj A (applyWord t x))) := by
          have hback := congrArg (reidxA A rfl (congrArg (foldObj A) (swapAt_involutive ig (applyWord t x)).symm)) heq
          rw [reidxA_trans] at hback
          exact hback
        rw [hcomp_id]
        have hmid : ∀ {y z : A.Obj} (hz : y = z) (f : A.Hom (foldObj A x) y),
            (F.mapCompHom (reidxA A rfl hz (A.id₁ y)) f).1 = false := by
          intro _ _ hz f; cases hz; exact leftUnit w f
        exact hmid _ _
      rw [hid_comp, Bool.false_xor] at hassoc
      rw [hpos, hc_self]
      have hphase_eq : (stepPhase F g.1 g.2 (swapAt h.1 (applyWord t x)) ⊕ₛ stepPhase F h.1 h.2 (applyWord t x)) =
          ((F.mapCompHom (evalStep A g.1 g.2 (swapAt h.1 (applyWord t x)))
            (evalWord A (h :: t) x)).1 ⊕ₛ
           (F.mapCompHom (evalStep A h.1 h.2 (applyWord t x)) (evalWord A t x)).1) :=
        hphase_sum.trans hassoc
      generalize stepPhase F g.1 g.2 (swapAt h.1 (applyWord t x)) = p1 at hphase_eq ⊢
      generalize stepPhase F h.1 h.2 (applyWord t x) = p2 at hphase_eq ⊢
      generalize (F.mapCompHom (evalStep A g.1 g.2 (swapAt h.1 (applyWord t x))) (evalWord A (h :: t) x)).1 = p3 at hphase_eq ⊢
      generalize (F.mapCompHom (evalStep A h.1 h.2 (applyWord t x)) (evalWord A t x)).1 = p4 at hphase_eq ⊢
      generalize wordPhase F t x = p5
      generalize Label.c (stepPos F h.1 h.2 (applyWord t x)) (wordPos F t x) = p6
      cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> cases p6 <;> simp_all
    · split
      · rename_i hc hm
        have hins : ins g (h :: t) = h :: ins g t := by simp only [ins, hc, hm.1, hm.2, and_self, ↓reduceIte]
        dsimp only
        erw [mapHom2_isoA_trans, mapHom2_isoA_eq, mapHom2_isoA_trans, mapHom2_isoA_reidx,
             mapHom2_isoA_whiskerL₁, mapHom2_isoA_trans, mapHom2_isoA_eq,
             mapHom2_isoA_trans, mapHom2_isoA_whiskerR₁, mapHom2_isoA_eq]
        rw [hins, evalWord_ins_norm w g t x]
        erw [evalStep_comm_sign F w ((comm_symm g.1 h.1) ▸ hm.1) h.2 g.2 (applyWord t x)]
        simp only [wordPhase, wordPos, applyWord, wordPos_ins F w g t x, Label.cr]
        have hsp_h : stepPos F h.1 h.2 (applyWord (ins g t) x) = stepPos F h.1 h.2 (applyWord t x) := by
          rw [applyWord_ins g t x]
          exact stepPos_comm_eq F w ((comm_symm g.1 h.1) ▸ hm.1) h.2 (applyWord t x)
        have hsph_h : stepPhase F h.1 h.2 (applyWord (ins g t) x) = stepPhase F h.1 h.2 (applyWord t x) := by
          rw [applyWord_ins g t x]
          exact stepPhase_comm_other F w ((comm_symm g.1 h.1) ▸ hm.1) h.2 (applyWord t x)
        rw [hsp_h, hsph_h,
            stepPos_comm_eq F w hm.1 g.2 (applyWord t x),
            stepPhase_comm_other F w hm.1 g.2 (applyWord t x)]
        have hc_gh : Label.c (stepPos F g.1 g.2 (applyWord t x)) (stepPos F h.1 h.2 (applyWord t x)) =
            (F.mapHom (evalStep A g.1 g.2 (applyWord t x)) && F.mapHom (evalStep A h.1 h.2 (applyWord t x))) := by
          rw [c_stepPos, decide_eq_true hm.2, Bool.and_true]
        have hc_hg : Label.c (stepPos F h.1 h.2 (applyWord t x)) (stepPos F g.1 g.2 (applyWord t x)) = false := by
          rw [c_stepPos, decide_eq_false (Nat.not_lt_of_lt hm.2), Bool.and_false]
        have ha1 := assocSign F (evalStep A h.1 h.2 (swapAt g.1 (applyWord t x)))
          (evalStep A g.1 g.2 (applyWord t x)) (evalWord A t x)
        have ha2 := assocSign F (evalStep A g.1 g.2 (swapAt h.1 (applyWord t x)))
          (evalStep A h.1 h.2 (applyWord t x)) (evalWord A t x)
        have hcomp_reidx : (F.mapCompHom (evalStep A h.1 h.2 (swapAt g.1 (applyWord t x)))
            (reidxA A rfl (congrArg (foldObj A) (applyWord_ins g t x)) (evalWord A (ins g t) x))).1 =
            (F.mapCompHom (evalStep A h.1 h.2 (applyWord (ins g t) x)) (evalWord A (ins g t) x)).1 := by
          have hsub : ∀ {z₁ z₂ : List A.Obj} (hz : z₁ = z₂) (f : A.Hom (foldObj A x) (foldObj A z₁)),
              (F.mapCompHom (evalStep A h.1 h.2 z₂) (reidxA A rfl (congrArg (foldObj A) hz) f)).1 =
              (F.mapCompHom (evalStep A h.1 h.2 z₁) f).1 := by
            intro _ _ hz _; cases hz; rfl
          exact hsub (applyWord_ins g t x) (evalWord A (ins g t) x)
        have hcomp_reidx2 : (F.mapCompHom
            (reidxA A rfl (congrArg (foldObj A) (swapAt_comm ((comm_symm g.1 h.1) ▸ hm.1) (applyWord t x)))
              (A.comp₁ (evalStep A h.1 h.2 (swapAt g.1 (applyWord t x))) (evalStep A g.1 g.2 (applyWord t x))))
            (evalWord A t x)).1 =
            (F.mapCompHom (A.comp₁ (evalStep A h.1 h.2 (swapAt g.1 (applyWord t x))) (evalStep A g.1 g.2 (applyWord t x)))
              (evalWord A t x)).1 := by
          have hsub : ∀ {z₁ z₂ : A.Obj} (hz : z₁ = z₂)
              (f : A.Hom (foldObj A (applyWord t x)) z₁),
              (F.mapCompHom (reidxA A rfl hz f) (evalWord A t x)).1 = (F.mapCompHom f (evalWord A t x)).1 := by
            intro _ _ hz _; cases hz; rfl
          exact hsub _ _
        rw [hc_gh, hc_hg, hcomp_reidx, hcomp_reidx2, Bool.and_comm (F.mapHom (evalStep A h.1 h.2 _))]
        -- Now apply `ha1` and `ha2` and cancel with `bits`!
        have h1 : (F.mapCompHom (evalStep A h.1 h.2 (swapAt g.1 (applyWord t x)))
            (A.comp₁ (evalStep A g.1 g.2 (applyWord t x)) (evalWord A t x))).1 =
            ((F.mapCompHom (A.comp₁ (evalStep A h.1 h.2 (swapAt g.1 (applyWord t x)))
                (evalStep A g.1 g.2 (applyWord t x))) (evalWord A t x)).1 ⊕ₛ
             (F.mapCompHom (evalStep A h.1 h.2 (swapAt g.1 (applyWord t x)))
                (evalStep A g.1 g.2 (applyWord t x))).1 ⊕ₛ
             (F.mapCompHom (evalStep A g.1 g.2 (applyWord t x)) (evalWord A t x)).1) := by
          have ha1' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (evalStep A g.1 g.2 (applyWord t x)) (evalWord A t x)).1) ha1.symm
          simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using ha1'
        have h2 : (F.mapCompHom (evalStep A g.1 g.2 (swapAt h.1 (applyWord t x)))
            (A.comp₁ (evalStep A h.1 h.2 (applyWord t x)) (evalWord A t x))).1 =
            ((F.mapCompHom (A.comp₁ (evalStep A g.1 g.2 (swapAt h.1 (applyWord t x)))
                (evalStep A h.1 h.2 (applyWord t x))) (evalWord A t x)).1 ⊕ₛ
             (F.mapCompHom (evalStep A g.1 g.2 (swapAt h.1 (applyWord t x)))
                (evalStep A h.1 h.2 (applyWord t x))).1 ⊕ₛ
             (F.mapCompHom (evalStep A h.1 h.2 (applyWord t x)) (evalWord A t x)).1) := by
          have ha2' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (evalStep A h.1 h.2 (applyWord t x)) (evalWord A t x)).1) ha2.symm
          simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using ha2'
        erw [h1, h2]
        simp only [Bool.false_xor, Bool.xor_false]
        have hxor : ∀ (p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ p₁₁ : Bool),
            ((((p₁ ⊕ₛ p₂ ⊕ₛ p₃) ⊕ₛ p₄ ⊕ₛ p₅) ⊕ₛ (p₆ ⊕ₛ p₇ ⊕ₛ p₈ ⊕ₛ p₉ ⊕ₛ p₁₀) ⊕ₛ p₁₁ ⊕ₛ (p₄ ⊕ₛ p₂ ⊕ₛ p₁₀)) =
             ((p₇ ⊕ₛ p₆ ⊕ₛ (p₃ ⊕ₛ p₈ ⊕ₛ p₁ ⊕ₛ p₉) ⊕ₛ p₁₁) ⊕ₛ p₇ ⊕ₛ (p₇ ⊕ₛ p₈ ⊕ₛ p₉ ⊕ₛ p₅))) → True := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
        clear hxor
        -- Abstract the 11 boolean atoms so `ac_rfl` / `cases` is instant (<1ms)
        generalize (F.mapHom (evalStep A g.1 g.2 (applyWord t x)) && F.mapHom (evalStep A h.1 h.2 (applyWord t x))) = b1
        generalize (F.mapCompHom (evalStep A h.1 h.2 (swapAt g.1 (applyWord t x))) (evalStep A g.1 g.2 (applyWord t x))).1 = b2
        generalize (F.mapCompHom (evalStep A g.1 g.2 (swapAt h.1 (applyWord t x))) (evalStep A h.1 h.2 (applyWord t x))).1 = b3
        generalize (F.mapCompHom (A.comp₁ (evalStep A h.1 h.2 (swapAt g.1 (applyWord t x))) (evalStep A g.1 g.2 (applyWord t x))) (evalWord A t x)).1 = b4
        generalize (F.mapCompHom (A.comp₁ (evalStep A g.1 g.2 (swapAt h.1 (applyWord t x))) (evalStep A h.1 h.2 (applyWord t x))) (evalWord A t x)).1 = b5
        generalize wordPhase F (ins g t) x = b6
        generalize stepPhase F g.1 g.2 (applyWord t x) = b7
        generalize wordPhase F t x = b8
        generalize Label.c (stepPos F g.1 g.2 (applyWord t x)) (wordPos F t x) = b9
        generalize (F.mapCompHom (evalStep A g.1 g.2 (applyWord t x)) (evalWord A t x)).1 = b10
        generalize (F.mapCompHom (evalStep A h.1 h.2 (applyWord (ins g t) x)) (evalWord A (ins g t) x)).1 = b11
        generalize stepPhase F h.1 h.2 (applyWord t x) = b12
        generalize Label.c (stepPos F h.1 h.2 (applyWord t x)) (wordPos F t x) = b13
        generalize (F.mapCompHom (evalStep A h.1 h.2 (applyWord t x)) (evalWord A t x)).1 = b14
        haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
        haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
        have hcancel : ∀ x y : Bool, xor x (xor x y) = y := fun x y => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
        -- Cancel `b2, b4, b10` on LHS and `b3, b14` on RHS via `ac_rfl`
        have hL : ((((b1 ⊕ₛ b2 ⊕ₛ b3) ⊕ₛ b4 ⊕ₛ b5) ⊕ₛ (b6 ⊕ₛ b7 ⊕ₛ b8 ⊕ₛ b9 ⊕ₛ b10) ⊕ₛ b11 ⊕ₛ (b4 ⊕ₛ b2 ⊕ₛ b10)) =
                   (b1 ⊕ₛ b3 ⊕ₛ b5 ⊕ₛ b6 ⊕ₛ b7 ⊕ₛ b8 ⊕ₛ b9 ⊕ₛ b11)) := by
          have h : (((b1 ⊕ₛ b2 ⊕ₛ b3) ⊕ₛ b4 ⊕ₛ b5) ⊕ₛ (b6 ⊕ₛ b7 ⊕ₛ b8 ⊕ₛ b9 ⊕ₛ b10) ⊕ₛ b11 ⊕ₛ (b4 ⊕ₛ b2 ⊕ₛ b10)) =
              (b2 ⊕ₛ b2 ⊕ₛ b4 ⊕ₛ b4 ⊕ₛ b10 ⊕ₛ b10 ⊕ₛ (b1 ⊕ₛ b3 ⊕ₛ b5 ⊕ₛ b6 ⊕ₛ b7 ⊕ₛ b8 ⊕ₛ b9 ⊕ₛ b11)) := by ac_rfl
          rw [h, hcancel, hcancel, hcancel]
        have hR : ((b12 ⊕ₛ b6 ⊕ₛ b13 ⊕ₛ b11) ⊕ₛ b7 ⊕ₛ (b12 ⊕ₛ b8 ⊕ₛ b13 ⊕ₛ b14) ⊕ₛ (b1 ⊕ₛ b9) ⊕ₛ (b5 ⊕ₛ b3 ⊕ₛ b14)) =
                   (b1 ⊕ₛ b3 ⊕ₛ b5 ⊕ₛ b6 ⊕ₛ b7 ⊕ₛ b8 ⊕ₛ b9 ⊕ₛ b11) := by
          have h : ((b12 ⊕ₛ b6 ⊕ₛ b13 ⊕ₛ b11) ⊕ₛ b7 ⊕ₛ (b12 ⊕ₛ b8 ⊕ₛ b13 ⊕ₛ b14) ⊕ₛ (b1 ⊕ₛ b9) ⊕ₛ (b5 ⊕ₛ b3 ⊕ₛ b14)) =
              (b12 ⊕ₛ b12 ⊕ₛ b13 ⊕ₛ b13 ⊕ₛ b14 ⊕ₛ b14 ⊕ₛ (b1 ⊕ₛ b3 ⊕ₛ b5 ⊕ₛ b6 ⊕ₛ b7 ⊕ₛ b8 ⊕ₛ b9 ⊕ₛ b11)) := by ac_rfl
          rw [h, hcancel, hcancel, hcancel]
        exact hL.trans hR.symm
      · rename_i hc hm
        have hins : ins g (h :: t) = g :: h :: t := by simp only [ins, hc, hm, ↓reduceIte]
        dsimp only
        erw [mapHom2_isoA_eq]
        rw [hins]
        change false =
          ((stepPhase F g.1 g.2 (applyWord (h :: t) x) ⊕ₛ wordPhase F (h :: t) x ⊕ₛ
            Label.c (stepPos F g.1 g.2 (applyWord (h :: t) x)) (wordPos F (h :: t) x) ⊕ₛ
            (F.mapCompHom (evalStep A g.1 g.2 (applyWord (h :: t) x)) (evalWord A (h :: t) x)).1) ⊕ₛ
           (stepPhase F g.1 g.2 (applyWord (h :: t) x) ⊕ₛ wordPhase F (h :: t) x ⊕ₛ
            Label.c (stepPos F g.1 g.2 (applyWord (h :: t) x)) (wordPos F (h :: t) x) ⊕ₛ
            (F.mapCompHom (evalStep A g.1 g.2 (applyWord (h :: t) x)) (evalWord A (h :: t) x)).1))
        exact (Bool.xor_self _).symm

/-- Position preservation for `appNF`. -/
theorem wordPos_appNF (w : Laws A F) : ∀ (u v : List Step) (x : List A.Obj),
    wordPos F (appNF u v) x = Label.plus (wordPos F u (applyWord v x)) (wordPos F v x)
  | [], v, x => by simp only [appNF, wordPos, Label.lz]
  | g :: u, v, x => by
    simp only [appNF, wordPos, wordPos_ins F w g _ x, wordPos_appNF w u v x,
      applyWord_appNF, Label.assoc]

/-- Norm-zero theorem for `evalWord_appNF`. -/
theorem evalWord_appNF_norm (w : Laws A F) : ∀ (u v : List Step) (x : List A.Obj),
    (F.mapHom2 (evalWord_appNF A u v x).hom).1 =
      (wordPhase F (appNF u v) x ⊕ₛ
       wordPhase F u (applyWord v x) ⊕ₛ wordPhase F v x ⊕ₛ
       Label.c (wordPos F u (applyWord v x)) (wordPos F v x) ⊕ₛ
       (F.mapCompHom (evalWord A u (applyWord v x)) (evalWord A v x)).1)
  | [], v, x => by
    change (F.mapHom2 (isoA_eq A _).hom).1 = _
    erw [mapHom2_isoA_eq]
    simp only [appNF, wordPhase, wordPos, Label.cz]
    have hlu : (F.mapCompHom (A.id₁ (foldObj A (applyWord v x))) (evalWord A v x)).1 = false :=
      leftUnit w _
    change false = (wordPhase F v x ⊕ₛ false ⊕ₛ wordPhase F v x ⊕ₛ false ⊕ₛ
      (F.mapCompHom (A.id₁ (foldObj A (applyWord v x))) (evalWord A v x)).1)
    rw [hlu]; bits
  | g :: u, v, x => by
    unfold evalWord_appNF
    dsimp only
    erw [mapHom2_isoA_trans, mapHom2_isoA_eq, mapHom2_isoA_trans, mapHom2_isoA_reidx,
         mapHom2_isoA_trans, mapHom2_isoA_eq, mapHom2_isoA_trans, mapHom2_isoA_whiskerL₁,
         mapHom2_isoA_eq]
    rw [evalWord_ins_norm F w g (appNF u v) x, evalWord_appNF_norm w u v x]
    simp only [appNF, wordPhase, wordPos, applyWord, wordPos_appNF F w u v x,
      applyWord_appNF u v x, Label.cl, Label.cr]
    have hcomp_reidx : (F.mapCompHom (evalStep A g.1 g.2 (applyWord u (applyWord v x)))
        (reidxA A rfl (congrArg (foldObj A) (applyWord_appNF u v x)) (evalWord A (appNF u v) x))).1 =
        (F.mapCompHom (evalStep A g.1 g.2 (applyWord (appNF u v) x)) (evalWord A (appNF u v) x)).1 := by
      have hsub : ∀ {z₁ z₂ : List A.Obj} (hz : z₁ = z₂) (f : A.Hom (foldObj A x) (foldObj A z₁)),
          (F.mapCompHom (evalStep A g.1 g.2 z₂) (reidxA A rfl (congrArg (foldObj A) hz) f)).1 =
          (F.mapCompHom (evalStep A g.1 g.2 z₁) f).1 := by
        intro _ _ hz _; cases hz; rfl
      exact hsub (applyWord_appNF u v x) (evalWord A (appNF u v) x)
    have hassoc := assocSign F (evalStep A g.1 g.2 (applyWord u (applyWord v x)))
      (evalWord A u (applyWord v x)) (evalWord A v x)
    have hcomp_eq : (F.mapCompHom (evalStep A g.1 g.2 (applyWord u (applyWord v x)))
        (A.comp₁ (evalWord A u (applyWord v x)) (evalWord A v x))).1 =
        ((F.mapCompHom (A.comp₁ (evalStep A g.1 g.2 (applyWord u (applyWord v x)))
            (evalWord A u (applyWord v x))) (evalWord A v x)).1 ⊕ₛ
         (F.mapCompHom (evalStep A g.1 g.2 (applyWord u (applyWord v x)))
            (evalWord A u (applyWord v x))).1 ⊕ₛ
         (F.mapCompHom (evalWord A u (applyWord v x)) (evalWord A v x)).1) := by
      have h' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (evalWord A u (applyWord v x)) (evalWord A v x)).1) hassoc.symm
      simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h'
    rw [hcomp_reidx, hcomp_eq]
    have hb11_eq : (F.mapCompHom (evalWord A (g :: u) (applyWord v x)) (evalWord A v x)).1 =
        (F.mapCompHom (A.comp₁ (evalStep A g.1 g.2 (applyWord u (applyWord v x)))
          (evalWord A u (applyWord v x))) (evalWord A v x)).1 := rfl
    erw [hb11_eq]
    simp only [Bool.false_xor, Bool.xor_false]
    generalize wordPhase F (ins g (appNF u v)) x = b1
    generalize stepPhase F g.1 g.2 (applyWord u (applyWord v x)) = b2
    generalize wordPhase F (appNF u v) x = b3
    generalize Label.c (stepPos F g.1 g.2 (applyWord u (applyWord v x))) (wordPos F u (applyWord v x)) = b4
    generalize Label.c (stepPos F g.1 g.2 (applyWord u (applyWord v x))) (wordPos F v x) = b5
    generalize (F.mapCompHom (evalStep A g.1 g.2 (applyWord (appNF u v) x)) (evalWord A (appNF u v) x)).1 = b6
    generalize wordPhase F u (applyWord v x) = b7
    generalize wordPhase F v x = b8
    generalize Label.c (wordPos F u (applyWord v x)) (wordPos F v x) = b9
    generalize (F.mapCompHom (evalWord A u (applyWord v x)) (evalWord A v x)).1 = b10
    generalize (F.mapCompHom (A.comp₁ (evalStep A g.1 g.2 (applyWord u (applyWord v x)))
      (evalWord A u (applyWord v x))) (evalWord A v x)).1 = b11
    generalize (F.mapCompHom (evalStep A g.1 g.2 (applyWord u (applyWord v x)))
      (evalWord A u (applyWord v x))).1 = b12
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    have hL : (((b3 ⊕ₛ b7 ⊕ₛ b8 ⊕ₛ b9 ⊕ₛ b10) ⊕ₛ b6 ⊕ₛ (b11 ⊕ₛ b12 ⊕ₛ b10)) ⊕ₛ
               (b1 ⊕ₛ b2 ⊕ₛ b3 ⊕ₛ (b4 ⊕ₛ b5) ⊕ₛ b6)) =
              (b1 ⊕ₛ b2 ⊕ₛ b4 ⊕ₛ b5 ⊕ₛ b7 ⊕ₛ b8 ⊕ₛ b9 ⊕ₛ b11 ⊕ₛ b12) := by
      have h : (((b3 ⊕ₛ b7 ⊕ₛ b8 ⊕ₛ b9 ⊕ₛ b10) ⊕ₛ b6 ⊕ₛ (b11 ⊕ₛ b12 ⊕ₛ b10)) ⊕ₛ
                (b1 ⊕ₛ b2 ⊕ₛ b3 ⊕ₛ (b4 ⊕ₛ b5) ⊕ₛ b6)) =
               (b3 ⊕ₛ b3 ⊕ₛ b6 ⊕ₛ b6 ⊕ₛ b10 ⊕ₛ b10 ⊕ₛ
                (b1 ⊕ₛ b2 ⊕ₛ b4 ⊕ₛ b5 ⊕ₛ b7 ⊕ₛ b8 ⊕ₛ b9 ⊕ₛ b11 ⊕ₛ b12)) := by ac_rfl
      rw [h, hcancel, hcancel, hcancel]
    have hR : (b1 ⊕ₛ (b2 ⊕ₛ b7 ⊕ₛ b4 ⊕ₛ b12) ⊕ₛ b8 ⊕ₛ (b5 ⊕ₛ b9) ⊕ₛ b11) =
              (b1 ⊕ₛ b2 ⊕ₛ b4 ⊕ₛ b5 ⊕ₛ b7 ⊕ₛ b8 ⊕ₛ b9 ⊕ₛ b11 ⊕ₛ b12) := by ac_rfl
    exact hL.trans hR.symm

theorem braidPos_comp (w : Laws A F) {x y z : List A.Obj} (b₂ : Braid y z) (b₁ : Braid x y) :
    braidPos F (b₂.comp b₁) = Label.plus (braidPos F b₂) (braidPos F b₁) := by
  cases b₁ with | mk w1 nf1 v1 t1 =>
  cases b₂ with | mk w2 nf2 v2 t2 =>
  cases t1; cases t2
  exact wordPos_appNF F w w2 w1 x

theorem evalB_comp_norm (w : Laws A F) {x y z : List A.Obj} (b₂ : Braid y z) (b₁ : Braid x y) :
    (F.mapHom2 (evalB_comp A b₂ b₁).hom).1 =
      (braidPhase F (b₂.comp b₁) ⊕ₛ braidPhase F b₂ ⊕ₛ braidPhase F b₁ ⊕ₛ
       Label.c (braidPos F b₂) (braidPos F b₁) ⊕ₛ
       (F.mapCompHom (evalB A b₂) (evalB A b₁)).1) := by
  cases b₁ with | mk w1 nf1 v1 t1 =>
  cases b₂ with | mk w2 nf2 v2 t2 =>
  cases t1; cases t2
  unfold evalB_comp
  dsimp only
  erw [mapHom2_isoA_trans, mapHom2_isoA_eq, Bool.xor_false]
  exact evalWord_appNF_norm F w w2 w1 x

theorem pos_comp1 (w : Laws A F) {x y z : List A.Obj} : (g : Hom1 A y z) → (f : Hom1 A x y) →
    pos F (comp1 A g f) = Label.plus (pos F g) (pos F f)
  | .pure b₂, .pure b₁ => braidPos_comp F w b₂ b₁
  | .pure b₂, .step b₁ u rest => by
    change Label.plus (braidPos F (b₂.comp b₁)) (pos F rest) =
           Label.plus (braidPos F b₂) (Label.plus (braidPos F b₁) (pos F rest))
    rw [braidPos_comp F w b₂ b₁, Label.assoc]
  | .step b₂ u rest₂, f₁ => by
    change Label.plus (braidPos F b₂) (pos F (comp1 A rest₂ f₁)) =
           Label.plus (Label.plus (braidPos F b₂) (pos F rest₂)) (pos F f₁)
    rw [pos_comp1 w rest₂ f₁, Label.assoc]

/-- **Master norm-zero theorem for `eval_comp`:**
`norm F (toPath F (comp1 g f)) (mul F (toPath F g) (toPath F f)) (eval_comp A g f).hom = false`! -/
theorem eval_comp_norm (w : Laws A F) {x y z : List A.Obj} : (g : Hom1 A y z) → (f : Hom1 A x y) →
    (F.mapHom2 (eval_comp A g f).hom).1 =
      (phase F (comp1 A g f) ⊕ₛ phase F g ⊕ₛ phase F f ⊕ₛ
       Label.c (pos F g) (pos F f) ⊕ₛ
       (F.mapCompHom (eval A g) (eval A f)).1)
  | .pure b₂, .pure b₁ => evalB_comp_norm F w b₂ b₁
  | .pure b₂, .step b₁ u rest => by
    unfold eval_comp
    dsimp only
    erw [mapHom2_isoA_trans, mapHom2_isoA_eq, mapHom2_isoA_whiskerR₁, Bool.false_xor]
    rw [evalB_comp_norm F w b₂ b₁]
    simp only [comp1, phase, pos, braidPos_comp F w b₂ b₁, Label.cl, Label.cr, eval]
    have hassoc := assocSign F (evalB A b₂) (evalB A b₁) (A.comp₁ u (eval A rest))
    have hcomp : (F.mapCompHom (A.comp₁ (evalB A b₂) (evalB A b₁)) (A.comp₁ u (eval A rest))).1 =
        ((F.mapCompHom (evalB A b₂) (A.comp₁ (evalB A b₁) (A.comp₁ u (eval A rest)))).1 ⊕ₛ
         (F.mapCompHom (evalB A b₁) (A.comp₁ u (eval A rest))).1 ⊕ₛ
         (F.mapCompHom (evalB A b₂) (evalB A b₁)).1) := by
      have h' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (evalB A b₂) (evalB A b₁)).1) hassoc
      simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h'
    rw [hcomp]
    generalize braidPhase F (b₂.comp b₁) = p1
    generalize braidPhase F b₂ = p2
    generalize braidPhase F b₁ = p3
    generalize Label.c (braidPos F b₂) (braidPos F b₁) = p4
    generalize (F.mapCompHom (evalB A b₂) (evalB A b₁)).1 = p5
    generalize (F.mapCompHom (evalB A (b₂.comp b₁)) (A.comp₁ u (eval A rest))).1 = p6
    generalize (F.mapCompHom (evalB A b₂) (A.comp₁ (evalB A b₁) (A.comp₁ u (eval A rest)))).1 = p7
    generalize (F.mapCompHom (evalB A b₁) (A.comp₁ u (eval A rest))).1 = p8
    generalize phase F rest = p9
    generalize Label.c (braidPos F b₂) (pos F rest) = p10
    generalize Label.c (braidPos F b₁) (pos F rest) = p11
    generalize (F.mapCompHom u (eval A rest)).1 = p12
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    have hL : ((p1 ⊕ₛ p2 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p5) ⊕ₛ p6 ⊕ₛ (p7 ⊕ₛ p8 ⊕ₛ p5)) =
              (p1 ⊕ₛ p2 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p6 ⊕ₛ p7 ⊕ₛ p8) := by
      have h : ((p1 ⊕ₛ p2 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p5) ⊕ₛ p6 ⊕ₛ (p7 ⊕ₛ p8 ⊕ₛ p5)) =
               (p5 ⊕ₛ p5 ⊕ₛ (p1 ⊕ₛ p2 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p6 ⊕ₛ p7 ⊕ₛ p8)) := by ac_rfl
      rw [h, hcancel]
    have hR : ((p1 ⊕ₛ p9 ⊕ₛ (p10 ⊕ₛ p11) ⊕ₛ p6 ⊕ₛ p12) ⊕ₛ p2 ⊕ₛ (p3 ⊕ₛ p9 ⊕ₛ p11 ⊕ₛ p8 ⊕ₛ p12) ⊕ₛ (p4 ⊕ₛ p10) ⊕ₛ p7) =
              (p1 ⊕ₛ p2 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p6 ⊕ₛ p7 ⊕ₛ p8) := by
      have h : ((p1 ⊕ₛ p9 ⊕ₛ (p10 ⊕ₛ p11) ⊕ₛ p6 ⊕ₛ p12) ⊕ₛ p2 ⊕ₛ (p3 ⊕ₛ p9 ⊕ₛ p11 ⊕ₛ p8 ⊕ₛ p12) ⊕ₛ (p4 ⊕ₛ p10) ⊕ₛ p7) =
               (p9 ⊕ₛ p9 ⊕ₛ p10 ⊕ₛ p10 ⊕ₛ p11 ⊕ₛ p11 ⊕ₛ p12 ⊕ₛ p12 ⊕ₛ
                (p1 ⊕ₛ p2 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p6 ⊕ₛ p7 ⊕ₛ p8)) := by ac_rfl
      rw [h, hcancel, hcancel, hcancel, hcancel]
    exact hL.trans hR.symm
  | .step b₂ u rest₂, f₁ => by
    unfold eval_comp
    dsimp only
    erw [mapHom2_isoA_trans, mapHom2_isoA_eq, mapHom2_isoA_whiskerL₁, mapHom2_isoA_whiskerL₁, Bool.false_xor]
    rw [eval_comp_norm w rest₂ f₁]
    simp only [comp1, phase, pos, pos_comp1 F w rest₂ f₁, Label.cl, Label.cr, eval]
    have ha1 := assocSign F u (eval A rest₂) (eval A f₁)
    have ha2 := assocSign F (evalB A b₂) (A.comp₁ u (eval A rest₂)) (eval A f₁)
    have h1 : (F.mapCompHom u (A.comp₁ (eval A rest₂) (eval A f₁))).1 =
        ((F.mapCompHom (A.comp₁ u (eval A rest₂)) (eval A f₁)).1 ⊕ₛ
         (F.mapCompHom u (eval A rest₂)).1 ⊕ₛ
         (F.mapCompHom (eval A rest₂) (eval A f₁)).1) := by
      have h' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (eval A rest₂) (eval A f₁)).1) ha1.symm
      simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h'
    have h2 : (F.mapCompHom (evalB A b₂) (A.comp₁ u (A.comp₁ (eval A rest₂) (eval A f₁)))).1 =
        ((F.mapCompHom (A.comp₁ (evalB A b₂) (A.comp₁ u (eval A rest₂))) (eval A f₁)).1 ⊕ₛ
         (F.mapCompHom (evalB A b₂) (A.comp₁ u (eval A rest₂))).1 ⊕ₛ
         (F.mapCompHom (A.comp₁ u (eval A rest₂)) (eval A f₁)).1) := by
      have hassoc_eq : A.comp₁ u (A.comp₁ (eval A rest₂) (eval A f₁)) =
          A.comp₁ (A.comp₁ u (eval A rest₂)) (eval A f₁) :=
        (A.hom2Cat.assoc₁ u (eval A rest₂) (eval A f₁)).symm
      rw [hassoc_eq]
      have h' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (A.comp₁ u (eval A rest₂)) (eval A f₁)).1) ha2.symm
      simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h'
    rw [h1, h2]
    generalize phase F (comp1 A rest₂ f₁) = p1
    generalize phase F rest₂ = p2
    generalize phase F f₁ = p3
    generalize Label.c (pos F rest₂) (pos F f₁) = p4
    generalize (F.mapCompHom (eval A rest₂) (eval A f₁)).1 = p5
    generalize (F.mapCompHom u (eval A (comp1 A rest₂ f₁))).1 = p6
    generalize (F.mapCompHom (A.comp₁ u (eval A rest₂)) (eval A f₁)).1 = p7
    generalize (F.mapCompHom u (eval A rest₂)).1 = p8
    generalize (F.mapCompHom (evalB A b₂) (A.comp₁ u (eval A (comp1 A rest₂ f₁)))).1 = p9
    generalize (F.mapCompHom (A.comp₁ (evalB A b₂) (A.comp₁ u (eval A rest₂))) (eval A f₁)).1 = p10
    generalize (F.mapCompHom (evalB A b₂) (A.comp₁ u (eval A rest₂))).1 = p11
    generalize braidPhase F b₂ = p12
    generalize Label.c (braidPos F b₂) (pos F rest₂) = p13
    generalize Label.c (braidPos F b₂) (pos F f₁) = p14
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    have hL : ((((p1 ⊕ₛ p2 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p5) ⊕ₛ p6 ⊕ₛ (p7 ⊕ₛ p8 ⊕ₛ p5)) ⊕ₛ p9 ⊕ₛ (p10 ⊕ₛ p11 ⊕ₛ p7))) =
              (p1 ⊕ₛ p2 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p6 ⊕ₛ p8 ⊕ₛ p9 ⊕ₛ p10 ⊕ₛ p11) := by
      have h : ((((p1 ⊕ₛ p2 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p5) ⊕ₛ p6 ⊕ₛ (p7 ⊕ₛ p8 ⊕ₛ p5)) ⊕ₛ p9 ⊕ₛ (p10 ⊕ₛ p11 ⊕ₛ p7))) =
               (p5 ⊕ₛ p5 ⊕ₛ p7 ⊕ₛ p7 ⊕ₛ (p1 ⊕ₛ p2 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p6 ⊕ₛ p8 ⊕ₛ p9 ⊕ₛ p10 ⊕ₛ p11)) := by ac_rfl
      rw [h, hcancel, hcancel]
    have hR : ((p12 ⊕ₛ p1 ⊕ₛ (p13 ⊕ₛ p14) ⊕ₛ p9 ⊕ₛ p6) ⊕ₛ (p12 ⊕ₛ p2 ⊕ₛ p13 ⊕ₛ p11 ⊕ₛ p8) ⊕ₛ p3 ⊕ₛ (p14 ⊕ₛ p4) ⊕ₛ p10) =
              (p1 ⊕ₛ p2 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p6 ⊕ₛ p8 ⊕ₛ p9 ⊕ₛ p10 ⊕ₛ p11) := by
      have h : ((p12 ⊕ₛ p1 ⊕ₛ (p13 ⊕ₛ p14) ⊕ₛ p9 ⊕ₛ p6) ⊕ₛ (p12 ⊕ₛ p2 ⊕ₛ p13 ⊕ₛ p11 ⊕ₛ p8) ⊕ₛ p3 ⊕ₛ (p14 ⊕ₛ p4) ⊕ₛ p10) =
               (p12 ⊕ₛ p12 ⊕ₛ p13 ⊕ₛ p13 ⊕ₛ p14 ⊕ₛ p14 ⊕ₛ
                (p1 ⊕ₛ p2 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p6 ⊕ₛ p8 ⊕ₛ p9 ⊕ₛ p10 ⊕ₛ p11)) := by ac_rfl
      rw [h, hcancel, hcancel, hcancel]
    exact hL.trans hR.symm

/-! ### Whiskering Position & Phase Laws -/

private theorem label_sh_plus (n : Nat) (x y : Label) :
    Label.sh n (Label.plus x y) = Label.plus (Label.sh n x) (Label.sh n y) := rfl

private theorem label_c_sh (n : Nat) (x y : Label) :
    Label.c (Label.sh n x) (Label.sh n y) = Label.c x y := by
  change x.run (fun i => y.run (fun j => decide (n + j < n + i))) = x.run (fun i => y.run (fun j => decide (j < i)))
  have h : (fun i => y.run (fun j => decide (n + j < n + i))) = (fun i => y.run (fun j => decide (j < i))) := by
    funext i; congr 1; funext j; exact decide_eq_decide.mpr Nat.add_lt_add_iff_left
  rw [h]

private theorem evalStep_reidx_list_local (k : Nat) (s : Bool) {y₁ y₂ : List A.Obj} (hy : y₁ = y₂) :
    evalStep A k s y₁ =
      reidxA A (congrArg (foldObj A) hy.symm) (congrArg (foldObj A) (congrArg (swapAt k) hy.symm))
        (evalStep A k s y₂) := by
  cases hy; rfl

theorem stepPos_whiskerL (w : Laws A F) (a : List A.Obj) (i : Nat) (s : Bool) (x : List A.Obj)
    (hx : x ≠ []) :
    stepPos F (a.length + i) s (a ++ x) = Label.sh a.length (stepPos F i s x) := by
  unfold stepPos
  rw [evalStep_append_left A a i s x hx, mapHom_reidxA F, w.left]
  cases F.mapHom (evalStep A i s x)
  · rfl
  · rfl

theorem stepPhase_whiskerL (w : Laws A F) (a : List A.Obj) (i : Nat) (s : Bool) (x : List A.Obj)
    (hx : x ≠ []) :
    stepPhase F (a.length + i) s (a ++ x) = stepPhase F i s x := by
  cases s with
  | false => rfl
  | true =>
    unfold stepPhase
    have hx' : swapAt i x ≠ [] := by
      intro h; have hlen := swapAt_length i x; rw [h] at hlen; cases x with | nil => exact hx rfl | cons _ _ => exact Nat.noConfusion hlen
    have hsw : swapAt (a.length + i) (a ++ x) = a ++ swapAt i x := swapAt_append_left a i x
    have hsub : ∀ {z₁ z₂ : List A.Obj} (hz : z₁ = z₂)
        (f : A.Hom (foldObj A (a ++ x)) (foldObj A z₁)),
        (F.mapCompHom (evalStep A (a.length + i) false z₁) f).1 =
        (F.mapCompHom (evalStep A (a.length + i) false z₂) (reidxA A rfl (congrArg (foldObj A) hz) f)).1 := by
      intro _ _ hz _; cases hz; rfl
    rw [hsub hsw (evalStep A (a.length + i) true (a ++ x)),
        evalStep_append_left A a i false (swapAt i x) hx',
        evalStep_append_left A a i true x hx,
        reidxA_trans, mapCompHom_reidxA F, w.cl]

theorem wordPos_whiskerL (w : Laws A F) (a : List A.Obj) (u : List Step) (x : List A.Obj) (hx : x ≠ []) :
    wordPos F (shiftWord a.length u) (a ++ x) = Label.sh a.length (wordPos F u x) := by
  induction u with
  | nil => rfl
  | cons g t ih =>
    have ht : applyWord t x ≠ [] := by
      intro h; have hlen := applyWord_length t x; rw [h] at hlen; cases x with | nil => exact hx rfl | cons _ _ => exact Nat.noConfusion hlen
    simp only [shiftWord_cons, wordPos, shiftStep]
    rw [applyWord_shift a t x, stepPos_whiskerL F w a g.1 g.2 (applyWord t x) ht, ih, ← label_sh_plus]

theorem wordPhase_whiskerL (w : Laws A F) (a : List A.Obj) (u : List Step) (x : List A.Obj) (hx : x ≠ []) :
    wordPhase F (shiftWord a.length u) (a ++ x) = wordPhase F u x := by
  induction u with
  | nil => rfl
  | cons g t ih =>
    have ht : applyWord t x ≠ [] := by
      intro h; have hlen := applyWord_length t x; rw [h] at hlen; cases x with | nil => exact hx rfl | cons _ _ => exact Nat.noConfusion hlen
    simp only [shiftWord_cons, wordPhase, shiftStep]
    have hsw := applyWord_shift a t x
    have hword_eval : evalWord A (shiftWord a.length t) (a ++ x) =
        reidxA A (foldObj_append A a x).symm
                 ((foldObj_append A a (applyWord t x)).symm.trans (congrArg (foldObj A) hsw).symm)
                 (A.whiskerL (foldObj A a) (evalWord A t x)) := by
      clear ih
      induction t with
      | nil =>
        change A.id₁ (foldObj A (a ++ x)) = reidxA A _ _ (A.whiskerL (foldObj A a) (A.id₁ (foldObj A x)))
        rw [show A.whiskerL (foldObj A a) (A.id₁ (foldObj A x)) = A.id₁ _ from A.G.whiskerL₂_id _ _, reidxA_id]
      | cons g' t' iht' =>
        have ht' : applyWord t' x ≠ [] := by
          intro h; have hlen := applyWord_length t' x; rw [h] at hlen; cases x with | nil => exact hx rfl | cons _ _ => exact Nat.noConfusion hlen
        simp only [shiftWord_cons, evalWord, shiftStep]
        rw [iht' ht' (applyWord_shift a t' x), evalStep_reidx_list_local (a.length + g'.1) g'.2 (applyWord_shift a t' x),
            evalStep_append_left A a g'.1 g'.2 (applyWord t' x) ht']
        erw [reidxA_trans, reidxA_comp]
        have hcomp : A.comp₁ (A.whiskerL (foldObj A a) (evalStep A g'.1 g'.2 (applyWord t' x)))
            (A.whiskerL (foldObj A a) (evalWord A t' x)) =
            A.whiskerL (foldObj A a) (A.comp₁ (evalStep A g'.1 g'.2 (applyWord t' x)) (evalWord A t' x)) :=
          (A.G.whiskerL₂_comp _ _ _).symm
        rw [hcomp]; rfl
    have hcomp : (F.mapCompHom (evalStep A (a.length + g.1) g.2 (applyWord (shiftWord a.length t) (a ++ x)))
        (evalWord A (shiftWord a.length t) (a ++ x))).1 =
        (F.mapCompHom (evalStep A g.1 g.2 (applyWord t x)) (evalWord A t x)).1 := by
      have hsub : ∀ {z₁ z₂ : List A.Obj} (hz : z₁ = z₂) (f : A.Hom (foldObj A (a ++ x)) (foldObj A z₁)),
          (F.mapCompHom (evalStep A (a.length + g.1) g.2 z₁) f).1 =
          (F.mapCompHom (evalStep A (a.length + g.1) g.2 z₂) (reidxA A rfl (congrArg (foldObj A) hz) f)).1 := by
        intro _ _ hz _; cases hz; rfl
      rw [hsub hsw (evalWord A (shiftWord a.length t) (a ++ x)),
          hword_eval, evalStep_append_left A a g.1 g.2 (applyWord t x) ht,
          reidxA_trans, mapCompHom_reidxA F, w.cl]
    rw [hcomp, hsw, stepPhase_whiskerL F w a g.1 g.2 (applyWord t x) ht, ih,
        stepPos_whiskerL F w a g.1 g.2 (applyWord t x) ht, wordPos_whiskerL F w a t x hx,
        label_c_sh]

theorem braidPos_whiskerL (w : Laws A F) (a : List A.Obj) {x y : List A.Obj} (b : Braid x y) :
    braidPos F (Braid.whiskerL a b) = Label.sh a.length (braidPos F b) := by
  cases x with
  | nil =>
    cases b with | mk bw bnf bv bt =>
    cases bw with
    | nil => rfl
    | cons g _ => exact False.elim (Nat.not_lt_zero _ (bv g (List.Mem.head _)))
  | cons u x' =>
    exact wordPos_whiskerL F w a b.word (u :: x') (List.cons_ne_nil u x')

theorem braidPhase_whiskerL (w : Laws A F) (a : List A.Obj) {x y : List A.Obj} (b : Braid x y) :
    braidPhase F (Braid.whiskerL a b) = braidPhase F b := by
  cases x with
  | nil =>
    cases b with | mk bw bnf bv bt =>
    cases bw with
    | nil => rfl
    | cons g _ => exact False.elim (Nat.not_lt_zero _ (bv g (List.Mem.head _)))
  | cons u x' =>
    exact wordPhase_whiskerL F w a b.word (u :: x') (List.cons_ne_nil u x')

theorem pos_whiskerL1 (w : Laws A F) (a : List A.Obj) {x y : List A.Obj} : (f : Hom1 A x y) →
    pos F (whiskerL1 A a f) = Label.sh a.length (pos F f)
  | .pure b => braidPos_whiskerL F w a b
  | .step b u rest => by
    change Label.plus (braidPos F (Braid.whiskerL a b)) (pos F (whiskerL1 A a rest)) =
           Label.sh a.length (Label.plus (braidPos F b) (pos F rest))
    rw [braidPos_whiskerL F w a b, pos_whiskerL1 w a rest, ← label_sh_plus]

theorem phase_whiskerL1 (w : Laws A F) (a : List A.Obj) {x y : List A.Obj} : (f : Hom1 A x y) →
    phase F (whiskerL1 A a f) = phase F f
  | .pure b => braidPhase_whiskerL F w a b
  | .step b u rest => by
    change (braidPhase F (Braid.whiskerL a b) ⊕ₛ phase F (whiskerL1 A a rest) ⊕ₛ
            Label.c (braidPos F (Braid.whiskerL a b)) (pos F (whiskerL1 A a rest)) ⊕ₛ
            (F.mapCompHom (evalB A (Braid.whiskerL a b))
              (A.comp₁ (reidxA A (foldObj_append A a _).symm (foldObj_append A a _).symm (A.whiskerL (foldObj A a) u))
                (eval A (whiskerL1 A a rest)))).1 ⊕ₛ
            (F.mapCompHom (reidxA A (foldObj_append A a _).symm (foldObj_append A a _).symm (A.whiskerL (foldObj A a) u))
              (eval A (whiskerL1 A a rest))).1) = _
    rw [braidPhase_whiskerL F w a b, phase_whiskerL1 w a rest,
        braidPos_whiskerL F w a b, pos_whiskerL1 F w a rest, label_c_sh,
        evalB_whiskerL A a b, eval_whiskerL A a rest, reidxA_comp]
    have h1 : (F.mapCompHom (reidxA A (foldObj_append A a _).symm (foldObj_append A a _).symm (A.whiskerL (foldObj A a) (evalB A b)))
        (reidxA A (foldObj_append A a _).symm (foldObj_append A a _).symm
          (A.comp₁ (A.whiskerL (foldObj A a) u) (A.whiskerL (foldObj A a) (eval A rest))))).1 =
        (F.mapCompHom (evalB A b) (A.comp₁ u (eval A rest))).1 := by
      rw [mapCompHom_reidxA F]
      have hcomp : A.comp₁ (A.whiskerL (foldObj A a) u) (A.whiskerL (foldObj A a) (eval A rest)) =
          A.whiskerL (foldObj A a) (A.comp₁ u (eval A rest)) :=
        (A.G.whiskerL₂_comp _ _ _).symm
      rw [hcomp]; exact w.cl _ _ _
    have h2 : (F.mapCompHom (reidxA A (foldObj_append A a _).symm (foldObj_append A a _).symm (A.whiskerL (foldObj A a) u))
        (reidxA A (foldObj_append A a _).symm (foldObj_append A a _).symm (A.whiskerL (foldObj A a) (eval A rest)))).1 =
        (F.mapCompHom u (eval A rest)).1 := by
      rw [mapCompHom_reidxA F]; exact w.cl _ _ _
    rw [h1, h2]; rfl

theorem stepPos_whiskerR (w : Laws A F) (i : Nat) (s : Bool) (x a : List A.Obj) (hi : i + 1 < x.length) :
    stepPos F i s (x ++ a) = stepPos F i s x := by
  unfold stepPos
  rw [evalStep_append_right A i s x a hi, mapHom_reidxA F, w.right]

theorem stepPhase_whiskerR (w : Laws A F) (i : Nat) (s : Bool) (x a : List A.Obj) (hi : i + 1 < x.length) :
    stepPhase F i s (x ++ a) = stepPhase F i s x := by
  cases s with
  | false => rfl
  | true =>
    unfold stepPhase
    have hi' : i + 1 < (swapAt i x).length := by rw [swapAt_length]; exact hi
    have hsw : swapAt i (x ++ a) = swapAt i x ++ a := swapAt_append_right x a hi
    have hsub : ∀ {z₁ z₂ : List A.Obj} (hz : z₁ = z₂)
        (f : A.Hom (foldObj A (x ++ a)) (foldObj A z₁)),
        (F.mapCompHom (evalStep A i false z₁) f).1 =
        (F.mapCompHom (evalStep A i false z₂) (reidxA A rfl (congrArg (foldObj A) hz) f)).1 := by
      intro _ _ hz _; cases hz; rfl
    rw [hsub hsw (evalStep A i true (x ++ a)),
        evalStep_append_right A i false (swapAt i x) a hi',
        evalStep_append_right A i true x a hi,
        reidxA_trans, mapCompHom_reidxA F, w.cr]

theorem wordPos_whiskerR (w : Laws A F) (u : List Step) (x a : List A.Obj)
    (hu : FreeBraid.Below (x.length - 1) u) :
    wordPos F u (x ++ a) = wordPos F u x := by
  induction u with
  | nil => rfl
  | cons g t ih =>
    have ht : FreeBraid.Below (x.length - 1) t := fun k hk => hu k (List.mem_cons_of_mem _ hk)
    have hg : g.1 + 1 < (applyWord t x).length := by
      have h1 := hu g (List.Mem.head _); rw [applyWord_length]; omega
    simp only [wordPos]
    rw [applyWord_right t x a ht, stepPos_whiskerR F w g.1 g.2 (applyWord t x) a hg, ih ht]

theorem wordPhase_whiskerR (w : Laws A F) (u : List Step) (x a : List A.Obj)
    (hu : FreeBraid.Below (x.length - 1) u) :
    wordPhase F u (x ++ a) = wordPhase F u x := by
  induction u with
  | nil => rfl
  | cons g t ih =>
    have ht : FreeBraid.Below (x.length - 1) t := fun k hk => hu k (List.mem_cons_of_mem _ hk)
    have hg : g.1 + 1 < (applyWord t x).length := by
      have h1 := hu g (List.Mem.head _); rw [applyWord_length]; omega
    simp only [wordPhase]
    have hsw := applyWord_right t x a ht
    have hword_eval : ∀ (s : List Step) (hs : FreeBraid.Below (x.length - 1) s),
        evalWord A s (x ++ a) =
        reidxA A (foldObj_append A x a).symm
                 ((foldObj_append A (applyWord s x) a).symm.trans (congrArg (foldObj A) (applyWord_right s x a hs)).symm)
                 (A.whiskerR (evalWord A s x) (foldObj A a)) := by
      intro s
      induction s with
      | nil =>
        intro _
        change A.id₁ (foldObj A (x ++ a)) = reidxA A _ _ (A.whiskerR (A.id₁ (foldObj A x)) (foldObj A a))
        rw [show A.whiskerR (A.id₁ (foldObj A x)) (foldObj A a) = A.id₁ _ from A.G.whiskerR₂_id _ _, reidxA_id]
      | cons g' t' iht' =>
        intro hs
        have ht' : FreeBraid.Below (x.length - 1) t' := fun k hk => hs k (List.mem_cons_of_mem _ hk)
        have hg' : g'.1 + 1 < (applyWord t' x).length := by
          have h1 := hs g' (List.Mem.head _); rw [applyWord_length]; omega
        simp only [evalWord]
        rw [iht' ht', evalStep_reidx_list_local g'.1 g'.2 (applyWord_right t' x a ht'),
            evalStep_append_right A g'.1 g'.2 (applyWord t' x) a hg']
        erw [reidxA_trans, reidxA_comp]
        have hcomp : A.comp₁ (A.whiskerR (evalStep A g'.1 g'.2 (applyWord t' x)) (foldObj A a))
            (A.whiskerR (evalWord A t' x) (foldObj A a)) =
            A.whiskerR (A.comp₁ (evalStep A g'.1 g'.2 (applyWord t' x)) (evalWord A t' x)) (foldObj A a) :=
          (A.G.whiskerR₂_comp _ _ _).symm
        rw [hcomp]; rfl
    have hcomp : (F.mapCompHom (evalStep A g.1 g.2 (applyWord t (x ++ a))) (evalWord A t (x ++ a))).1 =
        (F.mapCompHom (evalStep A g.1 g.2 (applyWord t x)) (evalWord A t x)).1 := by
      have hsub : ∀ {z₁ z₂ : List A.Obj} (hz : z₁ = z₂) (f : A.Hom (foldObj A (x ++ a)) (foldObj A z₁)),
          (F.mapCompHom (evalStep A g.1 g.2 z₁) f).1 =
          (F.mapCompHom (evalStep A g.1 g.2 z₂) (reidxA A rfl (congrArg (foldObj A) hz) f)).1 := by
        intro _ _ hz _; cases hz; rfl
      rw [hsub hsw (evalWord A t (x ++ a)),
          hword_eval t ht, evalStep_append_right A g.1 g.2 (applyWord t x) a hg,
          reidxA_trans, mapCompHom_reidxA F, w.cr]
    rw [hcomp, hsw, stepPhase_whiskerR F w g.1 g.2 (applyWord t x) a hg, ih ht,
        stepPos_whiskerR F w g.1 g.2 (applyWord t x) a hg, wordPos_whiskerR F w t x a ht]

theorem braidPos_whiskerR (w : Laws A F) {x y : List A.Obj} (b : Braid x y) (a : List A.Obj) :
    braidPos F (Braid.whiskerR b a) = braidPos F b :=
  wordPos_whiskerR F w b.word x a b.valid

theorem braidPhase_whiskerR (w : Laws A F) {x y : List A.Obj} (b : Braid x y) (a : List A.Obj) :
    braidPhase F (Braid.whiskerR b a) = braidPhase F b :=
  wordPhase_whiskerR F w b.word x a b.valid

theorem pos_whiskerR1 (w : Laws A F) {x y : List A.Obj} : (f : Hom1 A x y) → (a : List A.Obj) →
    pos F (whiskerR1 A f a) = pos F f
  | .pure b, a => braidPos_whiskerR F w b a
  | .step b u rest, a => by
    change Label.plus (braidPos F (Braid.whiskerR b a)) (pos F (whiskerR1 A rest a)) =
           Label.plus (braidPos F b) (pos F rest)
    rw [braidPos_whiskerR F w b a, pos_whiskerR1 w rest a]

theorem phase_whiskerR1 (w : Laws A F) {x y : List A.Obj} : (f : Hom1 A x y) → (a : List A.Obj) →
    phase F (whiskerR1 A f a) = phase F f
  | .pure b, a => braidPhase_whiskerR F w b a
  | .step b u rest, a => by
    change (braidPhase F (Braid.whiskerR b a) ⊕ₛ phase F (whiskerR1 A rest a) ⊕ₛ
            Label.c (braidPos F (Braid.whiskerR b a)) (pos F (whiskerR1 A rest a)) ⊕ₛ
            (F.mapCompHom (evalB A (Braid.whiskerR b a))
              (A.comp₁ (reidxA A (foldObj_append A _ a).symm (foldObj_append A _ a).symm (A.whiskerR u (foldObj A a)))
                (eval A (whiskerR1 A rest a)))).1 ⊕ₛ
            (F.mapCompHom (reidxA A (foldObj_append A _ a).symm (foldObj_append A _ a).symm (A.whiskerR u (foldObj A a)))
              (eval A (whiskerR1 A rest a))).1) = _
    rw [braidPhase_whiskerR F w b a, phase_whiskerR1 w rest a,
        braidPos_whiskerR F w b a, pos_whiskerR1 F w rest a,
        evalB_whiskerR A b a, eval_whiskerR A rest a, reidxA_comp]
    have h1 : (F.mapCompHom (reidxA A (foldObj_append A _ a).symm (foldObj_append A _ a).symm (A.whiskerR (evalB A b) (foldObj A a)))
        (reidxA A (foldObj_append A _ a).symm (foldObj_append A _ a).symm
          (A.comp₁ (A.whiskerR u (foldObj A a)) (A.whiskerR (eval A rest) (foldObj A a))))).1 =
        (F.mapCompHom (evalB A b) (A.comp₁ u (eval A rest))).1 := by
      rw [mapCompHom_reidxA F]
      have hcomp : A.comp₁ (A.whiskerR u (foldObj A a)) (A.whiskerR (eval A rest) (foldObj A a)) =
          A.whiskerR (A.comp₁ u (eval A rest)) (foldObj A a) :=
        (A.G.whiskerR₂_comp _ _ _).symm
      rw [hcomp, w.cr]
    have h2 : (F.mapCompHom (reidxA A (foldObj_append A _ a).symm (foldObj_append A _ a).symm (A.whiskerR u (foldObj A a)))
        (reidxA A (foldObj_append A _ a).symm (foldObj_append A _ a).symm (A.whiskerR (eval A rest) (foldObj A a)))).1 =
        (F.mapCompHom u (eval A rest)).1 := by
      rw [mapCompHom_reidxA F, w.cr]
    rw [h1, h2]; rfl

/-! ### Weight and Bound Properties of `braidPos` (for `mixed_sharp`) -/

theorem wordPos_below (u : List Step) (x : List A.Obj) (n : Nat) (hu : FreeBraid.Below n u) :
    Reduction.Resolution.Below (wordPos F u x) n := by
  induction u with
  | nil => intro _ _ _; rfl
  | cons g t ih =>
    have hg : g.1 < n := hu g (List.Mem.head _)
    have ht : FreeBraid.Below n t := fun k hk => hu k (List.mem_cons_of_mem _ hk)
    intro f₁ f₂ heq
    change (stepPos F g.1 g.2 (applyWord t x)).run f₁ ⊕ₛ (wordPos F t x).run f₁ =
           (stepPos F g.1 g.2 (applyWord t x)).run f₂ ⊕ₛ (wordPos F t x).run f₂
    rw [ih ht f₁ f₂ heq]
    unfold stepPos
    cases F.mapHom (evalStep A g.1 g.2 (applyWord t x))
    · rfl
    · exact congrArg (· ⊕ₛ _) (heq g.1 hg)

theorem braidPos_below {x y : List A.Obj} (b : Braid x y) :
    Reduction.Resolution.Below (braidPos F b) x.length :=
  wordPos_below F b.word x x.length (fun g hg => Nat.lt_of_lt_of_le (b.valid g hg) (Nat.sub_le _ _))

theorem wordPos_wt (u : List Step) (x : List A.Obj) :
    Label.wt (wordPos F u x) = F.mapHom (evalWord A u x) := by
  induction u with
  | nil => exact (mapHom_id F (foldObj A x)).symm
  | cons g t ih =>
    change (Label.wt (stepPos F g.1 g.2 (applyWord t x)) ⊕ₛ Label.wt (wordPos F t x)) =
           F.mapHom (A.comp₁ (evalStep A g.1 g.2 (applyWord t x)) (evalWord A t x))
    rw [mapHom_comp F, ih]
    unfold stepPos
    cases F.mapHom (evalStep A g.1 g.2 (applyWord t x)) <;> rfl

theorem braidPos_wt {x y : List A.Obj} (b : Braid x y) :
    Label.wt (braidPos F b) = F.mapHom (evalB A b) := by
  rw [evalB_eq_reidxA A b, mapHom_reidxA F]
  exact wordPos_wt F b.word x

end PathTracking

/-! ## 4A. `freeAltStrict2Cat` and `freeAltGrayCategory` (G1–G9) -/

section GrayConstruction
variable {A} {F : Read A}

private theorem mapHom2_vcomp {x y : A.Obj} {p q r : A.Hom x y}
    (v : A.Hom2 q r) (u : A.Hom2 p q) :
    (F.mapHom2 (A.vcomp v u)).1 = ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1) :=
  congrArg Subtype.val (F.map_vcomp v u)

/-- Direct normalized sign on `A.Hom2 (eval A p) (eval A q)` (avoids `Cell`/`Path.run` unfolding). -/
def fnorm (F : Read A) {x y : List A.Obj} {p q : Hom1 A x y}
    (u : A.Hom2 (eval A p) (eval A q)) : Bool :=
  (F.mapHom2 u).1 ⊕ₛ phase F p ⊕ₛ phase F q

theorem fnorm_inj (w : Laws A F) {x y : List A.Obj} {p q : Hom1 A x y}
    {u v : A.Hom2 (eval A p) (eval A q)} (h : fnorm F u = fnorm F v) : u = v :=
  norm_inj w (toPath F p) (toPath F q) h

@[simp] theorem fnorm_id {x y : List A.Obj} (p : Hom1 A x y) :
    fnorm F (A.id₂ (eval A p)) = false :=
  norm_id F (toPath F p)

@[simp] theorem fnorm_vcomp {x y : List A.Obj} {p q r : Hom1 A x y}
    (v : A.Hom2 (eval A q) (eval A r)) (u : A.Hom2 (eval A p) (eval A q)) :
    fnorm F (A.vcomp v u) = (fnorm F v ⊕ₛ fnorm F u) :=
  norm_v F (toPath F p) (toPath F q) (toPath F r) v u

/-- Horizontal composition on `A.Hom2 (eval A p) (eval A q)` conjugated by `eval_comp`. -/
def freeHcomp {x y z : List A.Obj} {g g' : Hom1 A y z} {f f' : Hom1 A x y}
    (v : A.Hom2 (eval A g) (eval A g')) (u : A.Hom2 (eval A f) (eval A f')) :
    A.Hom2 (eval A (comp1 A g f)) (eval A (comp1 A g' f')) :=
  A.vcomp (eval_comp A g' f').inv (A.vcomp (A.hcomp v u) (eval_comp A g f).hom)

theorem fnorm_freeHcomp (w : Laws A F) {x y z : List A.Obj} {g g' : Hom1 A y z} {f f' : Hom1 A x y}
    (v : A.Hom2 (eval A g) (eval A g')) (u : A.Hom2 (eval A f) (eval A f')) :
    fnorm F (freeHcomp v u) =
      (fnorm F v ⊕ₛ fnorm F u ⊕ₛ
       Label.c (pos F g) (pos F f) ⊕ₛ Label.c (pos F g') (pos F f')) := by
  unfold freeHcomp fnorm
  have hv1 : (F.mapHom2 (A.vcomp (eval_comp A g' f').inv (A.vcomp (A.hcomp v u) (eval_comp A g f).hom))).1 =
      ((F.mapHom2 (eval_comp A g' f').inv).1 ⊕ₛ (F.mapHom2 (A.hcomp v u)).1 ⊕ₛ (F.mapHom2 (eval_comp A g f).hom).1) := by
    rw [mapHom2_vcomp, mapHom2_vcomp]
  have hinv : (F.mapHom2 (eval_comp A g' f').inv).1 = (F.mapHom2 (eval_comp A g' f').hom).1 :=
    mapHom2_isoA_symm F (eval_comp A g' f')
  have hh : (F.mapHom2 (A.hcomp v u)).1 =
      ((F.mapCompHom (eval A g') (eval A f')).1 ⊕ₛ (F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1 ⊕ₛ
       (F.mapCompHom (eval A g) (eval A f)).1) := by
    have h := congrArg Subtype.val (F.mapComp_natural v u)
    change ((F.mapHom2 (A.hcomp v u)).1 ⊕ₛ (F.mapCompHom (eval A g) (eval A f)).1) =
           ((F.mapCompHom (eval A g') (eval A f')).1 ⊕ₛ ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1)) at h
    have h' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (eval A g) (eval A f)).1) h
    have h'' : (F.mapHom2 (A.hcomp v u)).1 =
        (((F.mapCompHom (eval A g') (eval A f')).1 ⊕ₛ ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1)) ⊕ₛ
          (F.mapCompHom (eval A g) (eval A f)).1) := by
      simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h'
    rw [h'']; simp only [Bool.xor_assoc]
  rw [hv1, hinv, hh, eval_comp_norm F w g f, eval_comp_norm F w g' f']
  generalize phase F (comp1 A g f) = p1
  generalize phase F (comp1 A g' f') = p2
  generalize phase F g = p3
  generalize phase F f = p4
  generalize phase F g' = p5
  generalize phase F f' = p6
  generalize Label.c (pos F g) (pos F f) = p7
  generalize Label.c (pos F g') (pos F f') = p8
  generalize (F.mapCompHom (eval A g) (eval A f)).1 = p9
  generalize (F.mapCompHom (eval A g') (eval A f')).1 = p10
  generalize (F.mapHom2 v).1 = p11
  generalize (F.mapHom2 u).1 = p12
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  have hL : (((p2 ⊕ₛ p5 ⊕ₛ p6 ⊕ₛ p8 ⊕ₛ p10) ⊕ₛ (p10 ⊕ₛ p11 ⊕ₛ p12 ⊕ₛ p9) ⊕ₛ (p1 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p7 ⊕ₛ p9)) ⊕ₛ p1 ⊕ₛ p2) =
            (p3 ⊕ₛ p4 ⊕ₛ p5 ⊕ₛ p6 ⊕ₛ p7 ⊕ₛ p8 ⊕ₛ p11 ⊕ₛ p12) := by
    have h : (((p2 ⊕ₛ p5 ⊕ₛ p6 ⊕ₛ p8 ⊕ₛ p10) ⊕ₛ (p10 ⊕ₛ p11 ⊕ₛ p12 ⊕ₛ p9) ⊕ₛ (p1 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p7 ⊕ₛ p9)) ⊕ₛ p1 ⊕ₛ p2) =
             (p1 ⊕ₛ p1 ⊕ₛ p2 ⊕ₛ p2 ⊕ₛ p9 ⊕ₛ p9 ⊕ₛ p10 ⊕ₛ p10 ⊕ₛ
              (p3 ⊕ₛ p4 ⊕ₛ p5 ⊕ₛ p6 ⊕ₛ p7 ⊕ₛ p8 ⊕ₛ p11 ⊕ₛ p12)) := by ac_rfl
    rw [h, hcancel, hcancel, hcancel, hcancel]
  have hR : ((p11 ⊕ₛ p3 ⊕ₛ p5) ⊕ₛ (p12 ⊕ₛ p4 ⊕ₛ p6) ⊕ₛ p7 ⊕ₛ p8) =
            (p3 ⊕ₛ p4 ⊕ₛ p5 ⊕ₛ p6 ⊕ₛ p7 ⊕ₛ p8 ⊕ₛ p11 ⊕ₛ p12) := by ac_rfl
  exact hL.trans hR.symm

private theorem deg_eq_hom2 {x y : List A.Obj} {p q : Hom1 A x y} (u : A.Hom2 (eval A p) (eval A q)) :
    F.mapHom (eval A p) = F.mapHom (eval A q) :=
  (F.mapHom2 u).2

private theorem norm_eq_zero {x y : List A.Obj} {p q : Hom1 A x y} (h : p = q) :
    norm F (toPath F p) (toPath F q) (A.hom2Cat.eqToHom₂ (congrArg (eval A) h)) = false := by
  cases h; exact norm_id F (toPath F p)

abbrev freeAltStrict2CatCore (w : Laws A F) : Strict2CatCore where
  Obj := List A.Obj
  Hom := Hom1 A
  Hom2 p q := A.Hom2 (eval A p) (eval A q)
  id₁ := id1 A
  comp₁ := comp1 A
  id_comp₁ := id_comp1 A
  comp₁_id := comp1_id A
  assoc₁ := assoc1 A
  id₂ p := A.id₂ (eval A p)
  vcomp := A.vcomp
  id_vcomp u := A.hom2Cat.id_vcomp u
  vcomp_id u := A.hom2Cat.vcomp_id u
  vcomp_assoc u v r := A.hom2Cat.vcomp_assoc u v r
  hcomp := freeHcomp
  hcomp_id g f := by
    apply fnorm_inj w
    rw [fnorm_freeHcomp w, fnorm_id, fnorm_id, fnorm_id]
    simp only [Bool.xor_self]
  interchange v' v u' u := by
    apply fnorm_inj w
    simp only [fnorm_vcomp, fnorm_freeHcomp w]
    generalize fnorm F v' = b1
    generalize fnorm F v = b2
    generalize fnorm F u' = b3
    generalize fnorm F u = b4
    generalize Label.c (pos F _) (pos F _) = c1
    generalize Label.c (pos F _) (pos F _) = c2
    generalize Label.c (pos F _) (pos F _) = c3
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    have h : ((b1 ⊕ₛ b3 ⊕ₛ c1 ⊕ₛ c2) ⊕ₛ (b2 ⊕ₛ b4 ⊕ₛ c3 ⊕ₛ c1)) =
             (c1 ⊕ₛ c1 ⊕ₛ ((b1 ⊕ₛ b2) ⊕ₛ (b3 ⊕ₛ b4) ⊕ₛ c3 ⊕ₛ c2)) := by ac_rfl
    rw [h, hcancel]

@[simp] theorem freeAltCore_eqToHom₂ (w : Laws A F) {x y : List A.Obj} {p q : Hom1 A x y} (e : p = q) :
    fnorm F ((freeAltStrict2CatCore w).eqToHom₂ e) = false := by
  cases e; exact fnorm_id p

@[simp] theorem pos_id1 (x : List A.Obj) : pos F (id1 A x) = Label.nil := rfl
@[simp] theorem phase_id1 (x : List A.Obj) : phase F (id1 A x) = false := rfl

@[simp] theorem freeAltCore_eqToHom₁_pos (w : Laws A F) {x y : List A.Obj} (e : x = y) :
    pos F ((freeAltStrict2CatCore w).eqToHom₁ e) = Label.nil := by
  cases e; rfl

@[simp] theorem freeAltCore_eqToHom₁_deg (w : Laws A F) {x y : List A.Obj} (e : x = y) :
    F.mapHom (eval A ((freeAltStrict2CatCore w).eqToHom₁ e)) = false := by
  cases e; exact mapHom_id F (foldObj A x)

abbrev freeAltStrict2Cat (w : Laws A F) : Strict2Cat where
  toStrict2CatCore := freeAltStrict2CatCore w
  id_hcomp u := by
    apply fnorm_inj w
    simp only [fnorm_vcomp, fnorm_freeHcomp w, fnorm_id, freeAltCore_eqToHom₂ w, pos_id1, Label.cz,
      Bool.false_xor, Bool.xor_false]
  hcomp_id_right u := by
    apply fnorm_inj w
    simp only [fnorm_vcomp, fnorm_freeHcomp w, fnorm_id, freeAltCore_eqToHom₂ w, pos_id1, Label.zc,
      Bool.false_xor, Bool.xor_false]
  hcomp_assoc u v r := by
    apply fnorm_inj w
    simp only [fnorm_vcomp, fnorm_freeHcomp w, freeAltCore_eqToHom₂ w, pos_comp1 F w, Label.cl, Label.cr,
      Bool.false_xor, Bool.xor_false]
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    ac_rfl

/-- Reindexing `A.Hom2` along equalities of 1-cells. -/
private def reidxHom2 {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {f g : A.Hom x₁ y₁} (u : A.Hom2 f g) :
    A.Hom2 (reidxA A hx hy f) (reidxA A hx hy g) := by
  cases hx; cases hy; exact u

private theorem mapHom2_reidxHom2 {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {f g : A.Hom x₁ y₁} (u : A.Hom2 f g) :
    (F.mapHom2 (reidxHom2 hx hy u)).1 = (F.mapHom2 u).1 := by
  cases hx; cases hy; rfl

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

theorem fnorm_freeWhiskerL2 (w : Laws A F) (a : List A.Obj) {x y : List A.Obj} {p q : Hom1 A x y}
    (u : A.Hom2 (eval A p) (eval A q)) :
    fnorm F (freeWhiskerL2 a u) = fnorm F u := by
  unfold freeWhiskerL2 fnorm
  rw [mapHom2_vcomp, mapHom2_vcomp, eqSign F, eqSign F, mapHom2_reidxHom2, w.wl,
      phase_whiskerL1 F w a p, phase_whiskerL1 F w a q]
  simp only [Bool.false_xor, Bool.xor_false]

theorem fnorm_freeWhiskerR2 (w : Laws A F) {x y : List A.Obj} {p q : Hom1 A x y}
    (u : A.Hom2 (eval A p) (eval A q)) (a : List A.Obj) :
    fnorm F (freeWhiskerR2 u a) = fnorm F u := by
  unfold freeWhiskerR2 fnorm
  rw [mapHom2_vcomp, mapHom2_vcomp, eqSign F, eqSign F, mapHom2_reidxHom2, w.wr,
      phase_whiskerR1 F w p a, phase_whiskerR1 F w q a]
  simp only [Bool.false_xor, Bool.xor_false]

/-! ### Strict 1-cell Whiskering Laws on `Hom1 A` for `GrayCore` -/

private theorem shiftWord_zero (u : List Step) : shiftWord 0 u = u := by
  induction u with
  | nil => rfl
  | cons g t ih =>
    simp only [shiftWord_cons, shiftStep, Nat.zero_add, ih]

private theorem shiftWord_add (m n : Nat) (u : List Step) :
    shiftWord (m + n) u = shiftWord m (shiftWord n u) := by
  induction u with
  | nil => rfl
  | cons g t ih =>
    simp only [shiftWord_cons, shiftStep, Nat.add_assoc, ih]

private theorem braid_whiskerL_nil {x y : List A.Obj} (b : Braid x y) :
    Braid.whiskerL [] b = b := by
  apply Braid.ext; exact shiftWord_zero b.word

private theorem reidxA_of_eqToHom₁ {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (f : A.Hom x₁ y₁) (g : A.Hom x₂ y₂)
    (h : A.comp₁ (A.hom2Cat.eqToHom₁ hy) f = A.comp₁ g (A.hom2Cat.eqToHom₁ hx)) :
    reidxA A hx hy f = g := by
  cases hx; cases hy
  have h1 : A.comp₁ (A.id₁ y₁) f = f := A.hom2Cat.id_comp₁ f
  have h2 : A.comp₁ g (A.id₁ x₁) = g := A.hom2Cat.comp₁_id g
  exact h1.symm.trans (h.trans h2)

private theorem reidx1_eq_conj (w : Laws A F) {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p : Hom1 A x₁ y₁) :
    comp1 A ((freeAltStrict2CatCore w).eqToHom₁ hy) p =
    comp1 A (reidx1 A hx hy p) ((freeAltStrict2CatCore w).eqToHom₁ hx) := by
  cases hx; cases hy
  exact (id_comp1 A p).trans (comp1_id A p).symm

private theorem reidx1_eq_conj_symm (w : Laws A F) {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p : Hom1 A x₂ y₂) :
    comp1 A ((freeAltStrict2CatCore w).eqToHom₁ hy) (reidx1 A hx.symm hy.symm p) =
    comp1 A p ((freeAltStrict2CatCore w).eqToHom₁ hx) := by
  cases hx; cases hy
  exact (id_comp1 A p).trans (comp1_id A p).symm

private theorem whiskerL1_nil {x y : List A.Obj} : (p : Hom1 A x y) →
    whiskerL1 A [] p = p
  | .pure b => congrArg Hom1.pure (braid_whiskerL_nil b)
  | .step b u rest => by
    change Hom1.step (Braid.whiskerL [] b)
      (reidxA A (foldObj_append A [] _).symm (foldObj_append A [] _).symm (A.whiskerL A.unit u))
      (whiskerL1 A [] rest) = Hom1.step b u rest
    have hu : reidxA A (foldObj_append A [] _).symm (foldObj_append A [] _).symm (A.whiskerL A.unit u) = u := by
      apply reidxA_of_eqToHom₁
      have h := A.G.id_whiskerL₂ u
      exact h
    rw [braid_whiskerL_nil, hu, whiskerL1_nil rest]

private theorem whiskerR1_nil {x y : List A.Obj} : (p : Hom1 A x y) →
    whiskerR1 A p [] = reidx1 A (List.append_nil x).symm (List.append_nil y).symm p
  | .pure b => by
    have hsub : ∀ {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (b₁ : Braid x₁ y₁) (b₂ : Braid x₂ y₂),
        b₁.word = b₂.word → Hom1.pure b₁ = reidx1 A hx.symm hy.symm (Hom1.pure b₂) := by
      intro _ _ _ _ hx hy b₁ b₂ hw; cases hx; cases hy; exact congrArg Hom1.pure (Braid.ext hw)
    exact hsub (List.append_nil x) (List.append_nil y) (Braid.whiskerR b []) b rfl
  | .step b u rest => by
    have hsub : ∀ {x₀ x₀' x₁ x₂ y₁ y₂ z₁ z₂ : List A.Obj}
        (hx0 : x₀ = x₀') (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
        (b₁ : Braid y₁ z₁) (b₂ : Braid y₂ z₂)
        (u₁ : A.Hom (foldObj A x₁) (foldObj A y₁)) (u₂ : A.Hom (foldObj A x₂) (foldObj A y₂))
        (r₁ : Hom1 A x₀ x₁) (r₂ : Hom1 A x₀' x₂),
        b₁.word = b₂.word →
        reidxA A (congrArg (foldObj A) hx) (congrArg (foldObj A) hy) u₁ = u₂ →
        r₁ = reidx1 A hx0.symm hx.symm r₂ →
        Hom1.step b₁ u₁ r₁ = reidx1 A hx0.symm hz.symm (Hom1.step b₂ u₂ r₂) := by
      intro _ _ _ _ _ _ _ _ hx0 hx hy hz b₁ b₂ u₁ u₂ r₁ r₂ hbw hu hr
      cases hx0; cases hx; cases hy; cases hz
      have hb : b₁ = b₂ := Braid.ext hbw
      cases hb; cases hu; rw [hr]; rfl
    apply hsub (List.append_nil x) (List.append_nil _) (List.append_nil _) (List.append_nil y) _ _ _ _ _ _ rfl _ (whiskerR1_nil rest)
    rw [reidxA_trans]
    apply reidxA_of_eqToHom₁
    exact A.G.whiskerR_id₂ u

private theorem whiskerL1_append (a b : List A.Obj) {x y : List A.Obj} : (p : Hom1 A x y) →
    whiskerL1 A (a ++ b) p =
      reidx1 A (List.append_assoc a b x).symm (List.append_assoc a b y).symm
        (whiskerL1 A a (whiskerL1 A b p))
  | .pure br => by
    have hsub : ∀ {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₂ = x₁) (hy : y₂ = y₁)
        (b₁ : Braid x₁ y₁) (b₂ : Braid x₂ y₂),
        b₁.word = b₂.word → Hom1.pure b₁ = reidx1 A hx hy (Hom1.pure b₂) := by
      intro _ _ _ _ hx hy b₁ b₂ hw; cases hx; cases hy; exact congrArg Hom1.pure (Braid.ext hw)
    apply hsub (List.append_assoc a b x).symm (List.append_assoc a b y).symm
    change shiftWord (a ++ b).length br.word = shiftWord a.length (shiftWord b.length br.word)
    rw [List.length_append, shiftWord_add]
  | .step br u rest => by
    have hsub : ∀ {x₀ x₀' x₁ x₂ y₁ y₂ z₁ z₂ : List A.Obj}
        (hx0 : x₀' = x₀) (hx : x₂ = x₁) (hy : y₂ = y₁) (hz : z₂ = z₁)
        (b₁ : Braid y₁ z₁) (b₂ : Braid y₂ z₂)
        (u₁ : A.Hom (foldObj A x₁) (foldObj A y₁)) (u₂ : A.Hom (foldObj A x₂) (foldObj A y₂))
        (r₁ : Hom1 A x₀ x₁) (r₂ : Hom1 A x₀' x₂),
        b₁.word = b₂.word →
        u₁ = reidxA A (congrArg (foldObj A) hx) (congrArg (foldObj A) hy) u₂ →
        r₁ = reidx1 A hx0 hx r₂ →
        Hom1.step b₁ u₁ r₁ = reidx1 A hx0 hz (Hom1.step b₂ u₂ r₂) := by
      intro _ _ _ _ _ _ _ _ hx0 hx hy hz b₁ b₂ u₁ u₂ r₁ r₂ hbw hu hr
      cases hx0; cases hx; cases hy; cases hz
      have hb : b₁ = b₂ := Braid.ext hbw
      cases hb; rw [hu, hr]; rfl
    apply hsub (List.append_assoc a b x).symm (List.append_assoc a b _).symm (List.append_assoc a b _).symm (List.append_assoc a b y).symm
      _ _ _ _ _ _ (by change shiftWord (a ++ b).length br.word = shiftWord a.length (shiftWord b.length br.word); rw [List.length_append, shiftWord_add]) _ (whiskerL1_append a b rest)
    rw [reidxA_whiskerL, reidxA_trans, reidxA_trans]
    have h1 : reidxA A (A.G.assoc₁ (foldObj A a) (foldObj A b) _) (A.G.assoc₁ (foldObj A a) (foldObj A b) _)
        (A.whiskerL (A.tensor (foldObj A a) (foldObj A b)) u) =
        A.whiskerL (foldObj A a) (A.whiskerL (foldObj A b) u) :=
      reidxA_of_eqToHom₁ _ _ _ _ (A.G.comp_whiskerL₂ (foldObj A a) (foldObj A b) u)
    have h2 : A.whiskerL (foldObj A (a ++ b)) u =
        reidxA A (congrArg (fun z => A.tensor z _) (foldObj_append A a b).symm)
                 (congrArg (fun z => A.tensor z _) (foldObj_append A a b).symm)
                 (A.whiskerL (A.tensor (foldObj A a) (foldObj A b)) u) := by
      have hsub2 : ∀ {w₁ w₂ : A.Obj} (hw : w₁ = w₂),
          A.whiskerL w₂ u = reidxA A (congrArg (fun z => A.tensor z _) hw) (congrArg (fun z => A.tensor z _) hw) (A.whiskerL w₁ u) := by
        intro _ _ hw; cases hw; rfl
      exact hsub2 (foldObj_append A a b).symm
    rw [h2, reidxA_trans, ← h1, reidxA_trans]

private theorem whiskerR1_append {x y : List A.Obj} : (p : Hom1 A x y) → (a b : List A.Obj) →
    whiskerR1 A (whiskerR1 A p a) b =
      reidx1 A (List.append_assoc x a b).symm (List.append_assoc y a b).symm
        (whiskerR1 A p (a ++ b))
  | .pure br, a, b => by
    have hsub : ∀ {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₂ = x₁) (hy : y₂ = y₁)
        (b₁ : Braid x₁ y₁) (b₂ : Braid x₂ y₂),
        b₁.word = b₂.word → Hom1.pure b₁ = reidx1 A hx hy (Hom1.pure b₂) := by
      intro _ _ _ _ hx hy b₁ b₂ hw; cases hx; cases hy; exact congrArg Hom1.pure (Braid.ext hw)
    exact hsub (List.append_assoc x a b).symm (List.append_assoc y a b).symm _ _ rfl
  | .step br u rest, a, b => by
    have hsub : ∀ {x₀ x₀' x₁ x₂ y₁ y₂ z₁ z₂ : List A.Obj}
        (hx0 : x₀' = x₀) (hx : x₂ = x₁) (hy : y₂ = y₁) (hz : z₂ = z₁)
        (b₁ : Braid y₁ z₁) (b₂ : Braid y₂ z₂)
        (u₁ : A.Hom (foldObj A x₁) (foldObj A y₁)) (u₂ : A.Hom (foldObj A x₂) (foldObj A y₂))
        (r₁ : Hom1 A x₀ x₁) (r₂ : Hom1 A x₀' x₂),
        b₁.word = b₂.word →
        u₁ = reidxA A (congrArg (foldObj A) hx) (congrArg (foldObj A) hy) u₂ →
        r₁ = reidx1 A hx0 hx r₂ →
        Hom1.step b₁ u₁ r₁ = reidx1 A hx0 hz (Hom1.step b₂ u₂ r₂) := by
      intro _ _ _ _ _ _ _ _ hx0 hx hy hz b₁ b₂ u₁ u₂ r₁ r₂ hbw hu hr
      cases hx0; cases hx; cases hy; cases hz
      have hb : b₁ = b₂ := Braid.ext hbw
      cases hb; rw [hu, hr]; rfl
    apply hsub (List.append_assoc x a b).symm (List.append_assoc _ a b).symm (List.append_assoc _ a b).symm (List.append_assoc y a b).symm
      _ _ _ _ _ _ rfl _ (whiskerR1_append rest a b)
    rw [reidxA_whiskerR, reidxA_trans, reidxA_trans]
    have h1 : reidxA A (A.G.assoc₁ _ (foldObj A a) (foldObj A b)) (A.G.assoc₁ _ (foldObj A a) (foldObj A b))
        (A.whiskerR (A.whiskerR u (foldObj A a)) (foldObj A b)) =
        A.whiskerR u (A.tensor (foldObj A a) (foldObj A b)) :=
      reidxA_of_eqToHom₁ _ _ _ _ (A.G.whiskerR_comp₂ u (foldObj A a) (foldObj A b))
    have h2 : A.whiskerR u (foldObj A (a ++ b)) =
        reidxA A (congrArg (A.tensor _) (foldObj_append A a b).symm)
                 (congrArg (A.tensor _) (foldObj_append A a b).symm)
                 (A.whiskerR u (A.tensor (foldObj A a) (foldObj A b))) := by
      have hsub2 : ∀ {w₁ w₂ : A.Obj} (hw : w₁ = w₂),
          A.whiskerR u w₂ = reidxA A (congrArg (A.tensor _) hw) (congrArg (A.tensor _) hw) (A.whiskerR u w₁) := by
        intro _ _ hw; cases hw; rfl
      exact hsub2 (foldObj_append A a b).symm
    rw [h2, reidxA_trans, ← h1, reidxA_trans]

private theorem whisker_mid1 (a : List A.Obj) {x y : List A.Obj} : (p : Hom1 A x y) → (b : List A.Obj) →
    whiskerR1 A (whiskerL1 A a p) b =
      reidx1 A (List.append_assoc a x b).symm (List.append_assoc a y b).symm
        (whiskerL1 A a (whiskerR1 A p b))
  | .pure br, b => by
    have hsub : ∀ {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₂ = x₁) (hy : y₂ = y₁)
        (b₁ : Braid x₁ y₁) (b₂ : Braid x₂ y₂),
        b₁.word = b₂.word → Hom1.pure b₁ = reidx1 A hx hy (Hom1.pure b₂) := by
      intro _ _ _ _ hx hy b₁ b₂ hw; cases hx; cases hy; exact congrArg Hom1.pure (Braid.ext hw)
    exact hsub (List.append_assoc a x b).symm (List.append_assoc a y b).symm _ _ rfl
  | .step br u rest, b => by
    have hsub : ∀ {x₀ x₀' x₁ x₂ y₁ y₂ z₁ z₂ : List A.Obj}
        (hx0 : x₀' = x₀) (hx : x₂ = x₁) (hy : y₂ = y₁) (hz : z₂ = z₁)
        (b₁ : Braid y₁ z₁) (b₂ : Braid y₂ z₂)
        (u₁ : A.Hom (foldObj A x₁) (foldObj A y₁)) (u₂ : A.Hom (foldObj A x₂) (foldObj A y₂))
        (r₁ : Hom1 A x₀ x₁) (r₂ : Hom1 A x₀' x₂),
        b₁.word = b₂.word →
        u₁ = reidxA A (congrArg (foldObj A) hx) (congrArg (foldObj A) hy) u₂ →
        r₁ = reidx1 A hx0 hx r₂ →
        Hom1.step b₁ u₁ r₁ = reidx1 A hx0 hz (Hom1.step b₂ u₂ r₂) := by
      intro _ _ _ _ _ _ _ _ hx0 hx hy hz b₁ b₂ u₁ u₂ r₁ r₂ hbw hu hr
      cases hx0; cases hx; cases hy; cases hz
      have hb : b₁ = b₂ := Braid.ext hbw
      cases hb; rw [hu, hr]; rfl
    apply hsub (List.append_assoc a x b).symm (List.append_assoc a _ b).symm (List.append_assoc a _ b).symm (List.append_assoc a y b).symm
      _ _ _ _ _ _ rfl _ (whisker_mid1 a rest b)
    rw [reidxA_whiskerR, reidxA_whiskerL, reidxA_trans, reidxA_trans]
    have h1 : reidxA A (A.G.assoc₁ (foldObj A a) _ (foldObj A b)) (A.G.assoc₁ (foldObj A a) _ (foldObj A b))
        (A.whiskerR (A.whiskerL (foldObj A a) u) (foldObj A b)) =
        A.whiskerL (foldObj A a) (A.whiskerR u (foldObj A b)) :=
      reidxA_of_eqToHom₁ _ _ _ _ (A.G.whisker_mid₂ (foldObj A a) u (foldObj A b))
    rw [← h1, reidxA_trans, reidxA_trans]

abbrev freeAltGrayCore (w : Laws A F) : GrayCore where
  Obj := Unit
  hom _ _ := freeAltStrict2Cat w
  id₁ _ := []
  comp₁ := List.append
  id_comp₁ _ := rfl
  comp₁_id x := List.append_nil x
  assoc₁ x y z := List.append_assoc x y z
  whiskerL₂ := fun {_ _ _} a {_ _} p => whiskerL1 A a p
  whiskerL₂_id _ _ := congrArg Hom1.pure (Braid.ext rfl)
  whiskerL₂_comp := fun {_ _ _} a {_ _ _} g f => whiskerL1_comp A a g f
  whiskerL₃ := fun {_ _ _} a {_ _ _ _} u => freeWhiskerL2 a u
  whiskerL₃_id := by
    intros; apply fnorm_inj w
    rw [fnorm_freeWhiskerL2 w, fnorm_id, fnorm_id]
  whiskerL₃_vcomp := by
    intros; apply fnorm_inj w
    rw [fnorm_freeWhiskerL2 w, fnorm_vcomp, fnorm_vcomp, fnorm_freeWhiskerL2 w, fnorm_freeWhiskerL2 w]
  whiskerL₃_hcomp := by
    intros; apply fnorm_inj w
    simp only [Strict2Cat.eqToHom₂, fnorm_vcomp, freeAltCore_eqToHom₂ w, fnorm_freeWhiskerL2 w,
      fnorm_freeHcomp w, pos_whiskerL1 F w, label_c_sh, Bool.false_xor, Bool.xor_false]
  whiskerR₂ := fun {_ _ _ _ _} p a => whiskerR1 A p a
  whiskerR₂_id _ _ := congrArg Hom1.pure (Braid.ext rfl)
  whiskerR₂_comp g f a := whiskerR1_comp A g f a
  whiskerR₃ := fun {_ _ _ _ _ _ _} u a => freeWhiskerR2 u a
  whiskerR₃_id := by
    intros; apply fnorm_inj w
    rw [fnorm_freeWhiskerR2 w, fnorm_id, fnorm_id]
  whiskerR₃_vcomp := by
    intros; apply fnorm_inj w
    rw [fnorm_freeWhiskerR2 w, fnorm_vcomp, fnorm_vcomp, fnorm_freeWhiskerR2 w, fnorm_freeWhiskerR2 w]
  whiskerR₃_hcomp := by
    intros; apply fnorm_inj w
    simp only [Strict2Cat.eqToHom₂, fnorm_vcomp, freeAltCore_eqToHom₂ w, fnorm_freeWhiskerR2 w,
      fnorm_freeHcomp w, pos_whiskerR1 F w, Bool.false_xor, Bool.xor_false]
  id_whiskerL₂ := by
    intro _ _ _ _ p
    rw [whiskerL1_nil]
    exact (id_comp1 A p).trans (comp1_id A p).symm
  whiskerR_id₂ := by
    intro _ _ _ _ p
    rw [whiskerR1_nil]
    exact reidx1_eq_conj_symm w (List.append_nil _) (List.append_nil _) p
  comp_whiskerL₂ := by
    intro _ _ _ _ a b _ _ p
    change comp1 A ((freeAltStrict2CatCore w).eqToHom₁ _) (whiskerL1 A (a ++ b) p) = _
    rw [whiskerL1_append]
    exact reidx1_eq_conj_symm w (List.append_assoc a b _) (List.append_assoc a b _) _
  whiskerR_comp₂ := by
    intro _ _ _ _ _ _ p a b
    change comp1 A ((freeAltStrict2CatCore w).eqToHom₁ _) (whiskerR1 A (whiskerR1 A p a) b) =
           comp1 A (whiskerR1 A p (a ++ b)) ((freeAltStrict2CatCore w).eqToHom₁ _)
    rw [whiskerR1_append]
    exact reidx1_eq_conj_symm w (List.append_assoc _ a b) (List.append_assoc _ a b) _
  whisker_mid₂ := by
    intro _ _ _ _ a _ _ p b
    change comp1 A ((freeAltStrict2CatCore w).eqToHom₁ _) (whiskerR1 A (whiskerL1 A a p) b) =
           comp1 A (whiskerL1 A a (whiskerR1 A p b)) ((freeAltStrict2CatCore w).eqToHom₁ _)
    rw [whisker_mid1]
    exact reidx1_eq_conj_symm w (List.append_assoc a _ b) (List.append_assoc a _ b) _
  id_whiskerL₃ := by
    intros; apply fnorm_inj w
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, fnorm_vcomp, fnorm_freeHcomp w, fnorm_id, freeAltCore_eqToHom₂ w,
      fnorm_freeWhiskerL2 w, freeAltCore_eqToHom₁_pos w, Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
  whiskerR_id₃ := by
    intros; apply fnorm_inj w
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, fnorm_vcomp, fnorm_freeHcomp w, fnorm_id, freeAltCore_eqToHom₂ w,
      fnorm_freeWhiskerR2 w, freeAltCore_eqToHom₁_pos w, Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
  comp_whiskerL₃ := by
    intros; apply fnorm_inj w
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, fnorm_vcomp, fnorm_freeHcomp w, fnorm_id, freeAltCore_eqToHom₂ w,
      fnorm_freeWhiskerL2 w, freeAltCore_eqToHom₁_pos w, Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
  whiskerR_comp₃ := by
    intros; apply fnorm_inj w
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, fnorm_vcomp, fnorm_freeHcomp w, fnorm_id, freeAltCore_eqToHom₂ w,
      fnorm_freeWhiskerR2 w, freeAltCore_eqToHom₁_pos w, Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
  whisker_mid₃ := by
    intros; apply fnorm_inj w
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, fnorm_vcomp, fnorm_freeHcomp w, fnorm_id, freeAltCore_eqToHom₂ w,
      fnorm_freeWhiskerL2 w, fnorm_freeWhiskerR2 w, freeAltCore_eqToHom₁_pos w,
      Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]

/-- Gray interchanger in `FreeAlt(A)`, conjugated from `A.inter` via `eval_comp` and strict whiskering. -/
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

/-- Exact normalized sign of `freeInter β α`. -/
theorem fnorm_freeInter (w : Laws A F) {g g' d e : List A.Obj} (β : Hom1 A g g') (α : Hom1 A d e) :
    fnorm F (freeInter β α) =
      ((F.mapHom (eval A β) && F.mapHom (eval A α)) ⊕ₛ
       Label.c (pos F β) (Label.sh g.length (pos F α)) ⊕ₛ
       Label.c (Label.sh g'.length (pos F α)) (pos F β)) := by
  unfold freeInter fnorm
  dsimp only
  have hinv_sign : (F.mapHom2 (eval_comp A (whiskerL1 A g' α) (whiskerR1 A β d)).inv).1 =
      (F.mapHom2 (eval_comp A (whiskerL1 A g' α) (whiskerR1 A β d)).hom).1 :=
    mapHom2_isoA_symm F (eval_comp A (whiskerL1 A g' α) (whiskerR1 A β d))
  rw [mapHom2_vcomp, mapHom2_vcomp, mapHom2_vcomp, mapHom2_vcomp, hinv_sign,
      eqSign F, eqSign F, mapHom2_reidxHom2,
      eval_comp_norm F w (whiskerL1 A g' α) (whiskerR1 A β d),
      eval_comp_norm F w (whiskerR1 A β e) (whiskerL1 A g α),
      pos_whiskerL1 F w, pos_whiskerL1 F w, pos_whiskerR1 F w, pos_whiskerR1 F w,
      phase_whiskerL1 F w, phase_whiskerL1 F w, phase_whiskerR1 F w, phase_whiskerR1 F w]
  have hc1 : (F.mapCompHom (eval A (whiskerR1 A β e)) (eval A (whiskerL1 A g α))).1 =
      (F.mapCompHom (A.whiskerR (eval A β) (foldObj A e)) (A.whiskerL (foldObj A g) (eval A α))).1 := by
    rw [eval_whiskerR, eval_whiskerL, mapCompHom_reidxA F]
  have hc2 : (F.mapCompHom (eval A (whiskerL1 A g' α)) (eval A (whiskerR1 A β d))).1 =
      (F.mapCompHom (A.whiskerL (foldObj A g') (eval A α)) (A.whiskerR (eval A β) (foldObj A d))).1 := by
    rw [eval_whiskerL, eval_whiskerR, mapCompHom_reidxA F]
  erw [hc1, hc2]
  have hsw := w.swap (eval A β) (eval A α)
  have hsw' : (F.mapHom2 (A.inter (eval A β) (eval A α))).1 =
      ((F.mapHom (eval A β) && F.mapHom (eval A α)) ⊕ₛ
       (F.mapCompHom (A.whiskerR (eval A β) (foldObj A e)) (A.whiskerL (foldObj A g) (eval A α))).1 ⊕ₛ
       (F.mapCompHom (A.whiskerL (foldObj A g') (eval A α)) (A.whiskerR (eval A β) (foldObj A d))).1) := by
    have h := congrArg (fun b => b ⊕ₛ
      ((F.mapCompHom (A.whiskerR (eval A β) (foldObj A e)) (A.whiskerL (foldObj A g) (eval A α))).1 ⊕ₛ
       (F.mapCompHom (A.whiskerL (foldObj A g') (eval A α)) (A.whiskerR (eval A β) (foldObj A d))).1)) hsw
    simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h
  rw [hsw']
  simp only [Bool.false_xor]
  generalize phase F (comp1 A (whiskerL1 A g' α) (whiskerR1 A β d)) = p1
  generalize phase F (comp1 A (whiskerR1 A β e) (whiskerL1 A g α)) = p2
  generalize phase F α = p3
  generalize phase F β = p4
  generalize Label.c (Label.sh g'.length (pos F α)) (pos F β) = p5
  generalize Label.c (pos F β) (Label.sh g.length (pos F α)) = p6
  generalize (F.mapCompHom (A.whiskerL (foldObj A g') (eval A α)) (A.whiskerR (eval A β) (foldObj A d))).1 = p7
  generalize (F.mapCompHom (A.whiskerR (eval A β) (foldObj A e)) (A.whiskerL (foldObj A g) (eval A α))).1 = p8
  generalize (F.mapHom (eval A β) && F.mapHom (eval A α)) = p9
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  have h : (((p1 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p5 ⊕ₛ p7) ⊕ₛ (p9 ⊕ₛ p8 ⊕ₛ p7) ⊕ₛ (p2 ⊕ₛ p4 ⊕ₛ p3 ⊕ₛ p6 ⊕ₛ p8)) ⊕ₛ p2 ⊕ₛ p1) =
           (p1 ⊕ₛ p1 ⊕ₛ p2 ⊕ₛ p2 ⊕ₛ p3 ⊕ₛ p3 ⊕ₛ p4 ⊕ₛ p4 ⊕ₛ p7 ⊕ₛ p7 ⊕ₛ p8 ⊕ₛ p8 ⊕ₛ (p9 ⊕ₛ p6 ⊕ₛ p5)) := by ac_rfl
  rw [h, hcancel, hcancel, hcancel, hcancel, hcancel, hcancel]

theorem fnorm_freeInterInv {g g' d e : List A.Obj} (β : Hom1 A g g') (α : Hom1 A d e) :
    fnorm F (freeInterInv β α) = fnorm F (freeInter β α) := by
  have hinvA : (F.mapHom2 (A.G.interInv (eval A β) (eval A α))).1 =
      (F.mapHom2 (A.inter (eval A β) (eval A α))).1 := by
    have h := congrArg (fun u => (F.mapHom2 u).1) (A.G.inter_inv_comp (eval A β) (eval A α))
    rw [mapHom2_vcomp] at h
    have hid : (F.mapHom2 (A.id₂ (A.comp₁ (A.whiskerR (eval A β) (foldObj A e)) (A.whiskerL (foldObj A g) (eval A α))))).1 = false :=
      congrArg Subtype.val (F.map_id₂ _)
    change _ = (F.mapHom2 (A.id₂ _)).1 at h
    rw [hid] at h
    cases h1 : (F.mapHom2 (A.G.interInv (eval A β) (eval A α))).1 <;>
      cases h2 : (F.mapHom2 (A.inter (eval A β) (eval A α))).1 <;> simp_all
  have hinv1 : (F.mapHom2 (eval_comp A (whiskerR1 A β e) (whiskerL1 A g α)).inv).1 =
      (F.mapHom2 (eval_comp A (whiskerR1 A β e) (whiskerL1 A g α)).hom).1 :=
    mapHom2_isoA_symm F _
  have hinv2 : (F.mapHom2 (eval_comp A (whiskerL1 A g' α) (whiskerR1 A β d)).inv).1 =
      (F.mapHom2 (eval_comp A (whiskerL1 A g' α) (whiskerR1 A β d)).hom).1 :=
    mapHom2_isoA_symm F _
  unfold freeInterInv freeInter fnorm
  dsimp only
  rw [mapHom2_vcomp, mapHom2_vcomp, mapHom2_vcomp, mapHom2_vcomp,
      mapHom2_vcomp, mapHom2_vcomp, mapHom2_vcomp, mapHom2_vcomp,
      hinv1, hinv2,
      eqSign F, eqSign F, eqSign F, eqSign F,
      mapHom2_reidxHom2, mapHom2_reidxHom2, hinvA]
  simp only [Bool.false_xor]
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  ac_rfl

private theorem bool_and_xor_l (a b c : Bool) : ((a ⊕ₛ b) && c) = ((a && c) ⊕ₛ (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_and_xor_r (a b c : Bool) : (a && (b ⊕ₛ c)) = ((a && b) ⊕ₛ (a && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem deg_comp1 {x y z : List A.Obj} (g : Hom1 A y z) (f : Hom1 A x y) :
    F.mapHom (eval A (comp1 A g f)) = (F.mapHom (eval A g) ⊕ₛ F.mapHom (eval A f)) := by
  have h1 := (F.mapHom2 (eval_comp A g f).hom).2
  have h2 := (F.mapCompHom (eval A g) (eval A f)).2
  exact h1.trans h2.symm

private theorem deg_whiskerL1 (w : Laws A F) (a : List A.Obj) {x y : List A.Obj} (f : Hom1 A x y) :
    F.mapHom (eval A (whiskerL1 A a f)) = F.mapHom (eval A f) := by
  rw [eval_whiskerL A a f, mapHom_reidxA F, w.left]

private theorem deg_whiskerR1 (w : Laws A F) {x y : List A.Obj} (f : Hom1 A x y) (a : List A.Obj) :
    F.mapHom (eval A (whiskerR1 A f a)) = F.mapHom (eval A f) := by
  rw [eval_whiskerR A f a, mapHom_reidxA F, w.right]

private theorem list_len_append (a b : List A.Obj) :
    (List.append a b).length = a.length + b.length := List.length_append

/-- **Full Quotient-Free Gray-Category `freeAltGrayCategory w : GrayCategory`:**
all 9 Gray axioms (G1–G9) verified constructively with zero `Classical.choice`! -/
abbrev freeAltGrayCategory (w : Laws A F) : GrayCategory where
  toGrayCore := freeAltGrayCore w
  inter := fun {_ _ _ _ _ _ _} β α => freeInter β α
  interInv := fun {_ _ _ _ _ _ _} β α => freeInterInv β α
  inter_inv_comp β α := by
    apply fnorm_inj w
    rw [fnorm_vcomp, fnorm_freeInterInv, fnorm_id, Bool.xor_self]
  inter_comp_inv β α := by
    apply fnorm_inj w
    rw [fnorm_vcomp, fnorm_freeInterInv, fnorm_id, Bool.xor_self]
  inter_natural Ψ Φ := by
    apply fnorm_inj w
    simp only [fnorm_vcomp, fnorm_freeHcomp w, fnorm_freeWhiskerL2 w, fnorm_freeWhiskerR2 w, fnorm_freeInter w,
      pos_whiskerL1 F w, pos_whiskerR1 F w, deg_eq_hom2 Ψ, deg_eq_hom2 Φ]
    generalize fnorm F Ψ = b1
    generalize fnorm F Φ = b2
    generalize (F.mapHom (eval A _) && F.mapHom (eval A _)) = d
    generalize Label.c (pos F _) (Label.sh _ (pos F _)) = c1
    generalize Label.c (pos F _) (Label.sh _ (pos F _)) = c2
    generalize Label.c (Label.sh _ (pos F _)) (pos F _) = c3
    generalize Label.c (Label.sh _ (pos F _)) (pos F _) = c4
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    have hL : ((d ⊕ₛ c2 ⊕ₛ c4) ⊕ₛ (b1 ⊕ₛ b2 ⊕ₛ c1 ⊕ₛ c2)) = (c2 ⊕ₛ c2 ⊕ₛ (b1 ⊕ₛ b2 ⊕ₛ d ⊕ₛ c1 ⊕ₛ c4)) := by ac_rfl
    have hR : ((b2 ⊕ₛ b1 ⊕ₛ c3 ⊕ₛ c4) ⊕ₛ (d ⊕ₛ c1 ⊕ₛ c3)) = (c3 ⊕ₛ c3 ⊕ₛ (b1 ⊕ₛ b2 ⊕ₛ d ⊕ₛ c1 ⊕ₛ c4)) := by ac_rfl
    rw [hL, hR, hcancel, hcancel]
  inter_id_left := by
    intros; apply fnorm_inj w
    simp only [Strict2Cat.eqToHom₂, fnorm_vcomp, freeAltCore_eqToHom₂ w, fnorm_freeInter w,
      pos_id1, Label.cz, Label.zc]
    have hid : ∀ x : List A.Obj, F.mapHom (eval A (id1 A x)) = false :=
      fun x => mapHom_id F (foldObj A x)
    rw [hid]; simp only [Bool.false_and, Bool.false_xor]
  inter_id_right := by
    intros; apply fnorm_inj w
    simp only [Strict2Cat.eqToHom₂, fnorm_vcomp, freeAltCore_eqToHom₂ w, fnorm_freeInter w,
      pos_id1, Label.shnil, Label.cz, Label.zc]
    have hid : ∀ x : List A.Obj, F.mapHom (eval A (id1 A x)) = false :=
      fun x => mapHom_id F (foldObj A x)
    rw [hid]; simp only [Bool.and_false, Bool.false_xor]
  inter_comp_left β₂ β₁ α := by
    apply fnorm_inj w
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, GrayCore.interSrc, GrayCore.interTgt,
      fnorm_vcomp, fnorm_freeHcomp w, fnorm_id, freeAltCore_eqToHom₂ w, fnorm_freeInter w,
      pos_comp1 F w, pos_whiskerL1 F w, pos_whiskerR1 F w, deg_comp1, bool_and_xor_l,
      Label.cl, Label.cr, Bool.false_xor, Bool.xor_false]
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    generalize (F.mapHom (eval A β₂) && F.mapHom (eval A α)) = d2
    generalize (F.mapHom (eval A β₁) && F.mapHom (eval A α)) = d1
    generalize Label.c (pos F β₂) (Label.sh _ (pos F α)) = a1
    generalize Label.c (pos F β₁) (Label.sh _ (pos F α)) = a2
    generalize Label.c (Label.sh _ (pos F α)) (pos F β₂) = a3
    generalize Label.c (Label.sh _ (pos F α)) (pos F β₁) = a4
    generalize Label.c (pos F β₂) (pos F β₁) = a5
    generalize Label.c (pos F β₂) (Label.sh _ (pos F α)) = a6
    generalize Label.c (Label.sh _ (pos F α)) (pos F β₁) = a7
    have hR : (((d2 ⊕ₛ a6 ⊕ₛ a3) ⊕ₛ (a5 ⊕ₛ a7) ⊕ₛ a4 ⊕ₛ a5) ⊕ₛ (d1 ⊕ₛ a2 ⊕ₛ a7) ⊕ₛ (a5 ⊕ₛ a1) ⊕ₛ a6 ⊕ₛ a5) =
              (a5 ⊕ₛ a5 ⊕ₛ a5 ⊕ₛ a5 ⊕ₛ a6 ⊕ₛ a6 ⊕ₛ a7 ⊕ₛ a7 ⊕ₛ (d2 ⊕ₛ d1 ⊕ₛ a1 ⊕ₛ a2 ⊕ₛ a3 ⊕ₛ a4)) := by ac_rfl
    have hL : ((d2 ⊕ₛ d1) ⊕ₛ (a1 ⊕ₛ a2) ⊕ₛ (a3 ⊕ₛ a4)) = (d2 ⊕ₛ d1 ⊕ₛ a1 ⊕ₛ a2 ⊕ₛ a3 ⊕ₛ a4) := by ac_rfl
    rw [hL, hR, hcancel, hcancel, hcancel, hcancel]
  inter_comp_right β α₂ α₁ := by
    apply fnorm_inj w
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, GrayCore.interSrc, GrayCore.interTgt,
      fnorm_vcomp, fnorm_freeHcomp w, fnorm_id, freeAltCore_eqToHom₂ w, fnorm_freeInter w,
      pos_comp1 F w, pos_whiskerL1 F w, pos_whiskerR1 F w, deg_comp1, bool_and_xor_r,
      label_sh_plus, label_c_sh, Label.cl, Label.cr, Bool.false_xor, Bool.xor_false]
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    generalize (F.mapHom (eval A β) && F.mapHom (eval A α₂)) = d2
    generalize (F.mapHom (eval A β) && F.mapHom (eval A α₁)) = d1
    generalize Label.c (pos F β) (Label.sh _ (pos F α₂)) = a1
    generalize Label.c (pos F β) (Label.sh _ (pos F α₁)) = a2
    generalize Label.c (Label.sh _ (pos F α₂)) (pos F β) = a3
    generalize Label.c (Label.sh _ (pos F α₁)) (pos F β) = a4
    generalize Label.c (pos F α₂) (pos F α₁) = a5
    generalize Label.c (Label.sh _ (pos F α₂)) (Label.sh _ (pos F α₁)) = a6
    have hR : (((d1 ⊕ₛ a2 ⊕ₛ a4) ⊕ₛ (a3 ⊕ₛ a6) ⊕ₛ a5 ⊕ₛ a3) ⊕ₛ (d2 ⊕ₛ a1 ⊕ₛ a3) ⊕ₛ (a2 ⊕ₛ a5) ⊕ₛ a6 ⊕ₛ a2) =
              (a2 ⊕ₛ a2 ⊕ₛ a3 ⊕ₛ a3 ⊕ₛ a5 ⊕ₛ a5 ⊕ₛ a6 ⊕ₛ a6 ⊕ₛ (d2 ⊕ₛ d1 ⊕ₛ a1 ⊕ₛ a2 ⊕ₛ a3 ⊕ₛ a4)) := by ac_rfl
    have hL : ((d2 ⊕ₛ d1) ⊕ₛ (a1 ⊕ₛ a2) ⊕ₛ (a3 ⊕ₛ a4)) = (d2 ⊕ₛ d1 ⊕ₛ a1 ⊕ₛ a2 ⊕ₛ a3 ⊕ₛ a4) := by ac_rfl
    rw [hL, hR, hcancel, hcancel, hcancel, hcancel]
  inter_whiskerL := by
    intros; apply fnorm_inj w
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, GrayCore.eqToHom₂, fnorm_vcomp, fnorm_freeHcomp w, fnorm_id,
      freeAltCore_eqToHom₂ w, fnorm_freeInter w, fnorm_freeWhiskerL2 w,
      freeAltCore_eqToHom₁_pos w, pos_whiskerL1 F w, deg_whiskerL1 w,
      list_len_append, Label.shadd, label_c_sh, Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
  inter_whiskerR := by
    intros; apply fnorm_inj w
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, GrayCore.eqToHom₂, fnorm_vcomp, fnorm_freeHcomp w, fnorm_id,
      freeAltCore_eqToHom₂ w, fnorm_freeInter w, fnorm_freeWhiskerR2 w,
      freeAltCore_eqToHom₁_pos w, pos_whiskerR1 F w, deg_whiskerR1 w,
      Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
  inter_whiskerMid := by
    intros; apply fnorm_inj w
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, GrayCore.eqToHom₂, fnorm_vcomp, fnorm_freeHcomp w, fnorm_id,
      freeAltCore_eqToHom₂ w, fnorm_freeInter w,
      freeAltCore_eqToHom₁_pos w, pos_whiskerL1 F w, pos_whiskerR1 F w,
      deg_whiskerL1 w, deg_whiskerR1 w, list_len_append, ← Label.shadd,
      Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]

abbrev freeAltGrayMonoid (w : Laws A F) : GrayMonoid := ⟨freeAltGrayCategory w, ()⟩

end GrayConstruction

/-! ## 4B. Choice-Free `evalR_iso`, `freeAltBraidedGrayMonoid`, and `freeAltCrans4Tas` -/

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

/-- Naturality modification `freeMove₁ u y` in `FreeAlt(A)`, conjugated from `A.move₁`. -/
def freeMove₁ {x x' : List A.Obj} (u : Hom1 A x x') (y : List A.Obj) :
    IsoA A (eval A (comp1 A (freeR A x' y) (whiskerR1 A u y)))
           (eval A (comp1 A (whiskerL1 A y u) (freeR A x y))) := by
  have e1 := eval_comp A (freeR A x' y) (whiskerR1 A u y)
  have e2 : IsoA A
      (A.comp₁ (eval A (freeR A x' y)) (eval A (whiskerR1 A u y)))
      (reidxA A (foldObj_append A x y).symm (foldObj_append A y x').symm
        (A.comp₁ (A.R (foldObj A x') (foldObj A y)) (A.whiskerR (eval A u) (foldObj A y)))) := by
    refine isoA_trans A (isoA_whiskerR₁ A (evalR_iso x' y) (eval A (whiskerR1 A u y))) ?_
    exact isoA_eq A (by rw [eval_whiskerR, reidxA_comp])
  have e3 : IsoA A
      (reidxA A (foldObj_append A x y).symm (foldObj_append A y x').symm
        (A.comp₁ (A.R (foldObj A x') (foldObj A y)) (A.whiskerR (eval A u) (foldObj A y))))
      (reidxA A (foldObj_append A x y).symm (foldObj_append A y x').symm
        (A.comp₁ (A.whiskerL (foldObj A y) (eval A u)) (A.R (foldObj A x) (foldObj A y)))) :=
    isoA_reidx A (foldObj_append A x y).symm (foldObj_append A y x').symm
      { hom := (A.move₁ (eval A u) (foldObj A y)).hom
        inv := (A.move₁ (eval A u) (foldObj A y)).inv
        inv_hom := (A.move₁ _ _).inv_hom
        hom_inv := (A.move₁ _ _).hom_inv }
  have e4 : IsoA A
      (reidxA A (foldObj_append A x y).symm (foldObj_append A y x').symm
        (A.comp₁ (A.whiskerL (foldObj A y) (eval A u)) (A.R (foldObj A x) (foldObj A y))))
      (A.comp₁ (eval A (whiskerL1 A y u)) (eval A (freeR A x y))) := by
    refine isoA_trans A (isoA_eq A ?_) (isoA_whiskerL₁ A (eval A (whiskerL1 A y u)) (isoA_symm A (evalR_iso x y)))
    rw [eval_whiskerL, reidxA_comp]
  have e5 := isoA_symm A (eval_comp A (whiskerL1 A y u) (freeR A x y))
  exact isoA_trans A e1 (isoA_trans A e2 (isoA_trans A e3 (isoA_trans A e4 e5)))

/-- Naturality modification `freeMove₂ x v` in `FreeAlt(A)`, conjugated from `A.move₂`. -/
def freeMove₂ (x : List A.Obj) {y y' : List A.Obj} (v : Hom1 A y y') :
    IsoA A (eval A (comp1 A (freeR A x y') (whiskerL1 A x v)))
           (eval A (comp1 A (whiskerR1 A v x) (freeR A x y))) := by
  have e1 := eval_comp A (freeR A x y') (whiskerL1 A x v)
  have e2 : IsoA A
      (A.comp₁ (eval A (freeR A x y')) (eval A (whiskerL1 A x v)))
      (reidxA A (foldObj_append A x y).symm (foldObj_append A y' x).symm
        (A.comp₁ (A.R (foldObj A x) (foldObj A y')) (A.whiskerL (foldObj A x) (eval A v)))) := by
    refine isoA_trans A (isoA_whiskerR₁ A (evalR_iso x y') (eval A (whiskerL1 A x v))) ?_
    exact isoA_eq A (by rw [eval_whiskerL, reidxA_comp])
  have e3 : IsoA A
      (reidxA A (foldObj_append A x y).symm (foldObj_append A y' x).symm
        (A.comp₁ (A.R (foldObj A x) (foldObj A y')) (A.whiskerL (foldObj A x) (eval A v))))
      (reidxA A (foldObj_append A x y).symm (foldObj_append A y' x).symm
        (A.comp₁ (A.whiskerR (eval A v) (foldObj A x)) (A.R (foldObj A x) (foldObj A y)))) :=
    isoA_reidx A (foldObj_append A x y).symm (foldObj_append A y' x).symm
      { hom := (A.move₂ (foldObj A x) (eval A v)).hom
        inv := (A.move₂ (foldObj A x) (eval A v)).inv
        inv_hom := (A.move₂ _ _).inv_hom
        hom_inv := (A.move₂ _ _).hom_inv }
  have e4 : IsoA A
      (reidxA A (foldObj_append A x y).symm (foldObj_append A y' x).symm
        (A.comp₁ (A.whiskerR (eval A v) (foldObj A x)) (A.R (foldObj A x) (foldObj A y))))
      (A.comp₁ (eval A (whiskerR1 A v x)) (eval A (freeR A x y))) := by
    refine isoA_trans A (isoA_eq A ?_) (isoA_whiskerL₁ A (eval A (whiskerR1 A v x)) (isoA_symm A (evalR_iso x y)))
    rw [eval_whiskerR, reidxA_comp]
  have e5 := isoA_symm A (eval_comp A (whiskerR1 A v x) (freeR A x y))
  exact isoA_trans A e1 (isoA_trans A e2 (isoA_trans A e3 (isoA_trans A e4 e5)))

section BraidedAxioms
variable {F : Read A} (w : Laws A F)

/-- Auxiliary sign discrepancy `δ(x, y)` of `evalR_iso x y` (cancels in all `move` axioms). -/
def rDelta (F : Read A) (x y : List A.Obj) : Bool :=
  (F.mapHom2 (evalR_iso (A := A) x y).hom).1 ⊕ₛ braidPhase F (Braid.R x y)

/-- Normalized sign of `A.move₁ u y` in `A`. -/
def aMove1Sign (F : Read A) {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj) : Bool :=
  (F.mapHom2 (A.move₁ u y).hom).1 ⊕ₛ
  (F.mapCompHom (A.R x' y) (A.whiskerR u y)).1 ⊕ₛ
  (F.mapCompHom (A.whiskerL y u) (A.R x y)).1

/-- Normalized sign of `A.move₂ x v` in `A`. -/
def aMove2Sign (F : Read A) (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') : Bool :=
  (F.mapHom2 (A.move₂ x v).hom).1 ⊕ₛ
  (F.mapCompHom (A.R x y') (A.whiskerL x v)).1 ⊕ₛ
  (F.mapCompHom (A.whiskerR v x) (A.R x y)).1

theorem fnorm_freeMove₁ (w : Laws A F) {x x' : List A.Obj} (u : Hom1 A x x') (y : List A.Obj) :
    fnorm F (freeMove₁ u y).hom =
      (aMove1Sign F (eval A u) (foldObj A y) ⊕ₛ
       rDelta F x' y ⊕ₛ rDelta F x y ⊕ₛ
       Label.c (braidPos F (Braid.R x' y)) (pos F u) ⊕ₛ
       Label.c (Label.sh y.length (pos F u)) (braidPos F (Braid.R x y))) := by
  unfold freeMove₁ fnorm aMove1Sign rDelta
  dsimp only
  simp only [mapHom2_isoA_trans, mapHom2_isoA_eq, mapHom2_isoA_reidx, mapHom2_isoA_whiskerL₁]
  rw [mapHom2_isoA_symm F (eval_comp A (whiskerL1 A y u) (freeR A x y))]
  erw [mapHom2_isoA_symm F (evalR_iso x y)]
  rw [eval_comp_norm F w (freeR A x' y) (whiskerR1 A u y),
      eval_comp_norm F w (whiskerL1 A y u) (freeR A x y),
      pos_whiskerL1 F w, pos_whiskerR1 F w, phase_whiskerL1 F w, phase_whiskerR1 F w]
  have hc1 : (F.mapCompHom (reidxA A (foldObj_append A x' y).symm (foldObj_append A y x').symm
      (A.R (foldObj A x') (foldObj A y))) (eval A (whiskerR1 A u y))).1 =
      (F.mapCompHom (A.R (foldObj A x') (foldObj A y)) (A.whiskerR (eval A u) (foldObj A y))).1 := by
    rw [eval_whiskerR, mapCompHom_reidxA F]
  have hc2 : (F.mapCompHom (eval A (whiskerL1 A y u))
      (reidxA A (foldObj_append A x y).symm (foldObj_append A y x).symm
        (A.R (foldObj A x) (foldObj A y)))).1 =
      (F.mapCompHom (A.whiskerL (foldObj A y) (eval A u)) (A.R (foldObj A x) (foldObj A y))).1 := by
    rw [eval_whiskerL, mapCompHom_reidxA F]
  dsimp only [freeR, pos, phase, eval]
  simp only [mapHom2_isoA_trans, mapHom2_isoA_whiskerR₁, mapHom2_isoA_eq]
  rw [← hc1, ← hc2]
  simp only [Bool.false_xor, Bool.xor_false]
  generalize phase F (comp1 A (whiskerL1 A y u) (Hom1.pure (Braid.R x y))) = p1
  generalize phase F (comp1 A (Hom1.pure (Braid.R x' y)) (whiskerR1 A u y)) = p2
  generalize phase F u = p3
  generalize braidPhase F (Braid.R x y) = p4
  generalize braidPhase F (Braid.R x' y) = p5
  generalize Label.c (Label.sh y.length (pos F u)) (braidPos F (Braid.R x y)) = p6
  generalize Label.c (braidPos F (Braid.R x' y)) (pos F u) = p7
  generalize (F.mapCompHom (eval A (whiskerL1 A y u)) (evalB A (Braid.R x y))).1 = p8
  generalize (F.mapCompHom (evalB A (Braid.R x' y)) (eval A (whiskerR1 A u y))).1 = p9
  generalize (F.mapHom2 (evalR_iso x y).hom).1 = p10
  generalize (F.mapHom2 (evalR_iso x' y).hom).1 = p11
  generalize (F.mapHom2 (A.move₁ (eval A u) (foldObj A y)).hom).1 = p12
  generalize (F.mapCompHom (reidxA A (foldObj_append A x' y).symm (foldObj_append A y x').symm (A.R (foldObj A x') (foldObj A y))) (eval A (whiskerR1 A u y))).1 = p13
  generalize (F.mapCompHom (eval A (whiskerL1 A y u)) (reidxA A (foldObj_append A x y).symm (foldObj_append A y x).symm (A.R (foldObj A x) (foldObj A y)))).1 = p14
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  refine Eq.trans (by ac_rfl : _ = (p1 ⊕ₛ p1 ⊕ₛ p2 ⊕ₛ p2 ⊕ₛ p3 ⊕ₛ p3 ⊕ₛ p8 ⊕ₛ p8 ⊕ₛ p9 ⊕ₛ p9 ⊕ₛ
    ((p12 ⊕ₛ p13 ⊕ₛ p14) ⊕ₛ (p11 ⊕ₛ p5) ⊕ₛ (p10 ⊕ₛ p4) ⊕ₛ p7 ⊕ₛ p6))) ?_
  repeat rw [hcancel]

theorem fnorm_freeMove₂ (w : Laws A F) (x : List A.Obj) {y y' : List A.Obj} (v : Hom1 A y y') :
    fnorm F (freeMove₂ x v).hom =
      (aMove2Sign F (foldObj A x) (eval A v) ⊕ₛ
       rDelta F x y' ⊕ₛ rDelta F x y ⊕ₛ
       Label.c (braidPos F (Braid.R x y')) (Label.sh x.length (pos F v)) ⊕ₛ
       Label.c (pos F v) (braidPos F (Braid.R x y))) := by
  unfold freeMove₂ fnorm aMove2Sign rDelta
  dsimp only
  simp only [mapHom2_isoA_trans, mapHom2_isoA_eq, mapHom2_isoA_reidx, mapHom2_isoA_whiskerL₁]
  rw [mapHom2_isoA_symm F (eval_comp A (whiskerR1 A v x) (freeR A x y))]
  erw [mapHom2_isoA_symm F (evalR_iso x y)]
  rw [eval_comp_norm F w (freeR A x y') (whiskerL1 A x v),
      eval_comp_norm F w (whiskerR1 A v x) (freeR A x y),
      pos_whiskerL1 F w, pos_whiskerR1 F w, phase_whiskerL1 F w, phase_whiskerR1 F w]
  have hc1 : (F.mapCompHom (reidxA A (foldObj_append A x y').symm (foldObj_append A y' x).symm
      (A.R (foldObj A x) (foldObj A y'))) (eval A (whiskerL1 A x v))).1 =
      (F.mapCompHom (A.R (foldObj A x) (foldObj A y')) (A.whiskerL (foldObj A x) (eval A v))).1 := by
    rw [eval_whiskerL, mapCompHom_reidxA F]
  have hc2 : (F.mapCompHom (eval A (whiskerR1 A v x))
      (reidxA A (foldObj_append A x y).symm (foldObj_append A y x).symm
        (A.R (foldObj A x) (foldObj A y)))).1 =
      (F.mapCompHom (A.whiskerR (eval A v) (foldObj A x)) (A.R (foldObj A x) (foldObj A y))).1 := by
    rw [eval_whiskerR, mapCompHom_reidxA F]
  dsimp only [freeR, pos, phase, eval]
  simp only [mapHom2_isoA_trans, mapHom2_isoA_whiskerR₁, mapHom2_isoA_eq]
  rw [← hc1, ← hc2]
  simp only [Bool.false_xor, Bool.xor_false]
  generalize phase F (comp1 A (whiskerR1 A v x) (Hom1.pure (Braid.R x y))) = p1
  generalize phase F (comp1 A (Hom1.pure (Braid.R x y')) (whiskerL1 A x v)) = p2
  generalize phase F v = p3
  generalize braidPhase F (Braid.R x y) = p4
  generalize braidPhase F (Braid.R x y') = p5
  generalize Label.c (pos F v) (braidPos F (Braid.R x y)) = p6
  generalize Label.c (braidPos F (Braid.R x y')) (Label.sh x.length (pos F v)) = p7
  generalize (F.mapCompHom (eval A (whiskerR1 A v x)) (evalB A (Braid.R x y))).1 = p8
  generalize (F.mapCompHom (evalB A (Braid.R x y')) (eval A (whiskerL1 A x v))).1 = p9
  generalize (F.mapHom2 (evalR_iso x y).hom).1 = p10
  generalize (F.mapHom2 (evalR_iso x y').hom).1 = p11
  generalize (F.mapHom2 (A.move₂ (foldObj A x) (eval A v)).hom).1 = p12
  generalize (F.mapCompHom (reidxA A (foldObj_append A x y').symm (foldObj_append A y' x).symm (A.R (foldObj A x) (foldObj A y'))) (eval A (whiskerL1 A x v))).1 = p13
  generalize (F.mapCompHom (eval A (whiskerR1 A v x)) (reidxA A (foldObj_append A x y).symm (foldObj_append A y x).symm (A.R (foldObj A x) (foldObj A y)))).1 = p14
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  refine Eq.trans (by ac_rfl : _ = (p1 ⊕ₛ p1 ⊕ₛ p2 ⊕ₛ p2 ⊕ₛ p3 ⊕ₛ p3 ⊕ₛ p8 ⊕ₛ p8 ⊕ₛ p9 ⊕ₛ p9 ⊕ₛ
    ((p12 ⊕ₛ p13 ⊕ₛ p14) ⊕ₛ (p11 ⊕ₛ p5) ⊕ₛ (p10 ⊕ₛ p4) ⊕ₛ p7 ⊕ₛ p6))) ?_
  repeat rw [hcancel]

private theorem aMove1Sign_nat (w : Laws A F) {x x' : A.Obj} {u₁ u₂ : A.Hom x x'} (α : A.Hom2 u₁ u₂) (y : A.Obj) :
    aMove1Sign F u₂ y = aMove1Sign F u₁ y := by
  have hnat := congrArg (fun t => (F.mapHom2 t).1) (A.move₁_nat2 α y)
  rw [mapHom2_vcomp, mapHom2_vcomp] at hnat
  have h1 : (F.mapHom2 (A.whiskerR₁ (A.whiskerL2 y α) (A.R x y))).1 =
      ((F.mapHom2 α).1 ⊕ₛ (F.mapCompHom (A.whiskerL y u₁) (A.R x y)).1 ⊕ₛ (F.mapCompHom (A.whiskerL y u₂) (A.R x y)).1) := by
    have hn := congrArg Subtype.val (F.mapComp_natural (A.whiskerL2 y α) (A.id₂ (A.R x y)))
    have hid : (F.mapHom2 (A.id₂ (A.R x y))).1 = false := congrArg Subtype.val (F.map_id₂ _)
    change ((F.mapHom2 (A.whiskerR₁ (A.whiskerL2 y α) (A.R x y))).1 ⊕ₛ (F.mapCompHom (A.whiskerL y u₁) (A.R x y)).1) =
           ((F.mapCompHom (A.whiskerL y u₂) (A.R x y)).1 ⊕ₛ ((F.mapHom2 (A.whiskerL2 y α)).1 ⊕ₛ (F.mapHom2 (A.id₂ (A.R x y))).1)) at hn
    rw [w.wl, hid, Bool.xor_false] at hn
    have hn' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (A.whiskerL y u₁) (A.R x y)).1) hn
    have hn'' : (F.mapHom2 (A.whiskerR₁ (A.whiskerL2 y α) (A.R x y))).1 =
        (((F.mapCompHom (A.whiskerL y u₂) (A.R x y)).1 ⊕ₛ (F.mapHom2 α).1) ⊕ₛ (F.mapCompHom (A.whiskerL y u₁) (A.R x y)).1) := by
      simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hn'
    rw [hn'']; haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩; haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩; ac_rfl
  have h2 : (F.mapHom2 (A.whiskerL₁ (A.R x' y) (A.whiskerR2 α y))).1 =
      ((F.mapHom2 α).1 ⊕ₛ (F.mapCompHom (A.R x' y) (A.whiskerR u₁ y)).1 ⊕ₛ (F.mapCompHom (A.R x' y) (A.whiskerR u₂ y)).1) := by
    have hn := congrArg Subtype.val (F.mapComp_natural (A.id₂ (A.R x' y)) (A.whiskerR2 α y))
    have hid : (F.mapHom2 (A.id₂ (A.R x' y))).1 = false := congrArg Subtype.val (F.map_id₂ _)
    change ((F.mapHom2 (A.whiskerL₁ (A.R x' y) (A.whiskerR2 α y))).1 ⊕ₛ (F.mapCompHom (A.R x' y) (A.whiskerR u₁ y)).1) =
           ((F.mapCompHom (A.R x' y) (A.whiskerR u₂ y)).1 ⊕ₛ ((F.mapHom2 (A.id₂ (A.R x' y))).1 ⊕ₛ (F.mapHom2 (A.whiskerR2 α y)).1)) at hn
    rw [w.wr, hid, Bool.false_xor] at hn
    have hn' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (A.R x' y) (A.whiskerR u₁ y)).1) hn
    have hn'' : (F.mapHom2 (A.whiskerL₁ (A.R x' y) (A.whiskerR2 α y))).1 =
        (((F.mapCompHom (A.R x' y) (A.whiskerR u₂ y)).1 ⊕ₛ (F.mapHom2 α).1) ⊕ₛ (F.mapCompHom (A.R x' y) (A.whiskerR u₁ y)).1) := by
      simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hn'
    rw [hn'']; haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩; haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩; ac_rfl
  rw [h1, h2] at hnat
  unfold aMove1Sign
  generalize (F.mapHom2 (A.move₁ u₂ y).hom).1 = m2 at hnat ⊢
  generalize (F.mapHom2 (A.move₁ u₁ y).hom).1 = m1 at hnat ⊢
  generalize (F.mapHom2 α).1 = a at hnat ⊢
  generalize (F.mapCompHom (A.R x' y) (A.whiskerR u₁ y)).1 = c1 at hnat ⊢
  generalize (F.mapCompHom (A.R x' y) (A.whiskerR u₂ y)).1 = c2 at hnat ⊢
  generalize (F.mapCompHom (A.whiskerL y u₁) (A.R x y)).1 = d1 at hnat ⊢
  generalize (F.mapCompHom (A.whiskerL y u₂) (A.R x y)).1 = d2 at hnat ⊢
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have h' := congrArg (fun b => b ⊕ₛ (a ⊕ₛ c1 ⊕ₛ d2)) hnat
  have hcancel : ∀ p q : Bool, xor p (xor p q) = q := fun p q => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  have hL : ((a ⊕ₛ d1 ⊕ₛ d2) ⊕ₛ m1) ⊕ₛ (a ⊕ₛ c1 ⊕ₛ d2) = (a ⊕ₛ a ⊕ₛ d2 ⊕ₛ d2 ⊕ₛ (m1 ⊕ₛ c1 ⊕ₛ d1)) := by ac_rfl
  have hR : (m2 ⊕ₛ (a ⊕ₛ c1 ⊕ₛ c2)) ⊕ₛ (a ⊕ₛ c1 ⊕ₛ d2) = (a ⊕ₛ a ⊕ₛ c1 ⊕ₛ c1 ⊕ₛ (m2 ⊕ₛ c2 ⊕ₛ d2)) := by ac_rfl
  rw [hL, hR, hcancel, hcancel, hcancel, hcancel] at h'
  exact h'.symm

private theorem aMove2Sign_nat (w : Laws A F) (x : A.Obj) {y y' : A.Obj} {v₁ v₂ : A.Hom y y'} (β : A.Hom2 v₁ v₂) :
    aMove2Sign F x v₂ = aMove2Sign F x v₁ := by
  have hnat := congrArg (fun t => (F.mapHom2 t).1) (A.move₂_nat2 x β)
  rw [mapHom2_vcomp, mapHom2_vcomp] at hnat
  have h1 : (F.mapHom2 (A.whiskerR₁ (A.whiskerR2 β x) (A.R x y))).1 =
      ((F.mapHom2 β).1 ⊕ₛ (F.mapCompHom (A.whiskerR v₁ x) (A.R x y)).1 ⊕ₛ (F.mapCompHom (A.whiskerR v₂ x) (A.R x y)).1) := by
    have hn := congrArg Subtype.val (F.mapComp_natural (A.whiskerR2 β x) (A.id₂ (A.R x y)))
    have hid : (F.mapHom2 (A.id₂ (A.R x y))).1 = false := congrArg Subtype.val (F.map_id₂ _)
    change ((F.mapHom2 (A.whiskerR₁ (A.whiskerR2 β x) (A.R x y))).1 ⊕ₛ (F.mapCompHom (A.whiskerR v₁ x) (A.R x y)).1) =
           ((F.mapCompHom (A.whiskerR v₂ x) (A.R x y)).1 ⊕ₛ ((F.mapHom2 (A.whiskerR2 β x)).1 ⊕ₛ (F.mapHom2 (A.id₂ (A.R x y))).1)) at hn
    rw [w.wr, hid, Bool.xor_false] at hn
    have hn' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (A.whiskerR v₁ x) (A.R x y)).1) hn
    have hn'' : (F.mapHom2 (A.whiskerR₁ (A.whiskerR2 β x) (A.R x y))).1 =
        (((F.mapCompHom (A.whiskerR v₂ x) (A.R x y)).1 ⊕ₛ (F.mapHom2 β).1) ⊕ₛ (F.mapCompHom (A.whiskerR v₁ x) (A.R x y)).1) := by
      simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hn'
    rw [hn'']; haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩; haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩; ac_rfl
  have h2 : (F.mapHom2 (A.whiskerL₁ (A.R x y') (A.whiskerL2 x β))).1 =
      ((F.mapHom2 β).1 ⊕ₛ (F.mapCompHom (A.R x y') (A.whiskerL x v₁)).1 ⊕ₛ (F.mapCompHom (A.R x y') (A.whiskerL x v₂)).1) := by
    have hn := congrArg Subtype.val (F.mapComp_natural (A.id₂ (A.R x y')) (A.whiskerL2 x β))
    have hid : (F.mapHom2 (A.id₂ (A.R x y'))).1 = false := congrArg Subtype.val (F.map_id₂ _)
    change ((F.mapHom2 (A.whiskerL₁ (A.R x y') (A.whiskerL2 x β))).1 ⊕ₛ (F.mapCompHom (A.R x y') (A.whiskerL x v₁)).1) =
           ((F.mapCompHom (A.R x y') (A.whiskerL x v₂)).1 ⊕ₛ ((F.mapHom2 (A.id₂ (A.R x y'))).1 ⊕ₛ (F.mapHom2 (A.whiskerL2 x β)).1)) at hn
    rw [w.wl, hid, Bool.false_xor] at hn
    have hn' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (A.R x y') (A.whiskerL x v₁)).1) hn
    have hn'' : (F.mapHom2 (A.whiskerL₁ (A.R x y') (A.whiskerL2 x β))).1 =
        (((F.mapCompHom (A.R x y') (A.whiskerL x v₂)).1 ⊕ₛ (F.mapHom2 β).1) ⊕ₛ (F.mapCompHom (A.R x y') (A.whiskerL x v₁)).1) := by
      simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hn'
    rw [hn'']; haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩; haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩; ac_rfl
  rw [h1, h2] at hnat
  unfold aMove2Sign
  generalize (F.mapHom2 (A.move₂ x v₂).hom).1 = m2 at hnat ⊢
  generalize (F.mapHom2 (A.move₂ x v₁).hom).1 = m1 at hnat ⊢
  generalize (F.mapHom2 β).1 = a at hnat ⊢
  generalize (F.mapCompHom (A.R x y') (A.whiskerL x v₁)).1 = c1 at hnat ⊢
  generalize (F.mapCompHom (A.R x y') (A.whiskerL x v₂)).1 = c2 at hnat ⊢
  generalize (F.mapCompHom (A.whiskerR v₁ x) (A.R x y)).1 = d1 at hnat ⊢
  generalize (F.mapCompHom (A.whiskerR v₂ x) (A.R x y)).1 = d2 at hnat ⊢
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have h' := congrArg (fun b => b ⊕ₛ (a ⊕ₛ c1 ⊕ₛ d2)) hnat
  have hcancel : ∀ p q : Bool, xor p (xor p q) = q := fun p q => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  have hL : ((a ⊕ₛ d1 ⊕ₛ d2) ⊕ₛ m1) ⊕ₛ (a ⊕ₛ c1 ⊕ₛ d2) = (a ⊕ₛ a ⊕ₛ d2 ⊕ₛ d2 ⊕ₛ (m1 ⊕ₛ c1 ⊕ₛ d1)) := by ac_rfl
  have hR : (m2 ⊕ₛ (a ⊕ₛ c1 ⊕ₛ c2)) ⊕ₛ (a ⊕ₛ c1 ⊕ₛ d2) = (a ⊕ₛ a ⊕ₛ c1 ⊕ₛ c1 ⊕ₛ (m2 ⊕ₛ c2 ⊕ₛ d2)) := by ac_rfl
  rw [hL, hR, hcancel, hcancel, hcancel, hcancel] at h'
  exact h'.symm

private theorem mapHom2_A_eqToHom₂ {p q : A.Obj} {f g : A.Hom p q} (h : f = g) :
    (F.mapHom2 (A.eqToHom₂ h)).1 = false := by
  cases h; exact congrArg Subtype.val (F.map_id₂ f)

theorem mapHom2_A_hom2Cat_eqToHom₂ {p q : A.Obj} {f g : A.Hom p q} (h : f = g) :
    (F.mapHom2 (A.hom2Cat.eqToHom₂ h)).1 = false := by
  cases h; exact congrArg Subtype.val (F.map_id₂ f)

private theorem aMove1Sign_id (w : Laws A F) (x y : A.Obj) : aMove1Sign F (A.id₁ x) y = false := by
  obtain ⟨_, hcell⟩ := A.move₁_id x y
  unfold aMove1Sign
  rw [hcell, mapHom2_A_hom2Cat_eqToHom₂]
  have hwl : A.whiskerL y (A.id₁ x) = A.id₁ (A.tensor y x) := A.G.whiskerL₂_id y x
  have hwr : A.whiskerR (A.id₁ x) y = A.id₁ (A.tensor x y) := A.G.whiskerR₂_id x y
  rw [hwl, hwr, leftUnit w, rightUnit w]; rfl

private theorem aMove2Sign_id (w : Laws A F) (x y : A.Obj) : aMove2Sign F x (A.id₁ y) = false := by
  obtain ⟨_, hcell⟩ := A.move₂_id x y
  unfold aMove2Sign
  rw [hcell, mapHom2_A_hom2Cat_eqToHom₂]
  have hwl : A.whiskerL x (A.id₁ y) = A.id₁ (A.tensor x y) := A.G.whiskerL₂_id x y
  have hwr : A.whiskerR (A.id₁ y) x = A.id₁ (A.tensor y x) := A.G.whiskerR₂_id y x
  rw [hwl, hwr, leftUnit w, rightUnit w]; rfl

private theorem aMove1Sign_comp (w : Laws A F) {x x' x'' : A.Obj} (g : A.Hom x' x'') (f : A.Hom x x') (y : A.Obj) :
    aMove1Sign F (A.comp₁ g f) y = (aMove1Sign F g y ⊕ₛ aMove1Sign F f y) := by
  have hc := congrArg (fun t => (F.mapHom2 t).1) (A.move₁_comp g f y)
  simp only [mapHom2_vcomp, mapHom2_A_eqToHom₂, Bool.false_xor, Bool.xor_false] at hc
  have h1 : (F.mapHom2 (A.whiskerR₁ (A.move₁ g y).hom (A.whiskerR f y))).1 =
      ((F.mapHom2 (A.move₁ g y).hom).1 ⊕ₛ
       (F.mapCompHom (A.comp₁ (A.R x'' y) (A.whiskerR g y)) (A.whiskerR f y)).1 ⊕ₛ
       (F.mapCompHom (A.comp₁ (A.whiskerL y g) (A.R x' y)) (A.whiskerR f y)).1) := by
    have hn := congrArg Subtype.val (F.mapComp_natural (A.move₁ g y).hom (A.id₂ (A.whiskerR f y)))
    have hid : (F.mapHom2 (A.id₂ (A.whiskerR f y))).1 = false := congrArg Subtype.val (F.map_id₂ _)
    change ((F.mapHom2 (A.whiskerR₁ (A.move₁ g y).hom (A.whiskerR f y))).1 ⊕ₛ _) =
           (_ ⊕ₛ ((F.mapHom2 (A.move₁ g y).hom).1 ⊕ₛ (F.mapHom2 (A.id₂ (A.whiskerR f y))).1)) at hn
    rw [hid, Bool.xor_false] at hn
    have hn' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (A.comp₁ (A.R x'' y) (A.whiskerR g y)) (A.whiskerR f y)).1) hn
    have hn'' : (F.mapHom2 (A.whiskerR₁ (A.move₁ g y).hom (A.whiskerR f y))).1 =
        (((F.mapCompHom (A.comp₁ (A.whiskerL y g) (A.R x' y)) (A.whiskerR f y)).1 ⊕ₛ
          (F.mapHom2 (A.move₁ g y).hom).1) ⊕ₛ
         (F.mapCompHom (A.comp₁ (A.R x'' y) (A.whiskerR g y)) (A.whiskerR f y)).1) := by
      simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hn'
    rw [hn'']; haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩; haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩; ac_rfl
  have h2 : (F.mapHom2 (A.whiskerL₁ (A.whiskerL y g) (A.move₁ f y).hom)).1 =
      ((F.mapHom2 (A.move₁ f y).hom).1 ⊕ₛ
       (F.mapCompHom (A.whiskerL y g) (A.comp₁ (A.R x' y) (A.whiskerR f y))).1 ⊕ₛ
       (F.mapCompHom (A.whiskerL y g) (A.comp₁ (A.whiskerL y f) (A.R x y))).1) := by
    have hn := congrArg Subtype.val (F.mapComp_natural (A.id₂ (A.whiskerL y g)) (A.move₁ f y).hom)
    have hid : (F.mapHom2 (A.id₂ (A.whiskerL y g))).1 = false := congrArg Subtype.val (F.map_id₂ _)
    change ((F.mapHom2 (A.whiskerL₁ (A.whiskerL y g) (A.move₁ f y).hom)).1 ⊕ₛ _) =
           (_ ⊕ₛ ((F.mapHom2 (A.id₂ (A.whiskerL y g))).1 ⊕ₛ (F.mapHom2 (A.move₁ f y).hom).1)) at hn
    rw [hid, Bool.false_xor] at hn
    have hn' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (A.whiskerL y g) (A.comp₁ (A.R x' y) (A.whiskerR f y))).1) hn
    have hn'' : (F.mapHom2 (A.whiskerL₁ (A.whiskerL y g) (A.move₁ f y).hom)).1 =
        (((F.mapCompHom (A.whiskerL y g) (A.comp₁ (A.whiskerL y f) (A.R x y))).1 ⊕ₛ
          (F.mapHom2 (A.move₁ f y).hom).1) ⊕ₛ
         (F.mapCompHom (A.whiskerL y g) (A.comp₁ (A.R x' y) (A.whiskerR f y))).1) := by
      simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hn'
    rw [hn'']; haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩; haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩; ac_rfl
  rw [h1, h2] at hc
  have ha1 := assocSign F (A.R x'' y) (A.whiskerR g y) (A.whiskerR f y)
  have ha2 := assocSign F (A.whiskerL y g) (A.R x' y) (A.whiskerR f y)
  have ha3 := assocSign F (A.whiskerL y g) (A.whiskerL y f) (A.R x y)
  have hwr_c : A.comp₁ (A.whiskerR g y) (A.whiskerR f y) = A.whiskerR (A.comp₁ g f) y :=
    (A.G.whiskerR₂_comp g f y).symm
  have hwl_c : A.comp₁ (A.whiskerL y g) (A.whiskerL y f) = A.whiskerL y (A.comp₁ g f) :=
    (A.G.whiskerL₂_comp y g f).symm
  rw [hwr_c, w.cr g f y] at ha1
  rw [hwl_c, w.cl y g f] at ha3
  have hxor4 : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : Bool},
      a₁ = b₁ → a₂ = b₂ → a₃ = b₃ → a₄ = b₄ →
      (a₁ ⊕ₛ a₂ ⊕ₛ a₃ ⊕ₛ a₄) = (b₁ ⊕ₛ b₂ ⊕ₛ b₃ ⊕ₛ b₄) := by
    intro _ _ _ _ _ _ _ _ e1 e2 e3 e4; rw [e1, e2, e3, e4]
  have hall := hxor4 hc ha1 ha2 ha3
  clear hc ha1 ha2 ha3
  unfold aMove1Sign
  generalize (F.mapHom2 (A.move₁ (A.comp₁ g f) y).hom).1 = m0 at hall ⊢
  generalize (F.mapHom2 (A.move₁ g y).hom).1 = mg at hall ⊢
  generalize (F.mapHom2 (A.move₁ f y).hom).1 = mf at hall ⊢
  generalize (F.mapCompHom (A.R x'' y) (A.whiskerR (A.comp₁ g f) y)).1 = c0 at hall ⊢
  generalize (F.mapCompHom (A.whiskerL y (A.comp₁ g f)) (A.R x y)).1 = d0 at hall ⊢
  generalize (F.mapCompHom (A.R x'' y) (A.whiskerR g y)).1 = cg at hall ⊢
  generalize (F.mapCompHom (A.whiskerL y g) (A.R x' y)).1 = dg at hall ⊢
  generalize (F.mapCompHom (A.R x' y) (A.whiskerR f y)).1 = cf at hall ⊢
  generalize (F.mapCompHom (A.whiskerL y f) (A.R x y)).1 = df at hall ⊢
  generalize (F.mapCompHom g f).1 = gf at hall
  generalize (F.mapCompHom (A.comp₁ (A.R x'' y) (A.whiskerR g y)) (A.whiskerR f y)).1 = t1 at hall
  generalize (F.mapCompHom (A.comp₁ (A.whiskerL y g) (A.R x' y)) (A.whiskerR f y)).1 = t2 at hall
  generalize (F.mapCompHom (A.whiskerL y g) (A.comp₁ (A.R x' y) (A.whiskerR f y))).1 = t3 at hall
  generalize (F.mapCompHom (A.whiskerL y g) (A.comp₁ (A.whiskerL y f) (A.R x y))).1 = t4 at hall
  have h_eq : ∀ a b : Bool, (a ⊕ₛ b) = false → a = b := fun a b h => by cases a <;> cases b <;> simp_all
  have h0 : ∀ a b : Bool, a = b → (a ⊕ₛ b) = false := fun a b h => by rw [h, Bool.xor_self]
  have hzero := h0 _ _ hall
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  apply h_eq
  have hred : ((m0 ⊕ₛ (t1 ⊕ₛ cg) ⊕ₛ (t2 ⊕ₛ dg) ⊕ₛ (d0 ⊕ₛ gf)) ⊕ₛ
               (((mf ⊕ₛ t3 ⊕ₛ t4) ⊕ₛ (mg ⊕ₛ t1 ⊕ₛ t2)) ⊕ₛ (c0 ⊕ₛ gf) ⊕ₛ (t3 ⊕ₛ cf) ⊕ₛ (t4 ⊕ₛ df))) =
              (gf ⊕ₛ gf ⊕ₛ t1 ⊕ₛ t1 ⊕ₛ t2 ⊕ₛ t2 ⊕ₛ t3 ⊕ₛ t3 ⊕ₛ t4 ⊕ₛ t4 ⊕ₛ
               ((m0 ⊕ₛ c0 ⊕ₛ d0) ⊕ₛ ((mg ⊕ₛ cg ⊕ₛ dg) ⊕ₛ (mf ⊕ₛ cf ⊕ₛ df)))) := by ac_rfl
  rw [hred, hcancel, hcancel, hcancel, hcancel, hcancel] at hzero
  exact hzero

private theorem aMove2Sign_comp (w : Laws A F) (x : A.Obj) {y y' y'' : A.Obj} (g : A.Hom y' y'') (f : A.Hom y y') :
    aMove2Sign F x (A.comp₁ g f) = (aMove2Sign F x g ⊕ₛ aMove2Sign F x f) := by
  have hc := congrArg (fun t => (F.mapHom2 t).1) (A.move₂_comp x g f)
  simp only [mapHom2_vcomp, mapHom2_A_eqToHom₂, Bool.false_xor, Bool.xor_false] at hc
  have h1 : (F.mapHom2 (A.whiskerR₁ (A.move₂ x g).hom (A.whiskerL x f))).1 =
      ((F.mapHom2 (A.move₂ x g).hom).1 ⊕ₛ
       (F.mapCompHom (A.comp₁ (A.R x y'') (A.whiskerL x g)) (A.whiskerL x f)).1 ⊕ₛ
       (F.mapCompHom (A.comp₁ (A.whiskerR g x) (A.R x y')) (A.whiskerL x f)).1) := by
    have hn := congrArg Subtype.val (F.mapComp_natural (A.move₂ x g).hom (A.id₂ (A.whiskerL x f)))
    have hid : (F.mapHom2 (A.id₂ (A.whiskerL x f))).1 = false := congrArg Subtype.val (F.map_id₂ _)
    change ((F.mapHom2 (A.whiskerR₁ (A.move₂ x g).hom (A.whiskerL x f))).1 ⊕ₛ _) =
           (_ ⊕ₛ ((F.mapHom2 (A.move₂ x g).hom).1 ⊕ₛ (F.mapHom2 (A.id₂ (A.whiskerL x f))).1)) at hn
    rw [hid, Bool.xor_false] at hn
    have hn' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (A.comp₁ (A.R x y'') (A.whiskerL x g)) (A.whiskerL x f)).1) hn
    have hn'' : (F.mapHom2 (A.whiskerR₁ (A.move₂ x g).hom (A.whiskerL x f))).1 =
        (((F.mapCompHom (A.comp₁ (A.whiskerR g x) (A.R x y')) (A.whiskerL x f)).1 ⊕ₛ
          (F.mapHom2 (A.move₂ x g).hom).1) ⊕ₛ
         (F.mapCompHom (A.comp₁ (A.R x y'') (A.whiskerL x g)) (A.whiskerL x f)).1) := by
      simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hn'
    rw [hn'']; haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩; haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩; ac_rfl
  have h2 : (F.mapHom2 (A.whiskerL₁ (A.whiskerR g x) (A.move₂ x f).hom)).1 =
      ((F.mapHom2 (A.move₂ x f).hom).1 ⊕ₛ
       (F.mapCompHom (A.whiskerR g x) (A.comp₁ (A.R x y') (A.whiskerL x f))).1 ⊕ₛ
       (F.mapCompHom (A.whiskerR g x) (A.comp₁ (A.whiskerR f x) (A.R x y))).1) := by
    have hn := congrArg Subtype.val (F.mapComp_natural (A.id₂ (A.whiskerR g x)) (A.move₂ x f).hom)
    have hid : (F.mapHom2 (A.id₂ (A.whiskerR g x))).1 = false := congrArg Subtype.val (F.map_id₂ _)
    change ((F.mapHom2 (A.whiskerL₁ (A.whiskerR g x) (A.move₂ x f).hom)).1 ⊕ₛ _) =
           (_ ⊕ₛ ((F.mapHom2 (A.id₂ (A.whiskerR g x))).1 ⊕ₛ (F.mapHom2 (A.move₂ x f).hom).1)) at hn
    rw [hid, Bool.false_xor] at hn
    have hn' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (A.whiskerR g x) (A.comp₁ (A.R x y') (A.whiskerL x f))).1) hn
    have hn'' : (F.mapHom2 (A.whiskerL₁ (A.whiskerR g x) (A.move₂ x f).hom)).1 =
        (((F.mapCompHom (A.whiskerR g x) (A.comp₁ (A.whiskerR f x) (A.R x y))).1 ⊕ₛ
          (F.mapHom2 (A.move₂ x f).hom).1) ⊕ₛ
         (F.mapCompHom (A.whiskerR g x) (A.comp₁ (A.R x y') (A.whiskerL x f))).1) := by
      simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hn'
    rw [hn'']; haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩; haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩; ac_rfl
  rw [h1, h2] at hc
  have ha1 := assocSign F (A.R x y'') (A.whiskerL x g) (A.whiskerL x f)
  have ha2 := assocSign F (A.whiskerR g x) (A.R x y') (A.whiskerL x f)
  have ha3 := assocSign F (A.whiskerR g x) (A.whiskerR f x) (A.R x y)
  have hwl_c : A.comp₁ (A.whiskerL x g) (A.whiskerL x f) = A.whiskerL x (A.comp₁ g f) :=
    (A.G.whiskerL₂_comp x g f).symm
  have hwr_c : A.comp₁ (A.whiskerR g x) (A.whiskerR f x) = A.whiskerR (A.comp₁ g f) x :=
    (A.G.whiskerR₂_comp g f x).symm
  rw [hwl_c, w.cl x g f] at ha1
  rw [hwr_c, w.cr g f x] at ha3
  have hxor4 : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : Bool},
      a₁ = b₁ → a₂ = b₂ → a₃ = b₃ → a₄ = b₄ →
      (a₁ ⊕ₛ a₂ ⊕ₛ a₃ ⊕ₛ a₄) = (b₁ ⊕ₛ b₂ ⊕ₛ b₃ ⊕ₛ b₄) := by
    intro _ _ _ _ _ _ _ _ e1 e2 e3 e4; rw [e1, e2, e3, e4]
  have hall := hxor4 hc ha1 ha2 ha3
  clear hc ha1 ha2 ha3
  unfold aMove2Sign
  generalize (F.mapHom2 (A.move₂ x (A.comp₁ g f)).hom).1 = m0 at hall ⊢
  generalize (F.mapHom2 (A.move₂ x g).hom).1 = mg at hall ⊢
  generalize (F.mapHom2 (A.move₂ x f).hom).1 = mf at hall ⊢
  generalize (F.mapCompHom (A.R x y'') (A.whiskerL x (A.comp₁ g f))).1 = c0 at hall ⊢
  generalize (F.mapCompHom (A.whiskerR (A.comp₁ g f) x) (A.R x y)).1 = d0 at hall ⊢
  generalize (F.mapCompHom (A.R x y'') (A.whiskerL x g)).1 = cg at hall ⊢
  generalize (F.mapCompHom (A.whiskerR g x) (A.R x y')).1 = dg at hall ⊢
  generalize (F.mapCompHom (A.R x y') (A.whiskerL x f)).1 = cf at hall ⊢
  generalize (F.mapCompHom (A.whiskerR f x) (A.R x y)).1 = df at hall ⊢
  generalize (F.mapCompHom g f).1 = gf at hall
  generalize (F.mapCompHom (A.comp₁ (A.R x y'') (A.whiskerL x g)) (A.whiskerL x f)).1 = t1 at hall
  generalize (F.mapCompHom (A.comp₁ (A.whiskerR g x) (A.R x y')) (A.whiskerL x f)).1 = t2 at hall
  generalize (F.mapCompHom (A.whiskerR g x) (A.comp₁ (A.R x y') (A.whiskerL x f))).1 = t3 at hall
  generalize (F.mapCompHom (A.whiskerR g x) (A.comp₁ (A.whiskerR f x) (A.R x y))).1 = t4 at hall
  have h_eq : ∀ a b : Bool, (a ⊕ₛ b) = false → a = b := fun a b h => by cases a <;> cases b <;> simp_all
  have h0 : ∀ a b : Bool, a = b → (a ⊕ₛ b) = false := fun a b h => by rw [h, Bool.xor_self]
  have hzero := h0 _ _ hall
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  apply h_eq
  have hred : ((m0 ⊕ₛ (t1 ⊕ₛ cg) ⊕ₛ (t2 ⊕ₛ dg) ⊕ₛ (d0 ⊕ₛ gf)) ⊕ₛ
               (((mf ⊕ₛ t3 ⊕ₛ t4) ⊕ₛ (mg ⊕ₛ t1 ⊕ₛ t2)) ⊕ₛ (c0 ⊕ₛ gf) ⊕ₛ (t3 ⊕ₛ cf) ⊕ₛ (t4 ⊕ₛ df))) =
              (gf ⊕ₛ gf ⊕ₛ t1 ⊕ₛ t1 ⊕ₛ t2 ⊕ₛ t2 ⊕ₛ t3 ⊕ₛ t3 ⊕ₛ t4 ⊕ₛ t4 ⊕ₛ
               ((m0 ⊕ₛ c0 ⊕ₛ d0) ⊕ₛ ((mg ⊕ₛ cg ⊕ₛ dg) ⊕ₛ (mf ⊕ₛ cf ⊕ₛ df)))) := by ac_rfl
  rw [hred, hcancel, hcancel, hcancel, hcancel, hcancel] at hzero
  exact hzero

private theorem aMove_interchange (w : Laws A F) {x x' y y' : A.Obj} (u : A.Hom x x') (v : A.Hom y y') :
    (aMove1Sign F u y' ⊕ₛ aMove2Sign F x v) =
    (aMove2Sign F x' v ⊕ₛ aMove1Sign F u y) := by
  have hi := congrArg (fun t => (F.mapHom2 t).1) (A.move_interchange u v)
  simp only [mapHom2_vcomp, mapHom2_A_eqToHom₂, Bool.false_xor, Bool.xor_false] at hi
  -- Helper for whiskered 2-cell signs via `F.mapComp_natural`
  have hwR : ∀ {p q r : A.Obj} {g₁ g₂ : A.Hom q r} (α : A.Hom2 g₁ g₂) (f : A.Hom p q),
      (F.mapHom2 (A.whiskerR₁ α f)).1 =
        ((F.mapHom2 α).1 ⊕ₛ (F.mapCompHom g₁ f).1 ⊕ₛ (F.mapCompHom g₂ f).1) := by
    intro _ _ _ g₁ g₂ α f
    have hn := congrArg Subtype.val (F.mapComp_natural α (A.id₂ f))
    have hid : (F.mapHom2 (A.id₂ f)).1 = false := congrArg Subtype.val (F.map_id₂ _)
    change ((F.mapHom2 (A.whiskerR₁ α f)).1 ⊕ₛ (F.mapCompHom g₁ f).1) =
           ((F.mapCompHom g₂ f).1 ⊕ₛ ((F.mapHom2 α).1 ⊕ₛ (F.mapHom2 (A.id₂ f)).1)) at hn
    rw [hid, Bool.xor_false] at hn
    have hn' := congrArg (fun b => b ⊕ₛ (F.mapCompHom g₁ f).1) hn
    have hn'' : (F.mapHom2 (A.whiskerR₁ α f)).1 = (((F.mapCompHom g₂ f).1 ⊕ₛ (F.mapHom2 α).1) ⊕ₛ (F.mapCompHom g₁ f).1) := by
      simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hn'
    rw [hn'']; haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩; haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩; ac_rfl
  have hwL : ∀ {p q r : A.Obj} (g : A.Hom q r) {f₁ f₂ : A.Hom p q} (α : A.Hom2 f₁ f₂),
      (F.mapHom2 (A.whiskerL₁ g α)).1 =
        ((F.mapHom2 α).1 ⊕ₛ (F.mapCompHom g f₁).1 ⊕ₛ (F.mapCompHom g f₂).1) := by
    intro _ _ _ g f₁ f₂ α
    have hn := congrArg Subtype.val (F.mapComp_natural (A.id₂ g) α)
    have hid : (F.mapHom2 (A.id₂ g)).1 = false := congrArg Subtype.val (F.map_id₂ _)
    change ((F.mapHom2 (A.whiskerL₁ g α)).1 ⊕ₛ (F.mapCompHom g f₁).1) =
           ((F.mapCompHom g f₂).1 ⊕ₛ ((F.mapHom2 (A.id₂ g)).1 ⊕ₛ (F.mapHom2 α).1)) at hn
    rw [hid, Bool.false_xor] at hn
    have hn' := congrArg (fun b => b ⊕ₛ (F.mapCompHom g f₁).1) hn
    have hn'' : (F.mapHom2 (A.whiskerL₁ g α)).1 = (((F.mapCompHom g f₂).1 ⊕ₛ (F.mapHom2 α).1) ⊕ₛ (F.mapCompHom g f₁).1) := by
      simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hn'
    rw [hn'']; haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩; haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩; ac_rfl
  rw [hwR, hwL, hwR, hwL, hwR, hwL] at hi
  have hsw1 := w.swap u v
  have hsw2 := w.swap v u
  have hsw1' : (F.mapHom2 (A.inter u v)).1 =
      ((F.mapHom u && F.mapHom v) ⊕ₛ
       (F.mapCompHom (A.whiskerR u y') (A.whiskerL x v)).1 ⊕ₛ
       (F.mapCompHom (A.whiskerL x' v) (A.whiskerR u y)).1) := by
    have h := congrArg (fun b => b ⊕ₛ ((F.mapCompHom (A.whiskerR u y') (A.whiskerL x v)).1 ⊕ₛ (F.mapCompHom (A.whiskerL x' v) (A.whiskerR u y)).1)) hsw1
    simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h
  have hsw2' : (F.mapHom2 (A.inter v u)).1 =
      ((F.mapHom v && F.mapHom u) ⊕ₛ
       (F.mapCompHom (A.whiskerR v x') (A.whiskerL y u)).1 ⊕ₛ
       (F.mapCompHom (A.whiskerL y' u) (A.whiskerR v x)).1) := by
    have h := congrArg (fun b => b ⊕ₛ ((F.mapCompHom (A.whiskerR v x') (A.whiskerL y u)).1 ⊕ₛ (F.mapCompHom (A.whiskerL y' u) (A.whiskerR v x)).1)) hsw2
    simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h
  rw [hsw1', hsw2', Bool.and_comm (F.mapHom v) (F.mapHom u)] at hi
  -- Use `assocSign` on all 6 triples appearing in `move_interchange`
  have ha1 := assocSign F (A.R x' y') (A.whiskerR u y') (A.whiskerL x v)
  have ha2 := assocSign F (A.whiskerL y' u) (A.R x y') (A.whiskerL x v)
  have ha3 := assocSign F (A.whiskerL y' u) (A.whiskerR v x) (A.R x y)
  have ha4 := assocSign F (A.R x' y') (A.whiskerL x' v) (A.whiskerR u y)
  have ha5 := assocSign F (A.whiskerR v x') (A.R x' y) (A.whiskerR u y)
  have ha6 := assocSign F (A.whiskerR v x') (A.whiskerL y u) (A.R x y)
  -- Express each `mapCompHom (comp₁ a b) c ⊕ₛ mapCompHom a (comp₁ b c)` via `assocSign`
  have h1 : (F.mapCompHom (A.comp₁ (A.R x' y') (A.whiskerR u y')) (A.whiskerL x v)).1 ⊕ₛ
            (F.mapCompHom (A.R x' y') (A.comp₁ (A.whiskerR u y') (A.whiskerL x v))).1 =
            ((F.mapCompHom (A.R x' y') (A.whiskerR u y')).1 ⊕ₛ (F.mapCompHom (A.whiskerR u y') (A.whiskerL x v)).1) := by
    have h := congrArg (fun b => b ⊕ₛ ((F.mapCompHom (A.R x' y') (A.whiskerR u y')).1 ⊕ₛ
      (F.mapCompHom (A.R x' y') (A.comp₁ (A.whiskerR u y') (A.whiskerL x v))).1)) ha1
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩; haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hc : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    have hL : (((F.mapCompHom (A.comp₁ (A.R x' y') (A.whiskerR u y')) (A.whiskerL x v)).1 ⊕ₛ
                (F.mapCompHom (A.R x' y') (A.whiskerR u y')).1) ⊕ₛ
               ((F.mapCompHom (A.R x' y') (A.whiskerR u y')).1 ⊕ₛ
                (F.mapCompHom (A.R x' y') (A.comp₁ (A.whiskerR u y') (A.whiskerL x v))).1)) =
              ((F.mapCompHom (A.R x' y') (A.whiskerR u y')).1 ⊕ₛ (F.mapCompHom (A.R x' y') (A.whiskerR u y')).1 ⊕ₛ
               ((F.mapCompHom (A.comp₁ (A.R x' y') (A.whiskerR u y')) (A.whiskerL x v)).1 ⊕ₛ
                (F.mapCompHom (A.R x' y') (A.comp₁ (A.whiskerR u y') (A.whiskerL x v))).1)) := by ac_rfl
    have hR : (((F.mapCompHom (A.R x' y') (A.comp₁ (A.whiskerR u y') (A.whiskerL x v))).1 ⊕ₛ
                (F.mapCompHom (A.whiskerR u y') (A.whiskerL x v)).1) ⊕ₛ
               ((F.mapCompHom (A.R x' y') (A.whiskerR u y')).1 ⊕ₛ
                (F.mapCompHom (A.R x' y') (A.comp₁ (A.whiskerR u y') (A.whiskerL x v))).1)) =
              ((F.mapCompHom (A.R x' y') (A.comp₁ (A.whiskerR u y') (A.whiskerL x v))).1 ⊕ₛ
               (F.mapCompHom (A.R x' y') (A.comp₁ (A.whiskerR u y') (A.whiskerL x v))).1 ⊕ₛ
               ((F.mapCompHom (A.R x' y') (A.whiskerR u y')).1 ⊕ₛ (F.mapCompHom (A.whiskerR u y') (A.whiskerL x v)).1)) := by ac_rfl
    rw [hL, hR, hc, hc] at h; exact h
  -- Even simpler: xor `hi` with all 6 `assocSign` identities!
  have hxor6 : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ a₇ b₇ : Bool},
      a₁ = b₁ → a₂ = b₂ → a₃ = b₃ → a₄ = b₄ → a₅ = b₅ → a₆ = b₆ → a₇ = b₇ →
      (a₁ ⊕ₛ a₂ ⊕ₛ a₃ ⊕ₛ a₄ ⊕ₛ a₅ ⊕ₛ a₆ ⊕ₛ a₇) = (b₁ ⊕ₛ b₂ ⊕ₛ b₃ ⊕ₛ b₄ ⊕ₛ b₅ ⊕ₛ b₆ ⊕ₛ b₇) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ e1 e2 e3 e4 e5 e6 e7; rw [e1, e2, e3, e4, e5, e6, e7]
  have hall := hxor6 hi ha1 ha2 ha3 ha4 ha5 ha6
  clear h1 ha1 ha2 ha3 ha4 ha5 ha6 hi
  unfold aMove1Sign aMove2Sign
  generalize (F.mapHom2 (A.move₁ u y').hom).1 = m1y' at hall ⊢
  generalize (F.mapHom2 (A.move₁ u y).hom).1 = m1y at hall ⊢
  generalize (F.mapHom2 (A.move₂ x' v).hom).1 = m2x' at hall ⊢
  generalize (F.mapHom2 (A.move₂ x v).hom).1 = m2x at hall ⊢
  generalize (F.mapHom u && F.mapHom v) = d at hall
  generalize (F.mapCompHom (A.R x' y') (A.whiskerR u y')).1 = c1 at hall ⊢
  generalize (F.mapCompHom (A.whiskerL y' u) (A.R x y')).1 = c2 at hall ⊢
  generalize (F.mapCompHom (A.R x y') (A.whiskerL x v)).1 = c3 at hall ⊢
  generalize (F.mapCompHom (A.whiskerR v x) (A.R x y)).1 = c4 at hall ⊢
  generalize (F.mapCompHom (A.R x' y') (A.whiskerL x' v)).1 = c5 at hall ⊢
  generalize (F.mapCompHom (A.whiskerR v x') (A.R x' y)).1 = c6 at hall ⊢
  generalize (F.mapCompHom (A.R x' y) (A.whiskerR u y)).1 = c7 at hall ⊢
  generalize (F.mapCompHom (A.whiskerL y u) (A.R x y)).1 = c8 at hall ⊢
  generalize (F.mapCompHom (A.whiskerR u y') (A.whiskerL x v)).1 = s1 at hall
  generalize (F.mapCompHom (A.whiskerL x' v) (A.whiskerR u y)).1 = s2 at hall
  generalize (F.mapCompHom (A.whiskerR v x') (A.whiskerL y u)).1 = s3 at hall
  generalize (F.mapCompHom (A.whiskerL y' u) (A.whiskerR v x)).1 = s4 at hall
  generalize (F.mapCompHom (A.comp₁ (A.R x' y') (A.whiskerR u y')) (A.whiskerL x v)).1 = k1 at hall
  generalize (F.mapCompHom (A.R x' y') (A.comp₁ (A.whiskerR u y') (A.whiskerL x v))).1 = k2 at hall
  generalize (F.mapCompHom (A.comp₁ (A.whiskerL y' u) (A.R x y')) (A.whiskerL x v)).1 = k3 at hall
  generalize (F.mapCompHom (A.whiskerL y' u) (A.comp₁ (A.R x y') (A.whiskerL x v))).1 = k4 at hall
  generalize (F.mapCompHom (A.comp₁ (A.whiskerL y' u) (A.whiskerR v x)) (A.R x y)).1 = k5 at hall
  generalize (F.mapCompHom (A.whiskerL y' u) (A.comp₁ (A.whiskerR v x) (A.R x y))).1 = k6 at hall
  generalize (F.mapCompHom (A.comp₁ (A.R x' y') (A.whiskerL x' v)) (A.whiskerR u y)).1 = k7 at hall
  generalize (F.mapCompHom (A.R x' y') (A.comp₁ (A.whiskerL x' v) (A.whiskerR u y))).1 = k8 at hall
  generalize (F.mapCompHom (A.comp₁ (A.whiskerR v x') (A.R x' y)) (A.whiskerR u y)).1 = k9 at hall
  generalize (F.mapCompHom (A.whiskerR v x') (A.comp₁ (A.R x' y) (A.whiskerR u y))).1 = k10 at hall
  generalize (F.mapCompHom (A.comp₁ (A.whiskerR v x') (A.whiskerL y u)) (A.R x y)).1 = k11 at hall
  generalize (F.mapCompHom (A.whiskerR v x') (A.comp₁ (A.whiskerL y u) (A.R x y))).1 = k12 at hall
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  have hall' := congrArg (fun b => b ⊕ₛ (d ⊕ₛ s1 ⊕ₛ s2 ⊕ₛ s3 ⊕ₛ s4 ⊕ₛ
    k1 ⊕ₛ k2 ⊕ₛ k3 ⊕ₛ k4 ⊕ₛ k5 ⊕ₛ k6 ⊕ₛ k7 ⊕ₛ k8 ⊕ₛ k9 ⊕ₛ k10 ⊕ₛ k11 ⊕ₛ k12 ⊕ₛ
    c1 ⊕ₛ c2 ⊕ₛ c3 ⊕ₛ c4 ⊕ₛ c5 ⊕ₛ c6 ⊕ₛ c7 ⊕ₛ c8)) hall
  -- Now both sides reduce by `ac_rfl` + `hcancel` to `(m1y' ⊕ₛ c1 ⊕ₛ c2) ⊕ₛ (m2x ⊕ₛ c3 ⊕ₛ c4)` vs `(m2x' ⊕ₛ c5 ⊕ₛ c6) ⊕ₛ (m1y ⊕ₛ c7 ⊕ₛ c8)`!
  have h_eq : ∀ a b : Bool, (a ⊕ₛ b) = false → a = b := fun a b h => by cases a <;> cases b <;> simp_all
  apply h_eq
  have h0 : ∀ a b : Bool, a = b → (a ⊕ₛ b) = false := fun a b h => by rw [h, Bool.xor_self]
  have hzero := h0 _ _ hall
  refine Eq.trans ?_ hzero
  have hred : (d ⊕ₛ d ⊕ₛ s1 ⊕ₛ s1 ⊕ₛ s2 ⊕ₛ s2 ⊕ₛ s3 ⊕ₛ s3 ⊕ₛ s4 ⊕ₛ s4 ⊕ₛ
               k1 ⊕ₛ k1 ⊕ₛ k2 ⊕ₛ k2 ⊕ₛ k3 ⊕ₛ k3 ⊕ₛ k4 ⊕ₛ k4 ⊕ₛ k5 ⊕ₛ k5 ⊕ₛ k6 ⊕ₛ k6 ⊕ₛ
               k7 ⊕ₛ k7 ⊕ₛ k8 ⊕ₛ k8 ⊕ₛ k9 ⊕ₛ k9 ⊕ₛ k10 ⊕ₛ k10 ⊕ₛ k11 ⊕ₛ k11 ⊕ₛ k12 ⊕ₛ k12 ⊕ₛ
               (((m1y' ⊕ₛ c1 ⊕ₛ c2) ⊕ₛ (m2x ⊕ₛ c3 ⊕ₛ c4)) ⊕ₛ ((m2x' ⊕ₛ c5 ⊕ₛ c6) ⊕ₛ (m1y ⊕ₛ c7 ⊕ₛ c8)))) =
              (((m1y' ⊕ₛ c1 ⊕ₛ c2) ⊕ₛ (m2x ⊕ₛ c3 ⊕ₛ c4)) ⊕ₛ ((m2x' ⊕ₛ c5 ⊕ₛ c6) ⊕ₛ (m1y ⊕ₛ c7 ⊕ₛ c8))) := by
    repeat rw [hcancel]
  rw [← hred]
  ac_rfl

theorem free_first_strict (x y z : List A.Obj) :
    freeR A ((freeAltGrayMonoid w).tensor x y) z = (freeAltGrayMonoid w).splitFirst (freeR A) x y z := by
  have h := Braid.first_strict x y z
  have heq1 : ∀ {a b : List A.Obj} (e : a = b),
      (freeAltGrayMonoid w).eqToHom₁ e = Hom1.pure (e ▸ Braid.id a) := by
    intro _ _ e; cases e; rfl
  unfold GrayMonoid.splitFirst
  rw [heq1, heq1, heq1]
  change Hom1.pure _ = Hom1.pure _
  apply congrArg Hom1.pure
  apply Braid.ext
  have hw_eq : ∀ {a b : List A.Obj} (e : a = b), (e ▸ Braid.id a : Braid a b).word = [] := by
    intro _ _ e; cases e; rfl
  have hw_reidx : ∀ {a₁ a₂ b₁ b₂ : List A.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂) (p : Braid a₁ b₁),
      (Braid.reidx ha hb p).word = p.word := by
    intro _ _ _ _ ha hb p; cases ha; cases hb; rfl
  have hw_comp : ∀ {a b c : List A.Obj} (p : Braid b c) (q : Braid a b),
      (p.comp q).word = appNF p.word q.word := fun _ _ => rfl
  simp only [hw_comp, hw_eq, appNF, appNF_nil_right]
  rw [appNF_idempotent (Braid.whiskerL x (Braid.R y z)).isNF]
  have h' := congrArg Braid.word h
  simp only [hw_reidx, hw_comp] at h'
  exact h'

theorem free_second_strict (x y z : List A.Obj) :
    freeR A x ((freeAltGrayMonoid w).tensor y z) = (freeAltGrayMonoid w).splitSecond (freeR A) x y z := by
  have h := Braid.second_strict x y z
  have heq1 : ∀ {a b : List A.Obj} (e : a = b),
      (freeAltGrayMonoid w).eqToHom₁ e = Hom1.pure (e ▸ Braid.id a) := by
    intro _ _ e; cases e; rfl
  unfold GrayMonoid.splitSecond
  rw [heq1, heq1, heq1]
  change Hom1.pure _ = Hom1.pure _
  apply congrArg Hom1.pure
  apply Braid.ext
  have hw_eq : ∀ {a b : List A.Obj} (e : a = b), (e ▸ Braid.id a : Braid a b).word = [] := by
    intro _ _ e; cases e; rfl
  have hw_reidx : ∀ {a₁ a₂ b₁ b₂ : List A.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂) (p : Braid a₁ b₁),
      (Braid.reidx ha hb p).word = p.word := by
    intro _ _ _ _ ha hb p; cases ha; cases hb; rfl
  have hw_comp : ∀ {a b c : List A.Obj} (p : Braid b c) (q : Braid a b),
      (p.comp q).word = appNF p.word q.word := fun _ _ => rfl
  simp only [hw_comp, hw_eq, appNF, appNF_nil_right]
  rw [appNF_idempotent ((Braid.R x y).whiskerR z).isNF]
  have h' := congrArg Braid.word h
  simp only [hw_reidx, hw_comp] at h'
  exact h'

/-- **Quotient-Free `BraidedGrayMonoid` on `FreeAlt(A)`** for ANY coherent `BraidedGrayMonoid A`! -/
abbrev freeAltBraidedGrayMonoid : BraidedGrayMonoid where
  toGrayMonoid := freeAltGrayMonoid w
  R := freeR A
  S := freeS A
  R_inv := freeR_inv A
  R_rev := freeR_rev A
  move₁ := fun {_ _} u y =>
    { hom := (freeMove₁ u y).hom
      inv := (freeMove₁ u y).inv
      inv_hom := (freeMove₁ u y).inv_hom
      hom_inv := (freeMove₁ u y).hom_inv }
  move₂ := fun x {_ _} v =>
    { hom := (freeMove₂ x v).hom
      inv := (freeMove₂ x v).inv
      inv_hom := (freeMove₂ x v).inv_hom
      hom_inv := (freeMove₂ x v).hom_inv }
  hex₁ x y z :=
    { hom := (freeAltStrict2CatCore w).eqToHom₂ (free_first_strict w x y z)
      inv := (freeAltStrict2CatCore w).eqToHom₂ (free_first_strict w x y z).symm
      inv_hom := by apply fnorm_inj w; simp only [fnorm_vcomp, freeAltCore_eqToHom₂ w, fnorm_id]; rfl
      hom_inv := by apply fnorm_inj w; simp only [fnorm_vcomp, freeAltCore_eqToHom₂ w, fnorm_id]; rfl }
  hex₂ x y z :=
    { hom := (freeAltStrict2CatCore w).eqToHom₂ (free_second_strict w x y z)
      inv := (freeAltStrict2CatCore w).eqToHom₂ (free_second_strict w x y z).symm
      inv_hom := by apply fnorm_inj w; simp only [fnorm_vcomp, freeAltCore_eqToHom₂ w, fnorm_id]; rfl
      hom_inv := by apply fnorm_inj w; simp only [fnorm_vcomp, freeAltCore_eqToHom₂ w, fnorm_id]; rfl }
  R_unitL x := by
    have heq1 : ∀ {a b : List A.Obj} (e : a = b),
        (freeAltStrict2CatCore w).eqToHom₁ e = Hom1.pure (e ▸ Braid.id a) := by
      intro _ _ e; cases e; rfl
    change Hom1.pure (Braid.R [] x) = (freeAltStrict2CatCore w).eqToHom₁ _
    rw [heq1]; apply congrArg Hom1.pure; apply Braid.ext
    have hw_eq : ∀ {a b : List A.Obj} (e : a = b), (e ▸ Braid.id a : Braid a b).word = [] := by
      intro _ _ e; cases e; rfl
    rw [hw_eq]; rfl
  R_unitR x := by
    have heq1 : ∀ {a b : List A.Obj} (e : a = b),
        (freeAltStrict2CatCore w).eqToHom₁ e = Hom1.pure (e ▸ Braid.id a) := by
      intro _ _ e; cases e; rfl
    change Hom1.pure (Braid.R x []) = (freeAltStrict2CatCore w).eqToHom₁ _
    rw [heq1]; apply congrArg Hom1.pure; apply Braid.ext
    have hw_eq : ∀ {a b : List A.Obj} (e : a = b), (e ▸ Braid.id a : Braid a b).word = [] := by
      intro _ _ e; cases e; rfl
    rw [hw_eq]
    have h0 : ∀ n : Nat, tileR n 0 = [] := by
      intro n; induction n with
      | zero => rfl
      | succ k ih =>
        simp only [tileR, tileR1, ih]; rfl
    change nf (tileR x.length 0) = []
    rw [h0]; rfl
  move₁_nat2 α y := by
    apply fnorm_inj w
    have hpr : ∀ a b : List A.Obj, pos F (freeR A a b) = braidPos F (Braid.R a b) := fun _ _ => rfl
    simp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁,
      GrayMonoid.whiskerL, GrayMonoid.whiskerR, GrayMonoid.whiskerL2, GrayMonoid.whiskerR2,
      Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      fnorm_vcomp, fnorm_freeHcomp w, fnorm_id, fnorm_freeWhiskerL2 w, fnorm_freeWhiskerR2 w,
      fnorm_freeMove₁ w, pos_whiskerL1 F w, pos_whiskerR1 F w, hpr, aMove1Sign_nat w α (foldObj A y),
      Bool.false_xor]
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    generalize fnorm F α = a
    generalize aMove1Sign F (eval A _) (foldObj A y) = m
    generalize rDelta F _ y = r1
    generalize rDelta F _ y = r2
    generalize Label.c (braidPos F (Braid.R _ y)) (pos F _) = c1
    generalize Label.c (braidPos F (Braid.R _ y)) (pos F _) = c2
    generalize Label.c (Label.sh y.length (pos F _)) (braidPos F (Braid.R _ y)) = d1
    generalize Label.c (Label.sh y.length (pos F _)) (braidPos F (Braid.R _ y)) = d2
    have hL : ((a ⊕ₛ d1 ⊕ₛ d2) ⊕ₛ (m ⊕ₛ r1 ⊕ₛ r2 ⊕ₛ c1 ⊕ₛ d1)) = (d1 ⊕ₛ d1 ⊕ₛ (a ⊕ₛ m ⊕ₛ r1 ⊕ₛ r2 ⊕ₛ c1 ⊕ₛ d2)) := by ac_rfl
    have hR : ((m ⊕ₛ r1 ⊕ₛ r2 ⊕ₛ c2 ⊕ₛ d2) ⊕ₛ (a ⊕ₛ c1 ⊕ₛ c2)) = (c2 ⊕ₛ c2 ⊕ₛ (a ⊕ₛ m ⊕ₛ r1 ⊕ₛ r2 ⊕ₛ c1 ⊕ₛ d2)) := by ac_rfl
    rw [hL, hR, hcancel, hcancel]
  move₂_nat2 := fun x {_ _ _ _} β => by
    apply fnorm_inj w
    have hpr : ∀ a b : List A.Obj, pos F (freeR A a b) = braidPos F (Braid.R a b) := fun _ _ => rfl
    simp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁,
      GrayMonoid.whiskerL, GrayMonoid.whiskerR, GrayMonoid.whiskerL2, GrayMonoid.whiskerR2,
      Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      fnorm_vcomp, fnorm_freeHcomp w, fnorm_id, fnorm_freeWhiskerL2 w, fnorm_freeWhiskerR2 w,
      fnorm_freeMove₂ w, pos_whiskerL1 F w, pos_whiskerR1 F w, hpr, aMove2Sign_nat w (foldObj A x) β,
      Bool.false_xor]
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    generalize fnorm F β = a
    generalize aMove2Sign F (foldObj A x) (eval A _) = m
    generalize rDelta F x _ = r1
    generalize rDelta F x _ = r2
    generalize Label.c (braidPos F (Braid.R x _)) (Label.sh x.length (pos F _)) = c1
    generalize Label.c (braidPos F (Braid.R x _)) (Label.sh x.length (pos F _)) = c2
    generalize Label.c (pos F _) (braidPos F (Braid.R x _)) = d1
    generalize Label.c (pos F _) (braidPos F (Braid.R x _)) = d2
    have hL : ((a ⊕ₛ d1 ⊕ₛ d2) ⊕ₛ (m ⊕ₛ r1 ⊕ₛ r2 ⊕ₛ c1 ⊕ₛ d1)) = (d1 ⊕ₛ d1 ⊕ₛ (a ⊕ₛ m ⊕ₛ r1 ⊕ₛ r2 ⊕ₛ c1 ⊕ₛ d2)) := by ac_rfl
    have hR : ((m ⊕ₛ r1 ⊕ₛ r2 ⊕ₛ c2 ⊕ₛ d2) ⊕ₛ (a ⊕ₛ c1 ⊕ₛ c2)) = (c2 ⊕ₛ c2 ⊕ₛ (a ⊕ₛ m ⊕ₛ r1 ⊕ₛ r2 ⊕ₛ c1 ⊕ₛ d2)) := by ac_rfl
    rw [hL, hR, hcancel, hcancel]
  move₁_id x y := by
    have hq : comp1 A (freeR A x y) (whiskerR1 A (id1 A x) y) =
              comp1 A (whiskerL1 A y (id1 A x)) (freeR A x y) := by
      have h1 : whiskerR1 A (id1 A x) y = id1 A (x ++ y) := congrArg Hom1.pure (Braid.ext rfl)
      have h2 : whiskerL1 A y (id1 A x) = id1 A (y ++ x) := congrArg Hom1.pure (Braid.ext rfl)
      rw [h1, h2, comp1_id A, id_comp1 A]
    refine ⟨hq, ?_⟩
    apply fnorm_inj w
    rw [fnorm_freeMove₁ w, freeAltCore_eqToHom₂ w]
    change (aMove1Sign F (A.id₁ (foldObj A x)) (foldObj A y) ⊕ₛ
      rDelta F x y ⊕ₛ rDelta F x y ⊕ₛ
      Label.c (braidPos F (Braid.R x y)) Label.nil ⊕ₛ
      Label.c (Label.sh y.length Label.nil) (braidPos F (Braid.R x y))) = false
    rw [aMove1Sign_id w, Label.shnil, Label.zc, Label.cz]
    simp only [Bool.xor_false, Bool.xor_self]
  move₂_id x y := by
    have hq : comp1 A (freeR A x y) (whiskerL1 A x (id1 A y)) =
              comp1 A (whiskerR1 A (id1 A y) x) (freeR A x y) := by
      have h1 : whiskerL1 A x (id1 A y) = id1 A (x ++ y) := congrArg Hom1.pure (Braid.ext rfl)
      have h2 : whiskerR1 A (id1 A y) x = id1 A (y ++ x) := congrArg Hom1.pure (Braid.ext rfl)
      rw [h1, h2, comp1_id A, id_comp1 A]
    refine ⟨hq, ?_⟩
    apply fnorm_inj w
    rw [fnorm_freeMove₂ w, freeAltCore_eqToHom₂ w]
    change (aMove2Sign F (foldObj A x) (A.id₁ (foldObj A y)) ⊕ₛ
      rDelta F x y ⊕ₛ rDelta F x y ⊕ₛ
      Label.c (braidPos F (Braid.R x y)) (Label.sh x.length Label.nil) ⊕ₛ
      Label.c Label.nil (braidPos F (Braid.R x y))) = false
    rw [aMove2Sign_id w, Label.shnil, Label.zc, Label.cz]
    simp only [Bool.xor_false, Bool.xor_self]
  move₁_comp := fun {x x' x''} g f y => by
    apply fnorm_inj w
    have hpr : ∀ a b : List A.Obj, pos F (freeR A a b) = braidPos F (Braid.R a b) := fun _ _ => rfl
    have hcomp_m : aMove1Sign F (eval A (comp1 A g f)) (foldObj A y) =
        (aMove1Sign F (eval A g) (foldObj A y) ⊕ₛ aMove1Sign F (eval A f) (foldObj A y)) := by
      rw [← aMove1Sign_nat w (eval_comp A g f).hom (foldObj A y), aMove1Sign_comp w]
    simp only [GrayMonoid.vcomp, GrayMonoid.comp₁, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁,
      GrayMonoid.eqToHom₂, GrayMonoid.whiskerL, GrayMonoid.whiskerR,
      Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, fnorm_vcomp, fnorm_freeHcomp w, fnorm_id, freeAltCore_eqToHom₂ w,
      fnorm_freeMove₁ w, pos_comp1 F w, pos_whiskerL1 F w, pos_whiskerR1 F w, hpr,
      label_sh_plus, label_c_sh, Label.cl, Label.cr, hcomp_m, Bool.false_xor, Bool.xor_false]
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    generalize aMove1Sign F (eval A g) (foldObj A y) = mg
    generalize aMove1Sign F (eval A f) (foldObj A y) = mf
    generalize rDelta F x'' y = r2
    generalize rDelta F x' y = r1
    generalize rDelta F x y = r0
    generalize Label.c (braidPos F (Braid.R x'' y)) (pos F g) = cg
    generalize Label.c (braidPos F (Braid.R x'' y)) (pos F f) = cf
    generalize Label.c (Label.sh (List.length y) (pos F g)) (braidPos F (Braid.R x y)) = dg
    generalize Label.c (Label.sh (List.length y) (pos F f)) (braidPos F (Braid.R x y)) = df
    generalize Label.c (pos F g) (pos F f) = gf
    generalize Label.c (braidPos F (Braid.R x' y)) (pos F f) = mid1
    generalize Label.c (Label.sh (List.length y) (pos F g)) (braidPos F (Braid.R x' y)) = mid2
    generalize Label.c (Label.sh (List.length y) (pos F g)) (pos F f) = mid3
    refine Eq.trans ?_ (by ac_rfl : (r1 ⊕ₛ r1 ⊕ₛ gf ⊕ₛ gf ⊕ₛ mid1 ⊕ₛ mid1 ⊕ₛ mid2 ⊕ₛ mid2 ⊕ₛ mid3 ⊕ₛ mid3 ⊕ₛ
      ((mg ⊕ₛ mf) ⊕ₛ r2 ⊕ₛ r0 ⊕ₛ (cg ⊕ₛ cf) ⊕ₛ (dg ⊕ₛ df))) = _)
    repeat rw [hcancel]
  move₂_comp := fun x {y y' y''} g f => by
    apply fnorm_inj w
    have hpr : ∀ a b : List A.Obj, pos F (freeR A a b) = braidPos F (Braid.R a b) := fun _ _ => rfl
    have hcomp_m : aMove2Sign F (foldObj A x) (eval A (comp1 A g f)) =
        (aMove2Sign F (foldObj A x) (eval A g) ⊕ₛ aMove2Sign F (foldObj A x) (eval A f)) := by
      rw [← aMove2Sign_nat w (foldObj A x) (eval_comp A g f).hom, aMove2Sign_comp w]
    simp only [GrayMonoid.vcomp, GrayMonoid.comp₁, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁,
      GrayMonoid.eqToHom₂, GrayMonoid.whiskerL, GrayMonoid.whiskerR,
      Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, fnorm_vcomp, fnorm_freeHcomp w, fnorm_id, freeAltCore_eqToHom₂ w,
      fnorm_freeMove₂ w, pos_comp1 F w, pos_whiskerL1 F w, pos_whiskerR1 F w, hpr,
      label_sh_plus, label_c_sh, Label.cl, Label.cr, hcomp_m, Bool.false_xor, Bool.xor_false]
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    generalize aMove2Sign F (foldObj A x) (eval A g) = mg
    generalize aMove2Sign F (foldObj A x) (eval A f) = mf
    generalize rDelta F x y'' = r2
    generalize rDelta F x y' = r1
    generalize rDelta F x y = r0
    generalize Label.c (braidPos F (Braid.R x y'')) (Label.sh (List.length x) (pos F g)) = cg
    generalize Label.c (braidPos F (Braid.R x y'')) (Label.sh (List.length x) (pos F f)) = cf
    generalize Label.c (pos F g) (braidPos F (Braid.R x y)) = dg
    generalize Label.c (pos F f) (braidPos F (Braid.R x y)) = df
    generalize Label.c (pos F g) (pos F f) = gf
    generalize Label.c (braidPos F (Braid.R x y')) (Label.sh (List.length x) (pos F f)) = mid1
    generalize Label.c (pos F g) (braidPos F (Braid.R x y')) = mid2
    generalize Label.c (pos F g) (Label.sh (List.length x) (pos F f)) = mid3
    refine Eq.trans ?_ (by ac_rfl : (r1 ⊕ₛ r1 ⊕ₛ gf ⊕ₛ gf ⊕ₛ mid1 ⊕ₛ mid1 ⊕ₛ mid2 ⊕ₛ mid2 ⊕ₛ mid3 ⊕ₛ mid3 ⊕ₛ
      ((mg ⊕ₛ mf) ⊕ₛ r2 ⊕ₛ r0 ⊕ₛ (cg ⊕ₛ cf) ⊕ₛ (dg ⊕ₛ df))) = _)
    repeat rw [hcancel]
  move_interchange := fun {x x' y y'} u v => by
    apply fnorm_inj w
    have hpr : ∀ a b : List A.Obj, pos F (freeR A a b) = braidPos F (Braid.R a b) := fun _ _ => rfl
    simp only [GrayMonoid.vcomp, GrayMonoid.comp₁, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁,
      GrayMonoid.inter, GrayMonoid.eqToHom₂, GrayMonoid.whiskerL, GrayMonoid.whiskerR,
      Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, fnorm_vcomp, fnorm_freeHcomp w, fnorm_id, freeAltCore_eqToHom₂ w,
      fnorm_freeInter w, fnorm_freeMove₁ w, fnorm_freeMove₂ w,
      pos_comp1 F w, pos_whiskerL1 F w, pos_whiskerR1 F w, hpr,
      Label.cl, Label.cr, Bool.and_comm (F.mapHom (eval A v)) (F.mapHom (eval A u)),
      Bool.false_xor, Bool.xor_false]
    have hmi := aMove_interchange w (eval A u) (eval A v)
    generalize aMove1Sign F (eval A u) (foldObj A y') = m1y' at hmi ⊢
    generalize aMove2Sign F (foldObj A x) (eval A v) = m2x at hmi ⊢
    generalize aMove2Sign F (foldObj A x') (eval A v) = m2x' at hmi ⊢
    generalize aMove1Sign F (eval A u) (foldObj A y) = m1y at hmi ⊢
    generalize (F.mapHom (eval A u) && F.mapHom (eval A v)) = d
    generalize rDelta F x' y' = r1
    generalize rDelta F x y' = r2
    generalize rDelta F x' y = r3
    generalize rDelta F x y = r4
    generalize Label.c (braidPos F (Braid.R x' y')) (pos F u) = a1
    generalize Label.c (braidPos F (Braid.R x' y)) (pos F u) = a2
    generalize Label.c (Label.sh (List.length y') (pos F u)) (braidPos F (Braid.R x y')) = a3
    generalize Label.c (Label.sh (List.length y) (pos F u)) (braidPos F (Braid.R x y)) = a4
    generalize Label.c (braidPos F (Braid.R x' y')) (Label.sh (List.length x') (pos F v)) = b1
    generalize Label.c (braidPos F (Braid.R x y')) (Label.sh (List.length x) (pos F v)) = b2
    generalize Label.c (pos F v) (braidPos F (Braid.R x' y)) = b3
    generalize Label.c (pos F v) (braidPos F (Braid.R x y)) = b4
    generalize Label.c (pos F u) (Label.sh (List.length x) (pos F v)) = s1
    generalize Label.c (Label.sh (List.length x') (pos F v)) (pos F u) = s2
    generalize Label.c (pos F v) (Label.sh (List.length y) (pos F u)) = s3
    generalize Label.c (Label.sh (List.length y') (pos F u)) (pos F v) = s4
    generalize Label.c (braidPos F (Braid.R x' y')) (Label.sh (List.length x) (pos F v)) = t1
    generalize Label.c (Label.sh (List.length y') (pos F u)) (braidPos F (Braid.R x y)) = t2
    generalize Label.c (pos F v) (pos F u) = vu
    generalize Label.c (Label.sh (List.length y') (pos F u)) (Label.sh (List.length x) (pos F v)) = uv
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    have hL : ((d ⊕ₛ s3 ⊕ₛ s4) ⊕ₛ (b4 ⊕ₛ a4) ⊕ₛ t2 ⊕ₛ b4) ⊕ₛ
        ((m1y ⊕ₛ r3 ⊕ₛ r4 ⊕ₛ a2 ⊕ₛ a4) ⊕ₛ (b3 ⊕ₛ vu) ⊕ₛ s3 ⊕ₛ b4) ⊕ₛ
          ((m2x' ⊕ₛ r1 ⊕ₛ r3 ⊕ₛ b1 ⊕ₛ b3) ⊕ₛ (a1 ⊕ₛ s2) ⊕ₛ vu ⊕ₛ a2) ⊕ₛ
            (d ⊕ₛ s1 ⊕ₛ s2) ⊕ₛ (a1 ⊕ₛ t1) ⊕ₛ b1 ⊕ₛ a1 =
        (d ⊕ₛ d ⊕ₛ r3 ⊕ₛ r3 ⊕ₛ a1 ⊕ₛ a1 ⊕ₛ a2 ⊕ₛ a2 ⊕ₛ a4 ⊕ₛ a4 ⊕ₛ b1 ⊕ₛ b1 ⊕ₛ b3 ⊕ₛ b3 ⊕ₛ b4 ⊕ₛ b4 ⊕ₛ
         s2 ⊕ₛ s2 ⊕ₛ s3 ⊕ₛ s3 ⊕ₛ vu ⊕ₛ vu ⊕ₛ
         ((m2x' ⊕ₛ m1y) ⊕ₛ r1 ⊕ₛ r4 ⊕ₛ a1 ⊕ₛ b4 ⊕ₛ s1 ⊕ₛ s4 ⊕ₛ t1 ⊕ₛ t2)) := by ac_rfl
    rw [hL]; repeat rw [hcancel]
    rw [← hmi]
    refine Eq.trans ?_ (by ac_rfl : (r2 ⊕ₛ r2 ⊕ₛ a3 ⊕ₛ a3 ⊕ₛ b2 ⊕ₛ b2 ⊕ₛ uv ⊕ₛ uv ⊕ₛ
      ((m1y' ⊕ₛ m2x) ⊕ₛ r1 ⊕ₛ r4 ⊕ₛ a1 ⊕ₛ b4 ⊕ₛ s1 ⊕ₛ s4 ⊕ₛ t1 ⊕ₛ t2)) = _)
    repeat rw [hcancel]

/-- **Main Construction (Basamak A): Quotient-Free Sharp `StandardCrans4Tas` (`FreeAlt(A)`):**
for **every** coherent braided Gray-monoid `A` with faithful Koszul readout `w : Laws A F`,
`freeAltCrans4Tas w` is a genuine sharp `StandardCrans4Tas` whose 1-cells are alternating
braid/arrow lists (zero quotient on `A.Hom`, zero `Classical.choice`)! -/
def freeAltCrans4Tas : StandardCrans4Tas where
  toBraidedGrayMonoid := freeAltBraidedGrayMonoid w
  first_strict := free_first_strict w
  hex₁_strict _ _ _ := rfl
  second_strict := free_second_strict w
  hex₂_strict _ _ _ := rfl
  mixed_sharp a b d e := by
    have hq : comp1 A (whiskerR1 A (freeR A a d) (e ++ b)) (whiskerL1 A (a ++ d) (freeR A b e)) =
              comp1 A (whiskerL1 A (d ++ a) (freeR A b e)) (whiskerR1 A (freeR A a d) (b ++ e)) :=
      congrArg Hom1.pure (Braid.mixed_sharp a b d e)
    refine ⟨hq, ?_⟩
    apply fnorm_inj w
    rw [fnorm_freeInter w, freeAltCore_eqToHom₂ w]
    have hap := Reduction.Resolution.apart (braidPos_below F (Braid.R a d)) (braidPos F (Braid.R b e))
    have hlen : (d ++ a).length = (a ++ d).length :=
      (List.length_append (as := d) (bs := a)).trans ((Nat.add_comm _ _).trans (List.length_append (as := a) (bs := d)).symm)
    change ((F.mapHom (evalB A (Braid.R a d)) && F.mapHom (evalB A (Braid.R b e))) ⊕ₛ
            Label.c (braidPos F (Braid.R a d)) (Label.sh (a ++ d).length (braidPos F (Braid.R b e))) ⊕ₛ
            Label.c (Label.sh (d ++ a).length (braidPos F (Braid.R b e))) (braidPos F (Braid.R a d))) = false
    rw [hlen, hap.1, hap.2, braidPos_wt F, braidPos_wt F, Bool.false_xor, Bool.xor_self]

end BraidedAxioms
end BraidedConstruction

end OneCell
end TriDHTT.CransPowers.Coherent.FreeAlt
