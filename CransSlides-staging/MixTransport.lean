import MixTensor

/-! One-cell transport arguments adapted from the private proofs in
CransDichotomy.FreeAltCrans4Tas. The core here uses Mixed.strict. -/
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

namespace Cubical
theorem braid_whiskerL_nil {x y : List A.Obj} (b : Braid x y) :
    Braid.whiskerL [] b = b := by
  apply Braid.ext; exact shiftWord_zero b.word

theorem reidxA_of_eqToHom₁ {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (f : A.Hom x₁ y₁) (g : A.Hom x₂ y₂)
    (h : A.comp₁ (A.hom2Cat.eqToHom₁ hy) f = A.comp₁ g (A.hom2Cat.eqToHom₁ hx)) :
    reidxA A hx hy f = g := by
  cases hx; cases hy
  have h1 : A.comp₁ (A.id₁ y₁) f = f := A.hom2Cat.id_comp₁ f
  have h2 : A.comp₁ g (A.id₁ x₁) = g := A.hom2Cat.comp₁_id g
  exact h1.symm.trans (h.trans h2)

theorem reidx1_eq_conj_symm {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p : Hom1 A x₂ y₂) :
    comp1 A ((core A).eqToHom₁ hy) (reidx1 A hx.symm hy.symm p) =
    comp1 A p ((core A).eqToHom₁ hx) := by
  cases hx; cases hy
  exact (id_comp1 A p).trans (comp1_id A p).symm

theorem whiskerL1_nil {x y : List A.Obj} : (p : Hom1 A x y) →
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

theorem whiskerR1_nil {x y : List A.Obj} : (p : Hom1 A x y) →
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

theorem whiskerL1_append (a b : List A.Obj) {x y : List A.Obj} : (p : Hom1 A x y) →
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

theorem whiskerR1_append {x y : List A.Obj} : (p : Hom1 A x y) → (a b : List A.Obj) →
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

theorem whisker_mid1 (a : List A.Obj) {x y : List A.Obj} : (p : Hom1 A x y) → (b : List A.Obj) →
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

end Cubical

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

