import CransDichotomy.GeneralWordCrans4Tas

/-!
# Constructive Right-Angled Artin Group (RAAG) Normal Form for Sharp Braidings

To bypass the `LEM` / `LPO` choice obstruction (`WordChoice`, `WordOddChoice`,
`WordBoundary`) discovered for the rigid-quotient model `W(A)`, we build a
**representative-preserving** sharp `StandardCrans4Tas` whose 1-cells never
quotient `A.Hom`.

The key observation is that **none** of the 1-cell equalities required by
`StandardCrans4Tas` (`R_inv`, `R_rev`, `R_unitL`, `R_unitR`, `first_strict`,
`second_strict`, `mixed_sharp`) require the Yang–Baxter equation as a strict
1-cell equality! They require **only**:
1. Free-group cancellation: `σᵢ⁻¹ ∘ σᵢ = id` and `σᵢ ∘ σᵢ⁻¹ = id`,
2. Far commutativity: `σᵢ^ε₁ ∘ σⱼ^ε₂ = σⱼ^ε₂ ∘ σᵢ^ε₁` whenever `|i - j| ≥ 2`.

This is the path-graph Right-Angled Artin Group (RAAG), which admits a
5-line confluent left-insertion normal form `ins` with **zero axioms** and
computable evaluation `evalB : Braid x y → A.Hom (V x) (V y)` for any
`BraidedGrayMonoid A`!
-/

namespace TriDHTT.CransPowers.Coherent.FreeBraid

set_option autoImplicit false

/-! ## 1. Untyped Path-Graph RAAG with Confluent Shortlex Insertion -/

/-- A signed adjacent-transposition generator: `(i, false)` is `σᵢ`, `(i, true)` is `σᵢ⁻¹`. -/
abbrev Step := Nat × Bool

/-- Two generators at indices `i, j` commute iff `|i - j| ≥ 2`. -/
def comm (i j : Nat) : Bool :=
  decide (i + 2 ≤ j ∨ j + 2 ≤ i)

theorem comm_symm (i j : Nat) : comm i j = comm j i := by
  unfold comm
  if h : i + 2 ≤ j ∨ j + 2 ≤ i then
    have h' : j + 2 ≤ i ∨ i + 2 ≤ j := h.symm
    simp [h, h']
  else
    have h' : ¬(j + 2 ≤ i ∨ i + 2 ≤ j) := fun hc => h hc.symm
    simp [h, h']

theorem comm_self (i : Nat) : comm i i = false := by
  unfold comm
  have : ¬(i + 2 ≤ i ∨ i + 2 ≤ i) := by omega
  exact decide_eq_false this

private theorem if_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem if_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

theorem comm_iff (i j : Nat) : comm i j = true ↔ i + 2 ≤ j ∨ j + 2 ≤ i := by
  unfold comm; exact decide_eq_true_iff

/-- Inverse of a single generator. -/
def invStep (g : Step) : Step := (g.1, !g.2)

@[simp] theorem invStep_invStep (g : Step) : invStep (invStep g) = g := by
  cases g with | mk i s => simp [invStep]

/-- Confluent left-insertion into a normal-form word. -/
def ins (g : Step) : List Step → List Step
  | [] => [g]
  | h :: t =>
    if g.1 = h.1 ∧ g.2 ≠ h.2 then t
    else if comm g.1 h.1 = true ∧ h.1 < g.1 then h :: ins g t
    else g :: h :: t

/-- Normalize any word by folding `ins` from the right. -/
def nf : List Step → List Step
  | [] => []
  | g :: w => ins g (nf w)

/-- Predicate asserting a word is already in normal form. -/
def IsNF : List Step → Prop
  | [] => True
  | [_] => True
  | g :: h :: t =>
    ¬(g.1 = h.1 ∧ g.2 ≠ h.2) ∧
    ¬(comm g.1 h.1 = true ∧ h.1 < g.1) ∧
    IsNF (h :: t)

theorem isNF_tail {g : Step} {t : List Step} (h : IsNF (g :: t)) : IsNF t := by
  cases t with
  | nil => trivial
  | cons m t' => exact h.2.2

theorem ins_isNF (g : Step) : ∀ {w : List Step}, IsNF w → IsNF (ins g w) := by
  intro w hw
  induction w with
  | nil => trivial
  | cons h t ih =>
    simp only [ins]
    split
    · exact isNF_tail hw
    · rename_i hnc
      split
      · rename_i hcm
        have iht := ih (isNF_tail hw)
        cases ht : ins g t with
        | nil => trivial
        | cons m t' =>
          rw [ht] at iht
          refine ⟨?_, ?_, iht⟩
          · -- Show `¬(h.1 = m.1 ∧ h.2 ≠ m.2)`
            cases t with
            | nil =>
              simp only [ins, List.cons.injEq] at ht
              rcases ht with ⟨rfl, _⟩
              intro ⟨heq, _⟩; exact Nat.ne_of_lt hcm.2 heq
            | cons k t'' =>
              simp only [ins] at ht
              split at ht
              · rename_i hgk
                subst ht
                have hk_nf : IsNF (k :: m :: t') := hw.2.2
                intro ⟨heq, _⟩
                have hcomm_km : comm k.1 m.1 = true := by
                  rw [← heq, ← hgk.1]
                  exact hcm.1
                have hlt_mk : m.1 < k.1 := by
                  rw [← heq, ← hgk.1]; exact hcm.2
                exact hk_nf.2.1 ⟨hcomm_km, hlt_mk⟩
              · split at ht
                · injection ht with hkm _
                  subst hkm
                  exact hw.1
                · injection ht with hgm _
                  subst hgm
                  intro ⟨heq, _⟩; exact Nat.ne_of_lt hcm.2 heq
          · -- Show `¬(comm h.1 m.1 = true ∧ m.1 < h.1)`
            cases t with
            | nil =>
              simp only [ins, List.cons.injEq] at ht
              rcases ht with ⟨rfl, _⟩
              intro ⟨_, hlt⟩; exact Nat.lt_asymm hcm.2 hlt
            | cons k t'' =>
              simp only [ins] at ht
              split at ht
              · subst ht
                have hk_nf : IsNF (k :: m :: t') := hw.2.2
                intro ⟨hcm_hm, hlt_mh⟩
                have hgk : g.1 = k.1 := by rename_i hc; exact hc.1
                have hlt_mk : m.1 < k.1 := Nat.lt_trans hlt_mh (hgk ▸ hcm.2)
                have hcm_km : comm k.1 m.1 = true := by
                  rw [comm_iff] at hcm_hm ⊢
                  rw [comm_iff] at hcm
                  have h1 : h.1 + 2 ≤ k.1 := by
                    rcases hcm.1 with hle | hle <;> omega
                  omega
                exact hk_nf.2.1 ⟨hcm_km, hlt_mk⟩
              · split at ht
                · injection ht with hkm _
                  subst hkm
                  exact hw.2.1
                · injection ht with hgm _
                  subst hgm
                  intro ⟨_, hlt⟩; exact Nat.lt_asymm hcm.2 hlt
      · rename_i hncm
        exact ⟨hnc, hncm, hw⟩

theorem nf_isNF (w : List Step) : IsNF (nf w) := by
  induction w with
  | nil => trivial
  | cons g w ih => exact ins_isNF g ih

/-- Fundamental commutation lemma: if `comm g.1 h.1 = true`, then `ins g` and `ins h`
commute on every normal form `w`. -/
theorem ins_comm {g h : Step} (hgh : comm g.1 h.1 = true) :
    ∀ {w : List Step}, IsNF w → ins g (ins h w) = ins h (ins g w) := by
  -- Reduce to the case `g.1 < h.1` by symmetry
  suffices hlt : ∀ {a b : Step}, comm a.1 b.1 = true → a.1 < b.1 →
      ∀ {w : List Step}, IsNF w → ins a (ins b w) = ins b (ins a w) by
    intro w hw
    have hne : g.1 ≠ h.1 := by
      rw [comm_iff] at hgh; omega
    rcases Nat.lt_or_gt_of_ne hne with h1 | h2
    · exact hlt hgh h1 hw
    · exact (hlt ((comm_symm g.1 h.1) ▸ hgh) h2 hw).symm
  intro a b hab hlt_ab w hw
  have hba : comm b.1 a.1 = true := (comm_symm a.1 b.1) ▸ hab
  have hab_le : a.1 + 2 ≤ b.1 := by rw [comm_iff] at hab; omega
  induction w with
  | nil =>
    simp only [ins]
    have hne1 : b.1 ≠ a.1 := by omega
    have hne2 : a.1 ≠ b.1 := by omega
    have hnot_lt : ¬(b.1 < a.1) := by omega
    simp [hne1, hne2, hba, hlt_ab, hnot_lt]
  | cons k t ih =>
    -- Case split on whether `a` cancels `k`, `b` cancels `k`, etc.
    by_cases hak : a.1 = k.1 ∧ a.2 ≠ k.2
    · -- `a` cancels `k`
      have hbk_ne : ¬(b.1 = k.1 ∧ b.2 ≠ k.2) := by intro ⟨heq, _⟩; omega
      have hbk_cm : comm b.1 k.1 = true ∧ k.1 < b.1 := ⟨hak.1 ▸ hba, hak.1 ▸ hlt_ab⟩
      simp only [ins, if_t hak, if_f hbk_ne, if_t hbk_cm]
    · by_cases hbk : b.1 = k.1 ∧ b.2 ≠ k.2
      · -- `b` cancels `k`
        have hak_not_cm : ¬(comm a.1 k.1 = true ∧ k.1 < a.1) := by
          intro ⟨_, hlt⟩; omega
        have hba_ne : ¬(b.1 = a.1 ∧ b.2 ≠ a.2) := by intro ⟨heq, _⟩; omega
        have hba_cm : comm b.1 a.1 = true ∧ a.1 < b.1 := ⟨hba, hlt_ab⟩
        simp only [ins, if_t hbk, if_f hak, if_f hak_not_cm, if_f hba_ne, if_t hba_cm]
        cases t with
        | nil => rfl
        | cons m t' =>
          have hkm : ¬(comm k.1 m.1 = true ∧ m.1 < k.1) := hw.2.1
          have hm_gt : a.1 < m.1 := by
            rcases Nat.lt_or_ge a.1 m.1 with hlt | hle
            · exact hlt
            · exfalso
              have hcm_km : comm k.1 m.1 = true := by rw [comm_iff]; omega
              exact hkm ⟨hcm_km, by omega⟩
          have ham_ne : ¬(a.1 = m.1 ∧ a.2 ≠ m.2) := by intro ⟨heq, _⟩; omega
          have ham_not_lt : ¬(comm a.1 m.1 = true ∧ m.1 < a.1) := by intro ⟨_, hlt⟩; omega
          simp only [ins, if_f ham_ne, if_f ham_not_lt]
      · -- Neither `a` nor `b` cancels `k`
        by_cases ha_pass : comm a.1 k.1 = true ∧ k.1 < a.1
        · have hb_pass : comm b.1 k.1 = true ∧ k.1 < b.1 := by
            rw [comm_iff] at ha_pass ⊢
            exact ⟨by omega, by omega⟩
          simp only [ins, if_f hak, if_f hbk, if_t ha_pass, if_t hb_pass]
          exact congrArg (k :: ·) (ih (isNF_tail hw))
        · by_cases hb_pass : comm b.1 k.1 = true ∧ k.1 < b.1
          · have hba_ne : ¬(b.1 = a.1 ∧ b.2 ≠ a.2) := by intro ⟨heq, _⟩; omega
            have hba_cm : comm b.1 a.1 = true ∧ a.1 < b.1 := ⟨hba, hlt_ab⟩
            simp only [ins, if_f hak, if_f hbk, if_f ha_pass, if_t hb_pass,
              if_f hba_ne, if_t hba_cm]
          · have hba_ne : ¬(b.1 = a.1 ∧ b.2 ≠ a.2) := by intro ⟨heq, _⟩; omega
            have hab_ne : ¬(a.1 = b.1 ∧ a.2 ≠ b.2) := by intro ⟨heq, _⟩; omega
            have hba_cm : comm b.1 a.1 = true ∧ a.1 < b.1 := ⟨hba, hlt_ab⟩
            have hab_not_lt : ¬(comm a.1 b.1 = true ∧ b.1 < a.1) := by intro ⟨_, hlt⟩; omega
            simp only [ins, if_f hak, if_f hbk, if_f ha_pass, if_f hb_pass,
              if_f hba_ne, if_f hab_ne, if_t hba_cm, if_f hab_not_lt]

/-- Free-group cancellation on normal forms: `ins (invStep g) (ins g w) = w`. -/
theorem ins_inv (g : Step) : ∀ {w : List Step}, IsNF w → ins (invStep g) (ins g w) = w := by
  intro w hw
  induction w with
  | nil =>
    cases g with
    | mk i s =>
      simp only [ins, invStep]
      have hne : (!s) ≠ s := by cases s <;> decide
      simp [hne]
  | cons k t ih =>
    by_cases hgk : g.1 = k.1 ∧ g.2 ≠ k.2
    · have hkeq : invStep g = k := by
        cases g with | mk ig sg =>
        cases k with | mk ik sk =>
        simp only [invStep] at *
        have hs : (!sg) = sk := by cases sg <;> cases sk <;> simp_all
        exact Prod.ext hgk.1 hs
      simp only [ins, if_t hgk, hkeq]
      cases t with
      | nil => rfl
      | cons m t' =>
        simp only [ins, if_f hw.1, if_f hw.2.1]
    · by_cases hg_pass : comm g.1 k.1 = true ∧ k.1 < g.1
      · have hgi_ne : ¬((invStep g).1 = k.1 ∧ (invStep g).2 ≠ k.2) := by
          intro ⟨heq, _⟩; simp [invStep] at heq; omega
        have hgi_pass : comm (invStep g).1 k.1 = true ∧ k.1 < (invStep g).1 := by
          simpa [invStep] using hg_pass
        simp only [ins, if_f hgk, if_t hg_pass, if_f hgi_ne, if_t hgi_pass]
        exact congrArg (k :: ·) (ih (isNF_tail hw))
      · have hcancel : (invStep g).1 = g.1 ∧ (invStep g).2 ≠ g.2 := by
          cases g with | mk i s =>
          exact ⟨rfl, by cases s <;> simp [invStep]⟩
        simp only [ins, if_f hgk, if_f hg_pass, if_t hcancel]

/-- Folding `ins` over a list `u` onto a normal form `w`. -/
def appNF : List Step → List Step → List Step
  | [], w => w
  | g :: u, w => ins g (appNF u w)

theorem appNF_isNF (u : List Step) {w : List Step} (hw : IsNF w) : IsNF (appNF u w) := by
  induction u with
  | nil => exact hw
  | cons g u ih => exact ins_isNF g ih

theorem appNF_nil_right (u : List Step) : appNF u [] = nf u := by
  induction u with
  | nil => rfl
  | cons g u ih => simp only [appNF, nf, ih]

theorem appNF_append (u v w : List Step) : appNF (u ++ v) w = appNF u (appNF v w) := by
  induction u with
  | nil => rfl
  | cons g u ih => simp only [List.cons_append, appNF, ih]

theorem appNF_idempotent {w : List Step} (hw : IsNF w) : nf w = w := by
  induction w with
  | nil => rfl
  | cons g t ih =>
    simp only [nf, ih (isNF_tail hw)]
    cases t with
    | nil => rfl
    | cons m t' => simp only [ins, hw.1, hw.2.1, ↓reduceIte]

/-- Inverse of a raw word (reverse and invert every generator). -/
def invWord : List Step → List Step
  | [] => []
  | g :: u => invWord u ++ [invStep g]

theorem appNF_inv_left (u : List Step) {w : List Step} (hw : IsNF w) :
    appNF (invWord u) (appNF u w) = w := by
  induction u with
  | nil => rfl
  | cons g u ih =>
    simp only [invWord, appNF_append, appNF]
    exact (congrArg (appNF (invWord u)) (ins_inv g (appNF_isNF u hw))).trans ih

theorem invWord_invWord (u : List Step) : invWord (invWord u) = u := by
  induction u with
  | nil => rfl
  | cons g u ih =>
    have happ : ∀ a b, invWord (a ++ b) = invWord b ++ invWord a := by
      intro a; induction a with
      | nil => intro b; simp [invWord]
      | cons x a iha => intro b; simp [invWord, iha, List.append_assoc]
    simp [invWord, happ, ih]

theorem appNF_inv_right (u : List Step) {w : List Step} (hw : IsNF w) :
    appNF u (appNF (invWord u) w) = w := by
  have h := appNF_inv_left (invWord u) hw
  rwa [invWord_invWord] at h

/-- Shifting all generator indices by `k`. -/
def shiftStep (k : Nat) (g : Step) : Step := (k + g.1, g.2)

def shiftWord (k : Nat) : List Step → List Step := List.map (shiftStep k)

@[simp] theorem shiftWord_nil (k : Nat) : shiftWord k [] = [] := rfl
@[simp] theorem shiftWord_cons (k : Nat) (g : Step) (u : List Step) :
    shiftWord k (g :: u) = shiftStep k g :: shiftWord k u := rfl
@[simp] theorem shiftWord_append (k : Nat) (u v : List Step) :
    shiftWord k (u ++ v) = shiftWord k u ++ shiftWord k v := List.map_append

theorem comm_shift (k i j : Nat) : comm (k + i) (k + j) = comm i j := by
  unfold comm
  have h : (k + i + 2 ≤ k + j ∨ k + j + 2 ≤ k + i) ↔ (i + 2 ≤ j ∨ j + 2 ≤ i) :=
    ⟨fun hp => hp.imp (by omega) (by omega), fun hp => hp.imp (by omega) (by omega)⟩
  if hp : i + 2 ≤ j ∨ j + 2 ≤ i then
    rw [decide_eq_true hp, decide_eq_true (h.mpr hp)]
  else
    rw [decide_eq_false hp, decide_eq_false (mt h.mp hp)]

theorem ins_shift (k : Nat) (g : Step) (w : List Step) :
    ins (shiftStep k g) (shiftWord k w) = shiftWord k (ins g w) := by
  induction w with
  | nil => rfl
  | cons h t ih =>
    simp only [shiftWord_cons, ins, shiftStep, comm_shift]
    have h1 : (k + g.1 = k + h.1 ∧ g.2 ≠ h.2) ↔ (g.1 = h.1 ∧ g.2 ≠ h.2) :=
      ⟨fun ⟨a, b⟩ => ⟨Nat.add_left_cancel a, b⟩, fun ⟨a, b⟩ => ⟨congrArg (k + ·) a, b⟩⟩
    have h2 : (comm g.1 h.1 = true ∧ k + h.1 < k + g.1) ↔ (comm g.1 h.1 = true ∧ h.1 < g.1) :=
      ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, by omega⟩⟩
    if hc : g.1 = h.1 ∧ g.2 ≠ h.2 then
      simp only [if_t hc, if_t (h1.mpr hc)]
    else if hm : comm g.1 h.1 = true ∧ h.1 < g.1 then
      simp only [if_f hc, if_f (mt h1.mp hc), if_t hm, if_t (h2.mpr hm), shiftWord_cons]
      exact congrArg _ ih
    else
      simp only [if_f hc, if_f (mt h1.mp hc), if_f hm, if_f (mt h2.mp hm), shiftWord_cons, shiftStep]

theorem appNF_shift (k : Nat) (u w : List Step) :
    appNF (shiftWord k u) (shiftWord k w) = shiftWord k (appNF u w) := by
  induction u with
  | nil => rfl
  | cons g u ih => simp only [shiftWord_cons, appNF, ih, ins_shift]

theorem nf_shift (k : Nat) (u : List Step) : nf (shiftWord k u) = shiftWord k (nf u) := by
  simpa [appNF_nil_right] using appNF_shift k u []

theorem shiftWord_zero (u : List Step) : shiftWord 0 u = u := by
  induction u with
  | nil => rfl
  | cons g u ih =>
    cases g with | mk i s =>
    simp only [shiftWord_cons, shiftStep, Nat.zero_add, ih]

theorem shiftWord_add (m n : Nat) (u : List Step) :
    shiftWord m (shiftWord n u) = shiftWord (m + n) u := by
  induction u with
  | nil => rfl
  | cons g u ih =>
    cases g with | mk i s =>
    simp only [shiftWord_cons, shiftStep, Nat.add_assoc, ih]

/-- Every generator in `u` has index strictly below `b`. -/
def Below (b : Nat) (u : List Step) : Prop := ∀ g ∈ u, g.1 < b

/-- Every generator in `v` has index at least `a`. -/
def Above (a : Nat) (v : List Step) : Prop := ∀ g ∈ v, a ≤ g.1

/-- Disjointness: if `u` is below `b` and `v` is above `b + 1`, every generator of `u`
commutes with every generator of `v`, so `appNF u (appNF v w) = appNF v (appNF u w)`! -/
theorem appNF_comm_disjoint {b : Nat} {u v : List Step}
    (hu : Below b u) (hv : Above (b + 1) v) :
    ∀ {w : List Step}, IsNF w → appNF u (appNF v w) = appNF v (appNF u w) := by
  induction u with
  | nil => intro w _; rfl
  | cons g u ihu =>
    intro w hw
    have hg : g.1 < b := hu g (List.mem_cons_self ..)
    have hu' : Below b u := fun x hx => hu x (List.mem_cons_of_mem _ hx)
    simp only [appNF]
    rw [ihu hu' hw]
    -- Now push `ins g` past `appNF v`
    have hpush : ∀ {v' : List Step}, Above (b + 1) v' →
        ∀ {z : List Step}, IsNF z → ins g (appNF v' z) = appNF v' (ins g z) := by
      intro v' hv'
      induction v' with
      | nil => intro z _; rfl
      | cons k t ihv =>
        intro z hz
        have hk : b + 1 ≤ k.1 := hv' k (List.mem_cons_self ..)
        have ht : Above (b + 1) t := fun x hx => hv' x (List.mem_cons_of_mem _ hx)
        have hgk : comm g.1 k.1 = true := by rw [comm_iff]; omega
        simp only [appNF]
        rw [ins_comm hgk (appNF_isNF t hz), ihv ht hz]
    exact hpush hv (appNF_isNF u hw)

/-! ## 2. Block-Crossing Words `tileR` and `tileS` & Sharp Axioms -/

/-- Single strand at index `0` crossing past `n` strands to its right:
`σ_{n-1} ∘ ⋯ ∘ σ_1 ∘ σ_0` (note: head of list is applied LAST, i.e., composition order!). -/
def tileR1 (k : Nat) : Nat → List Step
  | 0 => []
  | n + 1 => shiftWord (k + 1) (tileR1 0 n) ++ [(k, false)]

theorem tileR1_shift (k n : Nat) : tileR1 k n = shiftWord k (tileR1 0 n) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [tileR1, shiftWord_append, shiftWord_cons, shiftWord_nil, shiftStep, Nat.add_zero]
    rw [shiftWord_add]

theorem tileR1_add (m n : Nat) :
    tileR1 0 (m + n) = shiftWord m (tileR1 0 n) ++ tileR1 0 m := by
  induction m with
  | zero =>
    simp [tileR1, shiftWord_zero]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [tileR1, ih, shiftWord_append, shiftWord_add, Nat.add_comm 1 m, List.append_assoc]

theorem tileR1_below (n : Nat) : Below n (tileR1 0 n) := by
  induction n with
  | zero => intro g hg; cases hg
  | succ n ih =>
    intro g hg
    simp only [tileR1, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · simp only [shiftWord, List.mem_map] at hg
      rcases hg with ⟨x, hx, rfl⟩
      have := ih x hx
      simp [shiftStep]; omega
    · omega

/-- Block crossing of `m` strands over `n` strands:
`R(m, n) = (R(1, n) ▷ (m - 1)) ∘ (1 ◁ R(m - 1, n))` — head of list is outer (left) composition. -/
def tileR : Nat → Nat → List Step
  | 0, _ => []
  | m + 1, n => tileR1 0 n ++ shiftWord 1 (tileR m n)

theorem tileR_zero_right (m : Nat) : tileR m 0 = [] := by
  induction m with
  | zero => rfl
  | succ m ih => simp [tileR, tileR1, ih, shiftWord]

theorem tileR_below (m n : Nat) : Below (m + n - 1) (tileR m n) := by
  induction m with
  | zero => intro g hg; cases hg
  | succ m ih =>
    intro g hg
    simp only [tileR, List.mem_append] at hg
    rcases hg with hg | hg
    · have h := tileR1_below n g hg
      omega
    · simp only [shiftWord, List.mem_map] at hg
      rcases hg with ⟨x, hx, rfl⟩
      have h := ih x hx
      simp only [shiftStep]
      cases m with
      | zero => cases hx
      | succ m' => omega

/-- **Sharp Axiom 1 (`first_strict`):** `R(a + b, c) = (R(a, c) ▷ b) ∘ (a ◁ R(b, c))`
holds **literally on raw words** (and hence on normal forms!). -/
theorem tileR_first (a b c : Nat) :
    tileR (a + b) c = tileR a c ++ shiftWord a (tileR b c) := by
  induction a with
  | zero => simp [tileR, shiftWord_zero]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [tileR, ih, shiftWord_append, shiftWord_add, Nat.add_comm 1 a, List.append_assoc]

/-- Master confluence lemma: `appNF (ins g v) w = ins g (appNF v w)` for normal forms `v, w`. -/
theorem appNF_ins_left (g : Step) :
    ∀ {v w : List Step}, IsNF v → IsNF w → appNF (ins g v) w = ins g (appNF v w) := by
  intro v w hv hw
  induction v with
  | nil => rfl
  | cons h t ih =>
    simp only [ins]
    split
    · rename_i hgh
      have heq : g = invStep h := by
        cases g with | mk ig sg =>
        cases h with | mk ih_ sh =>
        simp only [invStep]
        have hs : sg = !sh := by cases sg <;> cases sh <;> simp_all
        exact Prod.ext hgh.1 hs
      rw [heq, appNF, ins_inv h (appNF_isNF t hw)]
    · split
      · rename_i _ hcm
        simp only [appNF, ih (isNF_tail hv)]
        exact (ins_comm hcm.1 (appNF_isNF t hw)).symm
      · rfl

/-- Normalization on the left is absorbed by `appNF`: `appNF (nf u) w = appNF u w`. -/
theorem appNF_nf_left (u : List Step) {w : List Step} (hw : IsNF w) :
    appNF (nf u) w = appNF u w := by
  induction u with
  | nil => rfl
  | cons g u ih =>
    simp only [nf, appNF]
    rw [appNF_ins_left g (nf_isNF u) hw, ih]

theorem appNF_eq_of_nf_eq {u v : List Step} (h : nf u = nf v) {w : List Step} (hw : IsNF w) :
    appNF u w = appNF v w := by
  rw [← appNF_nf_left u hw, h, appNF_nf_left v hw]

/-- **Sharp Axiom 2 (`second_strict`):** `R(a, b + c) = (b ◁ R(a, c)) ∘ (R(a, b) ▷ c)`
holds on normal forms using ONLY far commutativity (`appNF_comm_disjoint`)! -/
theorem tileR_second_nf (a b c : Nat) :
    nf (tileR a (b + c)) = nf (shiftWord b (tileR a c) ++ tileR a b) := by
  induction a with
  | zero => simp [tileR, shiftWord, nf]
  | succ a ih =>
    have hshift : nf (shiftWord 1 (tileR a (b + c))) =
        nf (shiftWord (b + 1) (tileR a c) ++ shiftWord 1 (tileR a b)) := by
      rw [nf_shift, ih, ← nf_shift, shiftWord_append, shiftWord_add, Nat.add_comm 1 b]
    rw [← appNF_nil_right, ← appNF_nil_right]
    simp only [tileR, tileR1_add b c, List.append_assoc, appNF_append]
    rw [appNF_eq_of_nf_eq hshift (by trivial)]
    simp only [appNF_append]
    have hbel : Below b (tileR1 0 b) := tileR1_below b
    have habv : Above (b + 1) (shiftWord (b + 1) (tileR a c)) := by
      intro g hg
      simp only [shiftWord, List.mem_map] at hg
      rcases hg with ⟨x, _, rfl⟩
      simp only [shiftStep]; omega
    rw [appNF_comm_disjoint hbel habv (appNF_isNF _ (by trivial))]
    rw [shiftWord_append, shiftWord_add, appNF_append]

/-- **Sharp Axiom 3 (`mixed_sharp`):** Disjoint block braidings commute strictly on normal forms:
`(R(a, c) ▷ (d + b)) ∘ ((a + c) ◁ R(b, d)) = ((c + a) ◁ R(b, d)) ∘ (R(a, c) ▷ (b + d))`! -/
theorem tileR_mixed_nf (a b c d : Nat) :
    nf (tileR a c ++ shiftWord (a + c) (tileR b d)) =
      nf (shiftWord (c + a) (tileR b d) ++ tileR a c) := by
  rw [Nat.add_comm c a, ← appNF_nil_right, ← appNF_nil_right, appNF_append, appNF_append]
  cases hac : a + c with
  | zero =>
    have ha : a = 0 := by omega
    have hc : c = 0 := by omega
    subst ha; subst hc
    simp [tileR, appNF]
  | succ k =>
    have hbel : Below k (tileR a c) := by
      have h := tileR_below a c
      rw [hac] at h
      simpa using h
    have habv : Above (k + 1) (shiftWord (k + 1) (tileR b d)) := by
      intro g hg
      simp only [shiftWord, List.mem_map] at hg
      rcases hg with ⟨x, _, rfl⟩
      simp only [shiftStep]; omega
    exact appNF_comm_disjoint hbel habv (by trivial)

/-! ## 3. Typed Word Action & Strict Sharp Braided Monoidal 1-Category `Braid` -/

/-- Swap positions `i` and `i + 1` in a list (identity if out of bounds). -/
def swapAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | _, [a] => [a]
  | 0, a :: b :: t => b :: a :: t
  | i + 1, a :: b :: t => a :: swapAt i (b :: t)

@[simp] theorem swapAt_length {α : Type} (i : Nat) (x : List α) :
    (swapAt i x).length = x.length := by
  induction i generalizing x with
  | zero =>
    cases x with
    | nil => rfl
    | cons a t => cases t <;> rfl
  | succ i ih =>
    cases x with
    | nil => rfl
    | cons a t =>
      cases t with
      | nil => rfl
      | cons b t' => simp only [swapAt, List.length_cons, ih]

theorem swapAt_involutive {α : Type} (i : Nat) (x : List α) :
    swapAt i (swapAt i x) = x := by
  induction i generalizing x with
  | zero =>
    cases x with
    | nil => rfl
    | cons a t => cases t <;> rfl
  | succ i ih =>
    cases x with
    | nil => rfl
    | cons a t =>
      cases t with
      | nil => rfl
      | cons b t' =>
        simp only [swapAt]
        cases h : swapAt i (b :: t') with
        | nil =>
          have hlen := swapAt_length i (b :: t')
          rw [h] at hlen; exact False.elim (Nat.noConfusion hlen)
        | cons c t'' =>
          change a :: swapAt i (c :: t'') = a :: b :: t'
          rw [← h, ih]

theorem swapAt_comm {α : Type} {i j : Nat} (hij : comm i j = true) (x : List α) :
    swapAt i (swapAt j x) = swapAt j (swapAt i x) := by
  suffices hlt : ∀ {a b : Nat}, a + 2 ≤ b → ∀ (y : List α),
      swapAt a (swapAt b y) = swapAt b (swapAt a y) by
    rw [comm_iff] at hij
    rcases hij with h1 | h2
    · exact hlt h1 x
    · exact (hlt h2 x).symm
  intro a b hab y
  induction a generalizing b y with
  | zero =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hab)
    | succ b' =>
      cases b' with
      | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hab))
      | succ b'' =>
        cases y with
        | nil => rfl
        | cons u t =>
          cases t with
          | nil => rfl
          | cons v t' =>
            cases t' with
            | nil => rfl
            | cons w t'' => rfl
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hab)
    | succ b' =>
      cases y with
      | nil => rfl
      | cons u t =>
        cases t with
        | nil => rfl
        | cons v t' =>
          have h1 : (swapAt b' (v :: t')).length = (v :: t').length := swapAt_length b' (v :: t')
          have h2 : (swapAt a (v :: t')).length = (v :: t').length := swapAt_length a (v :: t')
          change swapAt (a + 1) (u :: swapAt b' (v :: t')) = swapAt (b' + 1) (u :: swapAt a (v :: t'))
          cases hb : swapAt b' (v :: t') with
          | nil => rw [hb] at h1; exact False.elim (Nat.noConfusion h1)
          | cons p ps =>
            cases ha : swapAt a (v :: t') with
            | nil => rw [ha] at h2; exact False.elim (Nat.noConfusion h2)
            | cons q qs =>
              change u :: swapAt a (p :: ps) = u :: swapAt b' (q :: qs)
              rw [← hb, ← ha]
              exact congrArg (u :: ·) (ih (Nat.le_of_succ_le_succ hab) (v :: t'))

theorem swapAt_append_left {α : Type} (a : List α) (i : Nat) (x : List α) :
    swapAt (a.length + i) (a ++ x) = a ++ swapAt i x := by
  induction a with
  | nil => simp
  | cons u a ih =>
    simp only [List.length_cons, Nat.succ_add, List.cons_append]
    cases ha : a ++ x with
    | nil =>
      have hx : x = [] := (List.append_eq_nil_iff.mp ha).2
      have ha' : a = [] := (List.append_eq_nil_iff.mp ha).1
      subst ha'; subst hx; simp [swapAt]
    | cons v t =>
      simp only [swapAt, ← ha, ih]

theorem swapAt_append_right {α : Type} {i : Nat} (x y : List α) (hi : i + 1 < x.length) :
    swapAt i (x ++ y) = swapAt i x ++ y := by
  induction i generalizing x with
  | zero =>
    cases x with
    | nil => simp at hi
    | cons u t =>
      cases t with
      | nil => simp at hi
      | cons v t' => rfl
  | succ i ih =>
    cases x with
    | nil => simp at hi
    | cons u t =>
      cases t with
      | nil => simp at hi
      | cons v t' =>
        simp only [List.cons_append, swapAt]
        exact congrArg (u :: ·) (ih (v :: t') (by simp at hi ⊢; omega))

/-- Apply a raw word of steps (composition order: head applied LAST, tail applied FIRST). -/
def applyWord {α : Type} : List Step → List α → List α
  | [], x => x
  | g :: w, x => swapAt g.1 (applyWord w x)

@[simp] theorem applyWord_length {α : Type} (w : List Step) (x : List α) :
    (applyWord w x).length = x.length := by
  induction w with
  | nil => rfl
  | cons g w ih => simp only [applyWord, swapAt_length, ih]

theorem applyWord_append {α : Type} (u v : List Step) (x : List α) :
    applyWord (u ++ v) x = applyWord u (applyWord v x) := by
  induction u with
  | nil => rfl
  | cons g u ih => simp only [List.cons_append, applyWord, ih]

theorem applyWord_ins {α : Type} (g : Step) (w : List Step) (x : List α) :
    applyWord (ins g w) x = swapAt g.1 (applyWord w x) := by
  induction w with
  | nil => rfl
  | cons h t ih =>
    simp only [ins]
    split
    · rename_i hc
      simp only [applyWord, hc.1, swapAt_involutive]
    · split
      · rename_i _ hm
        simp only [applyWord, ih]
        exact (swapAt_comm hm.1 (applyWord t x)).symm
      · rfl

theorem applyWord_appNF {α : Type} (u w : List Step) (x : List α) :
    applyWord (appNF u w) x = applyWord u (applyWord w x) := by
  induction u with
  | nil => rfl
  | cons g u ih => simp only [appNF, applyWord_ins, applyWord, ih]

theorem applyWord_nf {α : Type} (u : List Step) (x : List α) :
    applyWord (nf u) x = applyWord u x := by
  rw [← appNF_nil_right, applyWord_appNF]; rfl

theorem applyWord_shift {α : Type} (a : List α) (w : List Step) (x : List α) :
    applyWord (shiftWord a.length w) (a ++ x) = a ++ applyWord w x := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [shiftWord_cons, applyWord, ih, shiftStep, swapAt_append_left]

theorem applyWord_right {α : Type} (w : List Step) (x y : List α) (hw : Below (x.length - 1) w) :
    applyWord w (x ++ y) = applyWord w x ++ y := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    have hg : g.1 < x.length - 1 := hw g (List.mem_cons_self ..)
    have hw' : Below (x.length - 1) w := fun k hk => hw k (List.mem_cons_of_mem _ hk)
    simp only [applyWord, ih hw']
    exact swapAt_append_right (applyWord w x) y (by rw [applyWord_length]; omega)

theorem applyWord_tileR1 {α : Type} (a : α) (y : List α) :
    applyWord (tileR1 0 y.length) (a :: y) = y ++ [a] := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    simp only [List.length_cons, tileR1, applyWord_append, applyWord]
    change applyWord (shiftWord [b].length (tileR1 0 y.length)) ([b] ++ (a :: y)) = b :: (y ++ [a])
    rw [applyWord_shift, ih]; rfl

theorem applyWord_tileR {α : Type} (x y : List α) :
    applyWord (tileR x.length y.length) (x ++ y) = y ++ x := by
  induction x with
  | nil => simp [tileR, applyWord]
  | cons a x ih =>
    simp only [List.length_cons, tileR, applyWord_append, List.cons_append]
    have h1 : applyWord (shiftWord [a].length (tileR x.length y.length)) ([a] ++ (x ++ y)) =
        [a] ++ applyWord (tileR x.length y.length) (x ++ y) := applyWord_shift [a] _ _
    change applyWord (tileR1 0 y.length)
      (applyWord (shiftWord [a].length (tileR x.length y.length)) ([a] ++ (x ++ y))) = y ++ (a :: x)
    rw [h1, ih]
    have h2 : [a] ++ (y ++ x) = (a :: y) ++ x := rfl
    rw [h2]
    have hbel : Below ((a :: y).length - 1) (tileR1 0 y.length) := by
      simpa using tileR1_below y.length
    rw [applyWord_right (tileR1 0 y.length) (a :: y) x hbel, applyWord_tileR1]
    simp [List.append_assoc]

/-- Bounds preservation: `ins` never introduces any index not already in `g :: w`. -/
theorem ins_below {n : Nat} {g : Step} {w : List Step} (hg : g.1 < n) (hw : Below n w) :
    Below n (ins g w) := by
  induction w with
  | nil => intro x hx; simp [ins] at hx; subst hx; exact hg
  | cons h t ih =>
    have hh : h.1 < n := hw h (List.mem_cons_self ..)
    have ht : Below n t := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    simp only [ins]
    split
    · exact ht
    · split
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hh
        · exact ih ht x hx'
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hg
        · exact hw x hx'

theorem appNF_below {n : Nat} {u w : List Step} (hu : Below n u) (hw : Below n w) :
    Below n (appNF u w) := by
  induction u with
  | nil => exact hw
  | cons g u ih =>
    exact ins_below (hu g (List.mem_cons_self ..)) (ih (fun x hx => hu x (List.mem_cons_of_mem _ hx)))

theorem nf_below {n : Nat} {u : List Step} (hu : Below n u) : Below n (nf u) := by
  rw [← appNF_nil_right]; exact appNF_below hu (fun _ h => nomatch h)

/-- A typed element of the path-graph RAAG from word `x` to word `y`:
a canonical normal-form word of adjacent crossings with strictly valid bounds. -/
structure Braid {α : Type} (x y : List α) where
  word : List Step
  isNF : IsNF word
  valid : Below (x.length - 1) word
  target : applyWord word x = y

theorem Braid.ext {α : Type} {x y : List α} {b₁ b₂ : Braid x y} (h : b₁.word = b₂.word) :
    b₁ = b₂ := by
  cases b₁; cases b₂; simp only [Braid.mk.injEq]; exact h

def Braid.id {α : Type} (x : List α) : Braid x x where
  word := []
  isNF := trivial
  valid := fun _ h => nomatch h
  target := rfl

def Braid.comp {α : Type} {x y z : List α} (b₂ : Braid y z) (b₁ : Braid x y) : Braid x z where
  word := appNF b₂.word b₁.word
  isNF := appNF_isNF b₂.word b₁.isNF
  valid := by
    have hlen : y.length = x.length := by rw [← b₁.target, applyWord_length]
    exact appNF_below (hlen ▸ b₂.valid) b₁.valid
  target := by rw [applyWord_appNF, b₁.target, b₂.target]

theorem Braid.id_comp {α : Type} {x y : List α} (b : Braid x y) :
    Braid.comp (Braid.id y) b = b := Braid.ext rfl

theorem Braid.comp_id {α : Type} {x y : List α} (b : Braid x y) :
    Braid.comp b (Braid.id x) = b :=
  Braid.ext ((appNF_nil_right b.word).trans (appNF_idempotent b.isNF))

theorem Braid.assoc {α : Type} {w x y z : List α}
    (b₃ : Braid y z) (b₂ : Braid x y) (b₁ : Braid w x) :
    Braid.comp (Braid.comp b₃ b₂) b₁ = Braid.comp b₃ (Braid.comp b₂ b₁) := by
  apply Braid.ext
  change appNF (appNF b₃.word b₂.word) b₁.word = appNF b₃.word (appNF b₂.word b₁.word)
  have h1 : appNF (appNF b₃.word b₂.word) b₁.word = appNF (nf (b₃.word ++ b₂.word)) b₁.word := by
    rw [← appNF_nil_right, appNF_append, appNF_nil_right, appNF_idempotent b₂.isNF]
  rw [h1, appNF_nf_left _ b₁.isNF, appNF_append]

def Braid.whiskerL {α : Type} (a : List α) {x y : List α} (b : Braid x y) :
    Braid (a ++ x) (a ++ y) where
  word := shiftWord a.length b.word
  isNF := by
    have h := nf_shift a.length b.word
    rw [appNF_idempotent b.isNF] at h
    rw [← h]; exact nf_isNF _
  valid := by
    intro g hg
    simp only [shiftWord, List.mem_map] at hg
    rcases hg with ⟨k, hk, rfl⟩
    have h := b.valid k hk
    simp only [shiftStep, List.length_append]
    omega
  target := by rw [applyWord_shift, b.target]

def Braid.whiskerR {α : Type} {x y : List α} (b : Braid x y) (a : List α) :
    Braid (x ++ a) (y ++ a) where
  word := b.word
  isNF := b.isNF
  valid := by
    intro g hg
    have h := b.valid g hg
    simp only [List.length_append]; omega
  target := by rw [applyWord_right b.word x a b.valid, b.target]

def Braid.R {α : Type} (x y : List α) : Braid (x ++ y) (y ++ x) where
  word := nf (tileR x.length y.length)
  isNF := nf_isNF _
  valid := by
    have h := tileR_below x.length y.length
    rw [List.length_append]
    exact nf_below h
  target := by rw [applyWord_nf, applyWord_tileR]

def Braid.S {α : Type} (x y : List α) : Braid (y ++ x) (x ++ y) where
  word := nf (invWord (tileR x.length y.length))
  isNF := nf_isNF _
  valid := by
    have hinv : ∀ {n : Nat} {u : List Step}, Below n u → Below n (invWord u) := by
      intro n u hu
      induction u with
      | nil => intro g hg; cases hg
      | cons k u ih =>
        intro g hg
        simp only [invWord, List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact ih (fun z hz => hu z (List.mem_cons_of_mem _ hz)) g hg
        · exact hu k (List.mem_cons_self ..)
    rw [List.length_append, Nat.add_comm]
    exact nf_below (hinv (tileR_below x.length y.length))
  target := by
    suffices ∀ (u : List Step) (z : List α), applyWord (invWord u) (applyWord u z) = z by
      rw [applyWord_nf]
      have h := this (tileR x.length y.length) (x ++ y)
      rwa [applyWord_tileR] at h
    intro u
    induction u with
    | nil => intro z; rfl
    | cons k u ih =>
      intro z
      simp only [invWord, applyWord_append, applyWord, invStep, swapAt_involutive, ih]

theorem Braid.R_inv {α : Type} (x y : List α) :
    Braid.comp (Braid.S x y) (Braid.R x y) = Braid.id (x ++ y) := by
  apply Braid.ext
  change appNF (nf (invWord (tileR x.length y.length))) (nf (tileR x.length y.length)) = []
  rw [appNF_nf_left _ (nf_isNF _), ← appNF_nil_right]
  exact appNF_inv_left _ (by trivial)

theorem Braid.R_rev {α : Type} (x y : List α) :
    Braid.comp (Braid.R x y) (Braid.S x y) = Braid.id (y ++ x) := by
  apply Braid.ext
  change appNF (nf (tileR x.length y.length)) (nf (invWord (tileR x.length y.length))) = []
  rw [appNF_nf_left _ (nf_isNF _), ← appNF_nil_right]
  exact appNF_inv_right _ (by trivial)

def Braid.reidx {α : Type} {x x' y y' : List α} (hx : x = x') (hy : y = y')
    (b : Braid x y) : Braid x' y' where
  word := b.word
  isNF := b.isNF
  valid := hx ▸ b.valid
  target := hx ▸ hy ▸ b.target

theorem Braid.first_strict {α : Type} (a b c : List α) :
    Braid.R (a ++ b) c =
      Braid.reidx (List.append_assoc a b c).symm (List.append_assoc c a b)
        (Braid.comp (Braid.whiskerR (Braid.R a c) b)
          (Braid.reidx rfl (List.append_assoc a c b).symm (Braid.whiskerL a (Braid.R b c)))) := by
  apply Braid.ext
  change nf (tileR (a ++ b).length c.length) =
    appNF (nf (tileR a.length c.length)) (shiftWord a.length (nf (tileR b.length c.length)))
  rw [List.length_append, tileR_first, ← appNF_nil_right, appNF_append, appNF_nil_right,
      ← nf_shift, ← appNF_nf_left (tileR a.length c.length) (nf_isNF _)]

theorem Braid.second_strict {α : Type} (a b c : List α) :
    Braid.R a (b ++ c) =
      Braid.reidx (List.append_assoc a b c) (List.append_assoc b c a).symm
        (Braid.comp (Braid.whiskerL b (Braid.R a c))
          (Braid.reidx rfl (List.append_assoc b a c) (Braid.whiskerR (Braid.R a b) c))) := by
  apply Braid.ext
  change nf (tileR a.length (b ++ c).length) =
    appNF (shiftWord b.length (nf (tileR a.length c.length))) (nf (tileR a.length b.length))
  rw [List.length_append, tileR_second_nf, ← appNF_nil_right, appNF_append, appNF_nil_right,
      ← nf_shift, appNF_nf_left _ (nf_isNF _)]

theorem Braid.mixed_sharp {α : Type} (a b c d : List α) :
    Braid.comp (Braid.whiskerR (Braid.R a c) (d ++ b))
      (Braid.whiskerL (a ++ c) (Braid.R b d)) =
    Braid.comp (Braid.whiskerL (c ++ a) (Braid.R b d))
      (Braid.whiskerR (Braid.R a c) (b ++ d)) := by
  apply Braid.ext
  change appNF (nf (tileR a.length c.length)) (shiftWord (a ++ c).length (nf (tileR b.length d.length))) =
         appNF (shiftWord (c ++ a).length (nf (tileR b.length d.length))) (nf (tileR a.length c.length))
  rw [List.length_append, List.length_append, ← nf_shift, ← nf_shift,
      appNF_nf_left _ (nf_isNF _), appNF_nf_left _ (nf_isNF _),
      ← appNF_nil_right (shiftWord _ _), ← appNF_nil_right (tileR a.length c.length),
      ← appNF_append, ← appNF_append, appNF_nil_right, appNF_nil_right]
  exact tileR_mixed_nf a.length b.length c.length d.length

/-! ## 4. Choice-Free Evaluation `evalB : Braid x y → A.Hom (V x) (V y)` -/

section Eval
open Bridge

variable (A : BraidedGrayMonoid)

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

end TriDHTT.CransPowers.Coherent.FreeBraid
