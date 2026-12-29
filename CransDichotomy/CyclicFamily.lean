import CransDichotomy.GeneralObstruction

/-!
# Infinite Even-Cyclic Family `CyclicEven (2k)` and Complete Finite-vs-Infinite Dichotomy

This module constructs an **infinite family** of finite, non-sharp, odd-braided
braided Gray-monoids `CyclicEven k hk` indexed by all positive even moduli
`2 * k` (`k ≥ 1`, i.e. `ℤ/2, ℤ/4, ℤ/6, ℤ/8, ...`), and proves the **complete
finite/periodic-no-go vs. infinite-existence dichotomy** for every member of the
family (100% constructive, zero `sorry`, zero `Classical.choice`, strictly
`⊆ [propext, Quot.sound]`):

1. `CyclicEven k hk : BraidedGrayMonoid` with `Obj = Fin (2 * k)` and odd
   self-braiding at `1 : Fin (2 * k)`, equipped with `cyclicEvenKoszul k hk`
   and proven non-sharp (`cyclicEven_not_sharp`).
2. `InfiniteRes k hk : StandardCrans4Tas`: an explicit infinite Crans 4-tas
   (with `Obj = Nat` and linear-functional 1-cell labels from `Resolution.Label`)
   carrying a genuine `StandardBraidedMonoidalBiequiv` to `CyclicEven k hk`.
3. `cyclicEven_complete_dichotomy`: for **every** `k ≥ 1`, no finite-object and
   no periodic-power `StandardCrans4Tas` can be braided-monoidally biequivalent
   to `CyclicEven k hk`, while `InfiniteRes k hk` realizes an explicit infinite
   `StandardCrans4Tas` presentation of `CyclicEven k hk`.
-/

set_option autoImplicit false

namespace TriDHTT.CransPowers.CyclicFamily

open TriDHTT.CransPowers
open TriDHTT.CransPowers.Bridge
open TriDHTT.CransPowers.General
open TriDHTT.CransPowers.Reduction.Resolution

local infixr:60 " ⊕ₛ " => Bool.xor

/-! ## 1. Arithmetic & Parity Helpers Modulo `2 * k` -/

private def isOdd (n : Nat) : Bool := decide (n % 2 = 1)

private theorem isOdd_zero : isOdd 0 = false := rfl
private theorem isOdd_one : isOdd 1 = true := rfl

private theorem isOdd_add (a b : Nat) : isOdd (a + b) = (isOdd a ⊕ₛ isOdd b) := by
  unfold isOdd
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 = 1 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 = 1 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]

private theorem isOdd_mod_even (n k : Nat) (_hk : 0 < k) :
    isOdd (n % (2 * k)) = isOdd n := by
  unfold isOdd
  have h : (n % (2 * k)) % 2 = n % 2 := by
    have hdiv : 2 ∣ (2 * k) := ⟨k, rfl⟩
    exact Nat.mod_mod_of_dvd n hdiv
  rw [h]

private theorem isOdd_eq_color_fst (n : Nat) :
    isOdd n = (Four.color n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : isOdd (n + 1) = (isOdd n ⊕ₛ true) := isOdd_add n 1
    rw [h1, ih]
    change ((Four.color n).1 ⊕ₛ true) = (Four.add (Four.color n) Four.one).1
    rcases Four.color n with ⟨a, b⟩
    cases a <;> cases b <;> rfl

private theorem wt_grid_eq_isOdd (m n : Nat) :
    Label.wt (grid m n) = (isOdd m && isOdd n) := by
  rw [bitGrid, isOdd_eq_color_fst, isOdd_eq_color_fst]
  rfl

private theorem bool_xor_self_cancel (a b : Bool) : (a ⊕ₛ (a ⊕ₛ b)) = b := by
  cases a <;> cases b <;> rfl

private theorem bool_eq_of_xor_eq_false {a b : Bool} (h : (a ⊕ₛ b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl

private theorem bool_and_xor_l (a b c : Bool) : ((a ⊕ₛ b) && c) = ((a && c) ⊕ₛ (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_and_xor_r (a b c : Bool) : (a && (b ⊕ₛ c)) = ((a && b) ⊕ₛ (a && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## 2. Target Family `CyclicEven k hk : BraidedGrayMonoid` (`Obj = Fin (2 * k)`) -/

section CyclicTarget
variable (k : Nat) (hk : 0 < k)

private def cycZero : Fin (2 * k) := ⟨0, by omega⟩
private def cycOne : Fin (2 * k) := ⟨1, by omega⟩
private def cycAdd (a b : Fin (2 * k)) : Fin (2 * k) :=
  ⟨(a.val + b.val) % (2 * k), Nat.mod_lt _ (by omega)⟩

private theorem cycAdd_zero_left (a : Fin (2 * k)) : cycAdd k hk (cycZero k hk) a = a := by
  apply Fin.ext
  change (0 + a.val) % (2 * k) = a.val
  rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]

private theorem cycAdd_zero_right (a : Fin (2 * k)) : cycAdd k hk a (cycZero k hk) = a := by
  apply Fin.ext
  change (a.val + 0) % (2 * k) = a.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

private theorem cycAdd_assoc (a b c : Fin (2 * k)) :
    cycAdd k hk (cycAdd k hk a b) c = cycAdd k hk a (cycAdd k hk b c) := by
  apply Fin.ext
  change ((a.val + b.val) % (2 * k) + c.val) % (2 * k) =
    (a.val + (b.val + c.val) % (2 * k)) % (2 * k)
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem cycAdd_comm (a b : Fin (2 * k)) :
    cycAdd k hk a b = cycAdd k hk b a := by
  apply Fin.ext
  change (a.val + b.val) % (2 * k) = (b.val + a.val) % (2 * k)
  rw [Nat.add_comm]

private abbrev CycHom (a b : Fin (2 * k)) : Type := { _p : Bool // a = b }

private abbrev cycCore : Strict2CatCore where
  Obj := Fin (2 * k)
  Hom := CycHom k
  Hom2 {_ _} f g := SuperGray.Super3 f.1 g.1
  id₁ _ := ⟨false, rfl⟩
  comp₁ g f := ⟨g.1 ⊕ₛ f.1, f.2.trans g.2⟩
  id_comp₁ f := Subtype.ext (Bool.false_xor f.1)
  comp₁_id f := Subtype.ext (Bool.xor_false f.1)
  assoc₁ h g f := Subtype.ext (Bool.xor_assoc h.1 g.1 f.1)
  id₂ f := ⟨false, rfl⟩
  vcomp v u := ⟨v.1 ⊕ₛ u.1, u.2.trans v.2⟩
  id_vcomp u := SuperGray.Super3.ext (Bool.false_xor u.1)
  vcomp_id u := SuperGray.Super3.ext (Bool.xor_false u.1)
  vcomp_assoc w v u := SuperGray.Super3.ext (Bool.xor_assoc w.1 v.1 u.1)
  hcomp v u := ⟨v.1 ⊕ₛ u.1, by rw [u.2, v.2]⟩
  hcomp_id _ _ := SuperGray.Super3.ext rfl
  interchange v₂ v₁ u₂ u₁ := SuperGray.Super3.ext (by
    cases v₂.1 <;> cases v₁.1 <;> cases u₂.1 <;> cases u₁.1 <;> rfl)

@[simp] private theorem cycCore_eqToHom₁ {a b : (cycCore k).Obj} (h : a = b) :
    ((cycCore k).eqToHom₁ h).1 = false := by
  cases h; rfl

@[simp] private theorem cycCore_eqToHom₂ {a b : (cycCore k).Obj} {f g : (cycCore k).Hom a b} (h : f = g) :
    ((cycCore k).eqToHom₂ h).1 = false := by
  cases h; rfl

private abbrev cycStrict2Cat : Strict2Cat where
  toStrict2CatCore := cycCore k
  id_hcomp u := SuperGray.Super3.ext (by
    change ((cycCore k).eqToHom₂ _).1 ⊕ₛ (false ⊕ₛ u.1) = u.1 ⊕ₛ ((cycCore k).eqToHom₂ _).1
    rw [cycCore_eqToHom₂, cycCore_eqToHom₂, Bool.false_xor, Bool.false_xor, Bool.xor_false])
  hcomp_id_right u := SuperGray.Super3.ext (by
    change ((cycCore k).eqToHom₂ _).1 ⊕ₛ (u.1 ⊕ₛ false) = u.1 ⊕ₛ ((cycCore k).eqToHom₂ _).1
    rw [cycCore_eqToHom₂, cycCore_eqToHom₂, Bool.false_xor, Bool.xor_false])
  hcomp_assoc w v u := SuperGray.Super3.ext (by
    change ((cycCore k).eqToHom₂ _).1 ⊕ₛ ((w.1 ⊕ₛ v.1) ⊕ₛ u.1) =
      (w.1 ⊕ₛ (v.1 ⊕ₛ u.1)) ⊕ₛ ((cycCore k).eqToHom₂ _).1
    rw [cycCore_eqToHom₂, cycCore_eqToHom₂, Bool.false_xor, Bool.xor_false, Bool.xor_assoc])

private abbrev cycGrayCore : GrayCore where
  Obj := Unit
  hom _ _ := cycStrict2Cat k
  id₁ _ := cycZero k hk
  comp₁ := cycAdd k hk
  id_comp₁ := cycAdd_zero_left k hk
  comp₁_id := cycAdd_zero_right k hk
  assoc₁ := cycAdd_assoc k hk
  whiskerL₂ := fun {_ _ _} x {_ _} u => ⟨u.1, congrArg (cycAdd k hk x) u.2⟩
  whiskerL₂_id := fun _ _ => Subtype.ext rfl
  whiskerL₂_comp := by intros; rfl
  whiskerL₃ := fun {_ _ _} _ {_ _ _ _} α => α
  whiskerL₃_id := by intros; rfl
  whiskerL₃_vcomp := by intros; rfl
  whiskerL₃_hcomp := by intros; apply SuperGray.Super3.ext; simp [Strict2Cat.eqToHom₂]
  whiskerR₂ := fun u y => ⟨u.1, congrArg (fun z => cycAdd k hk z y) u.2⟩
  whiskerR₂_id := fun _ _ => Subtype.ext rfl
  whiskerR₂_comp := fun _ _ _ => Subtype.ext rfl
  whiskerR₃ := fun α _ => α
  whiskerR₃_id := fun _ _ => rfl
  whiskerR₃_vcomp := fun _ _ _ => rfl
  whiskerR₃_hcomp := by intros; apply SuperGray.Super3.ext; simp [Strict2Cat.eqToHom₂]
  id_whiskerL₂ := by intros; apply Subtype.ext; simp [Strict2Cat.eqToHom₁, cycCore_eqToHom₁]
  whiskerR_id₂ := by intros; apply Subtype.ext; simp [Strict2Cat.eqToHom₁, cycCore_eqToHom₁]
  comp_whiskerL₂ := by intros; apply Subtype.ext; simp [Strict2Cat.eqToHom₁, cycCore_eqToHom₁]
  whiskerR_comp₂ := by intros; apply Subtype.ext; simp [Strict2Cat.eqToHom₁, cycCore_eqToHom₁]
  whisker_mid₂ := by intros; apply Subtype.ext; simp [Strict2Cat.eqToHom₁, cycCore_eqToHom₁]
  id_whiskerL₃ := by intros; apply SuperGray.Super3.ext; simp [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, Strict2Cat.eqToHom₂, cycCore_eqToHom₂]
  whiskerR_id₃ := by intros; apply SuperGray.Super3.ext; simp [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, Strict2Cat.eqToHom₂, cycCore_eqToHom₂]
  comp_whiskerL₃ := by intros; apply SuperGray.Super3.ext; simp [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, Strict2Cat.eqToHom₂, cycCore_eqToHom₂]
  whiskerR_comp₃ := by intros; apply SuperGray.Super3.ext; simp [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, Strict2Cat.eqToHom₂, cycCore_eqToHom₂]
  whisker_mid₃ := by intros; apply SuperGray.Super3.ext; simp [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, Strict2Cat.eqToHom₂, cycCore_eqToHom₂]

/-- The Gray-category underlying `CyclicEven k hk`. -/
abbrev cyclicEvenGray : GrayCategory where
  toGrayCore := cycGrayCore k hk
  inter β α := ⟨β.1 && α.1, Bool.xor_comm β.1 α.1⟩
  interInv β α := ⟨β.1 && α.1, Bool.xor_comm α.1 β.1⟩
  inter_inv_comp β α := SuperGray.Super3.ext (Bool.xor_self (β.1 && α.1))
  inter_comp_inv β α := SuperGray.Super3.ext (Bool.xor_self (β.1 && α.1))
  inter_natural Ψ Φ := SuperGray.Super3.ext (by
    cases Ψ with | mk p hp =>
    cases Φ with | mk q hq =>
    change (q ⊕ₛ p) ⊕ₛ (_ && _) = (_ && _) ⊕ₛ (p ⊕ₛ q)
    rw [hp, hq]
    cases p <;> cases q <;> cases (_ && _) <;> rfl)
  inter_id_left := by
    intros; apply SuperGray.Super3.ext
    simp [Strict2Cat.eqToHom₂, cycCore_eqToHom₂]
  inter_id_right := by
    intros; apply SuperGray.Super3.ext
    simp [Strict2Cat.eqToHom₂, cycCore_eqToHom₂]
  inter_comp_left := by
    intros; apply SuperGray.Super3.ext
    simp [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, cycCore_eqToHom₂, bool_and_xor_l]
  inter_comp_right := by
    intros; apply SuperGray.Super3.ext
    simp [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, cycCore_eqToHom₂, bool_and_xor_r]
    exact Bool.xor_comm _ _
  inter_whiskerL := by
    intros; apply SuperGray.Super3.ext
    simp [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, cycCore_eqToHom₂]
  inter_whiskerR := by
    intros; apply SuperGray.Super3.ext
    simp [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, cycCore_eqToHom₂]
  inter_whiskerMid := by
    intros; apply SuperGray.Super3.ext
    simp [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, cycCore_eqToHom₂]

/-- **Target family `CyclicEven k hk` (`ℤ / 2k`):**
for every `k ≥ 1`, a finite braided Gray-monoid on `Fin (2 * k)` with odd
self-braiding `R 1 1` and non-strict mixed interchange. -/
def CyclicEven : BraidedGrayMonoid where
  G := cyclicEvenGray k hk
  o := ()
  R x y := ⟨isOdd x.val && isOdd y.val, cycAdd_comm k hk x y⟩
  S x y := ⟨isOdd x.val && isOdd y.val, (cycAdd_comm k hk x y).symm⟩
  R_inv x y := Subtype.ext (Bool.xor_self _)
  R_rev x y := Subtype.ext (Bool.xor_self _)
  move₁ u y :=
    { hom := ⟨false, by cases u with | mk _ h => cases h; exact Bool.xor_comm _ _⟩
      inv := ⟨false, by cases u with | mk _ h => cases h; exact Bool.xor_comm _ _⟩
      inv_hom := SuperGray.Super3.ext rfl
      hom_inv := SuperGray.Super3.ext rfl }
  move₂ := fun x {_ _} v =>
    { hom := ⟨false, by cases v with | mk _ h => cases h; exact Bool.xor_comm _ _⟩
      inv := ⟨false, by cases v with | mk _ h => cases h; exact Bool.xor_comm _ _⟩
      inv_hom := SuperGray.Super3.ext rfl
      hom_inv := SuperGray.Super3.ext rfl }
  hex₁ x y z :=
    { hom := ⟨false, by
        simp only [GrayMonoid.tensor, GrayMonoid.eqToHom₁, GrayCore.eqToHom₂,
          Strict2Cat.eqToHom₁, cycAdd, isOdd_mod_even _ k hk, isOdd_add, bool_and_xor_l]
        repeat erw [cycCore_eqToHom₁]
        simp only [Bool.false_xor, Bool.xor_false]⟩
      inv := ⟨false, by
        simp only [GrayMonoid.tensor, GrayMonoid.eqToHom₁, GrayCore.eqToHom₂,
          Strict2Cat.eqToHom₁, cycAdd, isOdd_mod_even _ k hk, isOdd_add, bool_and_xor_l]
        repeat erw [cycCore_eqToHom₁]
        simp only [Bool.false_xor, Bool.xor_false]⟩
      inv_hom := SuperGray.Super3.ext rfl
      hom_inv := SuperGray.Super3.ext rfl }
  hex₂ x y z :=
    { hom := ⟨false, by
        simp only [GrayMonoid.tensor, GrayMonoid.eqToHom₁, GrayCore.eqToHom₂,
          Strict2Cat.eqToHom₁, cycAdd, isOdd_mod_even _ k hk, isOdd_add, bool_and_xor_r]
        repeat erw [cycCore_eqToHom₁]
        simp only [Bool.false_xor, Bool.xor_false]
        exact Bool.xor_comm _ _⟩
      inv := ⟨false, by
        simp only [GrayMonoid.tensor, GrayMonoid.eqToHom₁, GrayCore.eqToHom₂,
          Strict2Cat.eqToHom₁, cycAdd, isOdd_mod_even _ k hk, isOdd_add, bool_and_xor_r]
        repeat erw [cycCore_eqToHom₁]
        simp only [Bool.false_xor, Bool.xor_false]
        exact Bool.xor_comm _ _⟩
      inv_hom := SuperGray.Super3.ext rfl
      hom_inv := SuperGray.Super3.ext rfl }
  R_unitL x := Subtype.ext (by
    simp only [GrayMonoid.unit, GrayMonoid.eqToHom₁, GrayCore.eqToHom₂, Strict2Cat.eqToHom₁,
      cycZero, isOdd]
    repeat erw [cycCore_eqToHom₁]
    rfl)
  R_unitR x := Subtype.ext (by
    simp only [GrayMonoid.unit, GrayMonoid.eqToHom₁, GrayCore.eqToHom₂, Strict2Cat.eqToHom₁,
      cycZero, isOdd]
    repeat erw [cycCore_eqToHom₁]
    cases decide (x.val % 2 = 1) <;> rfl)
  move₁_nat2 := by intros; apply SuperGray.Super3.ext; simp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, Bool.false_xor, Bool.xor_false]
  move₂_nat2 := by intros; apply SuperGray.Super3.ext; simp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, Bool.false_xor, Bool.xor_false]
  move₁_id x y := ⟨Subtype.ext (by simp only [GrayMonoid.comp₁, GrayMonoid.id₁, Bool.false_xor, Bool.xor_false]),
    SuperGray.Super3.ext (by simp only [GrayMonoid.eqToHom₂, Strict2Cat.eqToHom₂, cycCore_eqToHom₂])⟩
  move₂_id x y := ⟨Subtype.ext (by simp only [GrayMonoid.comp₁, GrayMonoid.id₁, Bool.false_xor, Bool.xor_false]),
    SuperGray.Super3.ext (by simp only [GrayMonoid.eqToHom₂, Strict2Cat.eqToHom₂, cycCore_eqToHom₂])⟩
  move₁_comp := by intros; apply SuperGray.Super3.ext; simp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, GrayMonoid.eqToHom₂, Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, Strict2Cat.eqToHom₂, cycCore_eqToHom₂, Bool.false_xor, Bool.xor_false]
  move₂_comp := by intros; apply SuperGray.Super3.ext; simp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, GrayMonoid.eqToHom₂, Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, Strict2Cat.eqToHom₂, cycCore_eqToHom₂, Bool.false_xor, Bool.xor_false]
  move_interchange := by
    intro _ _ _ _ u v
    apply SuperGray.Super3.ext
    simp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, GrayMonoid.eqToHom₂,
      GrayMonoid.inter, Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL,
      Strict2CatCore.whiskerR, Strict2Cat.eqToHom₂, cycCore_eqToHom₂, Bool.false_xor, Bool.xor_false]
    rw [Bool.and_comm v.1 u.1, Bool.xor_self]

/-- Exact Koszul readout on `CyclicEven k hk`. -/
def cyclicEvenKoszul : KoszulComparison (CyclicEven k hk).G (CyclicEven k hk).o where
  P :=
    { mapObj := fun _ => ()
      mapHom := fun f => f.1
      mapHom2 := fun α => α
      map_id₂ := fun _ => rfl
      map_vcomp := fun _ _ => rfl
      mapCompHom := fun _ _ => ⟨false, rfl⟩
      mapCompInv := fun _ _ => ⟨false, rfl⟩
      mapComp_hom_inv := fun _ _ => SuperGray.Super3.ext rfl
      mapComp_inv_hom := fun _ _ => SuperGray.Super3.ext rfl
      mapComp_natural := fun _ _ => SuperGray.Super3.ext (by
        change (_ ⊕ₛ _) ⊕ₛ false = false ⊕ₛ (_ ⊕ₛ _)
        rw [Bool.xor_false, Bool.false_xor])
      mapIdHom := fun _ => ⟨false, rfl⟩
      mapIdInv := fun _ => ⟨false, rfl⟩
      mapId_hom_inv := fun _ => SuperGray.Super3.ext rfl
      mapId_inv_hom := fun _ => SuperGray.Super3.ext rfl
      map_assoc := fun _ _ _ => SuperGray.Super3.ext (by
        change ((cycCore k).eqToHom₂ _).1 ⊕ₛ (false ⊕ₛ (false ⊕ₛ false)) =
          false ⊕ₛ ((false ⊕ₛ false) ⊕ₛ (SuperGray.homCore.eqToHom₂ _).1)
        erw [cycCore_eqToHom₂, SuperGray.homCore_eqToHom₂]; rfl)
      map_leftUnitor := fun _ => SuperGray.Super3.ext (by
        change ((cycCore k).eqToHom₂ _).1 ⊕ₛ (false ⊕ₛ (false ⊕ₛ false)) =
          (SuperGray.homCore.eqToHom₂ _).1
        erw [cycCore_eqToHom₂, SuperGray.homCore_eqToHom₂]; rfl)
      map_rightUnitor := fun _ => SuperGray.Super3.ext (by
        change ((cycCore k).eqToHom₂ _).1 ⊕ₛ (false ⊕ₛ (false ⊕ₛ false)) =
          (SuperGray.homCore.eqToHom₂ _).1
        erw [cycCore_eqToHom₂, SuperGray.homCore_eqToHom₂]; rfl) }
  padL _ _ := rfl
  padR _ _ := rfl
  square u v := by
    change ((u.cell.1 && v.cell.1) ⊕ₛ false) = (false ⊕ₛ (u.cell.1 && v.cell.1))
    rw [Bool.xor_false, Bool.false_xor]

/-- `1 : Fin (2 * k)` has an odd self-braiding in `CyclicEven k hk`. -/
theorem cyclicEven_odd_one :
    (cyclicEvenKoszul k hk).parity
      ⟨(CyclicEven k hk).tensor (cycOne k hk) (cycOne k hk),
       (CyclicEven k hk).R (cycOne k hk) (cycOne k hk)⟩ = true := rfl

/-- `CyclicEven k hk` is NOT sharp for any `k ≥ 1`. -/
theorem cyclicEven_not_sharp :
    ¬ (CyclicEven k hk).hom2Cat.IsEqToHom₂
      ((CyclicEven k hk).inter
        ((CyclicEven k hk).R (cycOne k hk) (cycOne k hk))
        ((CyclicEven k hk).R (cycOne k hk) (cycOne k hk))) := by
  rintro ⟨h, heq⟩
  have hv := congrArg Subtype.val heq
  erw [cycCore_eqToHom₂] at hv
  exact Bool.noConfusion hv

/-- **Negative Half for Every Even Modulus `2 * k` (`k ≥ 1`):**
No finite-object and no periodic-power `StandardCrans4Tas` can be
braided-monoidally biequivalent to `CyclicEven k hk`. -/
theorem cyclicEven_no_finite_or_periodic :
    (∀ (A : StandardCrans4Tas) (n : Nat) (code : A.Obj → Fin n),
      (∀ x₁ x₂, code x₁ = code x₂ → x₁ = x₂) →
      StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid (CyclicEven k hk) → False) ∧
    (∀ (A : StandardCrans4Tas),
      (∀ x : A.Obj, ∃ m n : Nat, m ≠ n ∧ A.power x m = A.power x n) →
      StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid (CyclicEven k hk) → False) :=
  general_no_finite_or_periodic (cyclicEvenKoszul k hk) (cycOne k hk) (cyclicEven_odd_one k hk)

end CyclicTarget

/-! ## 3. Infinite Positive `StandardCrans4Tas` Resolution `InfiniteRes k hk` for Every `k ≥ 1` -/

section InfiniteFamily
variable (k : Nat) (hk : 0 < k)

private def modC (n : Nat) : Fin (2 * k) := ⟨n % (2 * k), Nat.mod_lt _ (by omega)⟩

private theorem modC_add (a b : Nat) :
    modC k hk (a + b) = cycAdd k hk (modC k hk a) (modC k hk b) := by
  apply Fin.ext
  change (a + b) % (2 * k) = (a % (2 * k) + b % (2 * k)) % (2 * k)
  rw [Nat.add_mod]

private structure ResArrow (m n : Nat) where
  val : Label
  ok : modC k hk m = modC k hk n

private theorem ResArrow.ext {a b : Nat} {x y : ResArrow k hk a b} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private def resId (i : Nat) : ResArrow k hk i i := ⟨Label.nil, rfl⟩
private def resMul {a b d : Nat} (x : ResArrow k hk b d) (y : ResArrow k hk a b) : ResArrow k hk a d :=
  ⟨Label.plus x.val y.val, y.ok.trans x.ok⟩
private def resFront (n : Nat) {a b : Nat} (x : ResArrow k hk a b) : ResArrow k hk (n + a) (n + b) :=
  ⟨Label.sh n x.val, by rw [modC_add, modC_add, x.ok]⟩
private def resBack {a b : Nat} (x : ResArrow k hk a b) (n : Nat) : ResArrow k hk (a + n) (b + n) :=
  ⟨x.val, by rw [modC_add, modC_add, x.ok]⟩

private abbrev ResCell {a b : Nat} (x y : ResArrow k hk a b) : Type :=
  SuperGray.Super3 (Label.wt x.val) (Label.wt y.val)

private def resHor {a b d : Nat} {x x' : ResArrow k hk b d} {y y' : ResArrow k hk a b}
    (s : ResCell k hk x x') (t : ResCell k hk y y') :
    ResCell k hk (resMul k hk x y) (resMul k hk x' y') :=
  ⟨s.1 ⊕ₛ t.1 ⊕ₛ Label.c x.val y.val ⊕ₛ Label.c x'.val y'.val,
   by change (Label.wt x.val ⊕ₛ Label.wt y.val) = (Label.wt x'.val ⊕ₛ Label.wt y'.val); rw [s.2, t.2]⟩

private abbrev resCore : Strict2CatCore where
  Obj := Nat
  Hom := ResArrow k hk
  Hom2 := ResCell k hk
  id₁ := resId k hk
  comp₁ := resMul k hk
  id₂ _ := ⟨false, rfl⟩
  vcomp v u := ⟨v.1 ⊕ₛ u.1, u.2.trans v.2⟩
  id_comp₁ x := ResArrow.ext k hk (Label.lz x.val)
  comp₁_id x := ResArrow.ext k hk (Label.rz x.val)
  assoc₁ x y z := ResArrow.ext k hk (Label.assoc x.val y.val z.val)
  id_vcomp u := SuperGray.Super3.ext (Bool.false_xor _)
  vcomp_id u := SuperGray.Super3.ext (Bool.xor_false _)
  vcomp_assoc u v w := SuperGray.Super3.ext (Bool.xor_assoc _ _ _)
  hcomp := resHor k hk
  hcomp_id x y := SuperGray.Super3.ext (by
    change false ⊕ₛ false ⊕ₛ Label.c x.val y.val ⊕ₛ Label.c x.val y.val = false
    simp only [Bool.false_xor, Bool.xor_self])
  interchange {a b d} {β₁ β₂ β₃} {α₁ α₂ α₃} v₂ v₁ u₂ u₁ := SuperGray.Super3.ext (by
    dsimp only [resHor]
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hAC :
        ((v₂.1 ⊕ₛ (u₂.1 ⊕ₛ (Label.c β₂.val α₂.val ⊕ₛ Label.c β₃.val α₃.val))) ⊕ₛ
         (v₁.1 ⊕ₛ (u₁.1 ⊕ₛ (Label.c β₁.val α₁.val ⊕ₛ Label.c β₂.val α₂.val)))) =
        (Label.c β₂.val α₂.val ⊕ₛ (Label.c β₂.val α₂.val ⊕ₛ
         ((v₂.1 ⊕ₛ v₁.1) ⊕ₛ ((u₂.1 ⊕ₛ u₁.1) ⊕ₛ (Label.c β₁.val α₁.val ⊕ₛ Label.c β₃.val α₃.val))))) := by
      ac_rfl
    rw [hAC, bool_xor_self_cancel])

@[simp] private theorem resCore_eqToHom₁ {i j : (resCore k hk).Obj} (h : i = j) :
    ((resCore k hk).eqToHom₁ h).val = Label.nil := by cases h; rfl

@[simp] private theorem resCore_eqToHom₂ {i j : (resCore k hk).Obj} {x y : (resCore k hk).Hom i j} (h : x = y) :
    ((resCore k hk).eqToHom₂ h).1 = false := by cases h; rfl

private abbrev resStrict2Cat : Strict2Cat where
  toStrict2CatCore := resCore k hk
  id_hcomp u := SuperGray.Super3.ext (by
    change ((resCore k hk).eqToHom₂ _).1 ⊕ₛ (false ⊕ₛ u.1 ⊕ₛ Label.c Label.nil _ ⊕ₛ Label.c Label.nil _) =
      u.1 ⊕ₛ ((resCore k hk).eqToHom₂ _).1
    rw [resCore_eqToHom₂, resCore_eqToHom₂, Label.cz, Label.cz]
    simp only [Bool.false_xor, Bool.xor_false])
  hcomp_id_right u := SuperGray.Super3.ext (by
    change ((resCore k hk).eqToHom₂ _).1 ⊕ₛ (u.1 ⊕ₛ false ⊕ₛ Label.c _ Label.nil ⊕ₛ Label.c _ Label.nil) =
      u.1 ⊕ₛ ((resCore k hk).eqToHom₂ _).1
    rw [resCore_eqToHom₂, resCore_eqToHom₂, Label.zc, Label.zc]
    simp only [Bool.false_xor, Bool.xor_false])
  hcomp_assoc {a b d e} {w₁ w₂} {v₁ v₂} {u₁ u₂} w v u := SuperGray.Super3.ext (by
    change ((resCore k hk).eqToHom₂ _).1 ⊕ₛ
      ((w.1 ⊕ₛ v.1 ⊕ₛ Label.c w₁.val v₁.val ⊕ₛ Label.c w₂.val v₂.val) ⊕ₛ u.1 ⊕ₛ
        Label.c (Label.plus w₁.val v₁.val) u₁.val ⊕ₛ Label.c (Label.plus w₂.val v₂.val) u₂.val) =
      (w.1 ⊕ₛ (v.1 ⊕ₛ u.1 ⊕ₛ Label.c v₁.val u₁.val ⊕ₛ Label.c v₂.val u₂.val) ⊕ₛ
        Label.c w₁.val (Label.plus v₁.val u₁.val) ⊕ₛ Label.c w₂.val (Label.plus v₂.val u₂.val)) ⊕ₛ
      ((resCore k hk).eqToHom₂ _).1
    rw [resCore_eqToHom₂, resCore_eqToHom₂, Label.cl, Label.cl, Label.cr, Label.cr]
    simp only [Bool.false_xor, Bool.xor_false]
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    ac_rfl)

private abbrev resGrayCore : GrayCore where
  Obj := Unit
  hom _ _ := resStrict2Cat k hk
  id₁ _ := 0
  comp₁ := Nat.add
  id_comp₁ := Nat.zero_add
  comp₁_id := Nat.add_zero
  assoc₁ := Nat.add_assoc
  whiskerL₂ := fun {_ _ _} n {_ _} f => resFront k hk n f
  whiskerL₂_id _ _ := ResArrow.ext k hk (Label.shnil _)
  whiskerL₂_comp := by intros; rfl
  whiskerL₃ := fun {_ _ _} _ {_ _ _ _} α => α
  whiskerL₃_id := by intros; rfl
  whiskerL₃_vcomp := by intros; rfl
  whiskerL₃_hcomp := by
    intros; apply SuperGray.Super3.ext
    simp only [Strict2Cat.eqToHom₂, resHor, resFront, Label.cs]
    repeat erw [resCore_eqToHom₂]
    simp only [Bool.false_xor, Bool.xor_false]
  whiskerR₂ f n := resBack k hk f n
  whiskerR₂_id _ _ := ResArrow.ext k hk rfl
  whiskerR₂_comp _ _ _ := ResArrow.ext k hk rfl
  whiskerR₃ α _ := α
  whiskerR₃_id _ _ := rfl
  whiskerR₃_vcomp _ _ _ := rfl
  whiskerR₃_hcomp := by
    intros; apply SuperGray.Super3.ext
    simp only [Strict2Cat.eqToHom₂, resHor, resBack]
    repeat erw [resCore_eqToHom₂]
    simp only [Bool.false_xor, Bool.xor_false]
  id_whiskerL₂ := by intros; apply ResArrow.ext; simp only [Strict2Cat.eqToHom₁, resMul, resFront, Label.sh0]; repeat erw [resCore_eqToHom₁]; simp only [Label.lz, Label.rz]
  whiskerR_id₂ := by intros; apply ResArrow.ext; simp only [Strict2Cat.eqToHom₁, resMul, resBack]; repeat erw [resCore_eqToHom₁]; simp only [Label.lz, Label.rz]
  comp_whiskerL₂ := by intros; apply ResArrow.ext; simp only [Strict2Cat.eqToHom₁, resMul, resFront, nat_add_eq, Label.shadd]; repeat erw [resCore_eqToHom₁]; simp only [Label.lz, Label.rz]
  whiskerR_comp₂ := by intros; apply ResArrow.ext; simp only [Strict2Cat.eqToHom₁, resMul, resBack]; repeat erw [resCore_eqToHom₁]; simp only [Label.lz, Label.rz]
  whisker_mid₂ := by intros; apply ResArrow.ext; simp only [Strict2Cat.eqToHom₁, resMul, resFront, resBack]; repeat erw [resCore_eqToHom₁]; simp only [Label.lz, Label.rz]
  id_whiskerL₃ := by intros; apply SuperGray.Super3.ext; simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, Strict2Cat.eqToHom₂, Strict2Cat.eqToHom₁, resHor]; repeat erw [resCore_eqToHom₂]; repeat erw [resCore_eqToHom₁]; simp only [Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
  whiskerR_id₃ := by intros; apply SuperGray.Super3.ext; simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, Strict2Cat.eqToHom₂, Strict2Cat.eqToHom₁, resHor]; repeat erw [resCore_eqToHom₂]; repeat erw [resCore_eqToHom₁]; simp only [Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
  comp_whiskerL₃ := by intros; apply SuperGray.Super3.ext; simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, Strict2Cat.eqToHom₂, Strict2Cat.eqToHom₁, resHor]; repeat erw [resCore_eqToHom₂]; repeat erw [resCore_eqToHom₁]; simp only [Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
  whiskerR_comp₃ := by intros; apply SuperGray.Super3.ext; simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, Strict2Cat.eqToHom₂, Strict2Cat.eqToHom₁, resHor]; repeat erw [resCore_eqToHom₂]; repeat erw [resCore_eqToHom₁]; simp only [Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
  whisker_mid₃ := by intros; apply SuperGray.Super3.ext; simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, Strict2Cat.eqToHom₂, Strict2Cat.eqToHom₁, resHor]; repeat erw [resCore_eqToHom₂]; repeat erw [resCore_eqToHom₁]; simp only [Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]

/-- The Gray-category underlying `InfiniteRes k hk`. -/
abbrev infiniteResGray : GrayCategory where
  toGrayCore := resGrayCore k hk
  inter := fun {_ _ _ g g' _ _} β α =>
    ⟨interchangeSign g g' β.val α.val, Bool.xor_comm (Label.wt β.val) (Label.wt α.val)⟩
  interInv := fun {_ _ _ g g' _ _} β α =>
    ⟨interchangeSign g g' β.val α.val, Bool.xor_comm (Label.wt α.val) (Label.wt β.val)⟩
  inter_inv_comp _ _ := SuperGray.Super3.ext (Bool.xor_self _)
  inter_comp_inv _ _ := SuperGray.Super3.ext (Bool.xor_self _)
  inter_natural := by
    intro _ _ _ g g' _ _ β₁ β₂ α₁ α₂ Ψ Φ
    apply SuperGray.Super3.ext
    have hΨ : Label.wt β₁.val = Label.wt β₂.val := Ψ.2
    have hΦ : Label.wt α₁.val = Label.wt α₂.val := Φ.2
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      resHor, resFront, resBack, interchangeSign, hΨ, hΦ]
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hL :
        (Φ.1 ⊕ₛ (Ψ.1 ⊕ₛ (Label.c (Label.sh g' α₁.val) β₁.val ⊕ₛ Label.c (Label.sh g' α₂.val) β₂.val))) ⊕ₛ
        ((Label.wt β₂.val && Label.wt α₂.val) ⊕ₛ (Label.c β₁.val (Label.sh g α₁.val) ⊕ₛ Label.c (Label.sh g' α₁.val) β₁.val)) =
        Label.c (Label.sh g' α₁.val) β₁.val ⊕ₛ (Label.c (Label.sh g' α₁.val) β₁.val ⊕ₛ
        (Φ.1 ⊕ₛ (Ψ.1 ⊕ₛ ((Label.wt β₂.val && Label.wt α₂.val) ⊕ₛ
          (Label.c β₁.val (Label.sh g α₁.val) ⊕ₛ Label.c (Label.sh g' α₂.val) β₂.val))))) := by ac_rfl
    have hR :
        ((Label.wt β₂.val && Label.wt α₂.val) ⊕ₛ (Label.c β₂.val (Label.sh g α₂.val) ⊕ₛ Label.c (Label.sh g' α₂.val) β₂.val)) ⊕ₛ
        (Ψ.1 ⊕ₛ (Φ.1 ⊕ₛ (Label.c β₁.val (Label.sh g α₁.val) ⊕ₛ Label.c β₂.val (Label.sh g α₂.val)))) =
        Label.c β₂.val (Label.sh g α₂.val) ⊕ₛ (Label.c β₂.val (Label.sh g α₂.val) ⊕ₛ
        (Φ.1 ⊕ₛ (Ψ.1 ⊕ₛ ((Label.wt β₂.val && Label.wt α₂.val) ⊕ₛ
          (Label.c β₁.val (Label.sh g α₁.val) ⊕ₛ Label.c (Label.sh g' α₂.val) β₂.val))))) := by ac_rfl
    rw [hL, hR, bool_xor_self_cancel, bool_xor_self_cancel]
  inter_id_left := by
    intros; apply SuperGray.Super3.ext
    simp only [Strict2Cat.eqToHom₂, resId, interchangeSign, Label.wt0, Label.cz, Label.zc]
    repeat erw [resCore_eqToHom₂]
    rfl
  inter_id_right := by
    intros; apply SuperGray.Super3.ext
    simp only [Strict2Cat.eqToHom₂, resId, interchangeSign, Label.wt0, Label.shnil, Label.cz, Label.zc]
    repeat erw [resCore_eqToHom₂]
    cases Label.wt _ <;> rfl
  inter_comp_left := by
    intro _ _ _ g g' g'' _ _ β₂ β₁ α
    apply SuperGray.Super3.ext
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, GrayCore.interSrc, GrayCore.interTgt,
      resHor, resMul, resFront, resBack, interchangeSign,
      Label.wtp, bool_and_xor_l, Label.cl, Label.cr]
    repeat erw [resCore_eqToHom₂]
    simp only [Bool.false_xor, Bool.xor_false]
    apply bool_eq_of_xor_eq_false
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    refine Eq.trans (by ac_rfl : _ =
      (((Label.wt β₂.val && Label.wt α.val) ⊕ₛ (Label.wt β₂.val && Label.wt α.val)) ⊕ₛ
       ((Label.wt β₁.val && Label.wt α.val) ⊕ₛ (Label.wt β₁.val && Label.wt α.val)) ⊕ₛ
       (Label.c β₂.val (Label.sh g α.val) ⊕ₛ Label.c β₂.val (Label.sh g α.val)) ⊕ₛ
       (Label.c β₁.val (Label.sh g α.val) ⊕ₛ Label.c β₁.val (Label.sh g α.val)) ⊕ₛ
       (Label.c (Label.sh g'' α.val) β₂.val ⊕ₛ Label.c (Label.sh g'' α.val) β₂.val) ⊕ₛ
       (Label.c (Label.sh g'' α.val) β₁.val ⊕ₛ Label.c (Label.sh g'' α.val) β₁.val) ⊕ₛ
       (Label.c β₂.val β₁.val ⊕ₛ Label.c β₂.val β₁.val) ⊕ₛ
       (Label.c β₂.val β₁.val ⊕ₛ Label.c β₂.val β₁.val) ⊕ₛ
       (Label.c β₂.val (Label.sh g' α.val) ⊕ₛ Label.c β₂.val (Label.sh g' α.val)) ⊕ₛ
       (Label.c (Label.sh g' α.val) β₁.val ⊕ₛ Label.c (Label.sh g' α.val) β₁.val)))
      (by simp only [Bool.xor_self, Bool.false_xor])
  inter_comp_right := by
    intro _ _ _ g g' _ _ _ β α₂ α₁
    apply SuperGray.Super3.ext
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, GrayCore.interSrc, GrayCore.interTgt,
      resHor, resMul, resFront, resBack, interchangeSign,
      Label.wtp, bool_and_xor_r, Label.shp, Label.cl, Label.cr, Label.cs]
    repeat erw [resCore_eqToHom₂]
    simp only [Bool.false_xor, Bool.xor_false]
    apply bool_eq_of_xor_eq_false
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    refine Eq.trans (by ac_rfl : _ =
      (((Label.wt β.val && Label.wt α₂.val) ⊕ₛ (Label.wt β.val && Label.wt α₂.val)) ⊕ₛ
       ((Label.wt β.val && Label.wt α₁.val) ⊕ₛ (Label.wt β.val && Label.wt α₁.val)) ⊕ₛ
       (Label.c β.val (Label.sh g α₂.val) ⊕ₛ Label.c β.val (Label.sh g α₂.val)) ⊕ₛ
       (Label.c β.val (Label.sh g α₁.val) ⊕ₛ Label.c β.val (Label.sh g α₁.val)) ⊕ₛ
       (Label.c (Label.sh g' α₂.val) β.val ⊕ₛ Label.c (Label.sh g' α₂.val) β.val) ⊕ₛ
       (Label.c (Label.sh g' α₁.val) β.val ⊕ₛ Label.c (Label.sh g' α₁.val) β.val) ⊕ₛ
       (Label.c (Label.sh g' α₂.val) β.val ⊕ₛ Label.c (Label.sh g' α₂.val) β.val) ⊕ₛ
       (Label.c β.val (Label.sh g α₁.val) ⊕ₛ Label.c β.val (Label.sh g α₁.val)) ⊕ₛ
       (Label.c (Label.sh g' α₂.val) (Label.sh g α₁.val) ⊕ₛ Label.c (Label.sh g' α₂.val) (Label.sh g α₁.val)) ⊕ₛ
       (Label.c α₂.val α₁.val ⊕ₛ Label.c α₂.val α₁.val)))
      (by simp only [Bool.xor_self, Bool.false_xor])
  inter_whiskerL := by
    intros; apply SuperGray.Super3.ext
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, Strict2Cat.eqToHom₁, GrayCore.eqToHom₂,
      resHor, resFront, interchangeSign, nat_add_eq, Label.wts, Label.shadd, Label.cs]
    repeat erw [resCore_eqToHom₂]
    repeat erw [resCore_eqToHom₁]
    simp only [Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
  inter_whiskerR := by
    intros; apply SuperGray.Super3.ext
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, Strict2Cat.eqToHom₁, GrayCore.eqToHom₂,
      resHor, resBack, interchangeSign]
    repeat erw [resCore_eqToHom₂]
    repeat erw [resCore_eqToHom₁]
    simp only [Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
  inter_whiskerMid := by
    intros; apply SuperGray.Super3.ext
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, Strict2Cat.eqToHom₁, GrayCore.eqToHom₂,
      resHor, resFront, resBack, interchangeSign, nat_add_eq, Label.wts, Label.shadd]
    repeat erw [resCore_eqToHom₂]
    repeat erw [resCore_eqToHom₁]
    simp only [Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]

private def resCross (x y : Nat) : ResArrow k hk (x + y) (y + x) :=
  ⟨grid x y, congrArg (modC k hk) (Nat.add_comm x y)⟩

private theorem wt_grid_mod (x y : Nat) (h : modC k hk x = modC k hk y) :
    isOdd x = isOdd y := by
  have hv : x % (2 * k) = y % (2 * k) := congrArg Fin.val h
  rw [← isOdd_mod_even x k hk, ← isOdd_mod_even y k hk, hv]

private def resSlide₁ {x x' : Nat} (u : ResArrow k hk x x') (y : Nat) :
    ResCell k hk (resMul k hk (resCross k hk x' y) (resBack k hk u y))
      (resMul k hk (resFront k hk y u) (resCross k hk x y)) :=
  ⟨Label.c (grid x' y) u.val ⊕ₛ Label.c (Label.sh y u.val) (grid x y), by
    change (Label.wt (grid x' y) ⊕ₛ Label.wt u.val) = (Label.wt u.val ⊕ₛ Label.wt (grid x y))
    rw [wt_grid_eq_isOdd, wt_grid_eq_isOdd, wt_grid_mod k hk x x' u.ok, Bool.xor_comm]⟩

private def resSlide₂ (x : Nat) {y y' : Nat} (v : ResArrow k hk y y') :
    ResCell k hk (resMul k hk (resCross k hk x y') (resFront k hk x v))
      (resMul k hk (resBack k hk v x) (resCross k hk x y)) :=
  ⟨Label.c (grid x y') (Label.sh x v.val) ⊕ₛ Label.c v.val (grid x y), by
    change (Label.wt (grid x y') ⊕ₛ Label.wt v.val) = (Label.wt v.val ⊕ₛ Label.wt (grid x y))
    rw [wt_grid_eq_isOdd, wt_grid_eq_isOdd, wt_grid_mod k hk y y' v.ok, Bool.xor_comm]⟩

/-- **Explicit Infinite `StandardCrans4Tas` Resolution for Every `2 * k` (`k ≥ 1`):**
upgrades the linear-functional Gray-monoid on `Nat` to a full `StandardCrans4Tas`
with objects `Nat` and strict Crans hexagons & mixed interchange. -/
def InfiniteRes : StandardCrans4Tas where
  G := infiniteResGray k hk
  o := ()
  R := resCross k hk
  S x y := ⟨grid x y, congrArg (modC k hk) (Nat.add_comm y x)⟩
  R_inv _ _ := ResArrow.ext k hk (Label.dbl _)
  R_rev _ _ := ResArrow.ext k hk (Label.dbl _)
  move₁ u y :=
    { hom := resSlide₁ k hk u y
      inv := ⟨(resSlide₁ k hk u y).1, (resSlide₁ k hk u y).2.symm⟩
      inv_hom := SuperGray.Super3.ext (Bool.xor_self _)
      hom_inv := SuperGray.Super3.ext (Bool.xor_self _) }
  move₂ := fun x {_ _} v =>
    { hom := resSlide₂ k hk x v
      inv := ⟨(resSlide₂ k hk x v).1, (resSlide₂ k hk x v).2.symm⟩
      inv_hom := SuperGray.Super3.ext (Bool.xor_self _)
      hom_inv := SuperGray.Super3.ext (Bool.xor_self _) }
  hex₁ x y z :=
    let h : resCross k hk (x + y) z =
        (⟨infiniteResGray k hk, ()⟩ : GrayMonoid).splitFirst (resCross k hk) x y z := by
      apply ResArrow.ext
      change grid (x + y) z = Label.plus ((resCore k hk).eqToHom₁ _).val
        (Label.plus (grid x z) (Label.plus ((resCore k hk).eqToHom₁ _).val
          (Label.plus (Label.sh x (grid y z)) ((resCore k hk).eqToHom₁ _).val)))
      simp only [resCore_eqToHom₁, Label.lz, Label.rz]
      exact split₁ x y z
    { hom := (resCore k hk).eqToHom₂ h
      inv := (resCore k hk).eqToHom₂ h.symm
      inv_hom := SuperGray.Super3.ext (by
        change ((resCore k hk).eqToHom₂ _).1 ⊕ₛ ((resCore k hk).eqToHom₂ _).1 = false
        rw [resCore_eqToHom₂, resCore_eqToHom₂]; rfl)
      hom_inv := SuperGray.Super3.ext (by
        change ((resCore k hk).eqToHom₂ _).1 ⊕ₛ ((resCore k hk).eqToHom₂ _).1 = false
        rw [resCore_eqToHom₂, resCore_eqToHom₂]; rfl) }
  hex₂ x y z :=
    let h : resCross k hk x (y + z) =
        (⟨infiniteResGray k hk, ()⟩ : GrayMonoid).splitSecond (resCross k hk) x y z := by
      apply ResArrow.ext
      change grid x (y + z) = Label.plus ((resCore k hk).eqToHom₁ _).val
        (Label.plus (Label.sh y (grid x z)) (Label.plus ((resCore k hk).eqToHom₁ _).val
          (Label.plus (grid x y) ((resCore k hk).eqToHom₁ _).val)))
      simp only [resCore_eqToHom₁, Label.lz, Label.rz]
      exact split₂ x y z
    { hom := (resCore k hk).eqToHom₂ h
      inv := (resCore k hk).eqToHom₂ h.symm
      inv_hom := SuperGray.Super3.ext (by
        change ((resCore k hk).eqToHom₂ _).1 ⊕ₛ ((resCore k hk).eqToHom₂ _).1 = false
        rw [resCore_eqToHom₂, resCore_eqToHom₂]; rfl)
      hom_inv := SuperGray.Super3.ext (by
        change ((resCore k hk).eqToHom₂ _).1 ⊕ₛ ((resCore k hk).eqToHom₂ _).1 = false
        rw [resCore_eqToHom₂, resCore_eqToHom₂]; rfl) }
  R_unitL x := ResArrow.ext k hk (by
    change grid 0 x = ((resCore k hk).eqToHom₁ _).val
    rw [resCore_eqToHom₁]; rfl)
  R_unitR x := ResArrow.ext k hk (by
    change grid x 0 = ((resCore k hk).eqToHom₁ _).val
    rw [resCore_eqToHom₁]; exact grid₀' x)
  move₁_nat2 {x x'} {u₁ u₂} α y := SuperGray.Super3.ext (by
    change (α.1 ⊕ₛ false ⊕ₛ Label.c (Label.sh y u₁.val) (grid x y) ⊕ₛ Label.c (Label.sh y u₂.val) (grid x y)) ⊕ₛ
        (Label.c (grid x' y) u₁.val ⊕ₛ Label.c (Label.sh y u₁.val) (grid x y)) =
      (Label.c (grid x' y) u₂.val ⊕ₛ Label.c (Label.sh y u₂.val) (grid x y)) ⊕ₛ
        (false ⊕ₛ α.1 ⊕ₛ Label.c (grid x' y) u₁.val ⊕ₛ Label.c (grid x' y) u₂.val)
    simp only [Bool.false_xor, Bool.xor_false]
    apply bool_eq_of_xor_eq_false
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    refine Eq.trans (by ac_rfl : _ =
      ((α.1 ⊕ₛ α.1) ⊕ₛ
       (Label.c (Label.sh y u₁.val) (grid x y) ⊕ₛ Label.c (Label.sh y u₁.val) (grid x y)) ⊕ₛ
       (Label.c (Label.sh y u₂.val) (grid x y) ⊕ₛ Label.c (Label.sh y u₂.val) (grid x y)) ⊕ₛ
       (Label.c (grid x' y) u₁.val ⊕ₛ Label.c (grid x' y) u₁.val) ⊕ₛ
       (Label.c (grid x' y) u₂.val ⊕ₛ Label.c (grid x' y) u₂.val)))
      (by simp only [Bool.xor_self]))
  move₂_nat2 := fun x {y y'} {v₁ v₂} β => SuperGray.Super3.ext (by
    change (β.1 ⊕ₛ false ⊕ₛ Label.c v₁.val (grid x y) ⊕ₛ Label.c v₂.val (grid x y)) ⊕ₛ
        (Label.c (grid x y') (Label.sh x v₁.val) ⊕ₛ Label.c v₁.val (grid x y)) =
      (Label.c (grid x y') (Label.sh x v₂.val) ⊕ₛ Label.c v₂.val (grid x y)) ⊕ₛ
        (false ⊕ₛ β.1 ⊕ₛ Label.c (grid x y') (Label.sh x v₁.val) ⊕ₛ Label.c (grid x y') (Label.sh x v₂.val))
    simp only [Bool.false_xor, Bool.xor_false]
    apply bool_eq_of_xor_eq_false
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    refine Eq.trans (by ac_rfl : _ =
      ((β.1 ⊕ₛ β.1) ⊕ₛ
       (Label.c v₁.val (grid x y) ⊕ₛ Label.c v₁.val (grid x y)) ⊕ₛ
       (Label.c v₂.val (grid x y) ⊕ₛ Label.c v₂.val (grid x y)) ⊕ₛ
       (Label.c (grid x y') (Label.sh x v₁.val) ⊕ₛ Label.c (grid x y') (Label.sh x v₁.val)) ⊕ₛ
       (Label.c (grid x y') (Label.sh x v₂.val) ⊕ₛ Label.c (grid x y') (Label.sh x v₂.val))))
      (by simp only [Bool.xor_self]))
  move₁_id x y := ⟨ResArrow.ext k hk (by
    change Label.plus (grid x y) Label.nil = Label.plus (Label.sh y Label.nil) (grid x y)
    rw [Label.shnil, Label.lz, Label.rz]),
    SuperGray.Super3.ext (by
      change Label.c (grid x y) Label.nil ⊕ₛ Label.c (Label.sh y Label.nil) (grid x y) =
        ((resCore k hk).eqToHom₂ _).1
      rw [resCore_eqToHom₂, Label.shnil, Label.cz, Label.zc]; rfl)⟩
  move₂_id x y := ⟨ResArrow.ext k hk (by
    change Label.plus (grid x y) (Label.sh x Label.nil) = Label.plus Label.nil (grid x y)
    rw [Label.shnil, Label.lz, Label.rz]),
    SuperGray.Super3.ext (by
      change Label.c (grid x y) (Label.sh x Label.nil) ⊕ₛ Label.c Label.nil (grid x y) =
        ((resCore k hk).eqToHom₂ _).1
      rw [resCore_eqToHom₂, Label.shnil, Label.cz, Label.zc]; rfl)⟩
  move₁_comp {x x' x''} g f y := SuperGray.Super3.ext (by
    change ((resCore k hk).eqToHom₂ _).1 ⊕ₛ
      ((Label.c (grid x'' y) (Label.plus g.val f.val) ⊕ₛ Label.c (Label.sh y (Label.plus g.val f.val)) (grid x y)) ⊕ₛ
        ((resCore k hk).eqToHom₂ _).1) =
      (false ⊕ₛ (Label.c (grid x' y) f.val ⊕ₛ Label.c (Label.sh y f.val) (grid x y)) ⊕ₛ
        Label.c (Label.sh y g.val) (Label.plus (grid x' y) f.val) ⊕ₛ
        Label.c (Label.sh y g.val) (Label.plus (Label.sh y f.val) (grid x y))) ⊕ₛ
      (((resCore k hk).eqToHom₂ _).1 ⊕ₛ
        ((Label.c (grid x'' y) g.val ⊕ₛ Label.c (Label.sh y g.val) (grid x' y)) ⊕ₛ false ⊕ₛ
          Label.c (Label.plus (grid x'' y) g.val) f.val ⊕ₛ
          Label.c (Label.plus (Label.sh y g.val) (grid x' y)) f.val))
    rw [resCore_eqToHom₂, resCore_eqToHom₂, resCore_eqToHom₂,
        Label.shp, Label.cl, Label.cl, Label.cl, Label.cr, Label.cr, Label.cr, Label.cs]
    simp only [Bool.false_xor, Bool.xor_false]
    apply bool_eq_of_xor_eq_false
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    refine Eq.trans (by ac_rfl : _ =
      ((Label.c (grid x'' y) g.val ⊕ₛ Label.c (grid x'' y) g.val) ⊕ₛ
       (Label.c (grid x'' y) f.val ⊕ₛ Label.c (grid x'' y) f.val) ⊕ₛ
       (Label.c (Label.sh y g.val) (grid x y) ⊕ₛ Label.c (Label.sh y g.val) (grid x y)) ⊕ₛ
       (Label.c (Label.sh y f.val) (grid x y) ⊕ₛ Label.c (Label.sh y f.val) (grid x y)) ⊕ₛ
       (Label.c (grid x' y) f.val ⊕ₛ Label.c (grid x' y) f.val) ⊕ₛ
       (Label.c (Label.sh y g.val) (grid x' y) ⊕ₛ Label.c (Label.sh y g.val) (grid x' y)) ⊕ₛ
       (Label.c (Label.sh y g.val) f.val ⊕ₛ Label.c (Label.sh y g.val) f.val) ⊕ₛ
       (Label.c g.val f.val ⊕ₛ Label.c g.val f.val)))
      (by simp only [Bool.xor_self]))
  move₂_comp := fun x {y y' y''} g f => SuperGray.Super3.ext (by
    change ((resCore k hk).eqToHom₂ _).1 ⊕ₛ
      ((Label.c (grid x y'') (Label.sh x (Label.plus g.val f.val)) ⊕ₛ Label.c (Label.plus g.val f.val) (grid x y)) ⊕ₛ
        ((resCore k hk).eqToHom₂ _).1) =
      (false ⊕ₛ (Label.c (grid x y') (Label.sh x f.val) ⊕ₛ Label.c f.val (grid x y)) ⊕ₛ
        Label.c g.val (Label.plus (grid x y') (Label.sh x f.val)) ⊕ₛ
        Label.c g.val (Label.plus f.val (grid x y))) ⊕ₛ
      (((resCore k hk).eqToHom₂ _).1 ⊕ₛ
        ((Label.c (grid x y'') (Label.sh x g.val) ⊕ₛ Label.c g.val (grid x y')) ⊕ₛ false ⊕ₛ
          Label.c (Label.plus (grid x y'') (Label.sh x g.val)) (Label.sh x f.val) ⊕ₛ
          Label.c (Label.plus g.val (grid x y')) (Label.sh x f.val)))
    rw [resCore_eqToHom₂, resCore_eqToHom₂, resCore_eqToHom₂,
        Label.shp, Label.cl, Label.cl, Label.cl, Label.cr, Label.cr, Label.cr, Label.cs]
    simp only [Bool.false_xor, Bool.xor_false]
    apply bool_eq_of_xor_eq_false
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    refine Eq.trans (by ac_rfl : _ =
      ((Label.c (grid x y'') (Label.sh x g.val) ⊕ₛ Label.c (grid x y'') (Label.sh x g.val)) ⊕ₛ
       (Label.c (grid x y'') (Label.sh x f.val) ⊕ₛ Label.c (grid x y'') (Label.sh x f.val)) ⊕ₛ
       (Label.c g.val (grid x y) ⊕ₛ Label.c g.val (grid x y)) ⊕ₛ
       (Label.c f.val (grid x y) ⊕ₛ Label.c f.val (grid x y)) ⊕ₛ
       (Label.c (grid x y') (Label.sh x f.val) ⊕ₛ Label.c (grid x y') (Label.sh x f.val)) ⊕ₛ
       (Label.c g.val (grid x y') ⊕ₛ Label.c g.val (grid x y')) ⊕ₛ
       (Label.c g.val (Label.sh x f.val) ⊕ₛ Label.c g.val (Label.sh x f.val)) ⊕ₛ
       (Label.c g.val f.val ⊕ₛ Label.c g.val f.val)))
      (by simp only [Bool.xor_self]))
  move_interchange {x x' y y'} u v := SuperGray.Super3.ext (by
    change (interchangeSign y y' v.val u.val ⊕ₛ false ⊕ₛ
        Label.c (Label.plus v.val (Label.sh y u.val)) (grid x y) ⊕ₛ
        Label.c (Label.plus (Label.sh y' u.val) v.val) (grid x y)) ⊕ₛ
      (((resCore k hk).eqToHom₂ _).1 ⊕ₛ
        ((false ⊕ₛ (Label.c (grid x' y) u.val ⊕ₛ Label.c (Label.sh y u.val) (grid x y)) ⊕ₛ
            Label.c v.val (Label.plus (grid x' y) u.val) ⊕ₛ
            Label.c v.val (Label.plus (Label.sh y u.val) (grid x y))) ⊕ₛ
          (((resCore k hk).eqToHom₂ _).1 ⊕ₛ
            (((Label.c (grid x' y') (Label.sh x' v.val) ⊕ₛ Label.c v.val (grid x' y)) ⊕ₛ false ⊕ₛ
                Label.c (Label.plus (grid x' y') (Label.sh x' v.val)) u.val ⊕ₛ
                Label.c (Label.plus v.val (grid x' y)) u.val) ⊕ₛ
              (((resCore k hk).eqToHom₂ _).1 ⊕ₛ
                (false ⊕ₛ interchangeSign x x' u.val v.val ⊕ₛ
                  Label.c (grid x' y') (Label.plus u.val (Label.sh x v.val)) ⊕ₛ
                  Label.c (grid x' y') (Label.plus (Label.sh x' v.val) u.val))))))) =
      ((resCore k hk).eqToHom₂ _).1 ⊕ₛ
        ((false ⊕ₛ (Label.c (grid x y') (Label.sh x v.val) ⊕ₛ Label.c v.val (grid x y)) ⊕ₛ
            Label.c (Label.sh y' u.val) (Label.plus (grid x y') (Label.sh x v.val)) ⊕ₛ
            Label.c (Label.sh y' u.val) (Label.plus v.val (grid x y))) ⊕ₛ
          (((resCore k hk).eqToHom₂ _).1 ⊕ₛ
            (((Label.c (grid x' y') u.val ⊕ₛ Label.c (Label.sh y' u.val) (grid x y')) ⊕ₛ false ⊕ₛ
                Label.c (Label.plus (grid x' y') u.val) (Label.sh x v.val) ⊕ₛ
                Label.c (Label.plus (Label.sh y' u.val) (grid x y')) (Label.sh x v.val)) ⊕ₛ
              ((resCore k hk).eqToHom₂ _).1)))
    dsimp only [interchangeSign]
    simp only [resCore_eqToHom₂, Label.cl, Label.cr, Bool.false_xor, Bool.xor_false]
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    rw [Bool.and_comm (Label.wt v.val) (Label.wt u.val)]
    have hL :
        (((Label.wt u.val && Label.wt v.val) ⊕ₛ (Label.c v.val (Label.sh y u.val) ⊕ₛ Label.c (Label.sh y' u.val) v.val)) ⊕ₛ
          ((Label.c v.val (grid x y) ⊕ₛ Label.c (Label.sh y u.val) (grid x y)) ⊕ₛ
            (Label.c (Label.sh y' u.val) (grid x y) ⊕ₛ Label.c v.val (grid x y)))) ⊕ₛ
        (((Label.c (grid x' y) u.val ⊕ₛ Label.c (Label.sh y u.val) (grid x y)) ⊕ₛ
          ((Label.c v.val (grid x' y) ⊕ₛ Label.c v.val u.val) ⊕ₛ
            (Label.c v.val (Label.sh y u.val) ⊕ₛ Label.c v.val (grid x y)))) ⊕ₛ
          (((Label.c (grid x' y') (Label.sh x' v.val) ⊕ₛ Label.c v.val (grid x' y)) ⊕ₛ
            ((Label.c (grid x' y') u.val ⊕ₛ Label.c (Label.sh x' v.val) u.val) ⊕ₛ
              (Label.c v.val u.val ⊕ₛ Label.c (grid x' y) u.val))) ⊕ₛ
            (((Label.wt u.val && Label.wt v.val) ⊕ₛ (Label.c u.val (Label.sh x v.val) ⊕ₛ Label.c (Label.sh x' v.val) u.val)) ⊕ₛ
              ((Label.c (grid x' y') u.val ⊕ₛ Label.c (grid x' y') (Label.sh x v.val)) ⊕ₛ
                (Label.c (grid x' y') (Label.sh x' v.val) ⊕ₛ Label.c (grid x' y') u.val))))) =
        (Label.wt u.val && Label.wt v.val) ⊕ₛ ((Label.wt u.val && Label.wt v.val) ⊕ₛ
        (Label.c v.val (Label.sh y u.val) ⊕ₛ (Label.c v.val (Label.sh y u.val) ⊕ₛ
        (Label.c v.val (grid x y) ⊕ₛ (Label.c v.val (grid x y) ⊕ₛ
        (Label.c (Label.sh y u.val) (grid x y) ⊕ₛ (Label.c (Label.sh y u.val) (grid x y) ⊕ₛ
        (Label.c (grid x' y) u.val ⊕ₛ (Label.c (grid x' y) u.val ⊕ₛ
        (Label.c v.val (grid x' y) ⊕ₛ (Label.c v.val (grid x' y) ⊕ₛ
        (Label.c v.val u.val ⊕ₛ (Label.c v.val u.val ⊕ₛ
        (Label.c (grid x' y') (Label.sh x' v.val) ⊕ₛ (Label.c (grid x' y') (Label.sh x' v.val) ⊕ₛ
        (Label.c (Label.sh x' v.val) u.val ⊕ₛ (Label.c (Label.sh x' v.val) u.val ⊕ₛ
        (Label.c (grid x' y') u.val ⊕ₛ (Label.c (grid x' y') u.val ⊕ₛ
        (Label.c (Label.sh y' u.val) v.val ⊕ₛ (Label.c (Label.sh y' u.val) (grid x y) ⊕ₛ
          (Label.c v.val (grid x y) ⊕ₛ (Label.c (grid x' y') u.val ⊕ₛ
            (Label.c u.val (Label.sh x v.val) ⊕ₛ Label.c (grid x' y') (Label.sh x v.val))))))))))))))))))))))))) := by ac_rfl
    have hR :
        ((Label.c (grid x y') (Label.sh x v.val) ⊕ₛ Label.c v.val (grid x y)) ⊕ₛ
          ((Label.c (Label.sh y' u.val) (grid x y') ⊕ₛ Label.c (Label.sh y' u.val) (Label.sh x v.val)) ⊕ₛ
            (Label.c (Label.sh y' u.val) v.val ⊕ₛ Label.c (Label.sh y' u.val) (grid x y)))) ⊕ₛ
        ((Label.c (grid x' y') u.val ⊕ₛ Label.c (Label.sh y' u.val) (grid x y')) ⊕ₛ
          ((Label.c (grid x' y') (Label.sh x v.val) ⊕ₛ Label.c u.val (Label.sh x v.val)) ⊕ₛ
            (Label.c (Label.sh y' u.val) (Label.sh x v.val) ⊕ₛ Label.c (grid x y') (Label.sh x v.val)))) =
        Label.c (grid x y') (Label.sh x v.val) ⊕ₛ (Label.c (grid x y') (Label.sh x v.val) ⊕ₛ
        (Label.c (Label.sh y' u.val) (grid x y') ⊕ₛ (Label.c (Label.sh y' u.val) (grid x y') ⊕ₛ
        (Label.c (Label.sh y' u.val) (Label.sh x v.val) ⊕ₛ (Label.c (Label.sh y' u.val) (Label.sh x v.val) ⊕ₛ
        (Label.c (Label.sh y' u.val) v.val ⊕ₛ (Label.c (Label.sh y' u.val) (grid x y) ⊕ₛ
          (Label.c v.val (grid x y) ⊕ₛ (Label.c (grid x' y') u.val ⊕ₛ
            (Label.c u.val (Label.sh x v.val) ⊕ₛ Label.c (grid x' y') (Label.sh x v.val))))))))))) := by ac_rfl
    rw [hL, hR]
    simp only [bool_xor_self_cancel])
  first_strict x y z := by
    apply ResArrow.ext
    change grid (x + y) z = Label.plus ((resCore k hk).eqToHom₁ _).val
      (Label.plus (grid x z) (Label.plus ((resCore k hk).eqToHom₁ _).val
        (Label.plus (Label.sh x (grid y z)) ((resCore k hk).eqToHom₁ _).val)))
    simp only [resCore_eqToHom₁, Label.lz, Label.rz]
    exact split₁ x y z
  hex₁_strict _ _ _ := rfl
  second_strict x y z := by
    apply ResArrow.ext
    change grid x (y + z) = Label.plus ((resCore k hk).eqToHom₁ _).val
      (Label.plus (Label.sh y (grid x z)) (Label.plus ((resCore k hk).eqToHom₁ _).val
        (Label.plus (grid x y) ((resCore k hk).eqToHom₁ _).val)))
    simp only [resCore_eqToHom₁, Label.lz, Label.rz]
    exact split₂ x y z
  hex₂_strict _ _ _ := rfl
  mixed_sharp a b d e := by
    have eq : resMul k hk (resBack k hk (resCross k hk a d) (e + b))
          (resFront k hk (a + d) (resCross k hk b e)) =
        resMul k hk (resFront k hk (d + a) (resCross k hk b e))
          (resBack k hk (resCross k hk a d) (b + e)) := by
      apply ResArrow.ext
      change Label.plus (grid a d) (Label.sh (a + d) (grid b e)) =
        Label.plus (Label.sh (d + a) (grid b e)) (grid a d)
      rw [Nat.add_comm d a, Label.comm]
    refine ⟨eq, SuperGray.Super3.ext ?_⟩
    exact (separatedGrid a d (grid b e)).trans (resCore_eqToHom₂ k hk eq).symm

/-! ## 4. Genuine `StandardBraidedMonoidalBiequiv` from `InfiniteRes k hk` to `CyclicEven k hk` -/

private def resToCycFun :
    Pseudofunctor (Bicategory.ofStrict2Cat (resStrict2Cat k hk))
      (Bicategory.ofStrict2Cat (cycStrict2Cat k)) where
  mapObj := modC k hk
  mapHom u := ⟨Label.wt u.val, u.ok⟩
  mapHom2 α := α
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapCompHom u v := ⟨Label.c u.val v.val, rfl⟩
  mapCompInv u v := ⟨Label.c u.val v.val, rfl⟩
  mapComp_hom_inv _ _ := SuperGray.Super3.ext (Bool.xor_self _)
  mapComp_inv_hom _ _ := SuperGray.Super3.ext (Bool.xor_self _)
  mapComp_natural {a b d} {u₁ u₂} {v₁ v₂} α β := SuperGray.Super3.ext (by
    change (α.1 ⊕ₛ β.1 ⊕ₛ Label.c u₁.val v₁.val ⊕ₛ Label.c u₂.val v₂.val) ⊕ₛ Label.c u₁.val v₁.val =
      Label.c u₂.val v₂.val ⊕ₛ (α.1 ⊕ₛ β.1)
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hL :
        (α.1 ⊕ₛ (β.1 ⊕ₛ (Label.c u₁.val v₁.val ⊕ₛ Label.c u₂.val v₂.val))) ⊕ₛ Label.c u₁.val v₁.val =
        Label.c u₁.val v₁.val ⊕ₛ (Label.c u₁.val v₁.val ⊕ₛ (Label.c u₂.val v₂.val ⊕ₛ (α.1 ⊕ₛ β.1))) := by ac_rfl
    rw [hL, bool_xor_self_cancel])
  mapIdHom _ := ⟨false, rfl⟩
  mapIdInv _ := ⟨false, rfl⟩
  mapId_hom_inv _ := SuperGray.Super3.ext rfl
  mapId_inv_hom _ := SuperGray.Super3.ext rfl
  map_assoc w v u := SuperGray.Super3.ext (by
    change ((resCore k hk).eqToHom₂ _).1 ⊕ₛ (Label.c (Label.plus w.val v.val) u.val ⊕ₛ (Label.c w.val v.val ⊕ₛ false)) =
      Label.c w.val (Label.plus v.val u.val) ⊕ₛ ((false ⊕ₛ Label.c v.val u.val) ⊕ₛ ((cycCore k).eqToHom₂ _).1)
    rw [resCore_eqToHom₂, cycCore_eqToHom₂, Label.cl, Label.cr]
    simp only [Bool.false_xor, Bool.xor_false]
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    ac_rfl)
  map_leftUnitor u := SuperGray.Super3.ext (by
    change ((resCore k hk).eqToHom₂ _).1 ⊕ₛ (Label.c Label.nil u.val ⊕ₛ (false ⊕ₛ false)) =
      ((cycCore k).eqToHom₂ _).1
    rw [resCore_eqToHom₂, cycCore_eqToHom₂, Label.cz]; rfl)
  map_rightUnitor u := SuperGray.Super3.ext (by
    change ((resCore k hk).eqToHom₂ _).1 ⊕ₛ (Label.c u.val Label.nil ⊕ₛ (false ⊕ₛ false)) =
      ((cycCore k).eqToHom₂ _).1
    rw [resCore_eqToHom₂, cycCore_eqToHom₂, Label.zc]; rfl)

private def bitLabel (b : Bool) : Label := if b then Label.dot 0 else Label.nil

private theorem wt_bitLabel (b : Bool) : Label.wt (bitLabel b) = b := by
  cases b <;> rfl

private theorem c_bitLabel (a b : Bool) : Label.c (bitLabel a) (bitLabel b) = false := by
  cases a <;> cases b <;> rfl

private def cycToResFun :
    Pseudofunctor (Bicategory.ofStrict2Cat (cycStrict2Cat k))
      (Bicategory.ofStrict2Cat (resStrict2Cat k hk)) where
  mapObj x := x.val
  mapHom {x y} f := ⟨bitLabel f.1, by
    have h := congrArg Fin.val f.2
    apply Fin.ext
    change x.val % (2 * k) = y.val % (2 * k)
    rw [h]⟩
  mapHom2 {x y} {f g} α := ⟨α.1, by rw [wt_bitLabel, wt_bitLabel]; exact α.2⟩
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapCompHom f g := ⟨false, by
    change (Label.wt (bitLabel f.1) ⊕ₛ Label.wt (bitLabel g.1)) = Label.wt (bitLabel (f.1 ⊕ₛ g.1))
    rw [wt_bitLabel, wt_bitLabel, wt_bitLabel]⟩
  mapCompInv f g := ⟨false, by
    change Label.wt (bitLabel (f.1 ⊕ₛ g.1)) = (Label.wt (bitLabel f.1) ⊕ₛ Label.wt (bitLabel g.1))
    rw [wt_bitLabel, wt_bitLabel, wt_bitLabel]⟩
  mapComp_hom_inv _ _ := SuperGray.Super3.ext rfl
  mapComp_inv_hom _ _ := SuperGray.Super3.ext rfl
  mapComp_natural {x y z} {f₁ f₂} {g₁ g₂} α β := SuperGray.Super3.ext (by
    change (α.1 ⊕ₛ β.1) ⊕ₛ false = false ⊕ₛ (α.1 ⊕ₛ β.1 ⊕ₛ Label.c (bitLabel f₁.1) (bitLabel g₁.1) ⊕ₛ
      Label.c (bitLabel f₂.1) (bitLabel g₂.1))
    rw [c_bitLabel, c_bitLabel]
    simp only [Bool.false_xor, Bool.xor_false])
  mapIdHom _ := ⟨false, rfl⟩
  mapIdInv _ := ⟨false, rfl⟩
  mapId_hom_inv _ := SuperGray.Super3.ext rfl
  mapId_inv_hom _ := SuperGray.Super3.ext rfl
  map_assoc h g f := SuperGray.Super3.ext (by
    dsimp [resHor, resMul]
    repeat erw [cycCore_eqToHom₂]
    repeat erw [resCore_eqToHom₂]
    simp only [Label.cl, Label.cr, c_bitLabel, Bool.false_xor, Bool.xor_false])
  map_leftUnitor f := SuperGray.Super3.ext (by
    dsimp [resHor, resMul, resId]
    repeat erw [cycCore_eqToHom₂]
    repeat erw [resCore_eqToHom₂]
    simp only [Label.cz, Label.zc, c_bitLabel, Bool.false_xor, Bool.xor_false])
  map_rightUnitor f := SuperGray.Super3.ext (by
    dsimp [resHor, resMul, resId]
    repeat erw [cycCore_eqToHom₂]
    repeat erw [resCore_eqToHom₂]
    simp only [Label.cz, Label.zc, c_bitLabel, Bool.false_xor, Bool.xor_false])

private theorem modC_val_eq (n : Nat) : modC k hk (modC k hk n).val = modC k hk n := by
  apply Fin.ext
  change (n % (2 * k)) % (2 * k) = n % (2 * k)
  exact Nat.mod_mod n (2 * k)

private theorem modC_fin (x : Fin (2 * k)) : modC k hk x.val = x := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt x.isLt

private theorem c_bitLabel_left (b : Bool) (x : Label) :
    Label.c (bitLabel b) x = false := by
  cases b with
  | false => rfl
  | true =>
    change x.run (fun j => decide (j < 0)) = false
    exact Label.van x

private def resUnitToFun :
    PseudonaturalTrans (Pseudofunctor.id (Bicategory.ofStrict2Cat (resStrict2Cat k hk)))
      ((cycToResFun k hk).comp (resToCycFun k hk)) where
  app n := ⟨Label.nil, (modC_val_eq k hk n).symm⟩
  natHom f := ⟨false, by
    change (Label.wt Label.nil ⊕ₛ Label.wt f.val) = (Label.wt (bitLabel (Label.wt f.val)) ⊕ₛ Label.wt Label.nil)
    rw [Label.wt0, wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩
  natInv f := ⟨false, by
    change (Label.wt (bitLabel (Label.wt f.val)) ⊕ₛ Label.wt Label.nil) = (Label.wt Label.nil ⊕ₛ Label.wt f.val)
    rw [Label.wt0, wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩
  nat_inv_hom _ := SuperGray.Super3.ext rfl
  nat_hom_inv _ := SuperGray.Super3.ext rfl
  nat_naturality _ := SuperGray.Super3.ext (by
    simp only [Pseudofunctor.comp, Pseudofunctor.id, cycToResFun, resToCycFun, resHor,
      Label.cz, Label.zc, Bool.false_xor, Bool.xor_false])
  nat_id _ := SuperGray.Super3.ext (by
    simp only [Pseudofunctor.comp, Pseudofunctor.id, cycToResFun, resToCycFun, resHor,
      resId, Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
    repeat erw [resCore_eqToHom₂]
    rfl)
  nat_comp g f := SuperGray.Super3.ext (by
    simp only [Pseudofunctor.comp, Pseudofunctor.id, cycToResFun, resToCycFun, resHor,
      resMul, Label.lz, Label.rz, Label.cz, Label.zc, c_bitLabel_left, Bool.false_xor, Bool.xor_false]
    repeat erw [resCore_eqToHom₂]
    simp only [Bool.false_xor, Bool.xor_false, Bool.xor_self])

private def resUnitInvFun :
    PseudonaturalTrans ((cycToResFun k hk).comp (resToCycFun k hk))
      (Pseudofunctor.id (Bicategory.ofStrict2Cat (resStrict2Cat k hk))) where
  app n := ⟨Label.nil, modC_val_eq k hk n⟩
  natHom f := ⟨false, by
    change (Label.wt Label.nil ⊕ₛ Label.wt (bitLabel (Label.wt f.val))) = (Label.wt f.val ⊕ₛ Label.wt Label.nil)
    rw [Label.wt0, wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩
  natInv f := ⟨false, by
    change (Label.wt f.val ⊕ₛ Label.wt Label.nil) = (Label.wt Label.nil ⊕ₛ Label.wt (bitLabel (Label.wt f.val)))
    rw [Label.wt0, wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩
  nat_inv_hom _ := SuperGray.Super3.ext rfl
  nat_hom_inv _ := SuperGray.Super3.ext rfl
  nat_naturality _ := SuperGray.Super3.ext (by
    simp only [Pseudofunctor.comp, Pseudofunctor.id, cycToResFun, resToCycFun, resHor,
      Label.cz, Label.zc, Bool.false_xor, Bool.xor_false])
  nat_id _ := SuperGray.Super3.ext (by
    simp only [Pseudofunctor.comp, Pseudofunctor.id, cycToResFun, resToCycFun, resHor,
      resId, Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
    repeat erw [resCore_eqToHom₂]
    rfl)
  nat_comp g f := SuperGray.Super3.ext (by
    simp only [Pseudofunctor.comp, Pseudofunctor.id, cycToResFun, resToCycFun, resHor,
      resMul, Label.lz, Label.rz, Label.cz, Label.zc, c_bitLabel_left, Bool.false_xor, Bool.xor_false]
    repeat erw [resCore_eqToHom₂]
    simp only [Bool.false_xor, Bool.xor_false]
    cases Label.c g.val (bitLabel (Label.wt f.val)) <;> cases Label.c g.val f.val <;> rfl)

private def resUnit :
    PseudonaturalAdjointEquiv (Pseudofunctor.id (Bicategory.ofStrict2Cat (resStrict2Cat k hk)))
      ((cycToResFun k hk).comp (resToCycFun k hk)) where
  toFun := resUnitToFun k hk
  invFun := resUnitInvFun k hk
  unit :=
    { hom :=
        { app := fun _ => ⟨false, rfl⟩
          naturality := fun _ => SuperGray.Super3.ext (by
            simp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp, Pseudofunctor.id,
              resUnitToFun, resUnitInvFun, resHor, resMul, resId,
              Label.lz, Label.rz, Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
            repeat erw [resCore_eqToHom₂]
            rfl) }
      inv :=
        { app := fun _ => ⟨false, rfl⟩
          naturality := fun _ => SuperGray.Super3.ext (by
            simp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp, Pseudofunctor.id,
              resUnitToFun, resUnitInvFun, resHor, resMul, resId,
              Label.lz, Label.rz, Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
            repeat erw [resCore_eqToHom₂]
            rfl) }
      inv_hom := fun _ => SuperGray.Super3.ext rfl
      hom_inv := fun _ => SuperGray.Super3.ext rfl }
  counit :=
    { hom :=
        { app := fun _ => ⟨false, rfl⟩
          naturality := fun _ => SuperGray.Super3.ext (by
            simp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp, Pseudofunctor.comp,
              cycToResFun, resToCycFun, resUnitToFun, resUnitInvFun, resHor,
              resMul, resId, Label.lz, Label.rz, Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
            repeat erw [resCore_eqToHom₂]
            rfl) }
      inv :=
        { app := fun _ => ⟨false, rfl⟩
          naturality := fun _ => SuperGray.Super3.ext (by
            simp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp, Pseudofunctor.comp,
              cycToResFun, resToCycFun, resUnitToFun, resUnitInvFun, resHor,
              resMul, resId, Label.lz, Label.rz, Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
            repeat erw [resCore_eqToHom₂]
            rfl) }
      inv_hom := fun _ => SuperGray.Super3.ext rfl
      hom_inv := fun _ => SuperGray.Super3.ext rfl }
  triangle_left _ := SuperGray.Super3.ext (by
    simp only [resUnitToFun, resUnitInvFun, resHor, resMul, resId,
      Label.rz, Label.cz, Label.zc, Bool.false_xor]
    repeat erw [resCore_eqToHom₂]
    rfl)
  triangle_right _ := SuperGray.Super3.ext (by
    simp only [resUnitToFun, resUnitInvFun, resHor, resMul, resId,
      Label.rz, Label.cz, Label.zc, Bool.false_xor]
    repeat erw [resCore_eqToHom₂]
    rfl)

private def resCounitToFun :
    PseudonaturalTrans ((resToCycFun k hk).comp (cycToResFun k hk))
      (Pseudofunctor.id (Bicategory.ofStrict2Cat (cycStrict2Cat k))) where
  app x := ⟨false, modC_fin k hk x⟩
  natHom f := ⟨false, by
    change (false ⊕ₛ Label.wt (bitLabel f.1)) = (f.1 ⊕ₛ false)
    rw [wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩
  natInv f := ⟨false, by
    change (f.1 ⊕ₛ false) = (false ⊕ₛ Label.wt (bitLabel f.1))
    rw [wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩
  nat_inv_hom _ := SuperGray.Super3.ext rfl
  nat_hom_inv _ := SuperGray.Super3.ext rfl
  nat_naturality _ := SuperGray.Super3.ext (by
    simp only [Pseudofunctor.comp, Pseudofunctor.id, resToCycFun, cycToResFun,
      Bool.false_xor, Bool.xor_false])
  nat_id _ := SuperGray.Super3.ext (by
    simp only [Pseudofunctor.comp, Pseudofunctor.id, resToCycFun, cycToResFun,
      Bool.false_xor, Bool.xor_false]
    repeat erw [cycCore_eqToHom₂]
    rfl)
  nat_comp _ _ := SuperGray.Super3.ext (by
    simp only [Pseudofunctor.comp, Pseudofunctor.id, resToCycFun, cycToResFun,
      c_bitLabel, Bool.false_xor, Bool.xor_false]
    repeat erw [cycCore_eqToHom₂]
    rfl)

private def resCounitInvFun :
    PseudonaturalTrans (Pseudofunctor.id (Bicategory.ofStrict2Cat (cycStrict2Cat k)))
      ((resToCycFun k hk).comp (cycToResFun k hk)) where
  app x := ⟨false, (modC_fin k hk x).symm⟩
  natHom f := ⟨false, by
    change (false ⊕ₛ f.1) = (Label.wt (bitLabel f.1) ⊕ₛ false)
    rw [wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩
  natInv f := ⟨false, by
    change (Label.wt (bitLabel f.1) ⊕ₛ false) = (false ⊕ₛ f.1)
    rw [wt_bitLabel, Bool.false_xor, Bool.xor_false]⟩
  nat_inv_hom _ := SuperGray.Super3.ext rfl
  nat_hom_inv _ := SuperGray.Super3.ext rfl
  nat_naturality _ := SuperGray.Super3.ext (by
    simp only [Pseudofunctor.comp, Pseudofunctor.id, resToCycFun, cycToResFun,
      Bool.false_xor, Bool.xor_false])
  nat_id _ := SuperGray.Super3.ext (by
    simp only [Pseudofunctor.comp, Pseudofunctor.id, resToCycFun, cycToResFun,
      Bool.false_xor, Bool.xor_false]
    repeat erw [cycCore_eqToHom₂]
    rfl)
  nat_comp _ _ := SuperGray.Super3.ext (by
    simp only [Pseudofunctor.comp, Pseudofunctor.id, resToCycFun, cycToResFun,
      c_bitLabel, Bool.false_xor, Bool.xor_false]
    repeat erw [cycCore_eqToHom₂]
    rfl)

private def resCounit :
    PseudonaturalAdjointEquiv ((resToCycFun k hk).comp (cycToResFun k hk))
      (Pseudofunctor.id (Bicategory.ofStrict2Cat (cycStrict2Cat k))) where
  toFun := resCounitToFun k hk
  invFun := resCounitInvFun k hk
  unit :=
    { hom :=
        { app := fun _ => ⟨false, rfl⟩
          naturality := fun _ => SuperGray.Super3.ext (by
            simp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp, Pseudofunctor.comp,
              resToCycFun, cycToResFun, resCounitToFun, resCounitInvFun,
              Bool.false_xor, Bool.xor_false]
            repeat erw [cycCore_eqToHom₂]
            rfl) }
      inv :=
        { app := fun _ => ⟨false, rfl⟩
          naturality := fun _ => SuperGray.Super3.ext (by
            simp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp, Pseudofunctor.comp,
              resToCycFun, cycToResFun, resCounitToFun, resCounitInvFun,
              Bool.false_xor, Bool.xor_false]
            repeat erw [cycCore_eqToHom₂]
            rfl) }
      inv_hom := fun _ => SuperGray.Super3.ext rfl
      hom_inv := fun _ => SuperGray.Super3.ext rfl }
  counit :=
    { hom :=
        { app := fun _ => ⟨false, rfl⟩
          naturality := fun _ => SuperGray.Super3.ext (by
            simp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp, Pseudofunctor.id,
              resCounitToFun, resCounitInvFun, Bool.false_xor, Bool.xor_false]
            repeat erw [cycCore_eqToHom₂]
            rfl) }
      inv :=
        { app := fun _ => ⟨false, rfl⟩
          naturality := fun _ => SuperGray.Super3.ext (by
            simp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp, Pseudofunctor.id,
              resCounitToFun, resCounitInvFun, Bool.false_xor, Bool.xor_false]
            repeat erw [cycCore_eqToHom₂]
            rfl) }
      inv_hom := fun _ => SuperGray.Super3.ext rfl
      hom_inv := fun _ => SuperGray.Super3.ext rfl }
  triangle_left _ := SuperGray.Super3.ext (by
    simp only [resCounitToFun, resCounitInvFun, Bool.false_xor]
    repeat erw [cycCore_eqToHom₂]
    rfl)
  triangle_right _ := SuperGray.Super3.ext (by
    simp only [resCounitToFun, resCounitInvFun, Bool.false_xor]
    repeat erw [cycCore_eqToHom₂]
    rfl)

/-- Local two-sided `Biequivalence` between `(InfiniteRes k hk).homBicat` and `(CyclicEven k hk).homBicat`. -/
def infiniteResHomBiequiv :
    Biequivalence (InfiniteRes k hk).homBicat (CyclicEven k hk).homBicat where
  toFun := resToCycFun k hk
  invFun := cycToResFun k hk
  unit := resUnit k hk
  counit := resCounit k hk

private theorem b_move_bool_aux (p q b1 b2 b3 b4 b5 b6 : Bool)
    (h1 : b1 = false) (h2 : b2 = false) (h3 : b3 = false)
    (h4 : b4 = false) (h5 : b5 = false) (h6 : b6 = false) :
    (((p ⊕ₛ q) ⊕ₛ false) ⊕ₛ ((p ⊕ₛ false) ⊕ₛ (b1 ⊕ₛ ((false ⊕ₛ false) ⊕ₛ (b2 ⊕ₛ ((false ⊕ₛ false) ⊕ₛ b3)))))) =
      ((q ⊕ₛ false) ⊕ₛ (b4 ⊕ₛ ((false ⊕ₛ false) ⊕ₛ (b5 ⊕ₛ ((false ⊕ₛ false) ⊕ₛ (b6 ⊕ₛ (false ⊕ₛ false))))))) := by
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
  cases p <;> cases q <;> rfl

/-- **Genuine `StandardBraidedMonoidalBiequiv` from `InfiniteRes k hk` to `CyclicEven k hk`**
for **every** `k ≥ 1`. -/
def infiniteResBiequiv :
    StandardBraidedMonoidalBiequiv (InfiniteRes k hk).toBraidedGrayMonoid (CyclicEven k hk) where
  homEquiv := infiniteResHomBiequiv k hk
  t x y := ⟨false, (modC_add k hk x y).symm⟩
  tInv x y := ⟨false, modC_add k hk x y⟩
  tUnit _ _ :=
    { hom := ⟨false, rfl⟩
      inv := ⟨false, rfl⟩
      inv_hom := SuperGray.Super3.ext rfl
      hom_inv := SuperGray.Super3.ext rfl }
  tCounit _ _ :=
    { hom := ⟨false, rfl⟩
      inv := ⟨false, rfl⟩
      inv_hom := SuperGray.Super3.ext rfl
      hom_inv := SuperGray.Super3.ext rfl }
  l := fun x {_ _} v =>
    { hom := ⟨false, by
        dsimp [CyclicEven, InfiniteRes, infiniteResHomBiequiv, resToCycFun,
          GrayMonoid.comp₁, GrayMonoid.whiskerL, resFront]
        erw [Label.wts]; rw [Bool.false_xor, Bool.xor_false]⟩
      inv := ⟨false, by
        dsimp [CyclicEven, InfiniteRes, infiniteResHomBiequiv, resToCycFun,
          GrayMonoid.comp₁, GrayMonoid.whiskerL, resFront]
        erw [Label.wts]; rw [Bool.false_xor, Bool.xor_false]⟩
      inv_hom := SuperGray.Super3.ext rfl
      hom_inv := SuperGray.Super3.ext rfl }
  r := fun {_ _} u y =>
    { hom := ⟨false, by
        dsimp [CyclicEven, InfiniteRes, infiniteResHomBiequiv, resToCycFun,
          GrayMonoid.comp₁, GrayMonoid.whiskerR, resBack]
        rw [Bool.false_xor, Bool.xor_false]⟩
      inv := ⟨false, by
        dsimp [CyclicEven, InfiniteRes, infiniteResHomBiequiv, resToCycFun,
          GrayMonoid.comp₁, GrayMonoid.whiskerR, resBack]
        rw [Bool.false_xor, Bool.xor_false]⟩
      inv_hom := SuperGray.Super3.ext rfl
      hom_inv := SuperGray.Super3.ext rfl }
  swap {x x' y y'} u v := SuperGray.Super3.ext (by
    change (interchangeSign x x' u.val v.val ⊕ₛ false) ⊕ₛ
      ((Label.c u.val (Label.sh x v.val) ⊕ₛ false) ⊕ₛ
        (((cycCore k).eqToHom₂ _).1 ⊕ₛ ((false ⊕ₛ false) ⊕ₛ
          (((cycCore k).eqToHom₂ _).1 ⊕ₛ ((false ⊕ₛ false) ⊕ₛ ((cycCore k).eqToHom₂ _).1))))) =
      (Label.c (Label.sh x' v.val) u.val ⊕ₛ false) ⊕ₛ
        (((cycCore k).eqToHom₂ _).1 ⊕ₛ ((false ⊕ₛ false) ⊕ₛ
          (((cycCore k).eqToHom₂ _).1 ⊕ₛ ((false ⊕ₛ false) ⊕ₛ
            (((cycCore k).eqToHom₂ _).1 ⊕ₛ (false ⊕ₛ (Label.wt u.val && Label.wt v.val)))))))
    dsimp only [interchangeSign]
    repeat erw [cycCore_eqToHom₂]
    simp only [Bool.false_xor, Bool.xor_false]
    apply bool_eq_of_xor_eq_false
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    refine Eq.trans (by ac_rfl : _ =
      (((Label.wt u.val && Label.wt v.val) ⊕ₛ (Label.wt u.val && Label.wt v.val)) ⊕ₛ
       (Label.c u.val (Label.sh x v.val) ⊕ₛ Label.c u.val (Label.sh x v.val)) ⊕ₛ
       (Label.c (Label.sh x' v.val) u.val ⊕ₛ Label.c (Label.sh x' v.val) u.val)))
      (by simp only [Bool.xor_self]))
  cellsL := fun _ {_ _ _ _} α => SuperGray.Super3.ext (by
    change (α.1 ⊕ₛ false) ⊕ₛ false = false ⊕ₛ (false ⊕ₛ α.1)
    simp only [Bool.false_xor, Bool.xor_false])
  cellsR := fun {_ _ _ _} β _ => SuperGray.Super3.ext (by
    change (β.1 ⊕ₛ false) ⊕ₛ false = false ⊕ₛ (false ⊕ₛ β.1)
    simp only [Bool.false_xor, Bool.xor_false])
  idL _ _ := SuperGray.Super3.ext (by
    dsimp [CyclicEven, InfiniteRes, infiniteResHomBiequiv, resToCycFun,
      GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, GrayMonoid.eqToHom₂,
      Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂]
    repeat erw [resCore_eqToHom₂]
    repeat erw [cycCore_eqToHom₂]
    rfl)
  idR _ _ := SuperGray.Super3.ext (by
    dsimp [CyclicEven, InfiniteRes, infiniteResHomBiequiv, resToCycFun,
      GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, GrayMonoid.eqToHom₂,
      Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂]
    repeat erw [resCore_eqToHom₂]
    repeat erw [cycCore_eqToHom₂]
    rfl)
  compL := fun x {_ _ _} g f => SuperGray.Super3.ext (by
    dsimp [CyclicEven, InfiniteRes, infiniteResHomBiequiv, resToCycFun,
      GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, GrayMonoid.eqToHom₂,
      GrayMonoid.whiskerL, Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL,
      Strict2CatCore.whiskerR, Strict2Cat.eqToHom₂, resFront]
    repeat erw [resCore_eqToHom₂]
    repeat erw [cycCore_eqToHom₂]
    erw [Label.cs]
    simp only [Bool.false_xor, Bool.xor_false])
  compR g f _ := SuperGray.Super3.ext (by
    dsimp [CyclicEven, InfiniteRes, infiniteResHomBiequiv, resToCycFun,
      GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, GrayMonoid.eqToHom₂,
      GrayMonoid.whiskerR, Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL,
      Strict2CatCore.whiskerR, Strict2Cat.eqToHom₂, resBack]
    repeat erw [resCore_eqToHom₂]
    repeat erw [cycCore_eqToHom₂]
    simp only [Bool.false_xor, Bool.xor_false])
  e := ⟨false, rfl⟩
  eInv := ⟨false, rfl⟩
  eUnit :=
    { hom := ⟨false, rfl⟩
      inv := ⟨false, rfl⟩
      inv_hom := SuperGray.Super3.ext rfl
      hom_inv := SuperGray.Super3.ext rfl }
  eCounit :=
    { hom := ⟨false, rfl⟩
      inv := ⟨false, rfl⟩
      inv_hom := SuperGray.Super3.ext rfl
      hom_inv := SuperGray.Super3.ext rfl }
  a _ _ _ :=
    { hom := ⟨false, by
        change (false ⊕ₛ false) = (((cycCore k).eqToHom₁ _).1 ⊕ₛ (false ⊕ₛ (false ⊕ₛ ((cycCore k).eqToHom₁ _).1)))
        erw [cycCore_eqToHom₁ k, cycCore_eqToHom₁ k]; rfl⟩
      inv := ⟨false, by
        change (((cycCore k).eqToHom₁ _).1 ⊕ₛ (false ⊕ₛ (false ⊕ₛ ((cycCore k).eqToHom₁ _).1))) = (false ⊕ₛ false)
        erw [cycCore_eqToHom₁ k, cycCore_eqToHom₁ k]; rfl⟩
      inv_hom := SuperGray.Super3.ext rfl
      hom_inv := SuperGray.Super3.ext rfl }
  lu _ :=
    { hom := ⟨false, by
        change (false ⊕ₛ false) = (((cycCore k).eqToHom₁ _).1 ⊕ₛ ((cycCore k).eqToHom₁ _).1)
        erw [cycCore_eqToHom₁ k, cycCore_eqToHom₁ k]⟩
      inv := ⟨false, by
        change (((cycCore k).eqToHom₁ _).1 ⊕ₛ ((cycCore k).eqToHom₁ _).1) = (false ⊕ₛ false)
        erw [cycCore_eqToHom₁ k, cycCore_eqToHom₁ k]⟩
      inv_hom := SuperGray.Super3.ext rfl
      hom_inv := SuperGray.Super3.ext rfl }
  ru _ :=
    { hom := ⟨false, by
        change (false ⊕ₛ false) = (false ⊕ₛ ((cycCore k).eqToHom₁ _).1)
        erw [cycCore_eqToHom₁ k]⟩
      inv := ⟨false, by
        change (false ⊕ₛ ((cycCore k).eqToHom₁ _).1) = (false ⊕ₛ false)
        erw [cycCore_eqToHom₁ k]⟩
      inv_hom := SuperGray.Super3.ext rfl
      hom_inv := SuperGray.Super3.ext rfl }
  b x y :=
    { hom := ⟨false, by
        let m : Nat := x
        let n : Nat := y
        change (false ⊕ₛ (isOdd (m % (2 * k)) && isOdd (n % (2 * k)))) =
          (Label.wt (grid m n) ⊕ₛ false)
        rw [isOdd_mod_even m k hk, isOdd_mod_even n k hk, wt_grid_eq_isOdd,
            Bool.false_xor, Bool.xor_false]⟩
      inv := ⟨false, by
        let m : Nat := x
        let n : Nat := y
        change (Label.wt (grid m n) ⊕ₛ false) =
          (false ⊕ₛ (isOdd (m % (2 * k)) && isOdd (n % (2 * k))))
        rw [isOdd_mod_even m k hk, isOdd_mod_even n k hk, wt_grid_eq_isOdd,
            Bool.false_xor, Bool.xor_false]⟩
      inv_hom := SuperGray.Super3.ext rfl
      hom_inv := SuperGray.Super3.ext rfl }
  b_move₁ _ _ := SuperGray.Super3.ext (b_move_bool_aux _ _ _ _ _ _ _ _
    (cycCore_eqToHom₂ k _) (cycCore_eqToHom₂ k _) (cycCore_eqToHom₂ k _)
    (cycCore_eqToHom₂ k _) (cycCore_eqToHom₂ k _) (cycCore_eqToHom₂ k _))
  b_move₂ := fun _ {_ _} _ => SuperGray.Super3.ext (b_move_bool_aux _ _ _ _ _ _ _ _
    (cycCore_eqToHom₂ k _) (cycCore_eqToHom₂ k _) (cycCore_eqToHom₂ k _)
    (cycCore_eqToHom₂ k _) (cycCore_eqToHom₂ k _) (cycCore_eqToHom₂ k _))

/-! ## 5. Headline Theorem: Complete Finite-vs-Infinite Dichotomy for the Entire `ℤ/2k` Family -/

/-- **Complete Finite-vs-Infinite Crans 4-tas Dichotomy for Every Even Modulus `2 * k` (`k ≥ 1`):**
For every positive integer `k ≥ 1`, the finite braided Gray-monoid `CyclicEven k hk`
(`Obj = Fin (2 * k)`):
1. admits **no finite-object** `StandardCrans4Tas` presentation;
2. admits **no periodic-power** `StandardCrans4Tas` presentation;
3. **does** admit an explicit **infinite** `StandardCrans4Tas` presentation
   (`InfiniteRes k hk`) via a genuine `StandardBraidedMonoidalBiequiv`, whose
   lifted odd generator has pairwise distinct tensor powers. -/
theorem cyclicEven_complete_dichotomy (k : Nat) (hk : 0 < k) :
    (∀ (A : StandardCrans4Tas) (n : Nat) (code : A.Obj → Fin n),
      (∀ x₁ x₂, code x₁ = code x₂ → x₁ = x₂) →
      StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid (CyclicEven k hk) → False) ∧
    (∀ (A : StandardCrans4Tas),
      (∀ x : A.Obj, ∃ m n : Nat, m ≠ n ∧ A.power x m = A.power x n) →
      StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid (CyclicEven k hk) → False) ∧
    (∃ (A : StandardCrans4Tas)
       (E : StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid (CyclicEven k hk)),
      (pullbackGeneral E (cyclicEvenKoszul k hk)).parity
        (A.towerAt (E.homEquiv.invFun.mapObj (cycOne k hk))).cross = true ∧
      ∀ m n : Nat,
        A.power (E.homEquiv.invFun.mapObj (cycOne k hk)) m =
        A.power (E.homEquiv.invFun.mapObj (cycOne k hk)) n → m = n) :=
  ⟨(cyclicEven_no_finite_or_periodic k hk).1,
   (cyclicEven_no_finite_or_periodic k hk).2,
   ⟨InfiniteRes k hk, infiniteResBiequiv k hk, by
      have hd : ((InfiniteRes k hk).towerAt ((infiniteResBiequiv k hk).homEquiv.invFun.mapObj (cycOne k hk))).cross =
        ⟨(InfiniteRes k hk).tensor _ _, (InfiniteRes k hk).R _ _⟩ :=
        ((InfiniteRes k hk).towerAt _).diagonal
      rw [hd]
      exact detectsGeneral (infiniteResBiequiv k hk) (cyclicEvenKoszul k hk) (cycOne k hk)
        (cyclicEven_odd_one k hk),
    fun _ _ h => general_powers_injective (infiniteResBiequiv k hk) (cyclicEvenKoszul k hk)
      (cycOne k hk) (cyclicEven_odd_one k hk) h⟩⟩

end InfiniteFamily

end TriDHTT.CransPowers.CyclicFamily
