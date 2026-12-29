import CransDichotomy.TensorDescent

/-!
# General Sharp Crans 4-tas on Free Words for Arbitrary Coherent Targets

Given **any** braided Gray-monoid `A : BraidedGrayMonoid` equipped with a faithful
Koszul readout `F : Read A` satisfying `w : Laws A F`, and **any** generator family
`f : X → A.Obj`, we construct:

1. `wordGrayCategory w f : GrayCategory` on `Obj = Unit`, 1-cells = `List X`,
   2-cells = `Q F (V a) (V b)` (Mimram rigid quotient), 3-cells = `Two p q`,
   verifying all 9 Gray-category axioms (G1–G9).
2. `wordCrans4Tas w f : StandardCrans4Tas` equipping `wordGrayCategory w f` with
   the lifted block braiding `R a b = proj F (cross w f a b)`, strict inverses
   `S a b`, descended naturality modifications `move₁`/`move₂`, and all 5 Crans
   sharpness axioms (`first_strict`, `hex₁_strict`, `second_strict`, `hex₂_strict`,
   `mixed_sharp`).

100% constructive, Mathlib-free, zero `sorry`, zero `Classical.choice`, strictly
`⊆ [propext, Quot.sound]`.
-/

namespace TriDHTT.CransPowers.Coherent.GeneralWord
open Bridge Check Reduction.Resolution Label Word Mark
set_option autoImplicit false
local infixr:60 " ⊕ₛ " => Bool.xor

private theorem twice (x y : Bool) : (x ⊕ₛ x ⊕ₛ y) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

local macro "bits" : tactic => `(tactic|
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, twice, Bool.xor_self,
    Bool.xor_false, Bool.false_xor, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true])

section Setup
variable {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F)

/-! ## 1. Boundary Reindexing on `Q F` and `Two` -/

def reidxQ {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (p : Q F x₁ y₁) : Q F x₂ y₂ :=
  hx ▸ hy ▸ p

def reidxTwo {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {p q : Q F x₁ y₁} (u : Two p q) : Two (reidxQ hx hy p) (reidxQ hx hy q) := by
  cases hx; cases hy; exact u

@[simp] theorem pos_reidxQ {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (p : Q F x₁ y₁) :
    pos (reidxQ hx hy p) = pos p := by
  cases hx; cases hy; rfl

@[simp] theorem deg_reidxQ {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (p : Q F x₁ y₁) :
    deg (reidxQ hx hy p) = deg p := by
  cases hx; cases hy; rfl

@[simp] theorem reidxTwo_val {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {p q : Q F x₁ y₁} (u : Two p q) : (reidxTwo hx hy u).val = u.val := by
  cases hx; cases hy; rfl

@[simp] theorem reidxQ_rfl {x y : A.Obj} (p : Q F x y) :
    reidxQ rfl rfl p = p := rfl

theorem reidxQ_trans {x₁ x₂ x₃ y₁ y₂ y₃ : A.Obj}
    (hx₁ : x₁ = x₂) (hx₂ : x₂ = x₃) (hy₁ : y₁ = y₂) (hy₂ : y₂ = y₃) (p : Q F x₁ y₁) :
    reidxQ hx₂ hy₂ (reidxQ hx₁ hy₁ p) = reidxQ (hx₁.trans hx₂) (hy₁.trans hy₂) p := by
  cases hx₁; cases hx₂; cases hy₁; cases hy₂; rfl

theorem reidxQ_compose {x₁ x₂ y₁ y₂ z₁ z₂ : A.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    (g : Q F y₁ z₁) (f : Q F x₁ y₁) :
    compose (reidxQ hy hz g) (reidxQ hx hy f) = reidxQ hx hz (compose g f) := by
  cases hx; cases hy; cases hz; rfl

theorem reidxQ_one {x₁ x₂ : A.Obj} (hx : x₁ = x₂) :
    reidxQ hx hx (one F x₁) = one F x₂ := by
  cases hx; rfl

theorem reidxQ_eq_conj (w : Laws A F) {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (p : Q F x₁ y₁) :
    reidxQ hx hy p = compose (proj F (cast A hy)) (compose p (proj F (cast A hx.symm))) := by
  cases hx; cases hy
  obtain ⟨f, rfl⟩ := covered p
  exact congrArg (proj F) ((mul_left w _).trans (mul_right w f)).symm

@[simp] theorem deg_one (x : A.Obj) : deg (one F x) = false :=
  (F.mapIdHom x).2.symm

@[simp] theorem deg_compose {x y z : A.Obj} (g : Q F y z) (f : Q F x y) :
    deg (compose g f) = (deg g ⊕ₛ deg f) := by
  obtain ⟨u, rfl⟩ := covered g
  obtain ⟨v, rfl⟩ := covered f
  exact (F.mapCompHom u.run v.run).2.symm

@[simp] theorem deg_left (a : A.Obj) (n : Nat) {x y : A.Obj} (p : Q F x y) :
    deg (left w a n p) = deg p := by
  obtain ⟨u, rfl⟩ := covered p
  exact w.left a u.run

@[simp] theorem deg_right {x y : A.Obj} (p : Q F x y) (a : A.Obj) :
    deg (right w p a) = deg p := by
  obtain ⟨u, rfl⟩ := covered p
  exact w.right u.run a

private theorem cast_phase_eq {x y : A.Obj} (e : x = y) :
    (cast A e).phase = false := rfl

private theorem cast_pos_eq {x y : A.Obj} (e : x = y) :
    (cast A e).pos = Label.nil := rfl

/-- Helper: two paths with equal `pos`, equal `phase`, and equal `run` are equal in `Q F`. -/
private theorem proj_eq_of_eq {x y : A.Obj} {p q : Path A x y}
    (hrun : p.run = q.run) (hpos : p.pos = q.pos) (hph : p.phase = q.phase) :
    proj F p = proj F q := by
  cases p; cases q
  simp only at hrun hpos hph
  subst hrun; subst hpos; subst hph
  rfl

private theorem reidxQ_of_square (w : Laws A F) {x₁ x₂ y₁ y₂ : A.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (p : Q F x₁ y₁) (q : Q F x₂ y₂)
    (h : compose (proj F (cast A hy)) p = compose q (proj F (cast A hx))) :
    p = reidxQ hx.symm hy.symm q := by
  cases hx; cases hy
  have hl : proj F (cast A (rfl : x₁ = x₁)) = one F x₁ := rfl
  have hr : proj F (cast A (rfl : y₁ = y₁)) = one F y₁ := rfl
  rw [hl, hr, one_l w, one_r w] at h
  exact h

/-- `id_whiskerL` on `Q F`: left-whiskering by `A.unit` at shift `0` is reindexing along `id_comp₁`. -/
private theorem left_unit_zero {x y : A.Obj} (p : Q F x y) :
    left w A.unit 0 p = reidxQ (A.G.id_comp₁ x).symm (A.G.id_comp₁ y).symm p := by
  apply reidxQ_of_square w (A.G.id_comp₁ x) (A.G.id_comp₁ y)
  obtain ⟨u, rfl⟩ := covered p
  apply proj_eq_of_eq (A.G.id_whiskerL₂ u.run)
  · change plus Label.nil (sh 0 u.pos) = plus u.pos Label.nil
    rw [sh0, lz, rz]
  · rw [phase_castL w, phase_castR w]; rfl

/-- `whiskerR_id` on `Q F`: right-whiskering by `A.unit` is reindexing along `comp₁_id`. -/
private theorem right_unit {x y : A.Obj} (p : Q F x y) :
    right w p A.unit = reidxQ (A.G.comp₁_id x).symm (A.G.comp₁_id y).symm p := by
  apply reidxQ_of_square w (A.G.comp₁_id x) (A.G.comp₁_id y)
  obtain ⟨u, rfl⟩ := covered p
  apply proj_eq_of_eq (A.G.whiskerR_id₂ u.run)
  · change plus Label.nil u.pos = plus u.pos Label.nil
    rw [lz, rz]
  · rw [phase_castL w, phase_castR w]; rfl

/-- `comp_whiskerL` on `Q F`: iterated left-whiskering matches `assoc₁` reindexing. -/
private theorem left_comp (a b : A.Obj) (na nb : Nat) {x y : A.Obj} (p : Q F x y) :
    left w (A.tensor a b) (na + nb) p =
      reidxQ (A.G.assoc₁ a b x).symm (A.G.assoc₁ a b y).symm
        (left w a na (left w b nb p)) := by
  apply reidxQ_of_square w (A.G.assoc₁ a b x) (A.G.assoc₁ a b y)
  obtain ⟨u, rfl⟩ := covered p
  apply proj_eq_of_eq (A.G.comp_whiskerL₂ a b u.run)
  · change plus Label.nil (sh (na + nb) u.pos) = plus (sh na (sh nb u.pos)) Label.nil
    rw [lz, rz, shadd]
  · rw [phase_castL w, phase_castR w]; rfl

/-- `whiskerR_comp` on `Q F`: iterated right-whiskering matches `assoc₁` reindexing. -/
private theorem right_comp {x y : A.Obj} (p : Q F x y) (a b : A.Obj) :
    right w p (A.tensor a b) =
      reidxQ (A.G.assoc₁ x a b) (A.G.assoc₁ y a b)
        (right w (right w p a) b) := by
  have h := reidxQ_of_square w (A.G.assoc₁ x a b) (A.G.assoc₁ y a b)
    (right w (right w p a) b) (right w p (A.tensor a b)) (by
      obtain ⟨u, rfl⟩ := covered p
      apply proj_eq_of_eq (A.G.whiskerR_comp₂ u.run a b)
      · change plus Label.nil u.pos = plus u.pos Label.nil
        rw [lz, rz]
      · rw [phase_castL w, phase_castR w]; rfl)
  rw [h, reidxQ_trans, reidxQ_rfl]

/-- `whisker_mid` on `Q F`: left- and right-whiskering commute up to `assoc₁` reindexing. -/
private theorem whisker_mid_Q (a : A.Obj) (na : Nat) {x y : A.Obj} (p : Q F x y) (b : A.Obj) :
    left w a na (right w p b) =
      reidxQ (A.G.assoc₁ a x b) (A.G.assoc₁ a y b)
        (right w (left w a na p) b) := by
  have h := reidxQ_of_square w (A.G.assoc₁ a x b) (A.G.assoc₁ a y b)
    (right w (left w a na p) b) (left w a na (right w p b)) (by
      obtain ⟨u, rfl⟩ := covered p
      apply proj_eq_of_eq (A.G.whisker_mid₂ a u.run b)
      · change plus Label.nil (sh na u.pos) = plus (sh na u.pos) Label.nil
        rw [lz, rz]
      · rw [phase_castL w, phase_castR w]; rfl)
  rw [h, reidxQ_trans, reidxQ_rfl]

/-! ## 2. `wordGrayCategory w f : GrayCategory` on Free Words `List X` -/

section WordGray
variable {X : Type} (f : X → A.Obj)
local notation "V" => Word.read (A := A) f

abbrev wordStrict2CatCore : Strict2CatCore where
  Obj := List X
  Hom a b := Q F (V a) (V b)
  Hom2 p q := Two p q
  id₁ a := one F (V a)
  comp₁ := compose
  id_comp₁ := one_l w
  comp₁_id := one_r w
  assoc₁ := assocQ
  id₂ := ident
  vcomp := vert
  id_vcomp _ := Subtype.ext (Bool.false_xor _)
  vcomp_id _ := Subtype.ext (Bool.xor_false _)
  vcomp_assoc _ _ _ := Subtype.ext (Bool.xor_assoc _ _ _)
  hcomp := horiz
  hcomp_id _ _ := by apply Subtype.ext; simp [horiz, ident]
  interchange := by intros; apply Subtype.ext; simp only [vert, horiz]; bits

@[simp] theorem wordCore_eqToHom₁ {a b : List X} (e : a = b) :
    (wordStrict2CatCore w f).eqToHom₁ e = reidxQ rfl (congrArg V e) (one F (V a)) := by
  cases e; rfl

@[simp] theorem wordCore_eqToHom₂ {a b : List X} {p q : Q F (V a) (V b)} (e : p = q) :
    ((wordStrict2CatCore w f).eqToHom₂ e).val = false := by
  cases e; rfl

abbrev wordStrict2Cat : Strict2Cat where
  toStrict2CatCore := wordStrict2CatCore w f
  id_hcomp u := Subtype.ext (by
    simp only [vert, horiz, ident, pos_one, cz, wordCore_eqToHom₂, Bool.xor_false, Bool.false_xor])
  hcomp_id_right u := Subtype.ext (by
    simp only [vert, horiz, ident, pos_one, zc, wordCore_eqToHom₂, Bool.xor_false, Bool.false_xor])
  hcomp_assoc u v r := Subtype.ext (by
    simp only [vert, horiz, wordCore_eqToHom₂, pos_comp, cl, cr, Bool.false_xor, Bool.xor_false]
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    ac_rfl)

def wordWhiskerL (a : List X) {x y : List X} (p : Q F (V x) (V y)) :
    Q F (V (a ++ x)) (V (a ++ y)) :=
  reidxQ (read_append f a x).symm (read_append f a y).symm (left w (V a) a.length p)

def wordWhiskerR {x y : List X} (p : Q F (V x) (V y)) (a : List X) :
    Q F (V (x ++ a)) (V (y ++ a)) :=
  reidxQ (read_append f x a).symm (read_append f y a).symm (right w p (V a))

def wordWhiskerL2 (a : List X) {x y : List X} {p q : Q F (V x) (V y)} (u : Two p q) :
    Two (wordWhiskerL w f a p) (wordWhiskerL w f a q) :=
  reidxTwo (read_append f a x).symm (read_append f a y).symm (left2 w (V a) a.length u)

def wordWhiskerR2 {x y : List X} {p q : Q F (V x) (V y)} (u : Two p q) (a : List X) :
    Two (wordWhiskerR w f p a) (wordWhiskerR w f q a) :=
  reidxTwo (read_append f x a).symm (read_append f y a).symm (right2 w u (V a))

@[simp] theorem pos_wordWhiskerL (a : List X) {x y : List X} (p : Q F (V x) (V y)) :
    pos (wordWhiskerL w f a p) = sh a.length (pos p) := by
  simp only [wordWhiskerL, pos_reidxQ, pos_left]

@[simp] theorem pos_wordWhiskerR {x y : List X} (p : Q F (V x) (V y)) (a : List X) :
    pos (wordWhiskerR w f p a) = pos p := by
  simp only [wordWhiskerR, pos_reidxQ, pos_right]

@[simp] theorem deg_wordWhiskerL (a : List X) {x y : List X} (p : Q F (V x) (V y)) :
    deg (wordWhiskerL w f a p) = deg p := by
  simp only [wordWhiskerL, deg_reidxQ, deg_left]

@[simp] theorem deg_wordWhiskerR {x y : List X} (p : Q F (V x) (V y)) (a : List X) :
    deg (wordWhiskerR w f p a) = deg p := by
  simp only [wordWhiskerR, deg_reidxQ, deg_right]

@[simp] theorem wordWhiskerL2_val (a : List X) {x y : List X} {p q : Q F (V x) (V y)} (u : Two p q) :
    (wordWhiskerL2 w f a u).val = u.val := by
  simp only [wordWhiskerL2, reidxTwo_val]; rfl

@[simp] theorem wordWhiskerR2_val {x y : List X} {p q : Q F (V x) (V y)} (u : Two p q) (a : List X) :
    (wordWhiskerR2 w f u a).val = u.val := by
  simp only [wordWhiskerR2, reidxTwo_val]; rfl

private theorem reidxQ_left {a₁ a₂ x₁ x₂ y₁ y₂ : A.Obj}
    (ha : a₁ = a₂) (hx : x₁ = x₂) (hy : y₁ = y₂) (n : Nat) (p : Q F x₁ y₁) :
    left w a₂ n (reidxQ hx hy p) =
      reidxQ (by rw [ha, hx]) (by rw [ha, hy]) (left w a₁ n p) := by
  cases ha; cases hx; cases hy; rfl

private theorem reidxQ_right {a₁ a₂ x₁ x₂ y₁ y₂ : A.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (ha : a₁ = a₂) (p : Q F x₁ y₁) :
    right w (reidxQ hx hy p) a₂ =
      reidxQ (by rw [hx, ha]) (by rw [hy, ha]) (right w p a₁) := by
  cases ha; cases hx; cases hy; rfl

private theorem word_eqToHom₁_conj {x y : List X} (e : x = y) :
    (wordStrict2CatCore w f).eqToHom₁ e = proj F (cast A (congrArg V e)) := by
  cases e; rfl

@[simp] private theorem pos_word_eqToHom₁ {x y : List X} (e : x = y) :
    pos ((wordStrict2Cat w f).eqToHom₁ e) = Label.nil := by
  cases e; rfl

private theorem reidxQ_square_eq (w : Laws A F) {x₁ x₂ y₁ y₂ : A.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (p : Q F x₁ y₁) :
    compose (proj F (cast A hy)) p = compose (reidxQ hx hy p) (proj F (cast A hx)) := by
  cases hx; cases hy
  have hl : proj F (cast A (rfl : x₁ = x₁)) = one F x₁ := rfl
  have hr : proj F (cast A (rfl : y₁ = y₁)) = one F y₁ := rfl
  rw [hl, hr, reidxQ_rfl, one_l w, one_r w]

abbrev wordGrayCore : GrayCore where
  Obj := Unit
  hom _ _ := wordStrict2Cat w f
  id₁ _ := []
  comp₁ := List.append
  id_comp₁ := List.nil_append
  comp₁_id := List.append_nil
  assoc₁ := List.append_assoc
  whiskerL₂ := fun {_ _ _} a {_ _} p => wordWhiskerL w f a p
  whiskerL₂_id := fun a x => by
    unfold wordWhiskerL
    have h : left w (V a) a.length (one F (V x)) = one F (A.tensor (V a) (V x)) := by
      change proj F (front (V a) a.length (unit A (V x))) = proj F (unit A (A.tensor (V a) (V x)))
      exact proj_eq_of_eq (A.G.whiskerL₂_id (V a) (V x)) (shnil _) rfl
    rw [h, reidxQ_one]; rfl
  whiskerL₂_comp := by
    intros; unfold wordWhiskerL
    change reidxQ _ _ (left w _ _ (compose _ _)) = compose (reidxQ _ _ _) (reidxQ _ _ _)
    rw [left_mul, reidxQ_compose]
  whiskerL₃ := fun {_ _ _} a {_ _ _ _} u => wordWhiskerL2 w f a u
  whiskerL₃_id := by intros; apply Subtype.ext; simp only [ident, wordWhiskerL2_val]
  whiskerL₃_vcomp := by intros; apply Subtype.ext; simp only [vert, wordWhiskerL2_val]
  whiskerL₃_hcomp := by
    intros; apply Subtype.ext
    simp only [Strict2Cat.eqToHom₂, wordCore_eqToHom₂, wordWhiskerL2_val, vert, horiz,
      pos_wordWhiskerL, cs, Bool.false_xor, Bool.xor_false]
  whiskerR₂ := fun {_ _ _} {_ _} p a => wordWhiskerR w f p a
  whiskerR₂_id := fun x a => by
    unfold wordWhiskerR
    have h : right w (one F (V x)) (V a) = one F (A.tensor (V x) (V a)) := by
      change proj F (back (unit A (V x)) (V a)) = proj F (unit A (A.tensor (V x) (V a)))
      exact proj_eq_of_eq (A.G.whiskerR₂_id (V x) (V a)) rfl rfl
    rw [h, reidxQ_one]; rfl
  whiskerR₂_comp := by
    intros; unfold wordWhiskerR
    change reidxQ _ _ (right w (compose _ _) _) = compose (reidxQ _ _ _) (reidxQ _ _ _)
    rw [right_mul, reidxQ_compose]
  whiskerR₃ := fun {_ _ _} {_ _ _ _} u a => wordWhiskerR2 w f u a
  whiskerR₃_id := by intros; apply Subtype.ext; simp only [ident, wordWhiskerR2_val]
  whiskerR₃_vcomp := by intros; apply Subtype.ext; simp only [vert, wordWhiskerR2_val]
  whiskerR₃_hcomp := by
    intros; apply Subtype.ext
    simp only [Strict2Cat.eqToHom₂, wordCore_eqToHom₂, wordWhiskerR2_val, vert, horiz,
      pos_wordWhiskerR, Bool.false_xor, Bool.xor_false]
  id_whiskerL₂ := by
    intro _ _ _ _ p
    unfold wordWhiskerL
    dsimp only [Word.read, List.length]
    change compose ((wordStrict2CatCore w f).eqToHom₁ _) (reidxQ _ _ (left w A.unit 0 p)) =
      compose p ((wordStrict2CatCore w f).eqToHom₁ _)
    rw [left_unit_zero w]
    erw [reidxQ_trans]
    rw [word_eqToHom₁_conj, word_eqToHom₁_conj]
    exact (reidxQ_square_eq w _ _ _).trans (by rw [reidxQ_trans, reidxQ_rfl])
  whiskerR_id₂ := by
    intro _ _ _ _ p
    unfold wordWhiskerR
    dsimp only [Word.read]
    change compose ((wordStrict2CatCore w f).eqToHom₁ _) (reidxQ _ _ (right w p A.unit)) =
      compose p ((wordStrict2CatCore w f).eqToHom₁ _)
    rw [right_unit w]
    erw [reidxQ_trans]
    rw [word_eqToHom₁_conj, word_eqToHom₁_conj]
    exact (reidxQ_square_eq w _ _ _).trans (by rw [reidxQ_trans, reidxQ_rfl])
  comp_whiskerL₂ := by
    intro _ _ _ _ a b _ _ p
    unfold wordWhiskerL
    change compose ((wordStrict2CatCore w f).eqToHom₁ _)
        (reidxQ _ _ (left w (V (a ++ b)) (a ++ b).length p)) =
      compose (reidxQ _ _ (left w (V a) a.length (reidxQ _ _ (left w (V b) b.length p))))
        ((wordStrict2CatCore w f).eqToHom₁ _)
    rw [reidxQ_left w (a₁ := V a) (a₂ := V a) rfl, reidxQ_trans]
    have hlen : (a ++ b).length = a.length + b.length := List.length_append
    have hcomp : left w (V (a ++ b)) (a ++ b).length p =
        reidxQ (congrArg (fun z => A.tensor z _) (read_append f a b).symm)
          (congrArg (fun z => A.tensor z _) (read_append f a b).symm)
          (left w (A.tensor (V a) (V b)) (a.length + b.length) p) := by
      rw [hlen]
      have h := reidxQ_left w (read_append f a b).symm rfl rfl (a.length + b.length) p
      simpa only [reidxQ_rfl] using h
    rw [hcomp, left_comp w, reidxQ_trans, reidxQ_trans, word_eqToHom₁_conj, word_eqToHom₁_conj]
    exact (reidxQ_square_eq w _ _ _).trans (by rw [reidxQ_trans])
  whiskerR_comp₂ := by
    intro _ _ _ _ _ _ p a b
    unfold wordWhiskerR
    change compose ((wordStrict2CatCore w f).eqToHom₁ _)
        (reidxQ _ _ (right w (reidxQ _ _ (right w p (V a))) (V b))) =
      compose (reidxQ _ _ (right w p (V (a ++ b))))
        ((wordStrict2CatCore w f).eqToHom₁ _)
    rw [reidxQ_right w _ _ (a₁ := V b) (a₂ := V b) rfl, reidxQ_trans]
    have hcomp : right w p (V (a ++ b)) =
        reidxQ (congrArg (fun z => A.tensor _ z) (read_append f a b).symm)
          (congrArg (fun z => A.tensor _ z) (read_append f a b).symm)
          (right w p (A.tensor (V a) (V b))) := by
      have h := reidxQ_right w rfl rfl (read_append f a b).symm p
      simpa only [reidxQ_rfl] using h
    rw [hcomp, right_comp w, reidxQ_trans, reidxQ_trans, word_eqToHom₁_conj, word_eqToHom₁_conj]
    exact (reidxQ_square_eq w _ _ _).trans (by rw [reidxQ_trans])
  whisker_mid₂ := by
    intro _ _ _ _ a _ _ p b
    unfold wordWhiskerL wordWhiskerR
    change compose ((wordStrict2CatCore w f).eqToHom₁ _)
        (reidxQ _ _ (right w (reidxQ _ _ (left w (V a) a.length p)) (V b))) =
      compose (reidxQ _ _ (left w (V a) a.length (reidxQ _ _ (right w p (V b)))))
        ((wordStrict2CatCore w f).eqToHom₁ _)
    rw [reidxQ_left w (a₁ := V a) (a₂ := V a) rfl, reidxQ_trans]
    rw [reidxQ_right w _ _ (a₁ := V b) (a₂ := V b) rfl, reidxQ_trans]
    rw [whisker_mid_Q w, reidxQ_trans, word_eqToHom₁_conj, word_eqToHom₁_conj]
    exact (reidxQ_square_eq w _ _ _).trans (by rw [reidxQ_trans])
  id_whiskerL₃ := by
    intros; apply Subtype.ext
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, wordCore_eqToHom₂, wordWhiskerL2_val, vert, horiz, ident,
      pos_word_eqToHom₁, cz, zc, Bool.false_xor, Bool.xor_false]
  whiskerR_id₃ := by
    intros; apply Subtype.ext
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, wordCore_eqToHom₂, wordWhiskerR2_val, vert, horiz, ident,
      pos_word_eqToHom₁, cz, zc, Bool.false_xor, Bool.xor_false]
  comp_whiskerL₃ := by
    intros; apply Subtype.ext
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, wordCore_eqToHom₂, wordWhiskerL2_val, vert, horiz, ident,
      pos_word_eqToHom₁, cz, zc, Bool.false_xor, Bool.xor_false]
  whiskerR_comp₃ := by
    intros; apply Subtype.ext
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, wordCore_eqToHom₂, wordWhiskerR2_val, vert, horiz, ident,
      pos_word_eqToHom₁, cz, zc, Bool.false_xor, Bool.xor_false]
  whisker_mid₃ := by
    intros; apply Subtype.ext
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, wordCore_eqToHom₂, wordWhiskerL2_val, wordWhiskerR2_val, vert, horiz, ident,
      pos_word_eqToHom₁, cz, zc, Bool.false_xor, Bool.xor_false]

def wordInter {g g' d e : List X} (β : Q F (V g) (V g')) (α : Q F (V d) (V e)) :
    Two (compose (wordWhiskerR w f β e) (wordWhiskerL w f g α))
        (compose (wordWhiskerL w f g' α) (wordWhiskerR w f β d)) :=
  ⟨swapPhase g.length g'.length β α, by
    have h := (reidxTwo (read_append f g d).symm (read_append f g' e).symm
      (swap w g.length g'.length β α)).property
    rw [reidxTwo_val] at h
    rw [← reidxQ_compose (read_append f g d).symm (read_append f g e).symm (read_append f g' e).symm,
        ← reidxQ_compose (read_append f g d).symm (read_append f g' d).symm (read_append f g' e).symm] at h
    exact h⟩

def wordInterInv {g g' d e : List X} (β : Q F (V g) (V g')) (α : Q F (V d) (V e)) :
    Two (compose (wordWhiskerL w f g' α) (wordWhiskerR w f β d))
        (compose (wordWhiskerR w f β e) (wordWhiskerL w f g α)) :=
  ⟨swapPhase g.length g'.length β α, by
    have h := (reidxTwo (read_append f g d).symm (read_append f g' e).symm
      (swapInv w g.length g'.length β α)).property
    rw [reidxTwo_val] at h
    rw [← reidxQ_compose (read_append f g d).symm (read_append f g e).symm (read_append f g' e).symm,
        ← reidxQ_compose (read_append f g d).symm (read_append f g' d).symm (read_append f g' e).symm] at h
    exact h⟩

@[simp] theorem wordInter_val {g g' d e : List X} (β : Q F (V g) (V g')) (α : Q F (V d) (V e)) :
    (wordInter w f β α).val = swapPhase g.length g'.length β α := rfl

@[simp] theorem wordInterInv_val {g g' d e : List X} (β : Q F (V g) (V g')) (α : Q F (V d) (V e)) :
    (wordInterInv w f β α).val = swapPhase g.length g'.length β α := rfl

private theorem bool_eq_of_xor_eq_false {a b : Bool} (h : (a ⊕ₛ b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

private theorem bool_and_xor_l (a b c : Bool) : ((a ⊕ₛ b) && c) = ((a && c) ⊕ₛ (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_and_xor_r (a b c : Bool) : (a && (b ⊕ₛ c)) = ((a && b) ⊕ₛ (a && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem list_len_append (a b : List X) :
    (List.append a b).length = a.length + b.length := List.length_append

/-- **Full Gray-Category on Free Words `List X` for ANY Coherent `BraidedGrayMonoid A`:**
verifies all 9 Gray-category axioms (G1–G9) constructively. -/
abbrev wordGrayCategory : GrayCategory where
  toGrayCore := wordGrayCore w f
  inter := fun {_ _ _ g g' d e} β α => wordInter w f β α
  interInv := fun {_ _ _ g g' d e} β α => wordInterInv w f β α
  inter_inv_comp _ _ := Subtype.ext (by simp only [vert, ident, wordInter_val, wordInterInv_val, Bool.xor_self])
  inter_comp_inv _ _ := Subtype.ext (by simp only [vert, ident, wordInter_val, wordInterInv_val, Bool.xor_self])
  inter_natural := fun {_ _ _ _ _ _ _ _ _ _ _} Ψ Φ => Subtype.ext (by
    simp only [vert, horiz, wordWhiskerL2_val, wordWhiskerR2_val, wordInter_val, swapPhase,
      pos_wordWhiskerL, pos_wordWhiskerR, deg_eq Ψ, deg_eq Φ]
    bits)
  inter_id_left := fun {_ _ _ _ _ _} α => Subtype.ext (by
    simp only [Strict2Cat.eqToHom₂, vert, wordCore_eqToHom₂, wordInter_val, swapPhase,
      pos_one, deg_one, cz, zc, Bool.false_and, Bool.false_xor])
  inter_id_right := fun {_ _ _ _ _ _} β => Subtype.ext (by
    simp only [Strict2Cat.eqToHom₂, vert, wordCore_eqToHom₂, wordInter_val, swapPhase,
      pos_one, deg_one, shnil, cz, zc, Bool.and_false, Bool.false_xor])
  inter_comp_left := fun {_ _ _ g g' g'' _ _} β₂ β₁ α => Subtype.ext (by
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, GrayCore.interSrc, GrayCore.interTgt,
      wordCore_eqToHom₂, wordInter_val, swapPhase, vert, horiz, ident,
      pos_comp, pos_wordWhiskerL, pos_wordWhiskerR, deg_compose, bool_and_xor_l, cl, cr,
      Bool.false_xor, Bool.xor_false]
    apply bool_eq_of_xor_eq_false
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    refine Eq.trans (by ac_rfl : _ =
      (((deg β₂ && deg α) ⊕ₛ (deg β₂ && deg α)) ⊕ₛ
       ((deg β₁ && deg α) ⊕ₛ (deg β₁ && deg α)) ⊕ₛ
       (c (pos β₂) (sh g.length (pos α)) ⊕ₛ c (pos β₂) (sh g.length (pos α))) ⊕ₛ
       (c (pos β₁) (sh g.length (pos α)) ⊕ₛ c (pos β₁) (sh g.length (pos α))) ⊕ₛ
       (c (sh g''.length (pos α)) (pos β₂) ⊕ₛ c (sh g''.length (pos α)) (pos β₂)) ⊕ₛ
       (c (sh g''.length (pos α)) (pos β₁) ⊕ₛ c (sh g''.length (pos α)) (pos β₁)) ⊕ₛ
       (c (pos β₂) (pos β₁) ⊕ₛ c (pos β₂) (pos β₁)) ⊕ₛ
       (c (pos β₂) (pos β₁) ⊕ₛ c (pos β₂) (pos β₁)) ⊕ₛ
       (c (pos β₂) (sh g'.length (pos α)) ⊕ₛ c (pos β₂) (sh g'.length (pos α))) ⊕ₛ
       (c (sh g'.length (pos α)) (pos β₁) ⊕ₛ c (sh g'.length (pos α)) (pos β₁))))
      (by simp only [Bool.xor_self]))
  inter_comp_right := fun {_ _ _ g g' _ _ _} β α₂ α₁ => Subtype.ext (by
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, GrayCore.interSrc, GrayCore.interTgt,
      wordCore_eqToHom₂, wordInter_val, swapPhase, vert, horiz, ident,
      pos_comp, pos_wordWhiskerL, pos_wordWhiskerR, deg_compose, bool_and_xor_r, shp, cl, cr, cs,
      Bool.false_xor, Bool.xor_false]
    apply bool_eq_of_xor_eq_false
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    refine Eq.trans (by ac_rfl : _ =
      (((deg β && deg α₂) ⊕ₛ (deg β && deg α₂)) ⊕ₛ
       ((deg β && deg α₁) ⊕ₛ (deg β && deg α₁)) ⊕ₛ
       (c (pos β) (sh g.length (pos α₂)) ⊕ₛ c (pos β) (sh g.length (pos α₂))) ⊕ₛ
       (c (pos β) (sh g.length (pos α₁)) ⊕ₛ c (pos β) (sh g.length (pos α₁))) ⊕ₛ
       (c (sh g'.length (pos α₂)) (pos β) ⊕ₛ c (sh g'.length (pos α₂)) (pos β)) ⊕ₛ
       (c (sh g'.length (pos α₁)) (pos β) ⊕ₛ c (sh g'.length (pos α₁)) (pos β)) ⊕ₛ
       (c (sh g'.length (pos α₂)) (pos β) ⊕ₛ c (sh g'.length (pos α₂)) (pos β)) ⊕ₛ
       (c (pos β) (sh g.length (pos α₁)) ⊕ₛ c (pos β) (sh g.length (pos α₁))) ⊕ₛ
       (c (sh g'.length (pos α₂)) (sh g.length (pos α₁)) ⊕ₛ c (sh g'.length (pos α₂)) (sh g.length (pos α₁))) ⊕ₛ
       (c (pos α₂) (pos α₁) ⊕ₛ c (pos α₂) (pos α₁))))
      (by simp only [Bool.xor_self]))
  inter_whiskerL := fun {_ _ _ _} h {_ _ _ _} β α => Subtype.ext (by
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, GrayCore.eqToHom₂, wordCore_eqToHom₂, wordInter_val, swapPhase,
      wordWhiskerL2_val, vert, horiz, ident, pos_word_eqToHom₁,
      pos_wordWhiskerL, deg_wordWhiskerL, list_len_append,
      shadd, cs, cz, zc, Bool.false_xor, Bool.xor_false])
  inter_whiskerR := fun {_ _ _ _ _ _ _ _} β α h => Subtype.ext (by
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, GrayCore.eqToHom₂, wordCore_eqToHom₂, wordInter_val, swapPhase,
      wordWhiskerR2_val, vert, horiz, ident, pos_word_eqToHom₁,
      pos_wordWhiskerR, deg_wordWhiskerR, cz, zc, Bool.false_xor, Bool.xor_false])
  inter_whiskerMid := fun {_ _ _ _ _ _ _ _} γ g α => Subtype.ext (by
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, GrayCore.eqToHom₂, wordCore_eqToHom₂, wordInter_val, swapPhase,
      vert, horiz, ident, pos_word_eqToHom₁,
      pos_wordWhiskerL, pos_wordWhiskerR, deg_wordWhiskerL, deg_wordWhiskerR,
      list_len_append, ← shadd, cz, zc, Bool.false_xor, Bool.xor_false])

/-! ## 3. General Sharp `StandardCrans4Tas` on Free Words `List X` -/

abbrev wordGrayMonoid : GrayMonoid := ⟨wordGrayCategory w f, ()⟩

/-- Commutativity of compositor phase on strict inverses `A.R` and `A.S`. -/
private theorem comp_phase_RS_eq_SR (w : Laws A F) (x y : A.Obj) :
    (F.mapCompHom (A.R x y) (A.S x y)).1 = (F.mapCompHom (A.S x y) (A.R x y)).1 := by
  have hassoc := assocSign F (A.R x y) (A.S x y) (A.R x y)
  have h1 : (F.mapCompHom (A.comp₁ (A.R x y) (A.S x y)) (A.R x y)).1 = false := by
    rw [A.R_rev x y]; exact leftUnit w (A.R x y)
  have h2 : (F.mapCompHom (A.R x y) (A.comp₁ (A.S x y) (A.R x y))).1 = false := by
    rw [A.R_inv x y]; exact rightUnit w (A.R x y)
  rw [h1, h2, Bool.false_xor, Bool.false_xor] at hassoc
  exact hassoc

private theorem xor_eq_xor {a b c d : Bool} (h1 : a = b) (h2 : c = d) :
    (a ⊕ₛ c) = (b ⊕ₛ d) := by rw [h1, h2]

def crossInv (a b : List X) : Path A (A.tensor (V b) (V a)) (A.tensor (V a) (V b)) :=
  ⟨A.S (V a) (V b), tiles (entry (Word.pull w f)) a b,
    beta (Word.pull w f) a b ⊕ₛ
    c (tiles (entry (Word.pull w f)) a b) (tiles (entry (Word.pull w f)) a b) ⊕ₛ
    (F.mapCompHom (A.S (V a) (V b)) (A.R (V a) (V b))).1⟩

def wordR (a b : List X) : Q F (V (a ++ b)) (V (b ++ a)) :=
  reidxQ (read_append f a b).symm (read_append f b a).symm (proj F (cross w f a b))

def wordS (a b : List X) : Q F (V (b ++ a)) (V (a ++ b)) :=
  reidxQ (read_append f b a).symm (read_append f a b).symm (proj F (crossInv w f a b))

theorem wordR_inv (a b : List X) : compose (wordS w f a b) (wordR w f a b) = one F (V (a ++ b)) := by
  unfold wordS wordR
  rw [reidxQ_compose]
  have h : compose (proj F (crossInv w f a b)) (proj F (cross w f a b)) =
      one F (A.tensor (V a) (V b)) := by
    apply proj_eq_of_eq (A.R_inv (V a) (V b)) (Label.dbl _)
    change (beta (Word.pull w f) a b ⊕ₛ
      c (tiles (entry (Word.pull w f)) a b) (tiles (entry (Word.pull w f)) a b) ⊕ₛ
      (F.mapCompHom (A.S (V a) (V b)) (A.R (V a) (V b))).1) ⊕ₛ
      beta (Word.pull w f) a b ⊕ₛ
      c (tiles (entry (Word.pull w f)) a b) (tiles (entry (Word.pull w f)) a b) ⊕ₛ
      (F.mapCompHom (A.S (V a) (V b)) (A.R (V a) (V b))).1 = false
    bits
  rw [h, reidxQ_one]

theorem wordR_rev (a b : List X) : compose (wordR w f a b) (wordS w f a b) = one F (V (b ++ a)) := by
  unfold wordS wordR
  rw [reidxQ_compose]
  have h : compose (proj F (cross w f a b)) (proj F (crossInv w f a b)) =
      one F (A.tensor (V b) (V a)) := by
    apply proj_eq_of_eq (A.R_rev (V a) (V b)) (Label.dbl _)
    change beta (Word.pull w f) a b ⊕ₛ
      (beta (Word.pull w f) a b ⊕ₛ
        c (tiles (entry (Word.pull w f)) a b) (tiles (entry (Word.pull w f)) a b) ⊕ₛ
        (F.mapCompHom (A.S (V a) (V b)) (A.R (V a) (V b))).1) ⊕ₛ
      c (tiles (entry (Word.pull w f)) a b) (tiles (entry (Word.pull w f)) a b) ⊕ₛ
      (F.mapCompHom (A.R (V a) (V b)) (A.S (V a) (V b))).1 = false
    rw [comp_phase_RS_eq_SR w]
    bits
  rw [h, reidxQ_one]

/-- Helper for descending `A.move₁` to `Q F`. -/
private def move₁Raw {x x' : List X} (u : Path A (V x) (V x')) (y : List X) : Bool :=
  norm F (mul F (cross w f x' y) (back u (V y)))
         (mul F (front (V y) y.length u) (cross w f x y))
         (A.move₁ u.run (V y)).hom

private theorem move₁Raw_eq {x x' : List X} {u₁ u₂ : Path A (V x) (V x')}
    (α : Cell u₁ u₂) (y : List X) :
    (norm F (mul F (front (V y) y.length u₁) (cross w f x y))
            (mul F (front (V y) y.length u₂) (cross w f x y))
            (A.whiskerR₁ (A.whiskerL2 (V y) α) (A.R (V x) (V y))) ⊕ₛ move₁Raw w f u₁ y) =
    (move₁Raw w f u₂ y ⊕ₛ
     norm F (mul F (cross w f x' y) (back u₁ (V y)))
            (mul F (cross w f x' y) (back u₂ (V y)))
            (A.whiskerL₁ (A.R (V x') (V y)) (A.whiskerR2 α (V y)))) := by
  have hnat := congrArg (fun cell =>
    norm F (mul F (cross w f x' y) (back u₁ (V y)))
           (mul F (front (V y) y.length u₂) (cross w f x y)) cell)
    (A.move₁_nat2 α (V y))
  have hl := norm_v F (mul F (cross w f x' y) (back u₁ (V y)))
    (mul F (front (V y) y.length u₁) (cross w f x y))
    (mul F (front (V y) y.length u₂) (cross w f x y))
    (A.whiskerR₁ (A.whiskerL2 (V y) α) (A.R (V x) (V y))) (A.move₁ u₁.run (V y)).hom
  have hr := norm_v F (mul F (cross w f x' y) (back u₁ (V y)))
    (mul F (cross w f x' y) (back u₂ (V y)))
    (mul F (front (V y) y.length u₂) (cross w f x y))
    (A.move₁ u₂.run (V y)).hom (A.whiskerL₁ (A.R (V x') (V y)) (A.whiskerR2 α (V y)))
  exact hl.symm.trans (hnat.trans hr)

private theorem move₁Raw_resp {x x' : List X} (y : List X)
    {u₁ u₂ : Path A (V x) (V x')} (h : Same F u₁ u₂) :
    move₁Raw w f u₁ y = move₁Raw w f u₂ y := by
  obtain ⟨⟨k⟩, _⟩ := h
  have hnat := move₁Raw_eq w f k.cell y
  have hl : norm F (mul F (front (V y) y.length u₁) (cross w f x y))
      (mul F (front (V y) y.length u₂) (cross w f x y))
      (A.whiskerR₁ (A.whiskerL2 (V y) k.cell) (A.R (V x) (V y))) = false := by
    have h1 := norm_h F (front (V y) y.length u₁) (front (V y) y.length u₂)
      (cross w f x y) (cross w f x y) (A.whiskerL2 (V y) k.cell) (A.id₂ (A.R (V x) (V y)))
    have hwl : norm F (front (V y) y.length u₁) (front (V y) y.length u₂)
        (A.whiskerL2 (V y) k.cell) = false := by
      simpa only [norm, front, w.wl] using k.zero
    rw [hwl] at h1; erw [norm_id] at h1
    exact h1.trans (by dsimp only [front]; rw [k.pos]; bits)
  have hr : norm F (mul F (cross w f x' y) (back u₁ (V y)))
      (mul F (cross w f x' y) (back u₂ (V y)))
      (A.whiskerL₁ (A.R (V x') (V y)) (A.whiskerR2 k.cell (V y))) = false := by
    have h2 := norm_h F (cross w f x' y) (cross w f x' y)
      (back u₁ (V y)) (back u₂ (V y)) (A.id₂ (A.R (V x') (V y))) (A.whiskerR2 k.cell (V y))
    have hwr : norm F (back u₁ (V y)) (back u₂ (V y)) (A.whiskerR2 k.cell (V y)) = false := by
      simpa only [norm, back, w.wr] using k.zero
    rw [hwr] at h2; erw [norm_id] at h2
    exact h2.trans (by dsimp only [back]; rw [k.pos]; bits)
  rw [hl, hr, Bool.false_xor, Bool.xor_false] at hnat
  exact hnat

def wordMove₁Phase {x x' : List X} (u : Q F (V x) (V x')) (y : List X) : Bool :=
  Quotient.lift (fun r => move₁Raw w f r y) (fun _ _ h => move₁Raw_resp w f y h) u

def wordMove₁ {x x' : List X} (u : Q F (V x) (V x')) (y : List X) :
    Two (compose (wordR w f x' y) (wordWhiskerR w f u y))
        (compose (wordWhiskerL w f y u) (wordR w f x y)) :=
  ⟨wordMove₁Phase w f u y, by
    obtain ⟨r, rfl⟩ := covered u
    have hp := (reidxTwo (read_append f x y).symm (read_append f y x').symm
      (push F (mul F (cross w f x' y) (back r (V y)))
              (mul F (front (V y) y.length r) (cross w f x y))
              (A.move₁ r.run (V y)).hom)).property
    rw [reidxTwo_val] at hp
    have hl : reidxQ (read_append f x y).symm (read_append f y x').symm
        (proj F (mul F (cross w f x' y) (back r (V y)))) =
        compose (wordR w f x' y) (wordWhiskerR w f (proj F r) y) := by
      unfold wordR wordWhiskerR
      rw [reidxQ_compose]; rfl
    have hr : reidxQ (read_append f x y).symm (read_append f y x').symm
        (proj F (mul F (front (V y) y.length r) (cross w f x y))) =
        compose (wordWhiskerL w f y (proj F r)) (wordR w f x y) := by
      unfold wordR wordWhiskerL
      rw [reidxQ_compose]; rfl
    rw [hl, hr] at hp
    exact hp⟩

def wordMove₁Inv {x x' : List X} (u : Q F (V x) (V x')) (y : List X) :
    Two (compose (wordWhiskerL w f y u) (wordR w f x y))
        (compose (wordR w f x' y) (wordWhiskerR w f u y)) :=
  ⟨wordMove₁Phase w f u y, by
    obtain ⟨r, rfl⟩ := covered u
    have hinv : norm F (mul F (front (V y) y.length r) (cross w f x y))
                       (mul F (cross w f x' y) (back r (V y)))
                       (A.move₁ r.run (V y)).inv = move₁Raw w f r y := by
      have e := (norm_id F (mul F (cross w f x' y) (back r (V y)))).symm.trans
        ((congrArg (norm F (mul F (cross w f x' y) (back r (V y)))
            (mul F (cross w f x' y) (back r (V y)))) (A.move₁ r.run (V y)).inv_hom).symm.trans
          (norm_v F (mul F (cross w f x' y) (back r (V y)))
            (mul F (front (V y) y.length r) (cross w f x y))
            (mul F (cross w f x' y) (back r (V y)))
            (A.move₁ r.run (V y)).inv (A.move₁ r.run (V y)).hom))
      exact bool_eq_of_xor_eq_false e.symm
    have hp := (reidxTwo (read_append f x y).symm (read_append f y x').symm
      (push F (mul F (front (V y) y.length r) (cross w f x y))
              (mul F (cross w f x' y) (back r (V y)))
              (A.move₁ r.run (V y)).inv)).property
    rw [reidxTwo_val] at hp
    have hl : reidxQ (read_append f x y).symm (read_append f y x').symm
        (proj F (mul F (cross w f x' y) (back r (V y)))) =
        compose (wordR w f x' y) (wordWhiskerR w f (proj F r) y) := by
      unfold wordR wordWhiskerR; rw [reidxQ_compose]; rfl
    have hr : reidxQ (read_append f x y).symm (read_append f y x').symm
        (proj F (mul F (front (V y) y.length r) (cross w f x y))) =
        compose (wordWhiskerL w f y (proj F r)) (wordR w f x y) := by
      unfold wordR wordWhiskerL; rw [reidxQ_compose]; rfl
    rw [hl, hr] at hp
    change Realized _ _ (norm F (mul F (front (V y) y.length r) (cross w f x y))
      (mul F (cross w f x' y) (back r (V y))) (A.move₁ r.run (V y)).inv) at hp
    rw [hinv] at hp
    exact hp⟩

/-- Helper for descending `A.move₂` to `Q F`. -/
private def move₂Raw (x : List X) {y y' : List X} (v : Path A (V y) (V y')) : Bool :=
  norm F (mul F (cross w f x y') (front (V x) x.length v))
         (mul F (back v (V x)) (cross w f x y))
         (A.move₂ (V x) v.run).hom

private theorem move₂Raw_eq (x : List X) {y y' : List X} {v₁ v₂ : Path A (V y) (V y')}
    (β : Cell v₁ v₂) :
    (norm F (mul F (back v₁ (V x)) (cross w f x y))
            (mul F (back v₂ (V x)) (cross w f x y))
            (A.whiskerR₁ (A.whiskerR2 β (V x)) (A.R (V x) (V y))) ⊕ₛ move₂Raw w f x v₁) =
    (move₂Raw w f x v₂ ⊕ₛ
     norm F (mul F (cross w f x y') (front (V x) x.length v₁))
            (mul F (cross w f x y') (front (V x) x.length v₂))
            (A.whiskerL₁ (A.R (V x) (V y')) (A.whiskerL2 (V x) β))) := by
  have hnat := congrArg (fun cell =>
    norm F (mul F (cross w f x y') (front (V x) x.length v₁))
           (mul F (back v₂ (V x)) (cross w f x y)) cell)
    (A.move₂_nat2 (V x) β)
  have hl := norm_v F (mul F (cross w f x y') (front (V x) x.length v₁))
    (mul F (back v₁ (V x)) (cross w f x y))
    (mul F (back v₂ (V x)) (cross w f x y))
    (A.whiskerR₁ (A.whiskerR2 β (V x)) (A.R (V x) (V y))) (A.move₂ (V x) v₁.run).hom
  have hr := norm_v F (mul F (cross w f x y') (front (V x) x.length v₁))
    (mul F (cross w f x y') (front (V x) x.length v₂))
    (mul F (back v₂ (V x)) (cross w f x y))
    (A.move₂ (V x) v₂.run).hom (A.whiskerL₁ (A.R (V x) (V y')) (A.whiskerL2 (V x) β))
  exact hl.symm.trans (hnat.trans hr)

private theorem move₂Raw_resp (x : List X) {y y' : List X}
    {v₁ v₂ : Path A (V y) (V y')} (h : Same F v₁ v₂) :
    move₂Raw w f x v₁ = move₂Raw w f x v₂ := by
  obtain ⟨⟨k⟩, _⟩ := h
  have hnat := move₂Raw_eq w f x k.cell
  have hl : norm F (mul F (back v₁ (V x)) (cross w f x y))
      (mul F (back v₂ (V x)) (cross w f x y))
      (A.whiskerR₁ (A.whiskerR2 k.cell (V x)) (A.R (V x) (V y))) = false := by
    have h1 := norm_h F (back v₁ (V x)) (back v₂ (V x))
      (cross w f x y) (cross w f x y) (A.whiskerR2 k.cell (V x)) (A.id₂ (A.R (V x) (V y)))
    have hwr : norm F (back v₁ (V x)) (back v₂ (V x)) (A.whiskerR2 k.cell (V x)) = false := by
      simpa only [norm, back, w.wr] using k.zero
    rw [hwr] at h1; erw [norm_id] at h1
    exact h1.trans (by dsimp only [back]; rw [k.pos]; bits)
  have hr : norm F (mul F (cross w f x y') (front (V x) x.length v₁))
      (mul F (cross w f x y') (front (V x) x.length v₂))
      (A.whiskerL₁ (A.R (V x) (V y')) (A.whiskerL2 (V x) k.cell)) = false := by
    have h2 := norm_h F (cross w f x y') (cross w f x y')
      (front (V x) x.length v₁) (front (V x) x.length v₂)
      (A.id₂ (A.R (V x) (V y'))) (A.whiskerL2 (V x) k.cell)
    have hwl : norm F (front (V x) x.length v₁) (front (V x) x.length v₂)
        (A.whiskerL2 (V x) k.cell) = false := by
      simpa only [norm, front, w.wl] using k.zero
    rw [hwl] at h2; erw [norm_id] at h2
    exact h2.trans (by dsimp only [front]; rw [k.pos]; bits)
  rw [hl, hr, Bool.false_xor, Bool.xor_false] at hnat
  exact hnat

def wordMove₂Phase (x : List X) {y y' : List X} (v : Q F (V y) (V y')) : Bool :=
  Quotient.lift (fun r => move₂Raw w f x r) (fun _ _ h => move₂Raw_resp w f x h) v

def wordMove₂ (x : List X) {y y' : List X} (v : Q F (V y) (V y')) :
    Two (compose (wordR w f x y') (wordWhiskerL w f x v))
        (compose (wordWhiskerR w f v x) (wordR w f x y)) :=
  ⟨wordMove₂Phase w f x v, by
    obtain ⟨r, rfl⟩ := covered v
    have hp := (reidxTwo (read_append f x y).symm (read_append f y' x).symm
      (push F (mul F (cross w f x y') (front (V x) x.length r))
              (mul F (back r (V x)) (cross w f x y))
              (A.move₂ (V x) r.run).hom)).property
    rw [reidxTwo_val] at hp
    have hl : reidxQ (read_append f x y).symm (read_append f y' x).symm
        (proj F (mul F (cross w f x y') (front (V x) x.length r))) =
        compose (wordR w f x y') (wordWhiskerL w f x (proj F r)) := by
      unfold wordR wordWhiskerL; rw [reidxQ_compose]; rfl
    have hr : reidxQ (read_append f x y).symm (read_append f y' x).symm
        (proj F (mul F (back r (V x)) (cross w f x y))) =
        compose (wordWhiskerR w f (proj F r) x) (wordR w f x y) := by
      unfold wordR wordWhiskerR; rw [reidxQ_compose]; rfl
    rw [hl, hr] at hp
    exact hp⟩

def wordMove₂Inv (x : List X) {y y' : List X} (v : Q F (V y) (V y')) :
    Two (compose (wordWhiskerR w f v x) (wordR w f x y))
        (compose (wordR w f x y') (wordWhiskerL w f x v)) :=
  ⟨wordMove₂Phase w f x v, by
    obtain ⟨r, rfl⟩ := covered v
    have hinv : norm F (mul F (back r (V x)) (cross w f x y))
                       (mul F (cross w f x y') (front (V x) x.length r))
                       (A.move₂ (V x) r.run).inv = move₂Raw w f x r := by
      have e := (norm_id F (mul F (cross w f x y') (front (V x) x.length r))).symm.trans
        ((congrArg (norm F (mul F (cross w f x y') (front (V x) x.length r))
            (mul F (cross w f x y') (front (V x) x.length r))) (A.move₂ (V x) r.run).inv_hom).symm.trans
          (norm_v F (mul F (cross w f x y') (front (V x) x.length r))
            (mul F (back r (V x)) (cross w f x y))
            (mul F (cross w f x y') (front (V x) x.length r))
            (A.move₂ (V x) r.run).inv (A.move₂ (V x) r.run).hom))
      exact bool_eq_of_xor_eq_false e.symm
    have hp := (reidxTwo (read_append f x y).symm (read_append f y' x).symm
      (push F (mul F (back r (V x)) (cross w f x y))
              (mul F (cross w f x y') (front (V x) x.length r))
              (A.move₂ (V x) r.run).inv)).property
    rw [reidxTwo_val] at hp
    have hl : reidxQ (read_append f x y).symm (read_append f y' x).symm
        (proj F (mul F (cross w f x y') (front (V x) x.length r))) =
        compose (wordR w f x y') (wordWhiskerL w f x (proj F r)) := by
      unfold wordR wordWhiskerL; rw [reidxQ_compose]; rfl
    have hr : reidxQ (read_append f x y).symm (read_append f y' x).symm
        (proj F (mul F (back r (V x)) (cross w f x y))) =
        compose (wordWhiskerR w f (proj F r) x) (wordR w f x y) := by
      unfold wordR wordWhiskerR; rw [reidxQ_compose]; rfl
    rw [hl, hr] at hp
    change Realized _ _ (norm F (mul F (back r (V x)) (cross w f x y))
      (mul F (cross w f x y') (front (V x) x.length r)) (A.move₂ (V x) r.run).inv) at hp
    rw [hinv] at hp
    exact hp⟩

/-- Strict first hexagon equality `R (a ++ b) d = splitFirst R a b d` in `wordGrayMonoid`. -/
theorem word_first_strict (a b d : List X) :
    wordR w f (a ++ b) d = (wordGrayMonoid w f).splitFirst (wordR w f) a b d := by
  have hlink : proj F (wholeL w f a b d) = proj F (piecesL w f a b d) :=
    sound ⟨⟨hexL w f a b d⟩, ⟨(hexL w f a b d).reverse (A.hex₁ (V a) (V b) (V d)).inv
      (A.hex₁ (V a) (V b) (V d)).inv_hom⟩⟩
  have hcastL : ∀ (z : A.Obj) (hz : z = A.tensor (V a) (V b)),
      reidxQ (congrArg (fun t => A.tensor t (V d)) hz) (congrArg (A.tensor (V d)) hz)
        (proj F ⟨A.R z (V d), tiles (entry (Word.pull w f)) (a ++ b) d, beta (Word.pull w f) (a ++ b) d⟩) =
      proj F (wholeL w f a b d) := by intro z hz; cases hz; rfl
  have hlhs : wordR w f (a ++ b) d =
      reidxQ ((read_append f (a ++ b) d).trans (congrArg (fun z => A.tensor z (V d)) (read_append f a b))).symm
             ((read_append f d (a ++ b)).trans (congrArg (A.tensor (V d)) (read_append f a b))).symm
             (proj F (wholeL w f a b d)) := by
    unfold wordR
    rw [← hcastL (V (a ++ b)) (read_append f a b), reidxQ_trans]
    rfl
  rw [hlhs, hlink]
  unfold GrayMonoid.splitFirst wordR
  dsimp only [GrayMonoid.tensor, GrayMonoid.comp₁, GrayMonoid.eqToHom₁, GrayCore.eqToHom₂,
    Strict2Cat.eqToHom₁, GrayMonoid.whiskerL, GrayMonoid.whiskerR]
  unfold wordWhiskerL wordWhiskerR piecesL
  rw [word_eqToHom₁_conj, word_eqToHom₁_conj, word_eqToHom₁_conj]
  rw [reidxQ_right w _ _ (a₁ := V b) (a₂ := V b) rfl,
      reidxQ_left w (a₁ := V a) (a₂ := V a) rfl]
  rw [reidxQ_trans, reidxQ_trans]
  change reidxQ _ _ (compose (proj F (cast A _))
    (compose (right w (proj F (Mark.cross w f a d)) (V b))
      (compose (proj F (cast A _))
        (compose (left w (V a) a.length (proj F (Mark.cross w f b d)))
          (proj F (cast A _)))))) = _
  repeat rw [reidxQ_eq_conj w]
  have hcc : ∀ {x y z : A.Obj} (h1 : y = z) (h2 : x = y),
      compose (proj F (cast A h1)) (proj F (cast A h2)) = proj F (cast A (h2.trans h1)) := by
    intro _ _ _ h1 h2; cases h1; cases h2; exact one_l w _
  have hcc2 : ∀ {x y z t : A.Obj} (h1 : z = t) (h2 : y = z) (p : Q F x y),
      compose (proj F (cast A h1)) (compose (proj F (cast A h2)) p) =
        compose (proj F (cast A (h2.trans h1))) p := by
    intro _ _ _ _ h1 h2 p; cases h1; cases h2; exact one_l w _
  simp only [assocQ, hcc, hcc2]

/-- Strict second hexagon equality `R a (b ++ d) = splitSecond R a b d` in `wordGrayMonoid`. -/
theorem word_second_strict (a b d : List X) :
    wordR w f a (b ++ d) = (wordGrayMonoid w f).splitSecond (wordR w f) a b d := by
  have hlink : proj F (wholeR w f a b d) = proj F (piecesR w f a b d) :=
    sound ⟨⟨hexR w f a b d⟩, ⟨(hexR w f a b d).reverse (A.hex₂ (V a) (V b) (V d)).inv
      (A.hex₂ (V a) (V b) (V d)).inv_hom⟩⟩
  have hcastR : ∀ (z : A.Obj) (hz : z = A.tensor (V b) (V d)),
      reidxQ (congrArg (A.tensor (V a)) hz) (congrArg (fun t => A.tensor t (V a)) hz)
        (proj F ⟨A.R (V a) z, tiles (entry (Word.pull w f)) a (b ++ d), beta (Word.pull w f) a (b ++ d)⟩) =
      proj F (wholeR w f a b d) := by intro z hz; cases hz; rfl
  have hlhs : wordR w f a (b ++ d) =
      reidxQ ((read_append f a (b ++ d)).trans (congrArg (A.tensor (V a)) (read_append f b d))).symm
             ((read_append f (b ++ d) a).trans (congrArg (fun z => A.tensor z (V a)) (read_append f b d))).symm
             (proj F (wholeR w f a b d)) := by
    unfold wordR
    rw [← hcastR (V (b ++ d)) (read_append f b d), reidxQ_trans]
    rfl
  rw [hlhs, hlink]
  unfold GrayMonoid.splitSecond wordR
  dsimp only [GrayMonoid.tensor, GrayMonoid.comp₁, GrayMonoid.eqToHom₁, GrayCore.eqToHom₂,
    Strict2Cat.eqToHom₁, GrayMonoid.whiskerL, GrayMonoid.whiskerR]
  unfold wordWhiskerL wordWhiskerR piecesR
  rw [word_eqToHom₁_conj, word_eqToHom₁_conj, word_eqToHom₁_conj]
  rw [reidxQ_left w (a₁ := V b) (a₂ := V b) rfl,
      reidxQ_right w _ _ (a₁ := V d) (a₂ := V d) rfl]
  rw [reidxQ_trans, reidxQ_trans]
  change reidxQ _ _ (compose (proj F (cast A _))
    (compose (left w (V b) b.length (proj F (Mark.cross w f a d)))
      (compose (proj F (cast A _))
        (compose (right w (proj F (Mark.cross w f a b)) (V d))
          (proj F (cast A _)))))) = _
  repeat rw [reidxQ_eq_conj w]
  have hcc : ∀ {x y z : A.Obj} (h1 : y = z) (h2 : x = y),
      compose (proj F (cast A h1)) (proj F (cast A h2)) = proj F (cast A (h2.trans h1)) := by
    intro _ _ _ h1 h2; cases h1; cases h2; exact one_l w _
  have hcc2 : ∀ {x y z t : A.Obj} (h1 : z = t) (h2 : y = z) (p : Q F x y),
      compose (proj F (cast A h1)) (compose (proj F (cast A h2)) p) =
        compose (proj F (cast A (h2.trans h1))) p := by
    intro _ _ _ _ h1 h2 p; cases h1; cases h2; exact one_l w _
  simp only [assocQ, hcc, hcc2]

private theorem reidxQ_cast {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (h : x₁ = y₁) :
    reidxQ hx hy (proj F (cast A h)) = proj F (cast A (hx.symm.trans (h.trans hy))) := by
  cases hx; cases hy; cases h; rfl

private theorem word_move₁_comp_aux {x x' x'' : List X}
    (rg : Path A (V x') (V x'')) (rf : Path A (V x) (V x')) (y : List X) :
    move₁Raw w f (mul F rg rf) y =
      ((move₁Raw w f rf y ⊕ₛ c (sh y.length rg.pos) (plus (tiles (entry (Word.pull w f)) x' y) rf.pos) ⊕ₛ
        c (sh y.length rg.pos) (plus (sh y.length rf.pos) (tiles (entry (Word.pull w f)) x y))) ⊕ₛ
       (move₁Raw w f rg y ⊕ₛ c (plus (tiles (entry (Word.pull w f)) x'' y) rg.pos) rf.pos ⊕ₛ
        c (plus (sh y.length rg.pos) (tiles (entry (Word.pull w f)) x' y)) rf.pos)) := by
  have hP : ∀ {a b : A.Obj} {p q : Path A a b} (h : p = q),
      norm F p q (A.hom2Cat.eqToHom₂ (congrArg Path.run h)) = false := by
    intro _ _ p q h; subst h; exact norm_id F p
  let q1 := mul F (mul F (Mark.cross w f x'' y) (back rg (V y))) (back rf (V y))
  let p1 := mul F (Mark.cross w f x'' y) (back (mul F rg rf) (V y))
  let p2 := mul F (front (V y) y.length (mul F rg rf)) (Mark.cross w f x y)
  let p3 := mul F (front (V y) y.length rg) (mul F (front (V y) y.length rf) (Mark.cross w f x y))
  let q2 := mul F (mul F (front (V y) y.length rg) (Mark.cross w f x' y)) (back rf (V y))
  let q3 := mul F (front (V y) y.length rg) (mul F (Mark.cross w f x' y) (back rf (V y)))
  have hq1p1 : q1 = p1 :=
    (mul_assoc F (Mark.cross w f x'' y) (back rg (V y)) (back rf (V y))).trans
      (congrArg (mul F (Mark.cross w f x'' y))
        (path_ext (A.G.whiskerR₂_comp rg.run rf.run (V y)).symm rfl (by simp only [back, mul, w.cr])))
  have hp23 : p2 = p3 :=
    (congrArg (fun t => mul F t (Mark.cross w f x y))
      (path_ext (A.G.whiskerL₂_comp (V y) rg.run rf.run) (shp _ _ _) (by simp only [front, mul, cs, w.cl]))).trans
      (mul_assoc F (front (V y) y.length rg) (front (V y) y.length rf) (Mark.cross w f x y))
  have hq23 : q2 = q3 := mul_assoc F (front (V y) y.length rg) (Mark.cross w f x' y) (back rf (V y))
  have heq := congrArg (norm F q1 p3) (A.move₁_comp rg.run rf.run (V y))
  have hL : norm F q1 p3 _ =
      (norm F p2 p3 (A.hom2Cat.eqToHom₂ (congrArg Path.run hp23)) ⊕ₛ
       (move₁Raw w f (mul F rg rf) y ⊕ₛ norm F q1 p1 (A.hom2Cat.eqToHom₂ (congrArg Path.run hq1p1)))) :=
    (norm_v F q1 p2 p3 _ _).trans (congrArg _ (norm_v F q1 p1 p2 _ _))
  have hR : norm F q1 p3 _ =
      (norm F q3 p3 (A.whiskerL₁ (A.whiskerL (V y) rg.run) (A.move₁ rf.run (V y)).hom) ⊕ₛ
       (norm F q2 q3 (A.hom2Cat.eqToHom₂ (congrArg Path.run hq23)) ⊕ₛ
        norm F q1 q2 (A.whiskerR₁ (A.move₁ rg.run (V y)).hom (A.whiskerR rf.run (V y))))) :=
    (norm_v F q1 q3 p3 _ _).trans (congrArg _ (norm_v F q1 q2 q3 _ _))
  simp only [hP hp23, hP hq1p1, Bool.false_xor, Bool.xor_false] at hL
  simp only [hP hq23, Bool.false_xor] at hR
  have hR1 := norm_h F (front (V y) y.length rg) (front (V y) y.length rg)
    (mul F (Mark.cross w f x' y) (back rf (V y))) (mul F (front (V y) y.length rf) (Mark.cross w f x y))
    (A.id₂ _) (A.move₁ rf.run (V y)).hom
  have hR2 := norm_h F (mul F (Mark.cross w f x'' y) (back rg (V y)))
    (mul F (front (V y) y.length rg) (Mark.cross w f x' y)) (back rf (V y)) (back rf (V y))
    (A.move₁ rg.run (V y)).hom (A.id₂ _)
  erw [norm_id] at hR1 hR2
  have hmain := hL.symm.trans (heq.trans hR)
  erw [hR1, hR2] at hmain
  simp only [mul, Mark.cross, back, front, Bool.false_xor] at hmain
  exact hmain

private theorem word_move₂_comp_aux (x : List X) {y y' y'' : List X}
    (rg : Path A (V y') (V y'')) (rf : Path A (V y) (V y')) :
    move₂Raw w f x (mul F rg rf) =
      ((move₂Raw w f x rf ⊕ₛ c rg.pos (plus (tiles (entry (Word.pull w f)) x y') (sh x.length rf.pos)) ⊕ₛ
        c rg.pos (plus rf.pos (tiles (entry (Word.pull w f)) x y))) ⊕ₛ
       (move₂Raw w f x rg ⊕ₛ c (plus (tiles (entry (Word.pull w f)) x y'') (sh x.length rg.pos)) (sh x.length rf.pos) ⊕ₛ
        c (plus rg.pos (tiles (entry (Word.pull w f)) x y')) (sh x.length rf.pos))) := by
  have hP : ∀ {a b : A.Obj} {p q : Path A a b} (h : p = q),
      norm F p q (A.hom2Cat.eqToHom₂ (congrArg Path.run h)) = false := by
    intro _ _ p q h; subst h; exact norm_id F p
  let q1 := mul F (mul F (Mark.cross w f x y'') (front (V x) x.length rg)) (front (V x) x.length rf)
  let p1 := mul F (Mark.cross w f x y'') (front (V x) x.length (mul F rg rf))
  let p2 := mul F (back (mul F rg rf) (V x)) (Mark.cross w f x y)
  let p3 := mul F (back rg (V x)) (mul F (back rf (V x)) (Mark.cross w f x y))
  let q2 := mul F (mul F (back rg (V x)) (Mark.cross w f x y')) (front (V x) x.length rf)
  let q3 := mul F (back rg (V x)) (mul F (Mark.cross w f x y') (front (V x) x.length rf))
  have hq1p1 : q1 = p1 :=
    (mul_assoc F (Mark.cross w f x y'') (front (V x) x.length rg) (front (V x) x.length rf)).trans
      (congrArg (mul F (Mark.cross w f x y''))
        (path_ext (A.G.whiskerL₂_comp (V x) rg.run rf.run).symm (shp _ _ _).symm
          (by simp only [front, mul, cs, w.cl])))
  have hp23_inner : back (mul F rg rf) (V x) = mul F (back rg (V x)) (back rf (V x)) :=
    path_ext (A.G.whiskerR₂_comp rg.run rf.run (V x)) rfl (by simp only [back, mul, w.cr])
  have hp23 : p2 = p3 :=
    (congrArg (fun t => mul F t (Mark.cross w f x y)) hp23_inner).trans
      (mul_assoc F (back rg (V x)) (back rf (V x)) (Mark.cross w f x y))
  have hq23 : q2 = q3 := mul_assoc F (back rg (V x)) (Mark.cross w f x y') (front (V x) x.length rf)
  have heq := congrArg (norm F q1 p3) (A.move₂_comp (V x) rg.run rf.run)
  have hL : norm F q1 p3 _ =
      (norm F p2 p3 (A.hom2Cat.eqToHom₂ (congrArg Path.run hp23)) ⊕ₛ
       (move₂Raw w f x (mul F rg rf) ⊕ₛ norm F q1 p1 (A.hom2Cat.eqToHom₂ (congrArg Path.run hq1p1)))) :=
    (norm_v F q1 p2 p3 _ _).trans (congrArg _ (norm_v F q1 p1 p2 _ _))
  have hR : norm F q1 p3 _ =
      (norm F q3 p3 (A.whiskerL₁ (A.whiskerR rg.run (V x)) (A.move₂ (V x) rf.run).hom) ⊕ₛ
       (norm F q2 q3 (A.hom2Cat.eqToHom₂ (congrArg Path.run hq23)) ⊕ₛ
        norm F q1 q2 (A.whiskerR₁ (A.move₂ (V x) rg.run).hom (A.whiskerL (V x) rf.run)))) :=
    (norm_v F q1 q3 p3 _ _).trans (congrArg _ (norm_v F q1 q2 q3 _ _))
  simp only [hP hp23, hP hq1p1, Bool.false_xor, Bool.xor_false] at hL
  simp only [hP hq23, Bool.false_xor] at hR
  have hR1 := norm_h F (back rg (V x)) (back rg (V x))
    (mul F (Mark.cross w f x y') (front (V x) x.length rf)) (mul F (back rf (V x)) (Mark.cross w f x y))
    (A.id₂ _) (A.move₂ (V x) rf.run).hom
  have hR2 := norm_h F (mul F (Mark.cross w f x y'') (front (V x) x.length rg))
    (mul F (back rg (V x)) (Mark.cross w f x y')) (front (V x) x.length rf) (front (V x) x.length rf)
    (A.move₂ (V x) rg.run).hom (A.id₂ _)
  erw [norm_id] at hR1 hR2
  have hmain := hL.symm.trans (heq.trans hR)
  erw [hR1, hR2] at hmain
  simp only [mul, Mark.cross, back, front, Bool.false_xor] at hmain
  exact hmain

private theorem word_move_interchange_aux {x x' y y' : List X}
    (ru : Path A (V x) (V x')) (rv : Path A (V y) (V y')) :
    ((swapPhase y.length y'.length (proj F rv) (proj F ru) ⊕ₛ
        c (plus rv.pos (sh y.length ru.pos)) (tiles (entry (Word.pull w f)) x y) ⊕ₛ
        c (plus (sh y'.length ru.pos) rv.pos) (tiles (entry (Word.pull w f)) x y)) ⊕ₛ
     ((move₁Raw w f ru y ⊕ₛ c rv.pos (plus (tiles (entry (Word.pull w f)) x' y) ru.pos) ⊕ₛ
        c rv.pos (plus (sh y.length ru.pos) (tiles (entry (Word.pull w f)) x y))) ⊕ₛ
      ((move₂Raw w f x' rv ⊕ₛ c (plus (tiles (entry (Word.pull w f)) x' y') (sh x'.length rv.pos)) ru.pos ⊕ₛ
        c (plus rv.pos (tiles (entry (Word.pull w f)) x' y)) ru.pos) ⊕ₛ
       (swapPhase x.length x'.length (proj F ru) (proj F rv) ⊕ₛ
        c (tiles (entry (Word.pull w f)) x' y') (plus ru.pos (sh x.length rv.pos)) ⊕ₛ
        c (tiles (entry (Word.pull w f)) x' y') (plus (sh x'.length rv.pos) ru.pos))))) =
    ((move₂Raw w f x rv ⊕ₛ c (sh y'.length ru.pos) (plus (tiles (entry (Word.pull w f)) x y') (sh x.length rv.pos)) ⊕ₛ
        c (sh y'.length ru.pos) (plus rv.pos (tiles (entry (Word.pull w f)) x y))) ⊕ₛ
     (move₁Raw w f ru y' ⊕ₛ c (plus (tiles (entry (Word.pull w f)) x' y') ru.pos) (sh x.length rv.pos) ⊕ₛ
        c (plus (sh y'.length ru.pos) (tiles (entry (Word.pull w f)) x y')) (sh x.length rv.pos))) := by
  have hP : ∀ {a b : A.Obj} {p q : Path A a b} (h : p = q),
      norm F p q (A.hom2Cat.eqToHom₂ (congrArg Path.run h)) = false := by
    intro _ _ p q h; subst h; exact norm_id F p
  let l0 := mul F (Mark.cross w f x' y') (src F x.length ru rv)
  let l1 := mul F (mul F (Mark.cross w f x' y') (back ru (V y'))) (front (V x) x.length rv)
  let l2 := mul F (mul F (front (V y') y'.length ru) (Mark.cross w f x y')) (front (V x) x.length rv)
  let l3 := mul F (front (V y') y'.length ru) (mul F (Mark.cross w f x y') (front (V x) x.length rv))
  let l4 := mul F (front (V y') y'.length ru) (mul F (back rv (V x)) (Mark.cross w f x y))
  let l5 := mul F (dst F y'.length rv ru) (Mark.cross w f x y)
  let r1 := mul F (Mark.cross w f x' y') (dst F x'.length ru rv)
  let r2 := mul F (mul F (Mark.cross w f x' y') (front (V x') x'.length rv)) (back ru (V y))
  let r3 := mul F (mul F (back rv (V x')) (Mark.cross w f x' y)) (back ru (V y))
  let r4 := mul F (back rv (V x')) (mul F (Mark.cross w f x' y) (back ru (V y)))
  let r5 := mul F (back rv (V x')) (mul F (front (V y) y.length ru) (Mark.cross w f x y))
  let r6 := mul F (src F y.length rv ru) (Mark.cross w f x y)
  have hl01 : l0 = l1 := (mul_assoc F (Mark.cross w f x' y') (back ru (V y')) (front (V x) x.length rv)).symm
  have hl23 : l2 = l3 := mul_assoc F (front (V y') y'.length ru) (Mark.cross w f x y') (front (V x) x.length rv)
  have hl45 : l4 = l5 := (mul_assoc F (front (V y') y'.length ru) (back rv (V x)) (Mark.cross w f x y)).symm
  have hr12 : r1 = r2 := (mul_assoc F (Mark.cross w f x' y') (front (V x') x'.length rv) (back ru (V y))).symm
  have hr34 : r3 = r4 := mul_assoc F (back rv (V x')) (Mark.cross w f x' y) (back ru (V y))
  have hr56 : r5 = r6 := (mul_assoc F (back rv (V x')) (front (V y) y.length ru) (Mark.cross w f x y)).symm
  have heq := congrArg (norm F l0 l5) (A.move_interchange ru.run rv.run)
  have hL : norm F l0 l5 _ =
      (norm F r6 l5 (A.whiskerR₁ (A.inter rv.run ru.run) (A.R (V x) (V y))) ⊕ₛ
       (norm F r5 r6 (A.hom2Cat.eqToHom₂ (congrArg Path.run hr56)) ⊕ₛ
        (norm F r4 r5 (A.whiskerL₁ (A.whiskerR rv.run (V x')) (A.move₁ ru.run (V y)).hom) ⊕ₛ
         (norm F r3 r4 (A.hom2Cat.eqToHom₂ (congrArg Path.run hr34)) ⊕ₛ
          (norm F r2 r3 (A.whiskerR₁ (A.move₂ (V x') rv.run).hom (A.whiskerR ru.run (V y))) ⊕ₛ
           (norm F r1 r2 (A.hom2Cat.eqToHom₂ (congrArg Path.run hr12)) ⊕ₛ
            norm F l0 r1 (A.whiskerL₁ (A.R (V x') (V y')) (A.inter ru.run rv.run)))))))) :=
    (norm_v F l0 r6 l5 _ _).trans (congrArg _ ((norm_v F l0 r5 r6 _ _).trans
      (congrArg _ ((norm_v F l0 r4 r5 _ _).trans (congrArg _ ((norm_v F l0 r3 r4 _ _).trans
        (congrArg _ ((norm_v F l0 r2 r3 _ _).trans (congrArg _ (norm_v F l0 r1 r2 _ _))))))))))
  have hR : norm F l0 l5 _ =
      (norm F l4 l5 (A.hom2Cat.eqToHom₂ (congrArg Path.run hl45)) ⊕ₛ
       (norm F l3 l4 (A.whiskerL₁ (A.whiskerL (V y') ru.run) (A.move₂ (V x) rv.run).hom) ⊕ₛ
        (norm F l2 l3 (A.hom2Cat.eqToHom₂ (congrArg Path.run hl23)) ⊕ₛ
         (norm F l1 l2 (A.whiskerR₁ (A.move₁ ru.run (V y')).hom (A.whiskerL (V x) rv.run)) ⊕ₛ
          norm F l0 l1 (A.hom2Cat.eqToHom₂ (congrArg Path.run hl01)))))) :=
    (norm_v F l0 l4 l5 _ _).trans (congrArg _ ((norm_v F l0 l3 l4 _ _).trans
      (congrArg _ ((norm_v F l0 l2 l3 _ _).trans (congrArg _ (norm_v F l0 l1 l2 _ _))))))
  simp only [hP hr56, hP hr34, hP hr12, Bool.false_xor] at hL
  simp only [hP hl45, hP hl23, hP hl01, Bool.false_xor, Bool.xor_false] at hR
  have hmain := hL.symm.trans (heq.trans hR)
  have hS_l := norm_h F (src F y.length rv ru) (dst F y'.length rv ru)
    (Mark.cross w f x y) (Mark.cross w f x y) (A.inter rv.run ru.run) (A.id₂ _)
  have hS_r := norm_h F (Mark.cross w f x' y') (Mark.cross w f x' y')
    (src F x.length ru rv) (dst F x'.length ru rv) (A.id₂ _) (A.inter ru.run rv.run)
  have hM1 := norm_h F (back rv (V x')) (back rv (V x'))
    (mul F (Mark.cross w f x' y) (back ru (V y))) (mul F (front (V y) y.length ru) (Mark.cross w f x y))
    (A.id₂ _) (A.move₁ ru.run (V y)).hom
  have hM2 := norm_h F (mul F (Mark.cross w f x' y') (front (V x') x'.length rv))
    (mul F (back rv (V x')) (Mark.cross w f x' y)) (back ru (V y)) (back ru (V y))
    (A.move₂ (V x') rv.run).hom (A.id₂ _)
  have hM3 := norm_h F (front (V y') y'.length ru) (front (V y') y'.length ru)
    (mul F (Mark.cross w f x y') (front (V x) x.length rv)) (mul F (back rv (V x)) (Mark.cross w f x y))
    (A.id₂ _) (A.move₂ (V x) rv.run).hom
  have hM4 := norm_h F (mul F (Mark.cross w f x' y') (back ru (V y')))
    (mul F (front (V y') y'.length ru) (Mark.cross w f x y')) (front (V x) x.length rv) (front (V x) x.length rv)
    (A.move₁ ru.run (V y')).hom (A.id₂ _)
  erw [norm_id] at hS_l hS_r hM1 hM2 hM3 hM4
  rw [swap_eval w y.length y'.length rv ru] at hS_l
  rw [swap_eval w x.length x'.length ru rv] at hS_r
  erw [hS_l, hS_r, hM1, hM2, hM3, hM4] at hmain
  simp only [src, dst, mul, Mark.cross, back, front, Bool.false_xor] at hmain
  exact hmain

/-- **Braided Gray-monoid structure on free words `List X`** for any coherent
braided Gray-monoid `A` (`w : Laws A F`) and generator map `f : X → A.Obj`. -/
abbrev wordBraidedGrayMonoid : BraidedGrayMonoid where
  toGrayMonoid := wordGrayMonoid w f
  R := wordR w f
  S := wordS w f
  R_inv := wordR_inv w f
  R_rev := wordR_rev w f
  move₁ u y :=
    { hom := wordMove₁ w f u y
      inv := wordMove₁Inv w f u y
      inv_hom := Subtype.ext (Bool.xor_self _)
      hom_inv := Subtype.ext (Bool.xor_self _) }
  move₂ := fun x {_ _} v =>
    { hom := wordMove₂ w f x v
      inv := wordMove₂Inv w f x v
      inv_hom := Subtype.ext (Bool.xor_self _)
      hom_inv := Subtype.ext (Bool.xor_self _) }
  hex₁ a b d :=
    { hom := (wordStrict2CatCore w f).eqToHom₂ (word_first_strict w f a b d)
      inv := (wordStrict2CatCore w f).eqToHom₂ (word_first_strict w f a b d).symm
      inv_hom := Subtype.ext (by simp only [vert, ident, wordCore_eqToHom₂]; rfl)
      hom_inv := Subtype.ext (by simp only [vert, ident, wordCore_eqToHom₂]; rfl) }
  hex₂ a b d :=
    { hom := (wordStrict2CatCore w f).eqToHom₂ (word_second_strict w f a b d)
      inv := (wordStrict2CatCore w f).eqToHom₂ (word_second_strict w f a b d).symm
      inv_hom := Subtype.ext (by simp only [vert, ident, wordCore_eqToHom₂]; rfl)
      hom_inv := Subtype.ext (by simp only [vert, ident, wordCore_eqToHom₂]; rfl) }
  R_unitL x := by
    unfold wordR
    dsimp only [GrayMonoid.unit, GrayMonoid.eqToHom₁, GrayCore.eqToHom₂, Strict2Cat.eqToHom₁]
    rw [word_eqToHom₁_conj]
    have hc : proj F (Mark.cross w f [] x) =
        proj F (cast A ((A.G.id_comp₁ (V x)).trans (A.G.comp₁_id (V x)).symm)) :=
      proj_eq_of_eq (A.R_unitL (V x)) rfl rfl
    erw [hc, reidxQ_cast]
  R_unitR x := by
    unfold wordR
    dsimp only [GrayMonoid.unit, GrayMonoid.eqToHom₁, GrayCore.eqToHom₂, Strict2Cat.eqToHom₁]
    rw [word_eqToHom₁_conj]
    have hpos : tiles (entry (Word.pull w f)) x [] = Label.nil := by
      induction x with
      | nil => rfl
      | cons _ xs ih => simp [tiles, row, ih]
    have hbeta : beta (Word.pull w f) x [] = false := by
      have h2 := beta_second (Word.pull w f) x [] []
      simp only [List.append_nil, J, (Word.pull w f).jr, (canonical (entry (Word.pull w f))).jr,
        Bool.xor_false] at h2
      cases hb : beta (Word.pull w f) x [] <;> simp [hb] at h2 ⊢
    have hc : proj F (Mark.cross w f x []) =
        proj F (cast A ((A.G.comp₁_id (V x)).trans (A.G.id_comp₁ (V x)).symm)) :=
      proj_eq_of_eq (A.R_unitR (V x)) hpos hbeta
    erw [hc, reidxQ_cast]
  move₁_nat2 {x x'} {u₁ u₂} α y := by
    obtain ⟨r₁, rfl⟩ := covered u₁
    obtain ⟨r₂, rfl⟩ := covered u₂
    obtain ⟨a, ha⟩ := α.property r₁ r₂ rfl rfl
    apply Subtype.ext
    have hnat := move₁Raw_eq w f a y
    have h1 := norm_h F (front (V y) y.length r₁) (front (V y) y.length r₂)
      (cross w f x y) (cross w f x y) (A.whiskerL2 (V y) a) (A.id₂ (A.R (V x) (V y)))
    have h2 := norm_h F (cross w f x' y) (cross w f x' y)
      (back r₁ (V y)) (back r₂ (V y)) (A.id₂ (A.R (V x') (V y))) (A.whiskerR2 a (V y))
    have hwl : norm F (front (V y) y.length r₁) (front (V y) y.length r₂) (A.whiskerL2 (V y) a) = α.val := by
      simpa only [norm, front, w.wl] using ha
    have hwr : norm F (back r₁ (V y)) (back r₂ (V y)) (A.whiskerR2 a (V y)) = α.val := by
      simpa only [norm, back, w.wr] using ha
    rw [hwl] at h1; erw [norm_id] at h1
    rw [hwr] at h2; erw [norm_id] at h2
    have hnat' := hnat
    rw [show norm F (mul F (front (V y) y.length r₁) (Mark.cross w f x y))
          (mul F (front (V y) y.length r₂) (Mark.cross w f x y))
          (A.whiskerR₁ (A.whiskerL2 (V y) a) (A.R (V x) (V y))) =
          (α.val ⊕ₛ false ⊕ₛ c (front (V y) y.length r₁).pos (Mark.cross w f x y).pos ⊕ₛ
            c (front (V y) y.length r₂).pos (Mark.cross w f x y).pos) from h1,
        show norm F (mul F (Mark.cross w f x' y) (back r₁ (V y)))
          (mul F (Mark.cross w f x' y) (back r₂ (V y)))
          (A.whiskerL₁ (A.R (V x') (V y)) (A.whiskerR2 a (V y))) =
          (false ⊕ₛ α.val ⊕ₛ c (Mark.cross w f x' y).pos (back r₁ (V y)).pos ⊕ₛ
            c (Mark.cross w f x' y).pos (back r₂ (V y)).pos) from h2] at hnat'
    simp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁,
      GrayMonoid.whiskerL, GrayMonoid.whiskerR, GrayMonoid.whiskerL2, GrayMonoid.whiskerR2,
      Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      vert, horiz, ident, wordWhiskerL2_val, wordWhiskerR2_val, wordMove₁, wordMove₁Phase,
      pos_wordWhiskerL, pos_wordWhiskerR, wordR, pos_reidxQ, Bool.false_xor]
    simp only [Mark.cross, back, front, Bool.false_xor] at hnat'
    exact hnat'
  move₂_nat2 := fun x {y y'} {v₁ v₂} β => by
    obtain ⟨r₁, rfl⟩ := covered v₁
    obtain ⟨r₂, rfl⟩ := covered v₂
    obtain ⟨b, hb⟩ := β.property r₁ r₂ rfl rfl
    apply Subtype.ext
    have hnat := move₂Raw_eq w f x b
    have h1 := norm_h F (back r₁ (V x)) (back r₂ (V x))
      (cross w f x y) (cross w f x y) (A.whiskerR2 b (V x)) (A.id₂ (A.R (V x) (V y)))
    have h2 := norm_h F (cross w f x y') (cross w f x y')
      (front (V x) x.length r₁) (front (V x) x.length r₂)
      (A.id₂ (A.R (V x) (V y'))) (A.whiskerL2 (V x) b)
    have hwr : norm F (back r₁ (V x)) (back r₂ (V x)) (A.whiskerR2 b (V x)) = β.val := by
      simpa only [norm, back, w.wr] using hb
    have hwl : norm F (front (V x) x.length r₁) (front (V x) x.length r₂) (A.whiskerL2 (V x) b) = β.val := by
      simpa only [norm, front, w.wl] using hb
    rw [hwr] at h1; erw [norm_id] at h1
    rw [hwl] at h2; erw [norm_id] at h2
    have hnat' := hnat
    rw [show norm F (mul F (back r₁ (V x)) (Mark.cross w f x y))
          (mul F (back r₂ (V x)) (Mark.cross w f x y))
          (A.whiskerR₁ (A.whiskerR2 b (V x)) (A.R (V x) (V y))) =
          (β.val ⊕ₛ false ⊕ₛ c (back r₁ (V x)).pos (Mark.cross w f x y).pos ⊕ₛ
            c (back r₂ (V x)).pos (Mark.cross w f x y).pos) from h1,
        show norm F (mul F (Mark.cross w f x y') (front (V x) x.length r₁))
          (mul F (Mark.cross w f x y') (front (V x) x.length r₂))
          (A.whiskerL₁ (A.R (V x) (V y')) (A.whiskerL2 (V x) b)) =
          (false ⊕ₛ β.val ⊕ₛ c (Mark.cross w f x y').pos (front (V x) x.length r₁).pos ⊕ₛ
            c (Mark.cross w f x y').pos (front (V x) x.length r₂).pos) from h2] at hnat'
    simp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁,
      GrayMonoid.whiskerL, GrayMonoid.whiskerR, GrayMonoid.whiskerL2, GrayMonoid.whiskerR2,
      Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      vert, horiz, ident, wordWhiskerL2_val, wordWhiskerR2_val, wordMove₂, wordMove₂Phase,
      pos_wordWhiskerL, pos_wordWhiskerR, wordR, pos_reidxQ, Bool.false_xor]
    simp only [Mark.cross, back, front, Bool.false_xor] at hnat'
    exact hnat'
  move₁_id x y := by
    obtain ⟨heq, hcell⟩ := A.move₁_id (V x) (V y)
    have hval : move₁Raw w f (unit A (V x)) y = false := by
      unfold move₁Raw norm
      dsimp only [unit, raw]
      rw [hcell]; erw [eqSign F]
      simp only [mul, Mark.cross, back, front, shnil, cz, zc]
      have hwl : A.whiskerL (V y) (A.id₁ (V x)) = A.id₁ (A.tensor (V y) (V x)) := A.G.whiskerL₂_id (V y) (V x)
      have hwr : A.whiskerR (A.id₁ (V x)) (V y) = A.id₁ (A.tensor (V x) (V y)) := A.G.whiskerR₂_id (V x) (V y)
      rw [hwl, hwr, leftUnit w, rightUnit w]
      bits
    have hq : compose (wordR w f x y) (wordWhiskerR w f (one F (V x)) y) =
        compose (wordWhiskerL w f y (one F (V x))) (wordR w f x y) := by
      have h1 : wordWhiskerR w f (one F (V x)) y = one F (V (x ++ y)) := (wordGrayCore w f).whiskerR₂_id x y
      have h2 : wordWhiskerL w f y (one F (V x)) = one F (V (y ++ x)) := (wordGrayCore w f).whiskerL₂_id y x
      rw [h1, h2, one_r w, one_l w]
    exact ⟨hq, Subtype.ext (hval.trans (wordCore_eqToHom₂ w f hq).symm)⟩
  move₂_id x y := by
    obtain ⟨heq, hcell⟩ := A.move₂_id (V x) (V y)
    have hval : move₂Raw w f x (unit A (V y)) = false := by
      unfold move₂Raw norm
      dsimp only [unit, raw]
      rw [hcell]; erw [eqSign F]
      simp only [mul, Mark.cross, back, front, shnil, cz, zc]
      have hwl : A.whiskerL (V x) (A.id₁ (V y)) = A.id₁ (A.tensor (V x) (V y)) := A.G.whiskerL₂_id (V x) (V y)
      have hwr : A.whiskerR (A.id₁ (V y)) (V x) = A.id₁ (A.tensor (V y) (V x)) := A.G.whiskerR₂_id (V y) (V x)
      rw [hwl, hwr, leftUnit w, rightUnit w]
      bits
    have hq : compose (wordR w f x y) (wordWhiskerL w f x (one F (V y))) =
        compose (wordWhiskerR w f (one F (V y)) x) (wordR w f x y) := by
      have h1 : wordWhiskerL w f x (one F (V y)) = one F (V (x ++ y)) := (wordGrayCore w f).whiskerL₂_id x y
      have h2 : wordWhiskerR w f (one F (V y)) x = one F (V (y ++ x)) := (wordGrayCore w f).whiskerR₂_id y x
      rw [h1, h2, one_r w, one_l w]
    exact ⟨hq, Subtype.ext (hval.trans (wordCore_eqToHom₂ w f hq).symm)⟩
  move₁_comp {x x' x''} g f₁ y := by
    obtain ⟨rg, rfl⟩ := covered g
    obtain ⟨rf, rfl⟩ := covered f₁
    apply Subtype.ext
    simp only [GrayMonoid.vcomp, GrayMonoid.comp₁, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁,
      GrayMonoid.eqToHom₂, GrayMonoid.whiskerL, GrayMonoid.whiskerR,
      Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, vert, horiz, ident, wordMove₁, wordMove₁Phase,
      pos_comp, pos_wordWhiskerL, pos_wordWhiskerR, wordR, pos_reidxQ]
    repeat erw [wordCore_eqToHom₂]
    simp only [Bool.false_xor, Bool.xor_false]
    exact word_move₁_comp_aux w f rg rf y
  move₂_comp := fun x {y y' y''} g f₁ => by
    obtain ⟨rg, rfl⟩ := covered g
    obtain ⟨rf, rfl⟩ := covered f₁
    apply Subtype.ext
    simp only [GrayMonoid.vcomp, GrayMonoid.comp₁, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁,
      GrayMonoid.eqToHom₂, GrayMonoid.whiskerL, GrayMonoid.whiskerR,
      Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      Strict2Cat.eqToHom₂, vert, horiz, ident, wordMove₂, wordMove₂Phase,
      pos_comp, pos_wordWhiskerL, pos_wordWhiskerR, wordR, pos_reidxQ]
    repeat erw [wordCore_eqToHom₂]
    simp only [Bool.false_xor, Bool.xor_false]
    exact word_move₂_comp_aux w f x rg rf
  move_interchange {x x' y y'} u v := by
    obtain ⟨ru, rfl⟩ := covered u
    obtain ⟨rv, rfl⟩ := covered v
    apply Subtype.ext
    have heq0 : ∀ {a b : (wordGrayMonoid w f).Obj} {p q : (wordGrayMonoid w f).Hom a b} (h : p = q),
        ((wordGrayMonoid w f).eqToHom₂ h).val = false :=
      fun h => by cases h; rfl
    simp only [GrayMonoid.vcomp, vert, heq0]
    simp only [GrayMonoid.comp₁, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁,
      GrayMonoid.inter, GrayMonoid.whiskerL, GrayMonoid.whiskerR,
      Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR,
      horiz, ident, wordInter_val, wordMove₁, wordMove₁Phase,
      wordMove₂, wordMove₂Phase, pos_comp, pos_wordWhiskerL, pos_wordWhiskerR, wordR, pos_reidxQ,
      Bool.false_xor, Bool.xor_false]
    exact word_move_interchange_aux w f ru rv

/-- **Main Construction: General Sharp `StandardCrans4Tas` on Free Words `List X`**
for **every** coherent braided Gray-monoid `A` (`w : Laws A F`) and **every**
generator map `f : X → A.Obj`. -/
def wordCrans4Tas : StandardCrans4Tas where
  toBraidedGrayMonoid := wordBraidedGrayMonoid w f
  first_strict := word_first_strict w f
  hex₁_strict _ _ _ := rfl
  second_strict := word_second_strict w f
  hex₂_strict _ _ _ := rfl
  mixed_sharp a b d e := by
    have hsw := marked_swap w f a d b e
    obtain ⟨heqQ, hcellQ⟩ := hsw
    have hval : swapPhase (a ++ d).length (d ++ a).length (wordR w f a d) (wordR w f b e) = false := by
      have h1 := (congrArg Subtype.val hcellQ).trans (eqPhase w heqQ)
      rw [List.length_append, List.length_append]
      simpa only [Mark.swap, swapPhase, wordR, pos_reidxQ, deg_reidxQ] using h1
    have hq : compose (wordWhiskerR w f (wordR w f a d) (e ++ b))
                      (wordWhiskerL w f (a ++ d) (wordR w f b e)) =
              compose (wordWhiskerL w f (d ++ a) (wordR w f b e))
                      (wordWhiskerR w f (wordR w f a d) (b ++ e)) := by
      unfold wordWhiskerL wordWhiskerR wordR
      rw [reidxQ_left w (a₁ := V (a ++ d)) (a₂ := V (a ++ d)) rfl,
          reidxQ_left w (a₁ := V (d ++ a)) (a₂ := V (d ++ a)) rfl,
          reidxQ_right w _ _ (a₁ := V (e ++ b)) (a₂ := V (e ++ b)) rfl,
          reidxQ_right w _ _ (a₁ := V (b ++ e)) (a₂ := V (b ++ e)) rfl]
      rw [reidxQ_trans, reidxQ_trans, reidxQ_trans, reidxQ_trans]
      have hl1 : left w (V (a ++ d)) (a ++ d).length (proj F (cross w f b e)) =
          reidxQ (congrArg (fun z => A.tensor z _) (read_append f a d).symm)
                 (congrArg (fun z => A.tensor z _) (read_append f a d).symm)
                 (left w (A.tensor (V a) (V d)) (a.length + d.length) (proj F (cross w f b e))) := by
        rw [List.length_append]
        simpa only [reidxQ_rfl] using
          reidxQ_left w (read_append f a d).symm rfl rfl (a.length + d.length) (proj F (cross w f b e))
      have hl2 : left w (V (d ++ a)) (d ++ a).length (proj F (cross w f b e)) =
          reidxQ (congrArg (fun z => A.tensor z _) (read_append f d a).symm)
                 (congrArg (fun z => A.tensor z _) (read_append f d a).symm)
                 (left w (A.tensor (V d) (V a)) (d.length + a.length) (proj F (cross w f b e))) := by
        rw [List.length_append]
        simpa only [reidxQ_rfl] using
          reidxQ_left w (read_append f d a).symm rfl rfl (d.length + a.length) (proj F (cross w f b e))
      have hr1 : right w (proj F (cross w f a d)) (V (e ++ b)) =
          reidxQ (congrArg (A.tensor _) (read_append f e b).symm)
                 (congrArg (A.tensor _) (read_append f e b).symm)
                 (right w (proj F (cross w f a d)) (A.tensor (V e) (V b))) := by
        simpa only [reidxQ_rfl] using
          reidxQ_right w rfl rfl (read_append f e b).symm (proj F (cross w f a d))
      have hr2 : right w (proj F (cross w f a d)) (V (b ++ e)) =
          reidxQ (congrArg (A.tensor _) (read_append f b e).symm)
                 (congrArg (A.tensor _) (read_append f b e).symm)
                 (right w (proj F (cross w f a d)) (A.tensor (V b) (V e))) := by
        simpa only [reidxQ_rfl] using
          reidxQ_right w rfl rfl (read_append f b e).symm (proj F (cross w f a d))
      rw [hl1, hl2, hr1, hr2, reidxQ_trans, reidxQ_trans, reidxQ_trans, reidxQ_trans]
      rw [reidxQ_compose, reidxQ_compose, heqQ]
    exact ⟨hq, Subtype.ext (by
      change (wordInter w f (wordR w f a d) (wordR w f b e)).val =
        ((wordStrict2CatCore w f).eqToHom₂ hq).val
      rw [wordInter_val, wordCore_eqToHom₂, hval])⟩

/-! ## 4. Headline Theorem: General Sharp 4-tas Construction for Arbitrary Coherent Targets -/

/-- **General Sharp Crans 4-tas Existence Theorem (Target-Agnostic):**
For **every** coherent braided Gray-monoid `A` with faithful Koszul readout `w : Laws A F`,
the free-word rigid quotient `wordCrans4Tas w id` is a genuine sharp `StandardCrans4Tas`
on `Obj = List A.Obj`, and `A` embeds locally into it via `inclusion w` (`x ↦ [x]`)
with full faithfulness and local essential surjectivity on hom-categories. -/
theorem general_word_crans4tas_exists :
    ∃ (C : StandardCrans4Tas),
      C.Obj = List A.Obj ∧
      (∀ x y : A.Obj,
        (∀ a b : A.Hom x y, ∀ v : Two (inc F a) (inc F b),
          ∃ u : A.Hom2 a b, (inclusion w).mapHom2 u = v ∧
            ∀ u', (inclusion w).mapHom2 u' = v → u' = u) ∧
        (∀ p : Q F x y, ∃ a : A.Hom x y, Nonempty
          ((Bicategory.ofStrict2Cat (quotient w)).Iso2 ((inclusion w).mapHom a) p))) :=
  ⟨wordCrans4Tas w id, rfl, fun x y => inclusion_local w x y⟩

end WordGray
end Setup
end TriDHTT.CransPowers.Coherent.GeneralWord
