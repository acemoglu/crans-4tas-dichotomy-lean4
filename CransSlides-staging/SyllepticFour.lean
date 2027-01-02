import SyllepticTransfer
import SyllepticSharp
import WeakFour

/-!
# The Koszul model `Four` as a symmetric braided Gray-monoid

Objects are the integers modulo four, 1-cells carry a parity, and a 2-cell is a
sign. The crossing of `x` and `y` is odd exactly when both are odd, and two odd
1-cells interchange with the sign `-1`.

The two syllepsis hexagons force a family of signs `s` to satisfy

  `s (x + y) z = s x z + s y z + x₁ y₁ z₂`  and
  `s x (y + z) = s x y + s x z + y₁ z₁ x₂`,

where `x₁`, `x₂` are the low and high bits. The solution `s x y = x₂ y₂` used here is
not bilinear. There is one other solution, and both are symmetric.
-/
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
open Bridge Wire.Packed Diagram
set_option autoImplicit false

/-! ## Witness 1: a symmetry on the Koszul model `Four` -/
/-- Quantification over pairs of bits is checked case by case. -/
local instance decPairs {p : Bool × Bool → Prop} [DecidablePred p] : Decidable (∀ a, p a) :=
  decidable_of_iff (∀ a b : Bool, p (a, b)) ⟨fun h a => h a.1 a.2, fun h a b => h (a, b)⟩

namespace FourSym
open Four Scalar
local notation "W" => fourBraided

/-- The sign of the syllepsis: the product of the two high bits. It is not
bilinear. Its second difference is the carry term of the first hexagon. -/
abbrev sgn (x y : Z) : Bool := x.2 && y.2

/-- Any function of two colours gives a family of cancellations. -/
def family (s : Z → Z → Bool) : SylFamily W := fun x y =>
  have e : bit ((W).comp₁ ((W).R y x) ((W).R x y)) = bit ((W).id₁ ((W).tensor x y)) := by
    change xor (Four.r y.1 x.1) (Four.r x.1 y.1) = false
    unfold Four.r; rw [Bool.and_comm y.1.1 x.1.1, Bool.xor_self]
  { hom := ⟨(), ⟨s x.1 y.1, e⟩⟩
    inv := ⟨(), ⟨s x.1 y.1, e.symm⟩⟩
    inv_hom := Reduction.Resolution.fourExt (Bool.xor_self _)
    hom_inv := Reduction.Resolution.fourExt (Bool.xor_self _) }

theorem read_ν (s : Z → Z → Bool) (x y : (W).Obj) :
    pack (A := W) (family s x y).hom =
      form (add (hue x) (hue y)) (xor (Four.r (hue y) (hue x)) (Four.r (hue x) (hue y)))
        (s (hue x) (hue y)) := classify _

theorem form_eq {a a' : Z} {i i' s s' : Bool} (h : a = a') (k : i = i') (l : s = s') :
    form a i s = form a' i' s' := by cases h; cases k; cases l; rfl
theorem form_sign {a a' : Z} {i i' s s' : Bool} (h : form a i s = form a' i' s') : s = s' := by
  have m : form a' i' s' (.of (signCell a i s)) := h ▸ rfl
  let f : Box W → Bool := fun b => match b with
    | .of t => t.2.1
  exact congrArg f (show Box.of (A := W) (signCell a i s) = .of (signCell a' i' s') from m)

section Rules
variable {P Q' : SetC W} {a a' : Z} {i j s t : Bool}
theorem ruleV (h : P = form a i s) (k : Q' = form a' j t) (e : a = a') (d : i = j) :
    V P Q' = form a i (xor s t) := by cases e; cases d; rw [h, k, formV]
theorem ruleH (h : P = form a i s) (k : Q' = form a' j t) (e : a = a') :
    Wire.Packed.H P Q' = form a (xor i j) (xor s t) := by cases e; rw [h, k, formH]
theorem ruleL (x : (W).Obj) (h : P = form a i s) :
    L (A := W) x P = form (add (hue x) a) i s := by rw [h, formL]
theorem ruleR (x : (W).Obj) (h : P = form a i s) :
    Rop (A := W) x P = form (add a (hue x)) i s := by rw [h, formR]
theorem compare (h : P = form a i s) (k : Q' = form a' j t) (e : a = a') (d : i = j)
    (c : s = t) : P = Q' := h.trans ((form_eq e d c).trans k.symm)
end Rules

/-- Read off the form of one side. -/
local macro "read_all" : tactic => `(tactic|
  (repeat' first
    | with_reducible apply ruleV | with_reducible apply ruleH
    | apply ruleL | apply ruleR
    | exact read_ν _ _ _ | exact hex1 _ _ _ | exact hex2 _ _ _
    | exact move1 _ _ | exact move2 _ _ | exact Scalar.id _ | exact classify _))

/-- Evaluate both sides of an equation. What remains are finite checks. -/
local macro "evaluate" : tactic => `(tactic|
  (apply compare <;> (repeat' first
    | with_reducible apply ruleV | with_reducible apply ruleH
    | apply ruleL | apply ruleR
    | exact read_ν _ _ _ | exact hex1 _ _ _ | exact hex2 _ _ _
    | exact move1 _ _ | exact move2 _ _ | exact Scalar.id _)))

theorem r_comm (a b : Z) : Four.r a b = Four.r b a := Bool.and_comm _ _

theorem natural_signs : ∀ s r r' u : Bool, r = r' →
    xor (xor false s) (xor (xor (r && u) false) (xor false (r' && u))) = xor s false := by decide

/-- The modification laws hold for every sign function. -/
theorem four_ν_nat₁ (s : Z → Z → Bool) {x x' : (W).Obj} (u : (W).Hom x x') (y : (W).Obj) :
    Syl.nat₁L (A := W) (family s) u y = Syl.nat₁R (A := W) (family s) u y := by
  obtain ⟨x, ⟨⟩⟩ := x; obtain ⟨x', ⟨⟩⟩ := x'; obtain ⟨y, ⟨⟩⟩ := y
  obtain ⟨⟨e⟩, u⟩ := u; cases e
  change Bool at u; change Z at x y
  evaluate
  case c => exact natural_signs _ _ _ _ (r_comm _ _)
  all_goals clear s; decide +revert
theorem four_ν_nat₂ (s : Z → Z → Bool) (x : (W).Obj) {y y' : (W).Obj} (v : (W).Hom y y') :
    Syl.nat₂L (A := W) (family s) x v = Syl.nat₂R (A := W) (family s) x v := by
  obtain ⟨x, ⟨⟩⟩ := x; obtain ⟨y', ⟨⟩⟩ := y'; obtain ⟨y, ⟨⟩⟩ := y
  obtain ⟨⟨e⟩, u⟩ := v; cases e
  change Bool at u; change Z at x y'
  evaluate
  case c => exact natural_signs _ _ _ _ (r_comm _ _)
  all_goals clear s; decide +revert

theorem reject {P Q' : SetC W} {a a' : Z} {i j s t : Bool} (h : P = form a i s)
    (k : Q' = form a' j t) (n : s ≠ t) : P ≠ Q' :=
  fun e => n (form_sign (h.symm.trans (e.trans k)))

/-- Like `evaluate`, for the two sides of a false equation. -/
local macro "refute" : tactic => `(tactic|
  (apply reject <;> (repeat' first
    | with_reducible apply ruleV | with_reducible apply ruleH
    | apply ruleL | apply ruleR
    | exact read_ν _ _ _ | exact hex1 _ _ _ | exact hex2 _ _ _
    | exact move1 _ _ | exact move2 _ _ | exact Scalar.id _)))

theorem four_syl_hex₁ (x y z : (W).Obj) :
    Syl.hex₁L (A := W) (family sgn) x y z = Syl.hex₁R (A := W) (family sgn) x y z := by
  obtain ⟨x, ⟨⟩⟩ := x; obtain ⟨y, ⟨⟩⟩ := y; obtain ⟨z, ⟨⟩⟩ := z
  change Z at x y z
  evaluate
  all_goals decide +revert
theorem four_syl_hex₂ (x y z : (W).Obj) :
    Syl.hex₂L (A := W) (family sgn) x y z = Syl.hex₂R (A := W) (family sgn) x y z := by
  obtain ⟨x, ⟨⟩⟩ := x; obtain ⟨y, ⟨⟩⟩ := y; obtain ⟨z, ⟨⟩⟩ := z
  change Z at x y z
  evaluate
  all_goals decide +revert
theorem four_sym_law (x y : (W).Obj) :
    Syl.symL (A := W) (family sgn) x y = Syl.symR (A := W) (family sgn) x y := by
  obtain ⟨x, ⟨⟩⟩ := x; obtain ⟨y, ⟨⟩⟩ := y
  change Z at x y
  evaluate
  all_goals decide +revert

/-- **Witness 1.** The Koszul model with its symmetry. The self-crossing of the
generator is odd, and the syllepsis of the object of order two with itself is `-1`. -/
def fourSymmetric : FullSymmetric where
  toFullBraided := fourFullBraided
  ν := family sgn
  ν_nat₁ := four_ν_nat₁ sgn
  ν_nat₂ x {_ _} v := four_ν_nat₂ sgn x v
  ν_unitL _ := unitCell _ rfl
  ν_unitR _ := unitCell _ (Bool.and_false _)
  syl_hex₁ := four_syl_hex₁
  syl_hex₂ := four_syl_hex₂
  sym_law := four_sym_law

abbrev one : (W).Obj := obj (true, false)
abbrev two : (W).Obj := obj (false, true)

theorem four_odd_crossing : bit (fourSymmetric.R one one) = true := rfl
theorem four_ν_odd : (fourSymmetric.ν two two).hom.2.1 = true ∧
    ¬ (W).hom2Cat.IsEqToHom₂ (fourSymmetric.ν two two).hom := by
  refine ⟨rfl, ?_⟩
  rintro ⟨e, h⟩
  have z : ∀ {x y : (W).Obj} {f g : (W).Hom x y} (p : f = g), ((W).eqToHom₂ p).2.1 = false := by
    intro _ _ _ _ p; cases p; rfl
  exact Bool.noConfusion ((congrArg (fun a => a.2.1) h).trans (z e) : true = false)

/-- In `Four` itself the double crossing is the identity on 1-cells, odd
self-crossing included, and 2-cells are not collapsed. What fails is mixed sharpness:
the interchanger of two odd crossings is `-1`. -/
theorem four_strict_not_sharp :
    (∀ x y, fourSymmetric.comp₁ (fourSymmetric.R y x) (fourSymmetric.R x y) =
      fourSymmetric.id₁ (fourSymmetric.tensor x y)) ∧
    ¬ (W).hom2Cat.IsEqToHom₂ ((W).inter ((W).R one one) ((W).R one one)) := by
  refine ⟨fun x y => fourBraidedGrayMonoid.R_inv x y, ?_⟩
  rintro ⟨e, h⟩
  have z : ∀ {x y : (W).Obj} {f g : (W).Hom x y} (p : f = g), ((W).eqToHom₂ p).2.1 = false := by
    intro _ _ _ _ p; cases p; rfl
  exact Bool.noConfusion ((congrArg (fun a => a.2.1) h).trans (z e) : true = false)

/-! ### Every syllepsis on `Four` is a symmetry -/

theorem scalar_symmetric (s : Z → Z → Bool)
    (h : ∀ x y z, s (add x y) z = xor (xor (s x z) (s y z)) (Four.H x y z))
    (k : ∀ x y z, s x (add y z) = xor (xor (s x y) (s x z)) (Four.H y z x)) :
    ∀ x y, s x y = xor (x.2 && y.2) ((x.1 && y.1) && s (true, false) (true, false)) := by
  let o : Z := (true, false)
  have e0 : ∀ z, s zero z = false := fun z => by
    have t : s zero z = xor (xor (s zero z) (s zero z)) false := h zero zero z
    rw [Bool.xor_self] at t; exact t
  have f0 : ∀ z, s z zero = false := fun z => by
    have t : s z zero = xor (xor (s z zero) (s z zero)) false := k z zero zero
    rw [Bool.xor_self] at t; exact t
  have e2 : ∀ z, s (false, true) z = z.2 := fun z => by
    have t : s (false, true) z = xor (xor (s o z) (s o z)) z.2 := h o o z
    rw [Bool.xor_self, Bool.false_xor] at t; exact t
  have f2 : s o (false, true) = false := by
    have t : s o (false, true) = xor (xor (s o o) (s o o)) false := k o o o
    rw [Bool.xor_self] at t; exact t
  have f3 : s o (true, true) = s o o := by
    have t : s o (true, true) = xor (xor (s o (false, true)) (s o o)) false := k o (false, true) o
    rw [f2, Bool.false_xor, Bool.xor_false] at t; exact t
  have e3 : ∀ z, s (true, true) z = xor z.2 (s o z) := fun z => by
    have t : s (true, true) z = xor (xor (s (false, true) z) (s o z)) false := h (false, true) o z
    rw [e2, Bool.xor_false] at t; exact t
  rintro ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d
  all_goals first
    | exact e0 _ | exact f0 _ | exact e2 _ | exact f2
    | exact f3.trans (Bool.false_xor _).symm
    | exact (e3 _).trans (congrArg (xor _) f2)
    | exact (e3 _).trans (congrArg (xor _) f3)
    | exact (e3 _).trans (congrArg (xor _) (f0 _))
    | exact e3 _
    | exact (Bool.false_xor _).symm

theorem extract {P Q' : SetC W} {a a' : Z} {i j s t : Bool} {C : Prop} (h : P = form a i s)
    (k : Q' = form a' j t) (e : P = Q') (f : s = t → C) : C :=
  f (form_sign (h.symm.trans (e.trans k)))

theorem order₁ : ∀ a b h : Bool,
    xor a (xor (xor false (xor b false)) (xor false h)) = xor (xor b a) h := by decide
theorem order₂ : ∀ a b h : Bool,
    xor a (xor (xor false (xor b false)) (xor h false)) = xor (xor a b) h := by decide

/-- The sign of a cancellation at two colours. -/
abbrev signAt (ν : SylFamily W) (x y : Z) : Bool := (ν (obj x) (obj y)).hom.2.1

theorem sign_hex₁ (ν : SylFamily W) (x y z : Z)
    (h : Syl.hex₁L (A := W) ν (obj x) (obj y) (obj z) =
      Syl.hex₁R (A := W) ν (obj x) (obj y) (obj z)) :
    signAt ν (add x y) z = xor (xor (signAt ν x z) (signAt ν y z)) (Four.H x y z) := by
  apply extract ?_ ?_ h (fun c => c.trans (order₁ _ _ _)) <;> read_all
  all_goals clear h ν; decide +revert
theorem sign_hex₂ (ν : SylFamily W) (x y z : Z)
    (h : Syl.hex₂L (A := W) ν (obj x) (obj y) (obj z) =
      Syl.hex₂R (A := W) ν (obj x) (obj y) (obj z)) :
    signAt ν x (add y z) = xor (xor (signAt ν x y) (signAt ν x z)) (Four.H y z x) := by
  apply extract ?_ ?_ h (fun c => c.trans (order₂ _ _ _)) <;> read_all
  all_goals clear h ν; decide +revert

/-- A syllepsis on the braiding of `Four` is determined by one sign, and it is
always a symmetry. So `Four` cannot separate the two notions. -/
theorem four_syllepsis_symmetric (ν : SylFamily W)
    (h : ∀ x y z, Syl.hex₁L (A := W) ν x y z = Syl.hex₁R (A := W) ν x y z)
    (k : ∀ x y z, Syl.hex₂L (A := W) ν x y z = Syl.hex₂R (A := W) ν x y z) :
    ∀ x y, Syl.SymAt (A := W) ν x y := by
  have t := scalar_symmetric (signAt ν)
    (fun x y z => sign_hex₁ ν x y z (h _ _ _)) (fun x y z => sign_hex₂ ν x y z (k _ _ _))
  intro x y
  obtain ⟨x, ⟨⟩⟩ := x; obtain ⟨y, ⟨⟩⟩ := y
  change Z at x y
  apply compare <;> read_all
  case c =>
    have u := t x y
    have v := t y x
    change xor false (ν (obj x) (obj y)).hom.2.1 = xor (ν (obj y) (obj x)).hom.2.1 false
    rw [Bool.false_xor, Bool.xor_false]
    exact u.trans ((congr (congrArg xor (Bool.and_comm _ _))
      (congrArg (fun b => b && _) (Bool.and_comm _ _))).trans v.symm)
  all_goals clear t h k ν; decide +revert

/-! ### Controls: wrong signs are rejected -/

/-- The signs of `sgn`, with the single value at the generator flipped. -/
abbrev flipped (x y : Z) : Bool := xor (sgn x y) ((x.1 && !x.2) && (y.1 && !y.2))

/-- Flipping one sign keeps both modification laws and both unit laws, and is
rejected by the first syllepsis hexagon. -/
theorem flipped_rejected :
    (∀ {x x' : (W).Obj} (u : (W).Hom x x') (y : (W).Obj),
      Syl.nat₁L (A := W) (family flipped) u y = Syl.nat₁R (A := W) (family flipped) u y) ∧
    (∀ (x : (W).Obj) {y y' : (W).Obj} (v : (W).Hom y y'),
      Syl.nat₂L (A := W) (family flipped) x v = Syl.nat₂R (A := W) (family flipped) x v) ∧
    (∀ x, (W).hom2Cat.IsEqToHom₂ (family flipped (W).unit x).hom) ∧
    (∀ x, (W).hom2Cat.IsEqToHom₂ (family flipped x (W).unit).hom) ∧
    (∀ x y, Syl.SymAt (A := W) (family flipped) x y) ∧
    Syl.hex₁L (A := W) (family flipped) two one one ≠
      Syl.hex₁R (A := W) (family flipped) two one one ∧
    Syl.hex₂L (A := W) (family flipped) one one two ≠
      Syl.hex₂R (A := W) (family flipped) one one two := by
  refine ⟨four_ν_nat₁ flipped, fun x _ _ v => four_ν_nat₂ flipped x v,
    fun _ => unitCell _ rfl, fun x => unitCell _ ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, ⟨⟩⟩ := x; change Z at x
    change flipped x zero = false
    decide +revert
  · intro x y
    obtain ⟨x, ⟨⟩⟩ := x; obtain ⟨y, ⟨⟩⟩ := y; change Z at x y
    evaluate
    all_goals decide +revert
  · refute <;> decide
  · refute <;> decide

/-- The second syllepsis on the same braiding. It is a genuine symmetry. -/
abbrev sgn' (x y : Z) : Bool := xor (x.2 && y.2) (x.1 && y.1)

theorem second_symmetry :
    (∀ x y z, Syl.hex₁L (A := W) (family sgn') x y z = Syl.hex₁R (A := W) (family sgn') x y z) ∧
    (∀ x y z, Syl.hex₂L (A := W) (family sgn') x y z = Syl.hex₂R (A := W) (family sgn') x y z) ∧
    (∀ x y, Syl.SymAt (A := W) (family sgn') x y) := by
  have h : ∀ x y z, Syl.hex₁L (A := W) (family sgn') x y z =
      Syl.hex₁R (A := W) (family sgn') x y z := by
    intro x y z
    obtain ⟨x, ⟨⟩⟩ := x; obtain ⟨y, ⟨⟩⟩ := y; obtain ⟨z, ⟨⟩⟩ := z
    change Z at x y z
    evaluate
    all_goals decide +revert
  have k : ∀ x y z, Syl.hex₂L (A := W) (family sgn') x y z =
      Syl.hex₂R (A := W) (family sgn') x y z := by
    intro x y z
    obtain ⟨x, ⟨⟩⟩ := x; obtain ⟨y, ⟨⟩⟩ := y; obtain ⟨z, ⟨⟩⟩ := z
    change Z at x y z
    evaluate
    all_goals decide +revert
  exact ⟨h, k, four_syllepsis_symmetric _ h k⟩

/-- Evaluation out of the sharp model of `fourSymmetric` respects the chosen syllepsis
and no other one: `b_syl` fails for every family with a different sign at the generator.
This covers the flipped family and also the second genuine symmetry `sgn'`. -/
theorem b_syl_rejects (s : Z → Z → Bool) (h : s (true, false) (true, false) = true) :
    ¬ ∀ x y, Syl.mapL (Slide.evaluation W) (freeν fourSymmetric.toFullSylleptic) x y =
      Syl.mapR (Slide.evaluation W) (family s) x y := by
  intro k
  have l : Syl.mapR (Slide.evaluation W) (family sgn) [one] [one] =
      Syl.mapR (Slide.evaluation W) (family s) [one] [one] :=
    (eval_b_syl fourSymmetric.toFullSylleptic [one] [one]).symm.trans (k [one] [one])
  apply extract ?_ ?_ l (fun c => ?_) <;> read_all
  all_goals first
    | rfl
    | (have d : false = xor (xor false false) (xor false (s (true, false) (true, false))) := c
       rw [h] at d
       exact Bool.noConfusion d)

theorem b_syl_rejects_flipped_and_second :
    (¬ ∀ x y, Syl.mapL (Slide.evaluation W) (freeν fourSymmetric.toFullSylleptic) x y =
      Syl.mapR (Slide.evaluation W) (family flipped) x y) ∧
    (¬ ∀ x y, Syl.mapL (Slide.evaluation W) (freeν fourSymmetric.toFullSylleptic) x y =
      Syl.mapR (Slide.evaluation W) (family sgn') x y) :=
  ⟨b_syl_rejects _ rfl, b_syl_rejects _ rfl⟩

/-! ### The resolution -/

def fourSymmetricResolution : Σ C : SymmetricCrans4Tas, SymmetricTwoSided fourSymmetric C :=
  symmetric_sharp_resolution fourSymmetric

/-- The sign `-1` of the syllepsis survives the round trip through the sharp model. -/
theorem four_ν_round_trip :
    let u := (fourSymmetric.ν two two).hom
    let out := fourSymmetricResolution.2.out.toComparison.F
    let into := fourSymmetricResolution.2.into.toComparison.F
    u.2.1 = true ∧ (out.mapHom2 (into.mapHom2 u)).2.1 = true := by
  refine ⟨rfl, ?_⟩
  have h := image_j (A := W) (fourSymmetric.ν two two).hom
  exact (form_sign ((classify _).symm.trans (h.trans (classify _))))

/-- Different 2-cells of the source stay different in the sharp model, and
different 2-cells of the model stay different under evaluation. -/
theorem four_resolution_faithful :
    (∀ {x y : fourSymmetric.Obj} {f g : fourSymmetric.Hom x y} (u v : fourSymmetric.Hom2 f g),
      u ≠ v → fourSymmetricResolution.2.into.toComparison.F.mapHom2 u ≠
        fourSymmetricResolution.2.into.toComparison.F.mapHom2 v) ∧
    (∀ {x y : fourSymmetricResolution.1.Obj} {f g : fourSymmetricResolution.1.Hom x y}
      (u v : fourSymmetricResolution.1.Hom2 f g),
      u ≠ v → fourSymmetricResolution.2.out.toComparison.F.mapHom2 u ≠
        fourSymmetricResolution.2.out.toComparison.F.mapHom2 v) :=
  ⟨fun _ _ h e => h (comparison_faithful fourSymmetricResolution.2.into.toComparison e),
   fun _ _ h e => h (comparison_faithful fourSymmetricResolution.2.out.toComparison e)⟩

/-- There are two different 2-cells on the syllepsis boundary, so the statement
above is not empty. -/
theorem four_not_thin :
    (fourSymmetric.ν two two).hom ≠ (family (fun _ _ => false) two two).hom :=
  fun h => Bool.noConfusion ((congrArg (fun a => a.2.1) h : true = false))

#print axioms four_ν_nat₁
#print axioms four_ν_nat₂
#print axioms four_syl_hex₁
#print axioms four_syl_hex₂
#print axioms four_sym_law
#print axioms fourSymmetric
#print axioms four_odd_crossing
#print axioms four_ν_odd
#print axioms four_strict_not_sharp
#print axioms four_syllepsis_symmetric
#print axioms flipped_rejected
#print axioms second_symmetry
#print axioms b_syl_rejects
#print axioms b_syl_rejects_flipped_and_second
#print axioms fourSymmetricResolution
#print axioms four_ν_round_trip
#print axioms four_resolution_faithful
#print axioms four_not_thin

end FourSym
end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
