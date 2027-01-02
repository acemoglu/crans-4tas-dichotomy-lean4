import SyllepticSharp

/-!
# A discrete Gray-monoid with sign 2-cells

The objects form the group `ℤ/2 × ℤ/2`, the only 1-cells are identities, and every
identity has the two automorphisms `±1`. With the trivial braiding this is already a
sharp Crans 4-tas with `R y x ∘ R x y = 1` on the nose. The
bilinear form `x₁ y₂` with values in signs is a syllepsis on it, and is not symmetric.
-/

namespace TriDHTT.CransPowers.Bilinear
set_option autoImplicit false

abbrev Q := Bool × Bool
def plus (a b : Q) : Q := (xor a.1 b.1, xor a.2 b.2)

instance decAll {p : Bool × Bool → Prop} [DecidablePred p] : Decidable (∀ a, p a) :=
  decidable_of_iff (∀ a b : Bool, p (a, b)) ⟨fun h a => h a.1 a.2, fun h a b => h (a, b)⟩

theorem plus_assoc : ∀ a b c : Q, plus (plus a b) c = plus a (plus b c) := by decide
theorem plus_zero : ∀ a : Q, plus a (false, false) = a := by decide
theorem zero_plus : ∀ a : Q, plus (false, false) a = a := by decide
theorem plus_comm : ∀ a b : Q, plus a b = plus b a := by decide
theorem xor_four : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide

/-- 2-cells are signs. The boundary is recorded in the type. -/
structure Cell {x y : Q} (f g : PLift (x = y)) : Type where
  sign : Bool

abbrev core : Strict2CatCore where
  Obj := Q
  Hom x y := PLift (x = y)
  Hom2 f g := Cell f g
  id₁ _ := ⟨rfl⟩
  comp₁ g f := ⟨f.down.trans g.down⟩
  id_comp₁ _ := rfl
  comp₁_id _ := rfl
  assoc₁ _ _ _ := rfl
  id₂ _ := ⟨false⟩
  vcomp u v := ⟨xor u.sign v.sign⟩
  id_vcomp _ := congrArg Cell.mk (Bool.false_xor _)
  vcomp_id _ := congrArg Cell.mk (Bool.xor_false _)
  vcomp_assoc _ _ _ := congrArg Cell.mk (Bool.xor_assoc _ _ _)
  hcomp u v := ⟨xor u.sign v.sign⟩
  hcomp_id _ _ := rfl
  interchange a b c d := congrArg Cell.mk (xor_four a.sign c.sign b.sign d.sign)

theorem pass : ∀ s : Bool, xor false s = xor s false := by decide
theorem passL : ∀ s : Bool, xor false (xor false s) = xor s false := by decide
theorem passR : ∀ s : Bool, xor false (xor s false) = xor s false := by decide
theorem pass₃ : ∀ r s t : Bool, xor false (xor (xor r s) t) = xor (xor r (xor s t)) false := by decide
theorem pass₂ : ∀ s : Bool, xor false (xor false s) = xor (xor s false) false := by decide

/-- Transports between equal 1-cells reduce to the trivial sign. -/
local macro "bits" : tactic => `(tactic|
  (intros
   first
   | rfl | exact congrArg Cell.mk (pass _) | exact congrArg Cell.mk (passL _)
   | exact congrArg Cell.mk (passR _) | exact congrArg Cell.mk (pass₂ _)
   | exact congrArg Cell.mk (pass₃ _ _ _)))

abbrev homs : Strict2Cat where
  toStrict2CatCore := core
  id_hcomp _ := by bits
  hcomp_id_right _ := by bits
  hcomp_assoc _ _ _ := by bits

abbrev grayCore : GrayCore where
  Obj := Unit
  hom _ _ := homs
  id₁ _ := (false, false)
  comp₁ := plus
  id_comp₁ := zero_plus
  comp₁_id := plus_zero
  assoc₁ := plus_assoc
  whiskerL₂ := fun {_ _ _} g {_ _} a => ⟨congrArg (plus g) a.down⟩
  whiskerR₂ := fun {_ _ _ _ _} a g => ⟨congrArg (fun t => plus t g) a.down⟩
  whiskerL₃ := fun {_ _ _} _ {_ _ _ _} u => ⟨u.sign⟩
  whiskerR₃ := fun {_ _ _ _ _ _ _} u _ => ⟨u.sign⟩
  whiskerL₂_id _ _ := rfl
  whiskerL₂_comp := by intros; rfl
  whiskerL₃_id := by intros; rfl
  whiskerL₃_vcomp := by intros; rfl
  whiskerL₃_hcomp := by bits
  whiskerR₂_id _ _ := rfl
  whiskerR₂_comp := by intros; rfl
  whiskerR₃_id := by intros; rfl
  whiskerR₃_vcomp := by intros; rfl
  whiskerR₃_hcomp := by bits
  id_whiskerL₂ := by intros; rfl
  whiskerR_id₂ := by intros; rfl
  comp_whiskerL₂ := by intros; rfl
  whiskerR_comp₂ := by intros; rfl
  whisker_mid₂ := by intros; rfl
  id_whiskerL₃ := by bits
  whiskerR_id₃ := by bits
  comp_whiskerL₃ := by bits
  whiskerR_comp₃ := by bits
  whisker_mid₃ := by bits

abbrev signGray : GrayCategory where
  toGrayCore := grayCore
  inter _ _ := ⟨false⟩
  interInv _ _ := ⟨false⟩
  inter_inv_comp := by intros; rfl
  inter_comp_inv := by intros; rfl
  inter_natural := by
    intros; refine congrArg Cell.mk ?_
    exact (Bool.xor_false _).trans ((Bool.xor_comm _ _).trans (Bool.false_xor _).symm)
  inter_id_left := by bits
  inter_id_right := by bits
  inter_comp_left := by bits
  inter_comp_right := by bits
  inter_whiskerL := by bits
  inter_whiskerR := by bits
  inter_whiskerMid := by bits

end TriDHTT.CransPowers.Bilinear
#print axioms TriDHTT.CransPowers.Bilinear.signGray

/-! ## The trivial braiding, and bilinear forms as syllepses -/
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full.Bilinear
open Bridge Wire.Packed TriDHTT.CransPowers.Bilinear
set_option autoImplicit false

abbrev gmon : GrayMonoid := ⟨signGray, ()⟩

abbrev cellIso {x y : Q} {f g : PLift (x = y)} (s : Bool) :
    gmon.homBicat.Iso2 (a := x) (b := y) f g :=
  ⟨(⟨s⟩ : Cell f g), (⟨s⟩ : Cell g f), congrArg Cell.mk (Bool.xor_self s),
    congrArg Cell.mk (Bool.xor_self s)⟩

abbrev strictBraided : BraidedGrayMonoid where
  toGrayMonoid := gmon
  R x y := ⟨plus_comm x y⟩
  S x y := ⟨plus_comm y x⟩
  R_inv _ _ := rfl
  R_rev _ _ := rfl
  move₁ _ _ := cellIso false
  move₂ _ _ _ _ := cellIso false
  hex₁ _ _ _ := cellIso false
  hex₂ _ _ _ := cellIso false
  R_unitL _ := rfl
  R_unitR _ := rfl
  move₁_nat2 {_ _ _ _} s _ := by obtain ⟨s⟩ := s; cases s <;> rfl
  move₂_nat2 _ {_ _ _ _} s := by obtain ⟨s⟩ := s; cases s <;> rfl
  move₁_id _ _ := ⟨rfl, rfl⟩
  move₂_id _ _ := ⟨rfl, rfl⟩
  move₁_comp := by intros; rfl
  move₂_comp := by intros; rfl
  move_interchange := by intros; rfl

abbrev base := weaken strictBraided
local notation "W" => base

/-- A sign on the identity of `x`. -/
def form (x : Q) (s : Bool) : SetC W :=
  pack (A := W) (x := x) (y := x) (⟨s⟩ : Cell ⟨rfl⟩ ⟨rfl⟩)

theorem read {x y : Q} {f g : PLift (x = y)} (s : Cell f g) :
    pack (A := W) (x := x) (y := y) s = form x s.sign := by
  obtain ⟨e⟩ := f; cases e; rfl
section Rules
variable {P Q' : SetC W} {x x' : Q} {s t : Bool}
theorem ruleV (h : P = form x s) (k : Q' = form x' t) (e : x = x') :
    V P Q' = form x (xor s t) := by
  cases e; rw [h, k]
  exact (pv (A := W) (x := x) (y := x) (⟨s⟩ : Cell ⟨rfl⟩ ⟨rfl⟩) (⟨t⟩ : Cell ⟨rfl⟩ ⟨rfl⟩)).symm
theorem ruleH (h : P = form x s) (k : Q' = form x' t) (e : x = x') :
    H P Q' = form x (xor s t) := by
  cases e; rw [h, k]
  exact (ph (A := W) (x := x) (y := x) (z := x) (⟨s⟩ : Cell ⟨rfl⟩ ⟨rfl⟩)
    (⟨t⟩ : Cell ⟨rfl⟩ ⟨rfl⟩)).symm
theorem ruleL (a : Q) (h : P = form x s) : L (A := W) a P = form (plus a x) s := by
  rw [h]; exact (pl (A := W) (x := x) (y := x) a (⟨s⟩ : Cell ⟨rfl⟩ ⟨rfl⟩)).symm
theorem ruleR (a : Q) (h : P = form x s) : Rop (A := W) a P = form (plus x a) s := by
  rw [h]; exact (pr (A := W) (x := x) (y := x) (⟨s⟩ : Cell ⟨rfl⟩ ⟨rfl⟩) a).symm
theorem compare (h : P = form x s) (k : Q' = form x' t) (e : x = x') (c : s = t) : P = Q' := by
  cases e; cases c; exact h.trans k.symm
theorem extract {C : Prop} (h : P = form x s) (k : Q' = form x' t) (e : P = Q')
    (f : s = t → C) : C := by
  refine f ?_
  have m : form x' t (.of (A := W) (x := x) (y := x) (⟨s⟩ : Cell ⟨rfl⟩ ⟨rfl⟩)) :=
    (h.symm.trans (e.trans k)) ▸ rfl
  exact congrArg (fun b : Box W => match b with | .of u => Cell.sign u) m
end Rules

/-- Read off the sign of one side. -/
local macro "read_all" : tactic => `(tactic|
  (repeat' first
    | with_reducible apply ruleV | with_reducible apply ruleH
    | apply ruleL | apply ruleR
    | exact read _))

/-- Evaluate both sides of an equation. What remains are finite checks. -/
local macro "signs" : tactic => `(tactic|
  (apply compare <;> read_all
   all_goals first | rfl | decide +revert))

theorem bil_hex₁_nat₁ {x x' : (W).Obj} (u : (W).Hom x x')
    (y z : (W).Obj) :
    V (H (I (A := W) ((W).whiskerL z ((W).whiskerR u y))) (pack (A := W) ((W).hex₁ x y z).hom))
      (pack (A := W) ((W).move₁ ((W).whiskerR u y) z).hom) =
    V (H (Rop y (pack (A := W) ((W).move₁ u z).hom)) (I (A := W) ((W).whiskerL x ((W).R y z))))
      (V (H (I (A := W) ((W).whiskerR ((W).R x' z) y))
          (pack (A := W) ((W).G.interInv u ((W).R y z))))
        (H (pack (A := W) ((W).hex₁ x' y z).hom) (I (A := W) ((W).whiskerR ((W).whiskerR u y) z)))) := by
  obtain ⟨e⟩ := u; cases e
  change Q at x y z; signs

theorem bil_hex₁_nat₂ (x : (W).Obj) {y y' : (W).Obj}
    (v : (W).Hom y y') (z : (W).Obj) :
    V (H (I (A := W) ((W).whiskerL z ((W).whiskerL x v))) (pack (A := W) ((W).hex₁ x y z).hom))
      (pack (A := W) ((W).move₁ ((W).whiskerL x v) z).hom) =
    V (H (pack (A := W) ((W).inter ((W).R x z) v)) (I (A := W) ((W).whiskerL x ((W).R y z))))
      (V (H (I (A := W) ((W).whiskerR ((W).R x z) y')) (L x (pack (A := W) ((W).move₁ v z).hom)))
        (H (pack (A := W) ((W).hex₁ x y' z).hom) (I (A := W) ((W).whiskerR ((W).whiskerL x v) z)))) := by
  obtain ⟨e⟩ := v; cases e
  change Q at x y z; signs

theorem bil_hex₁_nat₃ (x y : (W).Obj) {z z' : (W).Obj}
    (w : (W).Hom z z') :
    V (H (I (A := W) ((W).whiskerR w ((W).tensor x y))) (pack (A := W) ((W).hex₁ x y z).hom))
      (pack (A := W) ((W).move₂ ((W).tensor x y) w).hom) =
    V (H (Rop y (pack (A := W) ((W).move₂ x w).hom)) (I (A := W) ((W).whiskerL x ((W).R y z))))
      (V (H (I (A := W) ((W).whiskerR ((W).R x z') y)) (L x (pack (A := W) ((W).move₂ y w).hom)))
        (H (pack (A := W) ((W).hex₁ x y z').hom) (I (A := W) ((W).whiskerL ((W).tensor x y) w)))) := by
  obtain ⟨e⟩ := w; cases e
  change Q at x y z; signs

theorem bil_hex₂_nat₁ {x x' : (W).Obj} (u : (W).Hom x x')
    (y z : (W).Obj) :
    V (H (I (A := W) ((W).whiskerL ((W).tensor y z) u)) (pack (A := W) ((W).hex₂ x y z).hom))
      (pack (A := W) ((W).move₁ u ((W).tensor y z)).hom) =
    V (H (L y (pack (A := W) ((W).move₁ u z).hom)) (I (A := W) ((W).whiskerR ((W).R x y) z)))
      (V (H (I (A := W) ((W).whiskerL y ((W).R x' z))) (Rop z (pack (A := W) ((W).move₁ u y).hom)))
        (H (pack (A := W) ((W).hex₂ x' y z).hom) (I (A := W) ((W).whiskerR u ((W).tensor y z))))) := by
  obtain ⟨e⟩ := u; cases e
  change Q at x y z; signs

theorem bil_hex₂_nat₂ (x : (W).Obj) {y y' : (W).Obj}
    (v : (W).Hom y y') (z : (W).Obj) :
    V (H (I (A := W) ((W).whiskerR ((W).whiskerR v z) x)) (pack (A := W) ((W).hex₂ x y z).hom))
      (pack (A := W) ((W).move₂ x ((W).whiskerR v z)).hom) =
    V (H (pack (A := W) ((W).G.interInv v ((W).R x z))) (I (A := W) ((W).whiskerR ((W).R x y) z)))
      (V (H (I (A := W) ((W).whiskerL y' ((W).R x z))) (Rop z (pack (A := W) ((W).move₂ x v).hom)))
        (H (pack (A := W) ((W).hex₂ x y' z).hom) (I (A := W) ((W).whiskerL x ((W).whiskerR v z))))) := by
  obtain ⟨e⟩ := v; cases e
  change Q at x y z; signs

theorem bil_hex₂_nat₃ (x y : (W).Obj) {z z' : (W).Obj}
    (w : (W).Hom z z') :
    V (H (I (A := W) ((W).whiskerR ((W).whiskerL y w) x)) (pack (A := W) ((W).hex₂ x y z).hom))
      (pack (A := W) ((W).move₂ x ((W).whiskerL y w)).hom) =
    V (H (L y (pack (A := W) ((W).move₂ x w).hom)) (I (A := W) ((W).whiskerR ((W).R x y) z)))
      (V (H (I (A := W) ((W).whiskerL y ((W).R x z'))) (pack (A := W) ((W).inter ((W).R x y) w)))
        (H (pack (A := W) ((W).hex₂ x y z').hom) (I (A := W) ((W).whiskerL x ((W).whiskerL y w))))) := by
  obtain ⟨e⟩ := w; cases e
  change Q at x y z; signs

theorem bil_hex₁_assoc (a b c d : (W).Obj) :
    V (H (Rop c (pack (A := W) ((W).hex₁ a b d).hom))
        (I (A := W) ((W).whiskerL ((W).tensor a b) ((W).R c d))))
      (pack (A := W) ((W).hex₁ ((W).tensor a b) c d).hom) =
    V (H (I (A := W) ((W).whiskerR ((W).R a d) ((W).tensor b c)))
        (L a (pack (A := W) ((W).hex₁ b c d).hom)))
      (pack (A := W) ((W).hex₁ a ((W).tensor b c) d).hom) := by
  change Q at a b c d; signs

theorem bil_hex₂_assoc (a b c d : (W).Obj) :
    V (H (I (A := W) ((W).whiskerL ((W).tensor b c) ((W).R a d)))
        (Rop d (pack (A := W) ((W).hex₂ a b c).hom)))
      (pack (A := W) ((W).hex₂ a ((W).tensor b c) d).hom) =
    V (H (L b (pack (A := W) ((W).hex₂ a c d).hom))
        (I (A := W) ((W).whiskerR ((W).R a b) ((W).tensor c d))))
      (pack (A := W) ((W).hex₂ a b ((W).tensor c d)).hom) := by
  change Q at a b c d; signs

theorem bil_hex_mixed (a b c d : (W).Obj) :
    V (H (I (A := W) ((W).whiskerR ((W).whiskerL c ((W).R a d)) b))
        (H (pack (A := W) ((W).inter ((W).R a c) ((W).R b d)))
          (I (A := W) ((W).whiskerL a ((W).whiskerR ((W).R b c) d)))))
      (V (H (Rop b (pack (A := W) ((W).hex₂ a c d).hom)) (L a (pack (A := W) ((W).hex₂ b c d).hom)))
        (pack (A := W) ((W).hex₁ a b ((W).tensor c d)).hom)) =
    V (H (L c (pack (A := W) ((W).hex₁ a b d).hom)) (Rop d (pack (A := W) ((W).hex₁ a b c).hom)))
      (pack (A := W) ((W).hex₂ ((W).tensor a b) c d).hom) := by
  change Q at a b c d; signs

theorem bil_yang_baxter (a b c : (W).Obj) :
    V (H (I (A := W) ((W).whiskerL c ((W).R a b))) (pack (A := W) ((W).hex₁ a b c).hom))
      (V (pack (A := W) ((W).move₁ ((W).R a b) c).hom)
        (H (pack (A := W) ((W).hex₁ b a c).inv) (I (A := W) ((W).whiskerR ((W).R a b) c)))) =
    V (H (pack (A := W) ((W).hex₂ a c b).hom) (I (A := W) ((W).whiskerL a ((W).R b c))))
      (V (pack (A := W) ((W).move₂ a ((W).R b c)).inv)
        (H (I (A := W) ((W).whiskerR ((W).R b c) a)) (pack (A := W) ((W).hex₂ a b c).inv))) := by
  change Q at a b c; signs

/-- The trivially braided model as a sharp Crans 4-tas. -/
def bilinearCrans : FullCrans4Tas where
  toBraided := base
  hex₁_unitL _ _ := ⟨rfl, rfl⟩
  hex₁_unitM _ _ := ⟨rfl, rfl⟩
  hex₁_unitR _ _ := ⟨rfl, rfl⟩
  hex₂_unitL _ _ := ⟨rfl, rfl⟩
  hex₂_unitM _ _ := ⟨rfl, rfl⟩
  hex₂_unitR _ _ := ⟨rfl, rfl⟩
  hex₁_nat₁ := bil_hex₁_nat₁
  hex₁_nat₂ := bil_hex₁_nat₂
  hex₁_nat₃ := bil_hex₁_nat₃
  hex₂_nat₁ := bil_hex₂_nat₁
  hex₂_nat₂ := bil_hex₂_nat₂
  hex₂_nat₃ := bil_hex₂_nat₃
  hex₁_assoc := bil_hex₁_assoc
  hex₂_assoc := bil_hex₂_assoc
  hex_mixed := bil_hex_mixed
  yang_baxter := bil_yang_baxter
  R_inv _ _ := rfl
  R_rev _ _ := rfl
  first_strict _ _ _ := rfl
  hex₁_strict _ _ _ := rfl
  second_strict _ _ _ := rfl
  hex₂_strict _ _ _ := rfl
  mixed_sharp _ _ _ _ := ⟨rfl, rfl⟩

/-- The family of signs `β x y`. -/
def family (β : Q → Q → Bool) : SylFamily W := fun x y => cellIso (β x y)

/-- The bilinear form `(x, y) ↦ x₁ y₂`. It is not symmetric. -/
abbrev tilt (x y : Q) : Bool := x.1 && y.2

theorem tilt_nat₁ {x x' : (W).Obj} (u : (W).Hom x x') (y : (W).Obj) :
    Syl.nat₁L (A := W) (family tilt) u y = Syl.nat₁R (A := W) (family tilt) u y := by
  obtain ⟨e⟩ := u; cases e
  change Q at x y; signs
theorem tilt_nat₂ (x : (W).Obj) {y y' : (W).Obj} (v : (W).Hom y y') :
    Syl.nat₂L (A := W) (family tilt) x v = Syl.nat₂R (A := W) (family tilt) x v := by
  obtain ⟨e⟩ := v; cases e
  change Q at x y; signs
theorem tilt_hex₁ (x y z : (W).Obj) :
    Syl.hex₁L (A := W) (family tilt) x y z = Syl.hex₁R (A := W) (family tilt) x y z := by
  change Q at x y z; signs
theorem tilt_hex₂ (x y z : (W).Obj) :
    Syl.hex₂L (A := W) (family tilt) x y z = Syl.hex₂R (A := W) (family tilt) x y z := by
  change Q at x y z; signs

/-- A sharp Crans 4-tas with the syllepsis given by `tilt`. -/
def bilinearSylleptic : SyllepticCrans4Tas where
  toFullCrans4Tas := bilinearCrans
  ν := family tilt
  ν_nat₁ := tilt_nat₁
  ν_nat₂ := tilt_nat₂
  ν_unitL _ := ⟨rfl, rfl⟩
  ν_unitR x := ⟨rfl, congrArg Cell.mk (Bool.and_false x.1)⟩
  syl_hex₁ := tilt_hex₁
  syl_hex₂ := tilt_hex₂

/-- Crossing twice is the identity on the nose, for all objects. -/
theorem bilinear_strict (x y : bilinearSylleptic.Obj) :
    bilinearSylleptic.comp₁ (bilinearSylleptic.R y x) (bilinearSylleptic.R x y) =
      bilinearSylleptic.id₁ (bilinearSylleptic.tensor x y) := rfl

theorem bilinear_not_symmetric : ¬ ∀ x y, Syl.SymAt bilinearSylleptic.ν x y := by
  intro h
  have k := h ((true, false) : Q) ((false, true) : Q)
  apply extract (P := Syl.symL (A := W) (family tilt) ((true, false) : Q) ((false, true) : Q))
    (Q' := Syl.symR (A := W) (family tilt) ((true, false) : Q) ((false, true) : Q))
    ?_ ?_ k (fun c => ?_) <;> read_all
  all_goals first | rfl | exact absurd c (by decide)

/-- 2-cells are not collapsed: every identity has two different automorphisms. -/
theorem bilinear_not_thin (x : bilinearSylleptic.Obj) :
    ∃ u v : bilinearSylleptic.Hom2 (bilinearSylleptic.id₁ x) (bilinearSylleptic.id₁ x), u ≠ v :=
  ⟨(⟨true⟩ : Cell ⟨rfl⟩ ⟨rfl⟩), (⟨false⟩ : Cell ⟨rfl⟩ ⟨rfl⟩),
    fun h => Bool.noConfusion (congrArg Cell.sign h)⟩

#print axioms bilinearCrans
#print axioms bilinearSylleptic
#print axioms bilinear_strict
#print axioms bilinear_not_symmetric
#print axioms bilinear_not_thin

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full.Bilinear
