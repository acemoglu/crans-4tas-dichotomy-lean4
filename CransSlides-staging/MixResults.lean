import MixGray
import MixWitness
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

/-! The two equality laws at the level of arrows. These are adapted
from the arrow arguments of FreeAltCrans4Tas for Mixed.monoid. -/
section
variable (A)
theorem first (x y z : List A.Obj) :
    freeR A ((monoid A).tensor x y) z = (monoid A).splitFirst (freeR A) x y z := by
  have h := Braid.first_strict x y z
  have heq1 : ∀ {a b : List A.Obj} (e : a = b),
      (monoid A).eqToHom₁ e = Hom1.pure (e ▸ Braid.id a) := by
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

theorem second (x y z : List A.Obj) :
    freeR A x ((monoid A).tensor y z) = (monoid A).splitSecond (freeR A) x y z := by
  have h := Braid.second_strict x y z
  have heq1 : ∀ {a b : List A.Obj} (e : a = b),
      (monoid A).eqToHom₁ e = Hom1.pure (e ▸ Braid.id a) := by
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

theorem blocks (a b c d : List A.Obj) :
    comp1 A (whiskerR1 A (freeR A a c) (d ++ b)) (whiskerL1 A (a ++ c) (freeR A b d)) =
    comp1 A (whiskerL1 A (c ++ a) (freeR A b d)) (whiskerR1 A (freeR A a c) (b ++ d)) :=
  congrArg Hom1.pure (Braid.mixed_sharp a b c d)

#print axioms first
#print axioms second
#print axioms blocks
end

namespace Test
open Wire.Packed.Example Check
def heavy : Hom1 W X X := lift odd

theorem inter_sign : (freeInter heavy heavy).1.2.1 = true := by rfl

def grayWitness : GrayMonoid := monoid W
def comparison : Biequivalence W.homBicat grayWitness.homBicat := underlyingBiequiv W

/-- The equivalence preserves the positive weight cell. -/
theorem keep_tick :
    ((comparison.invFun.mapHom2 (comparison.toFun.mapHom2 (Joint.Weight.tick M))) :
      W.Hom2 _ _).2 = 1 := by rfl

theorem test :
    (∀ F : Read W, ¬ Laws W F) ∧
    Nonempty (Biequivalence W.homBicat grayWitness.homBicat) ∧
    odd ≠ W.id₁ (foldObj W X) ∧
    (eval_comp W top midBlock).hom.1.2.1 = true ∧
    (freeInter heavy heavy).1.2.1 = true :=
  ⟨noncollapse.1, ⟨comparison⟩, real_arrow, odd_cross, inter_sign⟩

#print axioms inter_sign
#print axioms comparison
#print axioms keep_tick
#print axioms test
end Test

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

