import MixBiequiv
import GridWitness
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

namespace Test
open Wire Wire.Packed.Example Check

abbrev X := Six.I
abbrev W := weighted

/-- No map to the Boolean sign model can reflect all parallel cells. -/
theorem impossible (F : Read W) (faith :
    ∀ {x y} {u v : W.Hom x y} {s t : W.Hom2 u v},
    (F.mapHom2 s).1 = (F.mapHom2 t).1 → s = t) : False := by
  let t := Joint.Weight.tick M
  have h : W.vcomp t t = W.id₂ (W.id₁ W.unit) := by
    apply faith
    exact (congrArg Subtype.val (F.map_vcomp t t)).trans
      ((Bool.xor_self _).trans (congrArg Subtype.val (F.map_id₂ _)).symm)
  have k : (2 : Nat) = 0 := congrArg Prod.snd h
  contradiction

def odd : W.Hom (foldObj W X) (foldObj W X) := ⟨⟨rfl⟩,true⟩

theorem real_arrow : odd ≠ W.id₁ (foldObj W X) := by
  intro e
  exact Bool.false_ne_true (congrArg (fun v : W.Hom _ _ => v.2) e.symm)

def top : Hom1 W X X := .step (lo false) odd (.pure (hi false))
def midBlock : Hom1 W X X := .step (mid false) odd (.pure (hi false))
def bottom : Hom1 W X X := .step (mid false) odd (.pure (lo true))

theorem odd_cross : (eval_comp W top midBlock).hom.1.2.1 = true := by rfl

theorem diagram :
    V (H (mu W top midBlock) (I (eval W bottom))) (mu W (comp1 W top midBlock) bottom) =
    V (H (I (eval W top)) (mu W midBlock bottom)) (mu W top (comp1 W midBlock bottom)) :=
  mixed W top midBlock bottom

def witness : Biequivalence W.homBicat (B W) := homBiequiv W

theorem noncollapse : (∀ F : Read W, ¬ Laws W F) ∧ Nonempty (Biequivalence W.homBicat (B W)) ∧
    odd ≠ W.id₁ (foldObj W X) ∧ (eval_comp W top midBlock).hom.1.2.1 = true :=
  ⟨fun F w => impossible F w.faithful, ⟨witness⟩,real_arrow,odd_cross⟩

#print axioms impossible
#print axioms odd_cross
#print axioms diagram
#print axioms witness
#print axioms noncollapse
end Test

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

