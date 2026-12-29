import CellComparison

/-! Computations on the original Four. Equality is checked on the whole
dependent Link. No readout is used to prove equality. -/
namespace TriDHTT.CransPowers.Coherent.Wire.Six
open FreeBraid Diamond Four
set_option autoImplicit false

abbrev fModel := Bridge.fourBraidedGrayMonoid
abbrev a (u : Bool) : Step := (4,u)
abbrev b (u : Bool) : Step := (2,u)
abbrev c (u : Bool) : Step := (0,u)
abbrev I := [obj one,obj one,obj one,obj one,obj one,obj one]
abbrev h (u v : Bool) : Far (a u) (b v) := Nat.le_refl _
abbrev k (v w : Bool) : Far (b v) (c w) := Nat.le_refl _
abbrev d (u w : Bool) : Far (a u) (c w) := by unfold Far; exact Nat.le.step (Nat.le.step (Nat.le_refl _))
theorem op (u : Bool) : Opp (b u) (b (!u)) := by
  exact ⟨rfl,by cases u <;> decide⟩

def firstRoute (u v w : Bool) : Diamond.Path [a u,b v,c w] [c w,b v,a u] :=
  .next (.swap (h u v) _) (.next (.under _ (.swap (d u w) []))
    (.next (.swap (k v w) _) (.stop _)))
def secondRoute (u v w : Bool) : Diamond.Path [a u,b v,c w] [c w,b v,a u] :=
  .next (.under _ (.swap (k v w) [])) (.next (.swap (d u w) _)
    (.next (.under _ (.swap (h u v) [])) (.stop _)))

theorem cube (u v w : Bool) :
    path fModel I (firstRoute u v w) = path fModel I (secondRoute u v w) := by
  cases u <;> cases v <;> cases w <;> rfl

theorem cube_nontrivial :
    ((path fModel I (firstRoute false false false)).atTarget (i := I) rfl rfl).hom.2.1 = true := by
  rfl

def cutLeft (u w : Bool) : Diamond.Path [b u,b (!u),c w] [c w] :=
  .next (.cut (op u) _) (.stop _)
def cutLate (u w : Bool) : Diamond.Path [b u,b (!u),c w] [c w] :=
  .next (.under _ (.swap (k (!u) w) [])) (.next (.swap (k u w) _)
    (.next (.under _ (.cut (op u) [])) (.stop _)))
def cutRight (u v : Bool) : Diamond.Path [a u,b v,b (!v)] [a u] :=
  .next (.under _ (.cut (op v) [])) (.stop _)
def cutAfter (u v : Bool) : Diamond.Path [a u,b v,b (!v)] [a u] :=
  .next (.swap (h u v) _) (.next (.under _ (.swap (h u (!v)) []))
    (.next (.cut (op v) _) (.stop _)))

theorem cancel₁ (u w : Bool) : path fModel I (cutLeft u w) = path fModel I (cutLate u w) := by
  cases u <;> cases w <;> rfl
theorem cancel₂ (u v : Bool) : path fModel I (cutRight u v) = path fModel I (cutAfter u v) := by
  cases u <;> cases v <;> rfl

#print axioms cube
#print axioms cube_nontrivial
#print axioms cancel₁
#print axioms cancel₂
end TriDHTT.CransPowers.Coherent.Wire.Six
