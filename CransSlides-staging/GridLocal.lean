import GridRead
namespace TriDHTT.CransPowers.Coherent.Wire.Packed
open Bridge FreeBraid Diamond
set_option autoImplicit false

variable (A : BraidedGrayMonoid) (l : List A.Obj)
theorem opp (i : Nat) (s : Bool) : Opp (i,s) (i,!s) :=
  ⟨rfl, by change s ≠ !s; cases s <;> decide⟩

def front {a b c : Step} (h : Opp a b) (k : Far b c) (d : Far a c) : Prop :=
    edge A l (.cut h (c :: [])) =
    ((edge A l (.under a (.swap k []))).seq (edge A l (.swap d (b :: [])))).seq
      (edge A l (.under c (.cut h [])))

abbrev frontAt {i j : Nat} (h : i+2 ≤ j) (s t : Bool) :=
  front A l (a := (j,s)) (b := (j,!s)) (c := (i,t)) (opp j s) (h) (h)

theorem frontShift {i j : Nat} (h : i+2 ≤ j) (s t : Bool) (x : A.Obj) (ih : frontAt A l h s t) :
    frontAt A (x :: l) (Nat.succ_le_succ h) s t := by
  unfold frontAt front at ih ⊢
  have z := from_eq A l (some x) ih
  apply recover
  simp only [stripU,trim,pvS] at z ⊢
  erw [outer,inner] at z ⊢
  simp only [put,swUp,C_shift,S_cons] at z ⊢
  exact z

def rear {a b c : Step} (h : Far a b) (k : Opp b c) (d : Far a c) : Prop :=
    ((edge A l (.swap h (c :: []))).seq (edge A l (.under b (.swap d [])))).seq
      (edge A l (.cut k (a :: []))) = edge A l (.under a (.cut k []))

abbrev rearAt {i j : Nat} (h : i+2 ≤ j) (s t : Bool) :=
  rear A l (a := (j,s)) (b := (i,t)) (c := (i,!t)) (h) (opp i t) (h)

theorem rearShift {i j : Nat} (h : i+2 ≤ j) (s t : Bool) (x : A.Obj) (ih : rearAt A l h s t) :
    rearAt A (x :: l) (Nat.succ_le_succ h) s t := by
  unfold rearAt rear at ih ⊢
  have z := from_eq A l (some x) ih
  apply recover
  simp only [strip,trimU,pvS] at z ⊢
  erw [outer,inner] at z ⊢
  simp only [put,swUp,C_shift,S_cons] at z ⊢
  exact z

def triple {a b c : Step} (h : Far a b) (k : Far b c) (d : Far a c) : Prop :=
    ((edge A l (.swap h (c :: []))).seq (edge A l (.under b (.swap d [])))).seq
      (edge A l (.swap k (a :: []))) =
    ((edge A l (.under a (.swap k []))).seq (edge A l (.swap d (b :: [])))).seq
      (edge A l (.under c (.swap h [])))

abbrev tripleAt {i j k : Nat} (h : i+2 ≤ j) (g : j+2 ≤ k) (s t r : Bool) :=
  triple A l (a := (k,s)) (b := (j,t)) (c := (i,r)) (g) (h) (Nat.le_trans h (Nat.le_trans (Nat.le_add_right j 2) g))

theorem tripleShift {i j k : Nat} (h : i+2 ≤ j) (g : j+2 ≤ k) (s t r : Bool) (x : A.Obj) (ih : tripleAt A l h g s t r) :
    tripleAt A (x :: l) (Nat.succ_le_succ h) (Nat.succ_le_succ g) s t r := by
  unfold tripleAt triple at ih ⊢
  have z := from_eq A l (some x) ih
  apply recover
  simp only [pvS] at z ⊢
  erw [outer,inner,outer,inner,outer,inner] at z ⊢
  simp only [put,swUp,C_shift,S_cons] at z ⊢
  exact z

end TriDHTT.CransPowers.Coherent.Wire.Packed

