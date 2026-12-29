import GridShort
namespace TriDHTT.CransPowers.Coherent.Wire.Packed
open Bridge FreeBraid Diamond
set_option autoImplicit false

variable (A : BraidedGrayMonoid)

theorem frontAll (l : List A.Obj) {i j : Nat} (h : i+2 ≤ j) (s t : Bool) :
    frontAt A l h s t := by
  induction i generalizing j l with
  | zero =>
    obtain _|_|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)).elim
    obtain _|⟨x,_|⟨y,l⟩⟩ := l
    · exact frontNil A h s t
    · exact frontOne A h s t x
    · exact frontZero A l j s t x y
  | succ i ih =>
    obtain _|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    cases l with
    | nil => exact frontNil A h s t
    | cons x l =>
      exact frontShift A l (Nat.le_of_succ_le_succ h) s t x
        (ih l (Nat.le_of_succ_le_succ h))

theorem rearAll (l : List A.Obj) {i j : Nat} (h : i+2 ≤ j) (s t : Bool) :
    rearAt A l h s t := by
  induction i generalizing j l with
  | zero =>
    obtain _|_|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)).elim
    obtain _|⟨x,_|⟨y,l⟩⟩ := l
    · exact rearNil A h s t
    · exact rearOne A h s t x
    · exact rearZero A l j s t x y
  | succ i ih =>
    obtain _|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    cases l with
    | nil => exact rearNil A h s t
    | cons x l =>
      exact rearShift A l (Nat.le_of_succ_le_succ h) s t x
        (ih l (Nat.le_of_succ_le_succ h))

theorem tripleAll (l : List A.Obj) {i j k : Nat} (h : i+2 ≤ j) (g : j+2 ≤ k) (s t r : Bool) :
    tripleAt A l h g s t r := by
  induction i generalizing j k l with
  | zero =>
    obtain _|_|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)).elim
    obtain _|_|k := k
    · exact (Nat.not_succ_le_zero _ g).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ g)).elim
    obtain _|⟨x,_|⟨y,l⟩⟩ := l
    · exact tripleNil A h g s t r
    · exact tripleOne A h g s t r x
    · exact tripleZero A l (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ g)) s t r x y
  | succ i ih =>
    obtain _|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    obtain _|k := k
    · exact (Nat.not_succ_le_zero _ g).elim
    cases l with
    | nil => exact tripleNil A h g s t r
    | cons x l =>
      exact tripleShift A l (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ g) s t r x
        (ih l (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ g))

#print axioms frontAll
#print axioms rearAll
#print axioms tripleAll

end TriDHTT.CransPowers.Coherent.Wire.Packed

