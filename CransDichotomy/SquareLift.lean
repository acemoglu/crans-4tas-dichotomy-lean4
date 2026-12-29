import CransDichotomy.Period

/-!
# A global mod-four lift from an equal-square pair

For x*x = y*y the difference of the two rows of r is a parity character.
Its lift uses the two diagonal hexagon values and a quadratic correction.
There is no commutativity, cancellation, unit, or associativity hypothesis.
-/
namespace TriDHTT.CransPowers.Coherent.SquareData
open Four
set_option autoImplicit false
local infixr:60 " ⊕ₛ " => Bool.xor
private theorem twice (x y : Bool) : (x ⊕ₛ x ⊕ₛ y) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

local macro "bits" : tactic => `(tactic|
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, twice, Bool.xor_self,
    Bool.xor_false, Bool.false_xor, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true])


variable {X : Type} {op : X → X → X} (s : SquareData X op)

/-- Transpose the matrix and exchange the two splittings. -/
def transpose : SquareData X op where
  r a b := s.r b a
  h a b z := s.j z a b
  j z a b := s.h a b z
  left a b c := s.right c a b
  right a b c := s.left b c a
  mixed a b c d := by
    have e := s.mixed c d a b
    have t := congrArg (fun b' => b' ⊕ₛ (s.r c a && s.r d b)) e
    simp only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at t
    exact t.symm

def lift (x y a : X) : Z :=
  (s.r x a ⊕ₛ s.r y a, s.h x x a ⊕ₛ s.h y y a ⊕ₛ (s.r x a && s.r y a))

private theorem carry (p q u v : Bool) :
    ((p && u) ⊕ₛ (q && v) ⊕ₛ ((p ⊕ₛ u) && (q ⊕ₛ v))) =
      ((p && q) ⊕ₛ (u && v) ⊕ₛ ((p ⊕ₛ q) && (u ⊕ₛ v))) := by
  cases p <;> cases q <;> cases u <;> cases v <;> rfl

theorem lift_add {x y : X} (same : op x x = op y y) (a b : X) :
    s.lift x y (op a b) = add (s.lift x y a) (s.lift x y b) := by
  have diag (z : X) : s.h z z (op a b) =
      (s.j (op z z) a b ⊕ₛ s.h z z a ⊕ₛ s.h z z b ⊕ₛ (s.r z a && s.r z b)) := by
    have e := s.mixed z z a b
    rw [Bool.xor_self,Bool.xor_false] at e
    exact e
  unfold lift add
  simp only [s.right,diag,same]
  apply Prod.ext
  · dsimp
    bits
  · dsimp
    have e := carry (s.r x a) (s.r y a) (s.r x b) (s.r y b)
    have m : ((s.r x a ⊕ₛ s.r x b) && (s.r y a ⊕ₛ s.r y b)) =
        ((s.r x a && s.r x b) ⊕ₛ (s.r y a && s.r y b) ⊕ₛ
         (s.r x a && s.r y a) ⊕ₛ (s.r x b && s.r y b) ⊕ₛ
         ((s.r x a ⊕ₛ s.r y a) && (s.r x b ⊕ₛ s.r y b))) := by
      rw [← e]
      bits
    rw [m]
    bits

theorem column_lift {x y : X} (same : op x x = op y y) :
    ∃ f : X → Z, (∀ a, (f a).1 = (s.r a x ⊕ₛ s.r a y)) ∧
      ∀ a b, f (op a b) = add (f a) (f b) :=
  ⟨s.transpose.lift x y,fun _ => rfl,s.transpose.lift_add same⟩


/-- A parity character in the first variable and a mod-four character
in the second suffice to construct mixed scalar data. -/
def product (op : X → X → X) (p : X → Bool) (q : X → Z)
    (hp : ∀ a b, p (op a b) = (p a ⊕ₛ p b))
    (hq : ∀ a b, q (op a b) = add (q a) (q b)) : SquareData X op where
  r a b := p a && (q b).1
  h a b c := p a && p b && (q c).2
  j _ _ _ := false
  left a b c := by rw [hp]; cases (q c).1 <;> simp
  right a b c := by rw [hq]; cases p a <;> simp [add]
  mixed a b c d := by
    rw [hq]
    cases p a <;> cases p b <;> simp [add]

/-- A periodic orbit can be detected from outside: its own self-crossing
may be even. It suffices that two equal-square rows disagree on it. -/
theorem external_period {x y : X} (same : op x x = op y y)
    (v : Nat → X) (mul : ∀ m n, op (v m) (v n) = v (m+n))
    (different : s.r x (v 1) ≠ s.r y (v 1)) {m n : Nat} (e : v m = v n) :
    m%4 = n%4 := by
  let q := s.lift x y
  have hq := s.lift_add same
  have hp (a b : X) : (q (op a b)).1 = ((q a).1 ⊕ₛ (q b).1) :=
    congrArg Prod.fst (hq a b)
  have odd : (q (v 1)).1 = true := by
    change (s.r x (v 1) ⊕ₛ s.r y (v 1)) = true
    revert different
    cases s.r x (v 1) <;> cases s.r y (v 1) <;> simp
  apply (product op (fun a => (q a).1) q hp hq).mod_four v mul _ e
  change ((q (v 1)).1 && (q (v 1)).1) = true
  rw [odd]; rfl

namespace Example
abbrev Carrier := Bool × Z
def mul (a b : Carrier) : Carrier := (a.1 ⊕ₛ b.1, add a.2 b.2)
def test := product mul Prod.fst Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
def x : Carrier := (true,zero)
def y : Carrier := (false,zero)
def v (n : Nat) : Carrier := (false,color n)

/-- The generator has even self-crossing. The external witness recovers
both bits of its mod-four orbit, including the nonzero high bit. -/
theorem sharp_external :
    mul x x = mul y y ∧ test.r (v 1) (v 1) = false ∧
    test.r x (v 1) ≠ test.r y (v 1) ∧
    (∀ n, test.lift x y (v n) = color n) ∧
    v 0 = v 4 ∧ ∀ m n, v m = v n → m%4 = n%4 := by
  refine ⟨rfl,rfl,(Ne.symm Bool.false_ne_true),?_,rfl,?_⟩
  · intro n
    change ((true && (color n).1) ⊕ₛ (false && (color n).1),
      (true && true && (color n).2) ⊕ₛ (false && false && (color n).2) ⊕ₛ
      ((true && (color n).1) && (false && (color n).1))) = color n
    simp
  · intro m n e
    exact test.external_period (x:=x) (y:=y) rfl v
      (fun a b => congrArg (fun z => (false,z)) (color_add a b))
      (Ne.symm Bool.false_ne_true) e
end Example



/-- Exact criterion for a rank-one matrix whose first factor
separates an equal-square pair. Only the mixed diagram is classified. -/
theorem rank_one_iff (p q : X → Bool)
    (hp : ∀ a b, p (op a b) = (p a ⊕ₛ p b))
    {x y : X} (same : op x x = op y y) (px : p x = true) (py : p y = false) :
    (∃ u : SquareData X op, ∀ a b, u.r a b = (p a && q b)) ↔
    (∃ f : X → Z, (∀ a, (f a).1 = q a) ∧ ∀ a b, f (op a b) = add (f a) (f b)) := by
  constructor
  · rintro ⟨u,e⟩
    refine ⟨u.lift x y,?_,u.lift_add same⟩
    intro a
    simp [lift,e,px,py]
  · rintro ⟨f,e,mul⟩
    exact ⟨product op p f hp mul,fun a b => congrArg (fun t => p a && t) (e b)⟩

/-- Actual coherent cyclic target at modulus four. -/
theorem four_lift :
    let u := squareData (targetLaws 2 (by decide) rfl)
    let A := target 2 (by decide)
    let x := generator 2 (by decide)
    let y := A.tensor x (A.tensor x x)
    A.tensor x x = A.tensor y y ∧ u.r x x = true ∧
    ∀ a b, u.lift x y (A.tensor a b) = add (u.lift x y a) (u.lift x y b) := by
  refine ⟨Fin.ext rfl,rfl,?_⟩
  exact (squareData (targetLaws 2 (by decide) rfl)).lift_add (Fin.ext rfl)

#print axioms lift_add
#print axioms column_lift
#print axioms product
#print axioms external_period
#print axioms Example.sharp_external
#print axioms rank_one_iff
#print axioms four_lift
end TriDHTT.CransPowers.Coherent.SquareData

