import CransDichotomy.Dichotomy

/-!
# The exponent modulo four is an invariant of literal tensor powers

For any system with a biadditive crossing bit and the mixed sign law,
two objects with equal squares satisfy a constraint on the four bits
of their crossing matrix. On a monogenic orbit this implies that every
repetition of an odd generator has gap divisible by four, even if the
orbit has a preperiod. No sharpness, finiteness or cancellation is used.
-/

namespace TriDHTT.CransPowers.Coherent
open Bridge Check
set_option autoImplicit false
local infixr:60 " ⊕ₛ " => Bool.xor

/-- The part of scalar coherence used by the period argument. -/
structure SquareData (X : Type) (op : X → X → X) where
  r : X → X → Bool
  h : X → X → X → Bool
  j : X → X → X → Bool
  left : ∀ a b c, r (op a b) c = (r a c ⊕ₛ r b c)
  right : ∀ a b c, r a (op b c) = (r a b ⊕ₛ r a c)
  mixed : ∀ a b c d, (h a b (op c d) ⊕ₛ j a c d ⊕ₛ j b c d) =
    (j (op a b) c d ⊕ₛ h a b c ⊕ₛ h a b d ⊕ₛ (r a c && r b d))

namespace SquareData
variable {X : Type} {op : X → X → X} (s : SquareData X op)

/-- Equal squares force equality of the two row differences. -/
theorem equal_squares {x y : X} (e : op x x = op y y) :
    (s.r x x ⊕ₛ s.r x y) = (s.r y x ⊕ₛ s.r y y) := by
  have pair (a b : X) : s.r a b = (s.h a a (op b b) ⊕ₛ s.j (op a a) b b) := by
    have t := s.mixed a a b b
    rw [Bool.xor_self,Bool.xor_false,← Bool.xor_assoc (s.h a a b),
      Bool.xor_self,Bool.false_xor,Bool.and_self] at t
    rw [t,Bool.xor_comm _ (s.j (op a a) b b),← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  rw [pair x x,pair x y,pair y x,pair y y,e]
  have cancel (a b c : Bool) : ((a ⊕ₛ b) ⊕ₛ a ⊕ₛ c) = (b ⊕ₛ c) := by
    cases a <;> cases b <;> cases c <;> rfl
  rw [cancel,cancel]

/-- This also excludes an odd square root of any idempotent. -/
theorem no_odd_root {x z : X} (xx : op x x = z) (zz : op z z = z) :
    s.r x x = false := by
  have e := s.equal_squares (xx.trans zz.symm)
  have l (a : X) : s.r z a = false := by
    have t := s.left z z a
    rw [zz,Bool.xor_self] at t
    exact t
  have t := s.right x z z
  rw [zz,Bool.xor_self] at t
  rw [t,l,l,Bool.xor_false] at e
  exact e

/-- Parity is computed at powers using only additivity. -/
private theorem parity (f : Nat → Bool)
    (h : ∀ i j, f (i+j) = (f i ⊕ₛ f j)) (n : Nat) :
    f n = (decide (n%2 = 1) && f 1) := by
  have dbl (a : Nat) : f (a+a) = false := (h a a).trans (Bool.xor_self _)
  by_cases e : n%2 = 1
  · rw [decide_eq_true e,Bool.true_and]
    exact (congrArg f (show n = n/2+n/2+1 by omega)).trans
      ((h _ _).trans (by rw [dbl,Bool.false_xor]))
  · rw [decide_eq_false e,Bool.false_and]
    exact (congrArg f (show n = n/2+n/2 by omega)).trans (dbl _)

/-- A collision first forces equal parities. Its midpoint is integral
and has the same square as the first endpoint. The four-entry test then
forces equal parity of the midpoint and the endpoint as well. -/
theorem mod_four (v : Nat → X) (mul : ∀ m n, op (v m) (v n) = v (m+n))
    (odd : s.r (v 1) (v 1) = true) {m n : Nat} (eq : v m = v n) :
    m%4 = n%4 := by
  have bit (i j : Nat) : s.r (v i) (v j) = (decide (i%2 = 1) && decide (j%2 = 1)) := by
    have a := parity (fun u => s.r (v u) (v j))
      (fun x y => by rw [← mul,s.left]) i
    have b := parity (fun u => s.r (v 1) (v u))
      (fun x y => by rw [← mul,s.right]) j
    rw [a,b,odd,Bool.and_true]
  have p := congrArg (fun x => s.r x (v 1)) eq
  change s.r (v m) (v 1) = s.r (v n) (v 1) at p
  rw [bit,bit,decide_eq_true (show 1%2 = 1 by rfl),Bool.and_true,Bool.and_true] at p
  have same : m%2 = n%2 := by
    by_cases e : m%2 = 1
    · rw [decide_eq_true e] at p
      exact e.trans (of_decide_eq_true p.symm).symm
    · rw [decide_eq_false e] at p
      have u : ¬ n%2 = 1 := of_decide_eq_false p.symm
      omega
  let t := (m+n)/2
  have e : op (v m) (v m) = op (v t) (v t) := by
    calc
      _ = op (v m) (v n) := congrArg (op (v m)) eq
      _ = v (m+n) := mul _ _
      _ = v (t+t) := congrArg v (by unfold t; omega)
      _ = _ := (mul _ _).symm
  have mid := s.equal_squares e
  rw [bit,bit,bit,bit] at mid
  by_cases a : m%2 = 1 <;> by_cases b : t%2 = 1 <;> simp [a,b] at mid <;> unfold t at * <;> omega

end SquareData


section
variable {A : BraidedGrayMonoid} {F : Read A}

private theorem addBit {x y z} (g : A.Hom y z) (f : A.Hom x y) :
    F.mapHom (A.comp₁ g f) = (F.mapHom g ⊕ₛ F.mapHom f) :=
  (F.mapCompHom g f).2.symm

private theorem castBit {x y : A.Obj} (e : x = y) :
    F.mapHom (A.eqToHom₁ e) = false := by
  cases e
  exact (F.mapIdHom x).2.symm

/-- Minimal readout hypotheses required for the modulo-4 period obstruction:
whiskering invariance on 1-cells and the mixed four-object sign equation.
Crucially, `Coordinates.faithful` (`|Hom2| ≤ 2`) is NOT required. -/
structure MixedReadout (A : BraidedGrayMonoid) (F : Read A) : Prop where
  left : ∀ x {y z} (f : A.Hom y z), F.mapHom (A.whiskerL x f) = F.mapHom f
  right : ∀ {y z} (f : A.Hom y z) x, F.mapHom (A.whiskerR f x) = F.mapHom f
  mixed : ∀ a b c d,
    splitL A F a b (A.tensor c d) ⊕ₛ splitR A F a c d ⊕ₛ splitR A F b c d =
      splitR A F (A.tensor a b) c d ⊕ₛ
        splitL A F a b c ⊕ₛ splitL A F a b d ⊕ₛ (F.mapHom (A.R a c) && F.mapHom (A.R b d))

theorem mixedReadoutOfLaws {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F) :
    MixedReadout A F :=
  ⟨w.left, w.right, fun a b c d => (w.blocks a b c d).2.2⟩

/-- Extract biadditivity from the actual invertible split cells, without assuming
`Coordinates.faithful`. -/
def squareDataOf (w : MixedReadout A F) : SquareData A.Obj A.tensor where
  r x y := F.mapHom (A.R x y)
  h := splitL A F
  j := splitR A F
  left a b c := by
    have h : F.mapHom (A.R (A.tensor a b) c) = F.mapHom (A.splitFirst A.R a b c) :=
      (F.mapHom2 (A.hex₁ a b c).hom).2
    rw [h]
    simp only [GrayMonoid.splitFirst,addBit (A := A) (F := F),castBit (A := A) (F := F),
      w.right,w.left,Bool.false_xor,Bool.xor_false]
  right a b c := by
    have h : F.mapHom (A.R a (A.tensor b c)) = F.mapHom (A.splitSecond A.R a b c) :=
      (F.mapHom2 (A.hex₂ a b c).hom).2
    rw [h]
    simp only [GrayMonoid.splitSecond,addBit (A := A) (F := F),castBit (A := A) (F := F),
      w.right,w.left,Bool.false_xor,Bool.xor_false]
    exact Bool.xor_comm _ _
  mixed := w.mixed

/-- Backward-compatible wrapper extracting `SquareData` from `Laws A F`. -/
def squareData (w : Laws A F) : SquareData A.Obj A.tensor :=
  squareDataOf (mixedReadoutOfLaws w)

def powers (A : BraidedGrayMonoid) (x : A.Obj) : Nat → A.Obj
  | 0 => A.unit
  | n+1 => A.tensor (powers A x n) x

theorem powers_add (x : A.Obj) (m n : Nat) :
    A.tensor (powers A x m) (powers A x n) = powers A x (m+n) := by
  induction n with
  | zero => exact A.G.comp₁_id _
  | succ n ih =>
    exact (A.G.assoc₁ (powers A x m) (powers A x n) x).symm.trans (congrArg (fun y => A.tensor y x) ih)

/-- The exponent class mod 4 survives every literal equality, including
in non-sharp models and models with arbitrary (unfaithful) `Hom2` sets.
It need not survive equivalence of objects. -/
theorem exponent_mod_four_of (w : MixedReadout A F) (x : A.Obj)
    (odd : F.mapHom (A.R x x) = true) {m n : Nat}
    (e : powers A x m = powers A x n) : m%4 = n%4 := by
  apply (squareDataOf w).mod_four (powers A x) (powers_add x) _ e
  have one : powers A x 1 = x := A.G.id_comp₁ x
  rw [one]
  exact odd

theorem gap_divisible_of (w : MixedReadout A F) (x : A.Obj)
    (odd : F.mapHom (A.R x x) = true) {m d : Nat}
    (e : powers A x m = powers A x (m+d)) : 4 ∣ d := by
  have eq := exponent_mod_four_of w x odd e
  omega

/-- In particular, there are at least four literal objects on the orbit. -/
theorem four_distinct_of (w : MixedReadout A F) (x : A.Obj) (odd : F.mapHom (A.R x x) = true)
    (i j : Fin 4) (e : powers A x i.val = powers A x j.val) : i = j := by
  have a := exponent_mod_four_of w x odd e
  rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at a
  exact Fin.ext a

/-- Backward-compatible specialization of `exponent_mod_four_of` to `Laws A F`. -/
theorem exponent_mod_four (w : Laws A F) (x : A.Obj)
    (odd : F.mapHom (A.R x x) = true) {m n : Nat}
    (e : powers A x m = powers A x n) : m%4 = n%4 :=
  exponent_mod_four_of (mixedReadoutOfLaws w) x odd e

theorem gap_divisible (w : Laws A F) (x : A.Obj)
    (odd : F.mapHom (A.R x x) = true) {m d : Nat}
    (e : powers A x m = powers A x (m+d)) : 4 ∣ d :=
  gap_divisible_of (mixedReadoutOfLaws w) x odd e

theorem four_distinct (w : Laws A F) (x : A.Obj) (odd : F.mapHom (A.R x x) = true)
    (i j : Fin 4) (e : powers A x i.val = powers A x j.val) : i = j :=
  four_distinct_of (mixedReadoutOfLaws w) x odd i j e

end

/-- Optimality at modulus 4. Period 4 really occurs, even though the
sharp presentation over the same target has no period. -/
theorem optimal :
    let A := target 2 (by decide)
    let x := generator 2 (by decide)
    powers A x 0 = powers A x 4 ∧
    (∀ m d, powers A x m = powers A x (m+d) → 4 ∣ d) ∧
    Dichotomy A (CyclicFamily.cyclicEvenKoszul 2 (by decide)) x := by
  refine ⟨Fin.ext rfl,?_,four_dichotomy⟩
  exact fun _ _ e => gap_divisible (targetLaws 2 (by decide) rfl)
    (generator 2 (by decide)) rfl e

#print axioms SquareData.equal_squares
#print axioms SquareData.no_odd_root
#print axioms SquareData.mod_four
#print axioms squareData
#print axioms exponent_mod_four
#print axioms gap_divisible
#print axioms four_distinct
#print axioms optimal

end TriDHTT.CransPowers.Coherent


