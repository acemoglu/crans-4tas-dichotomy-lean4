import CransDichotomy.WordResolution

/-!
# Transporting the six naturality equations and the braid equation

All slides below are signs in the target readout with explicitly given
word boundaries. There is no assumption that the arrow preserves length.
This does not construct a new Gray-category.
-/
namespace TriDHTT.CransPowers.Coherent.Word
open Bridge Check
set_option autoImplicit false
local infixr:60 " ⊕ₛ " => Bool.xor
private theorem twice (x y : Bool) : (x ⊕ₛ x ⊕ₛ y) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

local macro "bits" : tactic => `(tactic|
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, twice, Bool.xor_self,
    Bool.xor_false, Bool.false_xor, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true])


variable {X : Type} (s : Data X)

def L (x x' y : List X) (u : Bool) := u ⊕ₛ beta s x y ⊕ₛ beta s x' y
def R (x y y' : List X) (u : Bool) := u ⊕ₛ beta s x y ⊕ₛ beta s x y'

theorem first_coord (a b c : List X) : fst (entry s) a b c =
    (s.h a b c ⊕ₛ beta s (a++b) c ⊕ₛ beta s a c ⊕ₛ beta s b c) := by
  rw [beta_first]
  unfold H
  change (canonical (entry s)).h a b c = _
  bits

theorem second_coord (a b c : List X) : snd (entry s) a b c =
    (s.j a b c ⊕ₛ beta s a (b++c) ⊕ₛ beta s a b ⊕ₛ beta s a c) := by
  rw [beta_second]
  unfold J
  change (canonical (entry s)).j a b c = _
  bits

theorem correction_unit (a : List X) : beta s [] a = false ∧ beta s a [] = false := by
  have e := beta_second s a [] []
  simp only [List.nil_append,J,s.jl,(canonical (entry s)).jl,Bool.xor_false,Bool.xor_self] at e
  exact ⟨rfl,e⟩

private theorem head {a b c d : Bool} (e : (a ⊕ₛ b ⊕ₛ c) = d) :
    a = (d ⊕ₛ b ⊕ₛ c) := by
  rw [← e]
  bits

private theorem axisOne {a b c d e : Bool} (eq : (a ⊕ₛ b ⊕ₛ c) = (d ⊕ₛ e))
    (p q i j k : Bool) :
    ((a ⊕ₛ p ⊕ₛ q) ⊕ₛ (b ⊕ₛ p ⊕ₛ i ⊕ₛ k) ⊕ₛ (c ⊕ₛ q ⊕ₛ j ⊕ₛ k)) =
      ((d ⊕ₛ i ⊕ₛ j) ⊕ₛ e) := by
  rw [head eq]
  bits

private theorem axisTwo {a b c d e : Bool} (eq : (a ⊕ₛ b ⊕ₛ c) = (d ⊕ₛ e))
    (p q i j k : Bool) :
    ((a ⊕ₛ p ⊕ₛ q) ⊕ₛ (b ⊕ₛ p ⊕ₛ k ⊕ₛ i) ⊕ₛ (c ⊕ₛ q ⊕ₛ k ⊕ₛ j)) =
      ((d ⊕ₛ i ⊕ₛ j) ⊕ₛ e) := by
  rw [head eq]
  bits

private theorem axisThree {a b c d e : Bool} (eq : (a ⊕ₛ b ⊕ₛ c) = (d ⊕ₛ e))
    (p q i j k M : Bool) :
    ((a ⊕ₛ p ⊕ₛ q) ⊕ₛ (b ⊕ₛ p ⊕ₛ i ⊕ₛ k) ⊕ₛ (c ⊕ₛ q ⊕ₛ j ⊕ₛ M)) =
      ((d ⊕ₛ i ⊕ₛ j) ⊕ₛ (e ⊕ₛ k ⊕ₛ M)) := by
  rw [head eq]
  bits

private theorem braidMove {a b c d e g : Bool} (eq : (a ⊕ₛ b ⊕ₛ c) = (d ⊕ₛ e ⊕ₛ g))
    (p q i j k m n t : Bool) :
    ((a ⊕ₛ p ⊕ₛ i ⊕ₛ j) ⊕ₛ (b ⊕ₛ p ⊕ₛ q) ⊕ₛ (c ⊕ₛ q ⊕ₛ j ⊕ₛ i)) =
    ((d ⊕ₛ k ⊕ₛ n ⊕ₛ t) ⊕ₛ (e ⊕ₛ k ⊕ₛ m) ⊕ₛ (g ⊕ₛ m ⊕ₛ t ⊕ₛ n)) := by
  rw [head eq]
  bits

section
variable {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F) (f : X → A.Obj)
local notation "V" => read (A:=A) f
local notation "T" => pull w f
local notation "D" => fst (entry (T))
local notation "K" => snd (entry (T))
local notation "P" => L (T)
local notation "Q" => R (T)
local notation "l" => slideL A F
local notation "q" => slideR A F
local notation "r" => SquareData.r (Data.toSquareData (canonical (entry (T))))

theorem word_axes {x x' : List X} (u : A.Hom (V x) (V x')) (y z : List X) :
    ((P (x++y) (x'++y) z (l (A.whiskerR u (V y)) (V z)) ⊕ₛ D x y z ⊕ₛ D x' y z) =
      (P x x' z (l u (V z)) ⊕ₛ (F.mapHom u && r y z))) ∧
    ((P (y++x) (y++x') z (l (A.whiskerL (V y) u) (V z)) ⊕ₛ D y x z ⊕ₛ D y x' z) =
      (P x x' z (l u (V z)) ⊕ₛ (r y z && F.mapHom u))) ∧
    ((Q (y++z) x x' (q (V (y++z)) u) ⊕ₛ D y z x ⊕ₛ D y z x') =
      (Q y x x' (q (V y) u) ⊕ₛ Q z x x' (q (V z) u))) ∧
    ((Q z (x++y) (x'++y) (q (V z) (A.whiskerR u (V y))) ⊕ₛ K z x y ⊕ₛ K z x' y) =
      (Q z x x' (q (V z) u) ⊕ₛ (F.mapHom u && r z y))) ∧
    ((Q z (y++x) (y++x') (q (V z) (A.whiskerL (V y) u)) ⊕ₛ K z y x ⊕ₛ K z y x') =
      (Q z x x' (q (V z) u) ⊕ₛ (r z y && F.mapHom u))) ∧
    ((P x x' (y++z) (l u (V (y++z))) ⊕ₛ K x y z ⊕ₛ K x' y z) =
      (P x x' y (l u (V y)) ⊕ₛ P x x' z (l u (V z)))) := by
  obtain ⟨a,b,c,d,e,g⟩ := w.axes u (V y) (V z)
  simp only [L,R,first_coord,second_coord,recover,read_append]
  exact ⟨axisOne a _ _ _ _ _,axisTwo b _ _ _ _ _,axisThree c _ _ _ _ _ _,
    axisOne d _ _ _ _ _,axisTwo e _ _ _ _ _,axisThree g _ _ _ _ _ _⟩

theorem word_braid (x y z : List X) :
    (D x y z ⊕ₛ P (x++y) (y++x) z (l (A.R (V x) (V y)) (V z)) ⊕ₛ D y x z) =
    (K x y z ⊕ₛ Q x (y++z) (z++y) (q (V x) (A.R (V y) (V z))) ⊕ₛ K x z y) := by
  have e := w.braid (V x) (V y) (V z)
  simp only [L,R,first_coord,second_coord]
  exact braidMove e _ _ _ _ _ _ _ _
end

section
private abbrev four := target 2 (by decide)
private abbrev sign : Read four := targetRead 2 (by decide)
private abbrev ok : Laws four sign := targetLaws 2 (by decide) rfl
private abbrev letter (_ : Unit) : four.Obj := generator 2 (by decide)
private abbrev z := [()]
private abbrev obj (a : List Unit) := read (A:=four) letter a
private abbrev dat := pull ok letter
private abbrev cross : four.Hom (obj (z++z)) (obj (z++z)) := four.R (obj z) (obj z)

/-- On the odd crossing the right padding of a slide changes its sign. -/
theorem four_slide :
    sign.mapHom cross = true ∧
    L dat (z++z) (z++z) z (slideL four sign cross (obj z)) = false ∧
    L dat ((z++z)++z) ((z++z)++z) z
      (slideL four sign (four.whiskerR cross (obj z)) (obj z)) = true ∧
    (fst (entry dat) z z z ⊕ₛ L dat (z++z) (z++z) z (slideL four sign cross (obj z)) ⊕ₛ
      fst (entry dat) z z z) =
    (snd (entry dat) z z z ⊕ₛ R dat z (z++z) (z++z) (slideR four sign (obj z) cross) ⊕ₛ
      snd (entry dat) z z z) := by
  refine ⟨rfl,rfl,?_,word_braid ok letter z z z⟩
  have a := (word_axes ok letter (x:=z++z) (x':=z++z) cross z z).1
  rw [Bool.xor_self,Bool.xor_false] at a
  exact a.trans rfl
end

#print axioms first_coord
#print axioms second_coord
#print axioms correction_unit
#print axioms word_axes
#print axioms word_braid
#print axioms four_slide
end TriDHTT.CransPowers.Coherent.Word
