import CransDichotomy.WordSearch
/-! # The decision principle for uniform constructions on listed homs
No oracle is assumed. Both directions are terms, so one can also compare
mere inhabitation of the two function types. -/
namespace TriDHTT.CransPowers.Coherent
open Bridge Check GeneralWord Mark Reduction.Resolution Label Reverse WordBridge Equiv
set_option autoImplicit false

namespace Boundary
open Search TestMonoid

/-- Data-valued limited principle of omniscience. -/
def Detector := ∀ f : Nat → Bool, Decidable (∃ n, f n = true)

structure Listed (A : BraidedGrayMonoid) where
  arrows : ∀ x y, Listing (A.Hom x y)
  cells : ∀ {x y} (a b : A.Hom x y), Listing (A.Hom2 a b)

variable {A : BraidedGrayMonoid}

def effective (d : Detector) (l : Listed A) (F : Read A) : Effective A F where
  arrows := l.arrows
  cells := l.cells
  check a b s := by
    let scan (n : Nat) := match (l.cells a b).atIndex n with
      | none => false
      | some v => (F.mapHom2 v).1 == s
    cases d scan with
    | isTrue h =>
      apply isTrue
      obtain ⟨n,t⟩ := h
      unfold scan at t
      cases e : (l.cells a b).atIndex n with
      | none => rw [e] at t; contradiction
      | some u =>
        rw [e] at t
        exact ⟨u,beq_iff_eq.mp t⟩
    | isFalse h =>
      apply isFalse
      rintro ⟨u,t⟩
      obtain ⟨n,e⟩ := (l.cells a b).complete u
      exact h ⟨n,by simp [scan,e,t]⟩

private def event (f : Nat → Bool) := ∃ n, f n = true
private abbrev rel (f : Nat → Bool) := gate (event f)

private def atoms : Listing (Arr Bool) :=
  fromList [.one,.zero,.atom false,.atom true] (by
    intro a; cases a with
    | atom b => cases b <;> simp
    | _ => simp)

private def empty {Y : Type} (h : Y → False) : Listing Y :=
  ⟨fun _ => none,fun y => (h y).elim⟩

private def point {p : Prop} (h : p) : Listing (PLift p) :=
  ⟨fun _ => some ⟨h⟩,fun u => ⟨0,by cases u; rfl⟩⟩

private def atomCells (f : Nat → Bool) (a b : Bool) :
    Listing (Thin (rel f) (.atom a) (.atom b)) := by
  by_cases h : a = b
  · subst b; exact point rfl
  let t (n : Nat) : Option (Thin (rel f) (.atom a) (.atom b)) :=
    if e : f n = true then
      some ⟨congrArg Arr.atom (Quotient.sound
        (show (rel f).r a b from Or.inr ⟨n,e⟩))⟩
    else none
  refine ⟨t,?_⟩
  rintro ⟨u⟩
  have eq : Quotient.mk (rel f) a = Quotient.mk (rel f) b := Arr.atom.inj u
  have v : a = b ∨ event f := Quotient.exact eq
  obtain ⟨n,e⟩ := v.resolve_left h
  exact ⟨n,by simp [t,e]⟩

private def thinCells (f : Nat → Bool) (a b : Arr Bool) :
    Listing (Thin (rel f) a b) := by
  cases a <;> cases b
  all_goals first
    | exact point rfl
    | exact atomCells f _ _
    | exact empty (fun ⟨h⟩ => by contradiction)

def sample (f : Nat → Bool) : Listed (test (gate (∃ n, f n = true))) where
  arrows _ _ := atoms
  cells a b := thinCells f a b

#print axioms sample
#print axioms effective

/-- Uniform procedures, as opposed to a pointwise propositional assertion. -/
def SplitProcedure := ∀ {B : BraidedGrayMonoid} {R : Read B},
  Laws B R → Listed B → Split B R

def WordProcedure := ∀ {B : BraidedGrayMonoid} {R : Read B} (w : Laws B R),
  Listed B → Biequivalence B.homBicat (model w).homBicat

def BraidedProcedure := ∀ {B : BraidedGrayMonoid} {R : Read B} (w : Laws B R),
  Listed B → StandardBraidedMonoidalBiequiv B (model w).toBraidedGrayMonoid

def splitFromDetector (d : Detector) : SplitProcedure :=
  fun {_ R} _ l => Search.split (effective d l R)

def braidFromSplit (p : SplitProcedure) : BraidedProcedure :=
  fun w l => Forward.complete w (p w l)

def forget (p : BraidedProcedure) : WordProcedure :=
  fun w l => (p w l).homEquiv

def detectorFromWord (p : WordProcedure) : Detector :=
  fun f => decideGate (fromEquivalence (gate (∃ n, f n = true))
    (p (laws (gate (∃ n, f n = true))) (sample f)))

theorem split_iff_detector : Nonempty SplitProcedure ↔ Nonempty Detector :=
  ⟨fun ⟨p⟩ => ⟨detectorFromWord (forget (braidFromSplit p))⟩,
    fun ⟨d⟩ => ⟨splitFromDetector d⟩⟩

theorem word_iff_detector : Nonempty WordProcedure ↔ Nonempty Detector :=
  ⟨fun ⟨p⟩ => ⟨detectorFromWord p⟩,
    fun ⟨d⟩ => ⟨forget (braidFromSplit (splitFromDetector d))⟩⟩

theorem braided_iff_detector : Nonempty BraidedProcedure ↔ Nonempty Detector :=
  ⟨fun ⟨p⟩ => ⟨detectorFromWord (forget p)⟩,
    fun ⟨d⟩ => ⟨braidFromSplit (splitFromDetector d)⟩⟩

theorem pointwise_implies_lpo
    (h : ∀ {B : BraidedGrayMonoid} {R : Read B} (w : Laws B R), Listed B →
      Nonempty (Biequivalence B.homBicat (model w).homBicat)) (f : Nat → Bool) :
    (∃ n, f n = true) ∨ (∀ n, f n = false) := by
  have e := (word_gate (∃ n, f n = true)).mp
    (h (laws (gate (∃ n, f n = true))) (sample f))
  rcases e with t|t
  · exact Or.inl t
  · right
    intro n
    cases e : f n with
    | false => rfl
    | true => exact False.elim (t ⟨n,e⟩)

#print axioms splitFromDetector
#print axioms detectorFromWord
#print axioms split_iff_detector
#print axioms word_iff_detector
#print axioms braided_iff_detector
#print axioms pointwise_implies_lpo
end Boundary
end TriDHTT.CransPowers.Coherent

