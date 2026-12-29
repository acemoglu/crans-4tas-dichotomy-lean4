import CransDichotomy.WordSetoid
/-! # A choice obstruction for arbitrary biequivalences to the specified word model -/
namespace TriDHTT.CransPowers.Coherent
open Bridge Check GeneralWord Mark Reduction.Resolution Label Reverse WordBridge Equiv
set_option autoImplicit false

namespace TestMonoid
variable {X : Type} (r : Setoid X)
local notation "B₀" => test r
local notation "W" => model (laws r)
local notation "D" => GrayMonoid.homBicat (BraidedGrayMonoid.toGrayMonoid (test r))
local notation "C" => GrayMonoid.homBicat (BraidedGrayMonoid.toGrayMonoid (StandardCrans4Tas.toBraidedGrayMonoid (model (laws r))))

private theorem invertible {a b : Arr X} (e : tag r (mul a b) = tag r .one) :
    b = .one := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem unit_tag {H : Pseudofunctor (D) (D)}
    (u : PseudonaturalAdjointEquiv (Pseudofunctor.id (D)) H)
    (f : (D).Hom () ()) : tag r (H.mapHom f) = tag r f := by
  have e : u.toFun.app () = Arr.one := invertible r
    (a:=u.invFun.app ()) (b:=u.toFun.app ()) (u.unit.inv.app ()).down
  have h : tag r (mul (u.toFun.app ()) f) = tag r (mul (H.mapHom f) (u.toFun.app ())) :=
    (u.toFun.natHom f).down
  erw [e,right] at h
  exact h.symm

variable (E : Biequivalence (test r).homBicat (model (laws r)).homBicat)

def liftAtom (f : (D).Hom () ()) : Arr X :=
  E.invFun.mapHom (a:=E.toFun.mapObj ()) (b:=E.toFun.mapObj ())
    (normalize r (E.toFun.mapHom f))

theorem lift_tag (f : (D).Hom () ()) : tag r (liftAtom r E f) = tag r f := by
  let a := E.toFun.mapObj ()
  let v : (C).Hom a a := E.toFun.mapHom f
  let p : (C).Hom a a := normalize r v
  let h : (C).Hom2 p v := ⟨_,realizes r (normalized r v)⟩
  exact (E.invFun.mapHom2 h).down.trans (unit_tag r E.unit f)

theorem lift_congr (a b : X) (e : r.r a b) :
    liftAtom r E (.atom a) = liftAtom r E (.atom b) := by
  let u : (D).Hom2 (a:=()) (b:=()) (Arr.atom a) (Arr.atom b) :=
    ⟨congrArg Arr.atom (Quotient.sound e)⟩
  exact congrArg (fun v : (C).Hom (E.toFun.mapObj ()) (E.toFun.mapObj ()) =>
    E.invFun.mapHom v) (constant r (E.toFun.mapHom2 u))

def fromEquivalence : Section r :=
  select r (fun x => liftAtom r E (.atom x)) (fun x => lift_tag r E (.atom x)) (lift_congr r E)

theorem equivalence_iff : Nonempty (Biequivalence (D) (C)) ↔ Nonempty (Section r) :=
  ⟨fun ⟨e⟩ => ⟨fromEquivalence r e⟩, fun ⟨s⟩ =>
    ⟨(wordBiequivalence (laws r) (toSplit r s) (compatible r s)).symm⟩⟩

theorem braided_iff :
    Nonempty (StandardBraidedMonoidalBiequiv (B₀) (W).toBraidedGrayMonoid) ↔
      Nonempty (Section r) :=
  ⟨fun ⟨e⟩ => ⟨fromEquivalence r e.homEquiv⟩,fun ⟨s⟩ =>
    ⟨braided (laws r) (toSplit r s) (compatible r s)⟩⟩

#print axioms fromEquivalence
#print axioms equivalence_iff
#print axioms braided_iff

/-- A logical test. The two atoms are identified exactly under P. -/
def gate (P : Prop) : Setoid Bool where
  r a b := a = b ∨ P
  iseqv := ⟨fun _ => .inl rfl,fun h => h.imp Eq.symm id,by
    intro a b c h k
    rcases h with e|p
    · exact k.imp (e.trans ·) id
    · exact .inr p⟩

def decideGate {P : Prop} (s : Section (gate P)) : Decidable P :=
  let q := Quotient.mk (gate P)
  if h : s.pick (q false) = s.pick (q true) then
    isTrue (by
      have e : q false = q true :=
        (s.spec _).symm.trans ((congrArg q h).trans (s.spec _))
      exact (show false = true ∨ P from Quotient.exact e).resolve_left Bool.false_ne_true)
  else
    isFalse (fun p => h (congrArg s.pick (Quotient.sound (show (gate P).r false true from .inr p))))

def gateSection {P : Prop} (d : Decidable P) : Section (gate P) := by
  cases d with
  | isTrue p =>
    refine ⟨fun _ => false,?_⟩
    intro q
    induction q using Quotient.inductionOn with
    | _ a => exact Quotient.sound (show (gate P).r false a from .inr p)
  | isFalse p =>
    let f : Quotient (gate P) → Bool :=
      Quotient.lift id (fun a b h => (show a = b ∨ P from h).resolve_right p)
    refine ⟨f,?_⟩
    intro q
    induction q using Quotient.inductionOn
    rfl

theorem gate_iff (P : Prop) : Nonempty (Section (gate P)) ↔ P ∨ ¬ P := by
  constructor
  · rintro ⟨s⟩
    cases decideGate s with
    | isTrue h => exact .inl h
    | isFalse h => exact .inr h
  · rintro (h|h)
    · exact ⟨gateSection (isTrue h)⟩
    · exact ⟨gateSection (isFalse h)⟩

theorem split_gate (P : Prop) :
    Nonempty (Split (test (gate P)) (read (gate P))) ↔ P ∨ ¬ P :=
  (split_iff _).trans (gate_iff P)

theorem word_gate (P : Prop) :
    Nonempty (Biequivalence (test (gate P)).homBicat (model (laws (gate P))).homBicat)
      ↔ P ∨ ¬ P :=
  (equivalence_iff _).trans (gate_iff P)

theorem braided_gate (P : Prop) :
    Nonempty (StandardBraidedMonoidalBiequiv (test (gate P))
      (model (laws (gate P))).toBraidedGrayMonoid) ↔ P ∨ ¬ P :=
  (braided_iff _).trans (gate_iff P)

/-- The consequence holds even when one asks only for mere existence,
    without assigning any particular forward pseudofunctor. -/
theorem word_implies_sections
    (h : ∀ {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F),
      Nonempty (Biequivalence A.homBicat (model w).homBicat)) :
    ∀ {Y : Type} (s : Setoid Y), Nonempty (Section s) :=
  fun s => (equivalence_iff s).mp (h (laws s))

theorem split_implies_em
    (h : ∀ {A : BraidedGrayMonoid} {F : Read A}, Laws A F → Nonempty (Split A F)) :
    ∀ P : Prop, P ∨ ¬ P :=
  fun P => (split_gate P).mp (h (laws (gate P)))

theorem braided_implies_em
    (h : ∀ {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F),
      Nonempty (StandardBraidedMonoidalBiequiv A (model w).toBraidedGrayMonoid)) :
    ∀ P : Prop, P ∨ ¬ P :=
  fun P => (braided_gate P).mp (h (laws (gate P)))

#print axioms decideGate
#print axioms split_gate
#print axioms word_gate
#print axioms braided_gate
#print axioms word_implies_sections
#print axioms split_implies_em
#print axioms braided_implies_em
end TestMonoid
end TriDHTT.CransPowers.Coherent

