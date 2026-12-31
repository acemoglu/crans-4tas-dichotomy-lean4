import Miranda3125.Truncation
import Miranda3125.Reflection
import Miranda3125.ArtinClasses
import Miranda3125.CransTargetCheck

/-! A sharp resolution of the algebraic braid bigroupoid of Example 3.1.25.
The source here is presented by words. No comparison with a topological
fundamental bigroupoid is postulated. -/
namespace Miranda3125
open TriDHTT.CransPowers.Coherent.FreeBraid
set_option autoImplicit false
open TriDHTT TriDHTT.CransPowers TriDHTT.CransPowers.Bridge
open TriDHTT.CransPowers.Adjoint
open TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full

open OutputCheck

open Transport

variable {n : Nat}
def resolution : Σ C : FullCrans4Tas, NaturalTwoSided full C :=
  natural_sharp_resolution full

abbrev C := resolution.1
abbrev E := resolution.2.into.toComparison.homEquiv

def Linked (f g : Arrow n n) : Prop :=
  Nonempty (C.Hom2 (E.toFun.mapHom f) (E.toFun.mapHom g))

theorem sharpClassification (f g : Arrow n n) : Linked f g ↔ cls f = cls g := by
  rw [exactClass]
  exact ⟨fun ⟨p⟩ => ⟨pullCell E p⟩, fun ⟨p⟩ => ⟨E.toFun.mapHom2 p⟩⟩

theorem sharpPowers (a b : Nat) : Linked (powers a) (powers b) ↔ a = b := by
  rw [sharpClassification, exactClass]
  exact ⟨powersDistinct, fun h => by cases h; exact ⟨⟨.refl _⟩⟩⟩

theorem sharpNoncommuting : ¬ Linked (mul s0 s1) (mul s1 s0) :=
  fun h => noncommuting (exactClass.mp ((sharpClassification _ _).mp h))

theorem sharpYangBaxter : Linked (mul s0 (mul s1 s0)) (mul s1 (mul s0 s1)) :=
  (sharpClassification _ _).mpr (exactClass.mpr yangBaxter.2)

def one : full.Obj := (1 : Nat)

theorem powerWord (k : Nat) : braidPower full.toBraided one k = powers k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change mul (cross 1 1) (braidPower full.toBraided one k) = _
    rw [ih]
    rfl

theorem actualPowers {D : Braided} (e : Comparison full.toBraided D) (m k : Nat) :
    Nonempty (D.Hom2 (braidPower D (e.F.mapObj one) m)
      (braidPower D (e.F.mapObj one) k)) ↔ m = k := by
  constructor
  · rintro ⟨p⟩
    apply powersDistinct
    rw [← powerWord m, ← powerWord k]
    exact ⟨reflectPowers e one p⟩
  · intro h; cases h; exact ⟨D.id₂ _⟩

def generator : C.Obj := E.toFun.mapObj one

theorem sharpActualPowers (m k : Nat) :
    Nonempty (C.Hom2 (braidPower C.toBraided generator m)
      (braidPower C.toBraided generator k)) ↔ m = k :=
  actualPowers resolution.2.into.toComparison m k

theorem sharpNotSymmetric :
    ¬ Nonempty (C.Hom2 (C.comp₁ (C.R generator generator) (C.R generator generator))
        (C.id₁ (C.tensor generator generator))) := by
  rintro ⟨p⟩
  have q := C.whiskerL₁ (C.R generator generator)
    (C.eqToHom₂ (C.hom2Cat.comp₁_id (C.R generator generator)))
  exact Nat.noConfusion ((sharpActualPowers 2 0).mp ⟨C.vcomp p q⟩)

theorem inputNotSharp : ¬ Crans51 full.toBraided := by
  intro h
  obtain ⟨f,e,_⟩ := h.1 one one
  exact notStrict ⟨f,e⟩

/-- A test of the local discreteness hypothesis discussed for MO 513751.
The source already has a non-identity Reidemeister III cell. The two-sided
resolution retains its distinct braid classes. -/
theorem nonDiscreteResolution :
    (∃ (x y : full.Obj) (f g : full.Hom x y) (p : full.Hom2 f g),
      f ≠ g ∧ ¬ full.hom2Cat.IsEqToHom₂ p) ∧
    ¬ Crans51 full.toBraided ∧
    Crans51 C.toBraided ∧ CanonicalAdj C ∧ Nonempty (NaturalTwoSided full C) := by
  obtain ⟨ne, ⟨p⟩⟩ := yangBaxter
  refine ⟨⟨(3 : Nat), (3 : Nat), mul s0 (mul s1 s0), mul s1 (mul s0 s1), p, ne, ?_⟩,
    inputNotSharp, crans51_of_full C, constructed_adj full, ⟨resolution.2⟩⟩
  rintro ⟨e, _⟩
  exact ne e

/-- The proposed nonexistence statement restricted to this algebraic model. -/
def AlgebraicNoGo : Prop := ∀ D : FullCrans4Tas, Crans51 D.toBraided →
  CanonicalAdj D → ¬ Nonempty (NaturalTwoSided full D)

theorem miranda_algebraic_refutation : ¬ AlgebraicNoGo :=
  fun h => h C (crans51_of_full C) (constructed_adj full) ⟨resolution.2⟩

/-! A second route, using local thinness as in Gurski, Corollary 24.
This one has a locally discrete target and propositional local surjectivity.
The two-sided construction above does not choose quotient representatives. -/
namespace Ordinary
open Truncation

theorem locallyThin : ThinGroupoids braid.homBicat where
  unique := thin
  reverse p := ⟨⟨p.rel.symm⟩⟩

abbrev target := sharp (A := braid) locallyThin
abbrev proj {x y : Nat} (f : Arrow x y) : target.Hom x y := q locallyThin f

theorem ordinaryProjection : ProjectionLaws (A := braid) locallyThin :=
  projection_laws _

def toGroup : target.Hom n n → GroupAt n :=
  Quotient.lift (fun f : Arrow n n => cls f) (fun _ _ p => exactClass.mpr p)
def ofGroup : GroupAt n → target.Hom n n :=
  Quotient.lift (fun f : Arrow n n => proj f) (fun _ _ p => sound locallyThin ⟨p⟩)

theorem groupIdentification :
    (∀ u : GroupAt n, toGroup (ofGroup u) = u) ∧
    (∀ u : target.Hom n n, ofGroup (toGroup (n := n) u) = u) ∧
    (∀ u v : GroupAt n, ofGroup (product u v) = target.comp₁ (ofGroup u) (ofGroup v)) ∧
    (∀ a b : Nat, target.R a b = proj (cross a b)) := by
  refine ⟨?_, ?_, ?_, fun _ _ => rfl⟩
  · intro u; induction u using Quotient.inductionOn; rfl
  · intro u; change Q locallyThin n n at u; induction u using Quotient.inductionOn; rfl
  · intro u v
    induction u using Quotient.inductionOn
    induction v using Quotient.inductionOn
    rfl

theorem strictYangBaxter :
    target.comp₁ (proj s0) (target.comp₁ (proj s1) (proj s0)) =
    target.comp₁ (proj s1) (target.comp₁ (proj s0) (proj s1)) := by
  obtain ⟨p⟩ := yangBaxter.2
  exact sound locallyThin p

theorem ordinaryNotSymmetric :
    target.comp₁ (target.R one one) (target.R one one) ≠ target.id₁ (target.tensor one one) := by
  intro h
  have eq : proj (mul (cross 1 1) (cross 1 1)) = proj (ident 2) := h
  exact notSymmetric (Quotient.exact eq)

#print axioms ordinaryProjection
#print axioms groupIdentification
#print axioms strictYangBaxter
#print axioms ordinaryNotSymmetric
end Ordinary

#print axioms resolution
#print axioms inputNotSharp
#print axioms nonDiscreteResolution
#print axioms sharpClassification
#print axioms sharpPowers
#print axioms sharpNoncommuting
#print axioms sharpYangBaxter
#print axioms actualPowers
#print axioms sharpActualPowers
#print axioms sharpNotSymmetric
#print axioms miranda_algebraic_refutation

end Miranda3125
