import SlideWitness
import SlideInclusion
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}


/-- Both orientations of the repository's braided comparison, on the
same sharp object, with the same underlying two pseudofunctors. -/
structure TwoSided (D : BraidedGrayMonoid) (C : StandardCrans4Tas) where
  out : StandardBraidedMonoidalBiequiv C.toBraidedGrayMonoid D
  into : StandardBraidedMonoidalBiequiv D C.toBraidedGrayMonoid
  out_eq : out.F = into.inv
  into_eq : into.F = out.inv

def bothWays (A : BraidedGrayMonoid) : TwoSided A (sharp A) where
  out := evaluation A
  into := Include.inclusion A
  out_eq := rfl
  into_eq := rfl

def sharp_resolution (A : BraidedGrayMonoid) : Σ C : StandardCrans4Tas, TwoSided A C :=
  ⟨sharp A,bothWays A⟩

theorem two_sided_resolution (A : BraidedGrayMonoid) :
    ∃ C : StandardCrans4Tas, Nonempty (TwoSided A C) :=
  ⟨(sharp_resolution A).1, ⟨(sharp_resolution A).2⟩⟩

open Test Check Wire.Packed.Example

theorem weighted_two_sided :
    (∀ F : Read W, ¬ Laws W F) ∧
    Nonempty (TwoSided W (sharp W)) ∧
    ((bothWays W).out.F.mapHom2 ((bothWays W).into.F.mapHom2 (Joint.Weight.tick M))).2 = 1 ∧
    ((bothWays W).out.F.mapCompHom top midBlock).1.2.1 = true ∧
    ((bothWays W).out.F.mapHom2 ((sharp W).inter heavy heavy)).1.2.1 = true ∧
    Test.odd ≠ W.id₁ (foldObj W X) :=
  ⟨weighted_resolution.1, ⟨bothWays W⟩, Test.keep_tick, rfl, Test.inter_sign, Test.real_arrow⟩

theorem four_two_sided :
    Nonempty (TwoSided fourBraidedGrayMonoid (sharp fourBraidedGrayMonoid)) ∧
    fourEquiv.pullback.parity ((sharp fourBraidedGrayMonoid).towerAt fourEquiv.oddObject).cross = true ∧
    ∀ m n : Nat, (sharp fourBraidedGrayMonoid).power fourEquiv.oddObject m =
      (sharp fourBraidedGrayMonoid).power fourEquiv.oddObject n → m = n :=
  ⟨⟨bothWays _⟩, four_detection⟩

#print axioms bothWays
#print axioms sharp_resolution
#print axioms two_sided_resolution
#print axioms weighted_two_sided
#print axioms four_two_sided

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
