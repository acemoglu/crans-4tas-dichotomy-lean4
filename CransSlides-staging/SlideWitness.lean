import SlideResolution
import CransDichotomy.GeneralObstruction
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}


open Test Check

/-- An explicit instance with a nonidentity normalization cell and no faithful readout. -/
theorem weighted_resolution :
    (∀ F : Read W, ¬ Laws W F) ∧
    Nonempty (StandardBraidedMonoidalBiequiv (sharp W).toBraidedGrayMonoid W) ∧
    ((evaluation W).F.mapCompHom top midBlock).1.2.1 = true ∧
    ((evaluation W).F.mapCompInv top midBlock).1.2.1 = true ∧
    ((evaluation W).F.mapHom2 ((sharp W).inter heavy heavy)).1.2.1 = true ∧
    Test.odd ≠ W.id₁ (foldObj W X) :=
  ⟨Test.noncollapse.1, ⟨evaluation W⟩, rfl, odd_cross, inter_sign, real_arrow⟩

abbrev fourEquiv : StandardBraidedMonoidalBiequiv
    (sharp fourBraidedGrayMonoid).toBraidedGrayMonoid fourBraidedGrayMonoid :=
  evaluation fourBraidedGrayMonoid

theorem four_detection :
    fourEquiv.pullback.parity ((sharp fourBraidedGrayMonoid).towerAt fourEquiv.oddObject).cross = true ∧
    ∀ m n : Nat, (sharp fourBraidedGrayMonoid).power fourEquiv.oddObject m =
      (sharp fourBraidedGrayMonoid).power fourEquiv.oddObject n → m = n :=
  ⟨fourEquiv.detects fourEquiv.oddObject_color,
   fun _ _ h => standard_powers_injective fourEquiv fourEquiv.oddObject_color h⟩

#print axioms weighted_resolution
#print axioms four_detection

/-- The obstruction hypotheses only enter the negative direction and power detection. -/
theorem dichotomy {D : BraidedGrayMonoid} (F : KoszulComparison D.G D.o) (a : D.Obj)
    (h : F.parity ⟨D.tensor a a, D.R a a⟩ = true) :
    (∀ (C : StandardCrans4Tas) (n : Nat) (code : C.Obj → Fin n),
      (∀ x y, code x = code y → x = y) →
      StandardBraidedMonoidalBiequiv C.toBraidedGrayMonoid D → False) ∧
    (∀ (C : StandardCrans4Tas),
      (∀ x : C.Obj, ∃ m n : Nat, m ≠ n ∧ C.power x m = C.power x n) →
      StandardBraidedMonoidalBiequiv C.toBraidedGrayMonoid D → False) ∧
    (∃ (C : StandardCrans4Tas) (E : StandardBraidedMonoidalBiequiv C.toBraidedGrayMonoid D),
      ∀ m n, C.power (E.inv.mapObj a) m = C.power (E.inv.mapObj a) n → m = n) :=
  let neg := General.general_no_finite_or_periodic F a h
  ⟨neg.1,neg.2,sharp D,evaluation D,fun _ _ e =>
    General.general_powers_injective (A := sharp D) (evaluation D) F a h e⟩

#print axioms dichotomy

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
