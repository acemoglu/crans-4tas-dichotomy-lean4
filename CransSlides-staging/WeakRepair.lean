import WeakUnits
import WeakJoin

namespace TriDHTT.CransPowers.Adjoint.Transport.Test
open Bridge FreeAlt.Mixed.Full
set_option autoImplicit false

def distortedSplits : SplitCells (M := M) conjugated where
  first _ _ _ := ⟨(),(),rfl,rfl⟩
  second _ _ _ := ⟨(),(),rfl,rfl⟩

abbrev test : UnitTest M := fun x => Bool.decEq x false

def repaired := normalizedBraiding distortedSplits test

theorem repair :
    (Blocks (A := M) conjugated → False) ∧
    repaired.R false false = M.id₁ false ∧
    (∀ s : M.Hom true true, M.comp₁ s (repaired.R true true) ≠ M.id₁ true) ∧
    Nonempty (InvertibleModification conjugated.toFun
      (normal test conjugated (derivedUnits distortedSplits)).toFun) := by
  refine ⟨noDirectBlocks,repaired.R_unitL false,?_,⟨normalIso _ _ _⟩⟩
  intro s
  cases s <;> intro h <;> cases h

def repairedResolution : Σ C : StandardCrans4Tas, FreeAlt.Mixed.Slide.TwoSided repaired C :=
  FreeAlt.Mixed.Slide.sharp_resolution repaired

#print axioms repair
#print axioms repairedResolution
end TriDHTT.CransPowers.Adjoint.Transport.Test
