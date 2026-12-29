import WeakAssembly
import WeakWitness
import WeakFour

namespace TriDHTT.CransPowers.Adjoint.Transport.Test
open Bridge FreeAlt.Mixed.Full
set_option autoImplicit false

abbrev M := Join.exampleB.toGrayMonoid
abbrev K := tensor M

/-- Every pair of parallel arrows in this example has one comparison.
The arrows themselves have different values. -/
def adj {x y : M.Obj} (f : M.Hom x y) : BicatAdjEquiv M.homBicat (x := x) (y := y) f where
  inv := false
  unitHom := ()
  unitInv := ()
  unit_inv_hom := rfl
  unit_hom_inv := rfl
  counitHom := ()
  counitInv := ()
  counit_inv_hom := rfl
  counit_hom_inv := rfl
  triL := rfl
  triR := rfl

def natural {D : Bicategory} (F G : Pseudofunctor D M.homBicat)
    (u : D.Obj → Bool) : PseudonaturalTrans F G where
  app x := u x
  natHom _ := ()
  natInv _ := ()
  nat_inv_hom _ := rfl
  nat_hom_inv _ := rfl
  nat_naturality _ := rfl
  nat_id _ := rfl
  nat_comp _ _ := rfl

def make {D : Bicategory} (F G : Pseudofunctor D M.homBicat)
    (u : D.Obj → Bool) : PseudonaturalAdjointEquiv F G :=
  psNatAdjointEquivOfPointwise (natural F G u)
    (fun a => adj (x := F.mapObj a) (y := G.mapObj a) (u a))

def crossing : Crossing K := make K (swap K) (fun p => p.1 && p.2)

def blocks : Blocks (A := M) crossing where
  left := Join.exampleB.R_unitL
  right := Join.exampleB.R_unitR
  first := Join.exampleB.hex₁
  second := Join.exampleB.hex₂

theorem recover : assemble crossing blocks = Join.full.toBraided := by rfl

def gpsExample : Crossing (tensor (strictPoint Join.gray.toGPSTricategory ())) :=
  gpsCrossing Join.gray.toGPSTricategory () crossing

theorem realGap (s : M.Hom true true) :
    let b := assemble crossing blocks
    (b.comp₁ s (b.R true true) ≠ b.id₁ true ∧
      b.comp₁ (b.R true true) s ≠ b.id₁ true) ∧
    Nonempty (Σ C : FullCrans4Tas, FullTwoSided Join.full C) :=
  ⟨Join.no_inverse s,⟨Join.resolution⟩⟩

/-- A different tensor comparison for the identity biequivalence
can send a normalized crossing to a non-normalized crossing. -/
abbrev E := Biequivalence.id M.homBicat
def distorted := make (K.comp (E.toFun.prod E.toFun)) (E.toFun.comp K) (fun _ => true)

def conjugated := conjugate (S := M.hom2Cat) K K E distorted crossing

theorem unitDefect : Raw.R (A := M) conjugated false false ≠ M.id₁ false := by
  change true ≠ false
  decide

theorem noDirectBlocks : Blocks (A := M) conjugated → False := by
  intro b
  exact unitDefect (b.left false)

#print axioms recover
#print axioms realGap
#print axioms gpsExample
#print axioms unitDefect
#print axioms noDirectBlocks
end TriDHTT.CransPowers.Adjoint.Transport.Test
