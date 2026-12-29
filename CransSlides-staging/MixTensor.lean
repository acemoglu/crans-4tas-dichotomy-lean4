import MixSuffix
import MixBiequiv
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

namespace Side
variable (s : Side) (a : List A.Obj) {x y z : List A.Obj}
theorem allBasis : s.basis a := by
  cases s
  · exact TensorLeft.leftBasis A a
  · exact TensorRight.rightBasis A a

theorem tensor_mu (g : Hom1 A y z) (f : Hom1 A x y) :
    mu A (s.arrow a g) (s.arrow a f) = pack (s.cell a (eval_comp A g f).hom) :=
  s.extension a (s.allBasis a) g f

theorem tensor_horizontal {g g' : Hom1 A y z} {f f' : Hom1 A x y}
    (v : A.Hom2 (eval A g) (eval A g')) (u : A.Hom2 (eval A f) (eval A f')) :
    A.vcomp ((core A).eqToHom₂ (s.compArrow a g' f')) (s.two a (freeHcomp v u)) =
      A.vcomp (freeHcomp (s.two a v) (s.two a u)) ((core A).eqToHom₂ (s.compArrow a g f)) :=
  s.two_horizontal a (s.allBasis a) v u

def tensorFunctor : Strict2Functor (strict A) (strict A) where
  mapObj := s.word a
  mapHom := s.arrow a
  mapHom2 := s.two a
  map_id₁ x := by
    cases s
    · exact whiskerL1_id A a x
    · exact whiskerR1_id A x a
  map_comp₁ := s.compArrow a
  map_id₂ := s.two_id a
  map_vcomp := s.two_vertical a
  map_hcomp := fun {_ _ _ _ _ _ _} v u => by
    have e := congrArg (pack (A := A)) (s.tensor_horizontal a v u)
    apply inj (A := A)
    exact (eraseL (plainTransport _) _).symm.trans (e.trans (eraseL (plainTransport _) _).symm)

#print axioms tensor_mu
#print axioms tensor_horizontal
#print axioms tensorFunctor
end Side

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

