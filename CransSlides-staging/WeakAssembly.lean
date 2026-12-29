import WeakMove
import WeakFullSharp
namespace TriDHTT.CransPowers.Adjoint.Transport
open Bridge
set_option autoImplicit false

/-! The missing data for the Bridge interface are separated from the
pseudonatural braiding. In particular, no homwise inverse equalities,
slide axioms or extra comparison functors are inputs here. -/
variable {A : GrayMonoid}

structure Blocks (r : Crossing (tensor A)) where
  left : ∀ x : A.Obj, Raw.R r A.unit x =
    A.eqToHom₁ ((A.G.id_comp₁ x).trans (A.G.comp₁_id x).symm)
  right : ∀ x : A.Obj, Raw.R r x A.unit =
    A.eqToHom₁ ((A.G.comp₁_id x).trans (A.G.id_comp₁ x).symm)
  first : ∀ x y z : A.Obj,
    A.homBicat.Iso2 (Raw.R r (A.tensor x y) z) (A.splitFirst (Raw.R r) x y z)
  second : ∀ x y z : A.Obj,
    A.homBicat.Iso2 (Raw.R r x (A.tensor y z)) (A.splitSecond (Raw.R r) x y z)

def assemble (r : Crossing (tensor A)) (b : Blocks r) : Braided where
  toGrayMonoid := A
  R := Raw.R r
  S x y := (component r x y).inv
  cup x y := asCup (component r x y)
  capInv x y := asCapInv (component r x y)
  triangleR x y := zigR (component r x y)
  triangleS x y := zigS (component r x y)
  move₁ := Raw.m₁ r
  move₂ := fun x {_ _} v => Raw.m₂ r x v
  hex₁ := b.first
  hex₂ := b.second
  R_unitL := b.left
  R_unitR := b.right
  move₁_nat2 := Raw.move₁_nat2 r
  move₂_nat2 := Raw.move₂_nat2 r
  move₁_id := Raw.move₁_id r
  move₂_id := Raw.move₂_id r
  move₁_comp := Raw.move₁_comp r
  move₂_comp := Raw.move₂_comp r
  move_interchange := Raw.move_interchange r

open FreeAlt.Mixed
/-- The basic comparison is conditional on the two unit equalities and
two families of invertible block cells. Full preservation is separate. -/
def gpsBlockResolution (T : GPSTricategory) (a : T.Obj) (r : Crossing (loops T a))
    (b : Blocks (gpsCrossing T a r)) :
    Σ C : StandardCrans4Tas, Slide.TwoSided (assemble (gpsCrossing T a r) b) C :=
  Slide.sharp_resolution _

#print axioms assemble
#print axioms gpsBlockResolution
end TriDHTT.CransPowers.Adjoint.Transport
