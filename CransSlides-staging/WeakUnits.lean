import WeakNormalize

/-!
# Recovering units from the two block isomorphisms

At the unit, each block split exhibits an idempotent equivalence.
Cancelling it produces a unit isomorphism. We keep all the witnesses
in Type so that normalization can use them computationally.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport
open Bridge Replace
set_option autoImplicit false

variable {M : GrayMonoid} {x y z w : M.Obj}

inductive Arrow (M : GrayMonoid) : Type
  | box {a b : M.Obj} (f : M.Hom a b)
open Arrow

theorem dropL (e : y = z) (f : M.Hom x y) : box (M.comp₁ (M.eqToHom₁ e) f) = box f := by
  cases e; exact congrArg (box (M := M)) (M.hom2Cat.id_comp₁ f)
theorem dropR (f : M.Hom y z) (e : x = y) : box (M.comp₁ f (M.eqToHom₁ e)) = box f := by
  cases e; exact congrArg (box (M := M)) (M.hom2Cat.comp₁_id f)
theorem dropWL (f : M.Hom x y) : box (M.whiskerL M.unit f) = box f :=
  (dropL (M.G.id_comp₁ y) _).symm.trans
    ((congrArg (box (M := M)) (M.G.id_whiskerL₂ f)).trans (dropR _ _))
theorem dropWR (f : M.Hom x y) : box (M.whiskerR f M.unit) = box f :=
  (dropL (M.G.comp₁_id y) _).symm.trans
    ((congrArg (box (M := M)) (M.G.whiskerR_id₂ f)).trans (dropR _ _))

theorem splice {a b c d : M.Obj} (f : M.Hom z w) (g : M.Hom x y)
    (p : M.Hom c d) (q : M.Hom a b) (e : y = z) (k : b = c)
    (h : box f = box p) (l : box g = box q) :
    box (M.comp₁ f (M.comp₁ (M.eqToHom₁ e) g)) =
      box (M.comp₁ p (M.comp₁ (M.eqToHom₁ k) q)) := by
  cases h; cases l; rfl

def moveIso {f g : M.Hom x y} {p q : M.Hom z w}
    (u : M.homBicat.Iso2 f g) (h : box f = box p) (k : box g = box q) :
    M.homBicat.Iso2 p q := by
  cases h; cases k; exact u

def squash {f : M.Hom x y} (e : x = y) (a : BicatAdjEquiv M.homBicat f)
    (h : M.homBicat.Iso2 f (M.comp₁ f (M.comp₁ (M.eqToHom₁ e.symm) f))) :
    M.homBicat.Iso2 f (M.eqToHom₁ e) := by
  subst y
  have u : M.homBicat.Iso2 (M.id₁ x) (M.comp₁ a.inv f) :=
    ⟨_,_,a.unit_inv_hom,a.unit_hom_inv⟩
  have h' : M.homBicat.Iso2 f (M.comp₁ f f) := by
    have q : M.comp₁ (M.eqToHom₁ (Eq.refl x).symm) f = f := M.hom2Cat.id_comp₁ f
    rw [q] at h
    exact h
  exact chain (flip (M.homBicat.leftUnitor f))
    (chain (horizontal u (ident (C := M.homBicat) f))
      (chain (M.homBicat.assoc a.inv f f)
        (chain (horizontal (ident (C := M.homBicat) a.inv) (flip h')) (flip u))))

variable {r : Crossing (tensor M)} (b : SplitCells r)
include b in
def leftUnit (z : M.Obj) :
    M.homBicat.Iso2 (Raw.R r M.unit z)
      (M.eqToHom₁ ((M.G.id_comp₁ z).trans (M.G.comp₁_id z).symm)) := by
  let f := Raw.R r M.unit z
  refine squash (M := M) _ (point r (M.unit,z)) ?_
  refine moveIso (M := M) (b.first M.unit M.unit z) ?_ ?_
  · exact congrArg (fun a => box (M := M) (Raw.R r a z)) (M.G.id_comp₁ M.unit)
  · unfold GrayMonoid.splitFirst
    refine (dropL _ _).trans ?_
    exact splice _ _ f f _ _ (dropWR f) ((dropR _ _).trans (dropWL f))

include b in
def rightUnit (z : M.Obj) :
    M.homBicat.Iso2 (Raw.R r z M.unit)
      (M.eqToHom₁ ((M.G.comp₁_id z).trans (M.G.id_comp₁ z).symm)) := by
  let f := Raw.R r z M.unit
  refine squash (M := M) _ (point r (z,M.unit)) ?_
  refine moveIso (M := M) (b.second z M.unit M.unit) ?_ ?_
  · exact congrArg (fun a => box (M := M) (Raw.R r z a)) (M.G.id_comp₁ M.unit)
  · unfold GrayMonoid.splitSecond
    refine (dropL _ _).trans ?_
    exact splice _ _ f f _ _ (dropWL f) ((dropR _ _).trans (dropWR f))

def derivedUnits : UnitCells r := ⟨leftUnit b,rightUnit b⟩

def normalizedBraiding (d : UnitTest M) : Braided :=
  assemble (normal d r (derivedUnits b)) (normalize d r (derivedUnits b) b)

def fromGPS (T : GPSTricategory) (a : T.Obj) (s : Crossing (loops T a))
    (h : SplitCells (gpsCrossing T a s)) : Braided :=
  normalizedBraiding h (gpsTest T a)

open FreeAlt.Mixed
def gpsSplitResolution (T : GPSTricategory) (a : T.Obj) (s : Crossing (loops T a))
    (h : SplitCells (gpsCrossing T a s)) :
    Σ C : StandardCrans4Tas, Slide.TwoSided (fromGPS T a s h) C :=
  Slide.sharp_resolution _

#print axioms squash
#print axioms derivedUnits
#print axioms normalizedBraiding
#print axioms gpsSplitResolution
end TriDHTT.CransPowers.Adjoint.Transport
