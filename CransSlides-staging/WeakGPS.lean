import WeakConjugation
import WeakBridge
import TriDHTT.Coherence.GPSCoherenceCohEnd2

/-!
# Transport of the pseudonatural part of braiding through GPS

A pointed tricategory supplies the monoidal bicategory of endomorphisms.
The comparison uses the local biequivalence and the tensor comparison of
the same trihomomorphism. No claim on the hexagon modifications is made.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport
open Bridge
set_option autoImplicit false

abbrev tensor (M : GrayMonoid) :
    Pseudofunctor (M.homBicat.prod M.homBicat) M.homBicat :=
  M.G.compPseudofunctor M.o M.o M.o

abbrev loops (T : GPSTricategory) (a : T.Obj) := T.comp a a a

/-- Transport restricted to a single endomorphism bicategory. -/
def atPoint {T : GPSTricategory} {G : GrayCategory}
    (E : Triequivalence T G.toGPSTricategory) (a : T.Obj)
    (r : Crossing (loops T a)) :
    Crossing (G.compPseudofunctor (E.toFun.mapObj a) (E.toFun.mapObj a) (E.toFun.mapObj a)) := by
  let x : G.Obj := E.toFun.mapObj a
  refine conjugate (S := G.hom x x) (loops T a) (G.compPseudofunctor x x x)
    (E.localBiequiv a a) ?_ r
  rw [E.localBiequiv_eq]
  exact E.toFun.χ a a a

def strictPoint (T : GPSTricategory) (a : T.Obj) : GrayMonoid :=
  ⟨st T,(gpsCoherence T).toFun.mapObj a⟩

def gpsCrossing (T : GPSTricategory) (a : T.Obj) (r : Crossing (loops T a)) :
    Crossing (tensor (strictPoint T a)) :=
  atPoint (G := st T) (gpsCoherence T) a r

#print axioms atPoint
#print axioms gpsCrossing

section Triangles
variable {M : GrayMonoid} {x y : M.Obj}

/-- Removing the outer unitor and contracting the counit yields
the expansion form of the triangle used by the word calculus. -/
theorem expandTriangle {K : Strict2Cat} {a b : K.Obj} (f : K.Hom a b) (g : K.Hom b a)
    (u : K.Hom2 (K.id₁ a) (K.comp₁ g f))
    (v : K.Hom2 (K.comp₁ f g) (K.id₁ b))
    (w : K.Hom2 (K.id₁ b) (K.comp₁ f g))
    (cancel : K.vcomp w v = K.id₂ (K.comp₁ f g))
    (h : K.vcomp (K.eqToHom₂ (K.id_comp₁ f))
      (K.vcomp (K.hcomp v (K.id₂ f))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ f g f).symm)
          (K.vcomp (K.hcomp (K.id₂ f) u)
            (K.eqToHom₂ (K.comp₁_id f).symm)))) = K.id₂ f) :
    K.hcomp w (K.id₂ f) =
    K.vcomp (K.eqToHom₂ (K.assoc₁ f g f).symm)
      (K.vcomp (K.hcomp (K.id₂ f) u)
        (K.eqToHom₂ ((K.id_comp₁ f).trans (K.comp₁_id f).symm))) := by
  have e := congrArg (fun t => K.vcomp (K.hcomp w (K.id₂ f))
    (K.vcomp (K.eqToHom₂ (K.id_comp₁ f).symm) (K.vcomp t (K.eqToHom₂ (K.id_comp₁ f))))) h
  simp only [K.vcomp_assoc,K.id_vcomp] at e
  rw [← K.vcomp_assoc (K.eqToHom₂ (K.id_comp₁ f).symm), K.vcomp_eqToHom₂_cancel_left,
    K.id_vcomp,← K.vcomp_assoc (K.hcomp w _),K.interchange,cancel,K.id_vcomp,K.hcomp_id,
    K.id_vcomp,K.vcomp_id,s2_eqToHom₂_vcomp] at e
  exact e.symm

def asCup (e : S2AdjEquiv M.hom2Cat x y) :
    M.hom2Cat.Iso2 (M.id₁ x) (M.comp₁ e.inv e.to) :=
  ⟨e.η,e.ηInv,e.η_inv_hom,e.η_hom_inv⟩

def asCapInv (e : S2AdjEquiv M.hom2Cat x y) :
    M.hom2Cat.Iso2 (M.id₁ y) (M.comp₁ e.to e.inv) :=
  ⟨e.εInv,e.ε,e.ε_hom_inv,e.ε_inv_hom⟩

theorem zigR (e : S2AdjEquiv M.hom2Cat x y) :
    Zigzag M e.to e.inv (asCup e) (asCapInv e) :=
  expandTriangle (K := M.hom2Cat) e.to e.inv e.η e.ε e.εInv e.ε_inv_hom e.triangle_left

theorem zigS (e : S2AdjEquiv M.hom2Cat x y) :
    Zigzag M e.inv e.to (asCapInv e) (asCup e) :=
  expandTriangle (K := M.hom2Cat) e.inv e.to e.εInv e.ηInv e.η e.η_hom_inv e.triangle_right_inv
end Triangles

def component {M : GrayMonoid} (r : Crossing (tensor M)) (x y : M.Obj) :
    S2AdjEquiv M.hom2Cat (M.tensor x y) (M.tensor y x) :=
  S2AdjEquiv.ofPsNatAdjEquiv (C := M.hom2Cat) r (x,y)

#print axioms zigR
#print axioms zigS
#print axioms component
end TriDHTT.CransPowers.Adjoint.Transport
