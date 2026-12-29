import WeakLocal

/-!
# Comparison cells directly into the sharp model

Paste the two tensorators and the two braiding squares, keeping both
compositors. The data below are componentwise. The structure does not
impose modification or higher coherence equations.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport
open Bridge Frames
set_option autoImplicit false

variable {B C : Bicategory} {A D : Braided}

def shrink {x y z : C.Obj} {f : C.Hom x y} {g : C.Hom y x}
    {p : C.Hom y z} {q : C.Hom z y}
    (h : C.Iso2 (C.comp₁ g f) (C.id₁ x)) (k : C.Iso2 (C.comp₁ q p) (C.id₁ y)) :
    C.Iso2 (C.comp₁ (C.comp₁ g q) (C.comp₁ p f)) (C.id₁ x) :=
  chain (C.assoc _ _ _) (chain (postI g (contract k f)) h)

/-- Paste squares along their comparison arrows. The upper square is
 first sent through a pseudofunctor. -/
def stack (F : Pseudofunctor B C) {x y a b : B.Obj} {l r : C.Obj}
    {p : B.Hom x a} {q : B.Hom y b} {u : B.Hom x y} {v : B.Hom a b}
    {s : C.Hom l (F.mapObj x)} {t : C.Hom r (F.mapObj y)} {w : C.Hom l r}
    (i : B.Iso2 (B.comp₁ q u) (B.comp₁ v p))
    (j : C.Iso2 (C.comp₁ t w) (C.comp₁ (F.mapHom u) s)) :
    C.Iso2 (C.comp₁ (C.comp₁ (F.mapHom q) t) w)
      (C.comp₁ (F.mapHom v) (C.comp₁ (F.mapHom p) s)) :=
  let h := chain (comp F q u) (chain (send F i) (flip (comp F v p)))
  chain (C.assoc _ _ _) (chain (postI _ j)
    (chain (flip (C.assoc _ _ _)) (chain (preI h s) (C.assoc _ _ _))))

def pairSquare (H : Comparison A D) {x y a b : A.Obj} (u : A.Hom x y) (v : A.Hom a b) :
    D.homBicat.Iso2
      (D.comp₁ (H.t y b) (act (tensor D.toGrayMonoid) (H.F.mapHom u) (H.F.mapHom v)))
      (D.comp₁ (H.F.mapHom (act (tensor A.toGrayMonoid) u v)) (H.t x a)) :=
  chain (paste (H.r u b) (H.l x v))
    (preI (comp H.F (A.whiskerR u b) (A.whiskerL x v)) _)

structure Components {T : Bin B} (r : Crossing T) (M : Braided)
    (F : Pseudofunctor B M.homBicat) where
  t : ∀ x y, M.Hom (M.tensor (F.mapObj x) (F.mapObj y)) (F.mapObj (mul T x y))
  inv : ∀ x y, M.Hom (F.mapObj (mul T x y)) (M.tensor (F.mapObj x) (F.mapObj y))
  unit : ∀ x y, M.homBicat.Iso2 (M.id₁ _) (M.comp₁ (inv x y) (t x y))
  counit : ∀ x y, M.homBicat.Iso2 (M.comp₁ (t x y) (inv x y)) (M.id₁ _)
  square : ∀ {x y a b : B.Obj} (u : B.Hom x y) (v : B.Hom a b),
    M.homBicat.Iso2 (M.comp₁ (t y b) (act (tensor M.toGrayMonoid) (F.mapHom u) (F.mapHom v)))
      (M.comp₁ (F.mapHom (act T u v)) (t x a))
  braid : ∀ x y, M.homBicat.Iso2 (M.comp₁ (t y x) (M.R (F.mapObj x) (F.mapObj y)))
    (M.comp₁ (F.mapHom (cross r x y)) (t x y))

def combine {T : Bin B} {r : Crossing T} {F : Pseudofunctor B A.homBicat}
    (e : Compare T (tensor A.toGrayMonoid) F)
    (h : ∀ x y, A.homBicat.Iso2 (A.comp₁ (joiner e y x) (A.R (F.mapObj x) (F.mapObj y)))
      (A.comp₁ (F.mapHom (cross r x y)) (joiner e x y)))
    (H : Comparison A D) : Components r D (H.F.comp F) where
  t x y := D.comp₁ (H.F.mapHom (joiner e x y)) (H.t (F.mapObj x) (F.mapObj y))
  inv x y := D.comp₁ (H.tInv (F.mapObj x) (F.mapObj y)) (H.F.mapHom (e.invFun.app (x,y)))
  unit x y := flip (shrink (flip (H.tUnit _ _)) (flip (eta H.F (point e (x,y)))))
  counit x y := shrink (eps H.F (point e (x,y))) (H.tCounit _ _)
  square u v := stack H.F (tensorNat e u v) (pairSquare H _ _)
  braid x y := stack H.F (h x y) (H.b _ _)

variable {T : GPSTricategory} {a : T.Obj} (u : WeakInput T a)

def forwardComponents :
    Components u.braid (weaken (weakResolution u).1.toBraidedGrayMonoid) (forward u) :=
  combine (A := prepare u) (r := u.braid) (tensorComparison u) (gpsBraidingCell u)
    (weakResolution u).2.into

#print axioms pairSquare
#print axioms combine
#print axioms forwardComponents
end TriDHTT.CransPowers.Adjoint.Transport

