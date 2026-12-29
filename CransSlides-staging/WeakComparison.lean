import WeakResolution

/-! The comparison on braiding components for the first leg, and
reflection of parallel top cells through both legs. -/
namespace TriDHTT.CransPowers.Adjoint.Transport
open Bridge Frames
set_option autoImplicit false

section
variable {B : Bicategory} {M : GrayMonoid} {T : Bin B}
    (E : Biequivalence B M.homBicat) (e : Compare T (tensor M) E.toFun)
    (r : Crossing T)

def original (a : B.Obj) : Frame E.toFun (E.toFun.mapObj a) where
  obj := a
  arr := M.id₁ _
  adj := BicatAdjEquiv.s2Id M.hom2Cat _

def originalTensor (a b : B.Obj) :
    M.homBicat.Iso2 (fuse e (original E a) (original E b)).arr (joiner e a b) :=
  chain (postI (joiner e a b)
    (eqIso (C := M.homBicat) (M.G.compMap_id_eq (a := M.o) (b := M.o) (c := M.o)
      (E.toFun.mapObj a) (E.toFun.mapObj b)).symm)) (M.homBicat.rightUnitor _)

def preservation (a b : B.Obj) : M.homBicat.Iso2
    (M.comp₁ (joiner e b a) (cross (transfer E e r) (E.toFun.mapObj a) (E.toFun.mapObj b)))
    (M.comp₁ (E.toFun.mapHom (cross r a b)) (joiner e a b)) :=
  chain (preI (flip (originalTensor E e b a)) _)
    (chain (onFrames E e r (original E a) (original E b)) (postI _ (originalTensor E e a b)))

def normalizedPreservation (d : UnitTest M) (h : SplitCells (M := M) (transfer E e r))
    (a b : B.Obj) : M.homBicat.Iso2
      (M.comp₁ (joiner e b a) ((normalizedBraiding h d).R (E.toFun.mapObj a) (E.toFun.mapObj b)))
      (M.comp₁ (E.toFun.mapHom (cross r a b)) (joiner e a b)) :=
  chain (postI _ (flip (pick d _ (derivedUnits h) _ _).iso)) (preservation E e r a b)
end

variable {T : GPSTricategory} {a : T.Obj} (u : WeakInput T a)

def tensorComparison : Compare (loops T a) (tensor (prepare u).toGrayMonoid) (underlying u).toFun :=
  gpsTensor (G := st T) (gpsCoherence T) a

def gpsBraidingCell (x y : (T.hom a a).Obj) :
    (prepare u).homBicat.Iso2
      ((prepare u).comp₁ (joiner (tensorComparison u) y x)
        ((prepare u).R ((underlying u).toFun.mapObj x) ((underlying u).toFun.mapObj y)))
      ((prepare u).comp₁ ((underlying u).toFun.mapHom (cross u.braid x y))
        (joiner (tensorComparison u) x y)) :=
  normalizedPreservation (M := strictPoint T a) (underlying u) (tensorComparison u) u.braid
    (gpsTest T a) (gpsSplits u) x y

def forward : Pseudofunctor (T.hom a a) (weakResolution u).1.homBicat :=
  (weakResolution u).2.into.F.comp (underlying u).toFun

def backward : Pseudofunctor (weakResolution u).1.homBicat (T.hom a a) :=
  (underlying u).invFun.comp (weakResolution u).2.out.F

def readBack {B C : Bicategory} (e : Biequivalence B C) {x y : B.Obj} {f g : B.Hom x y}
    (p : C.Hom2 (e.toFun.mapHom f) (e.toFun.mapHom g)) : B.Hom2 f g :=
  retractHom2 e.unit (e.invFun.mapHom2 p)

theorem readBack_map {B C : Bicategory} (e : Biequivalence B C)
    {x y : B.Obj} {f g : B.Hom x y} (p : B.Hom2 f g) :
    readBack e (e.toFun.mapHom2 p) = p := retractHom2_map e.unit p

variable {x y : (T.hom a a).Obj} {f g : (T.hom a a).Hom x y}
def decode (p : (weakResolution u).1.Hom2 ((forward u).mapHom f) ((forward u).mapHom g)) :
    (T.hom a a).Hom2 f g :=
  readBack (underlying u) (readBack (weakResolution u).2.into.homEquiv p)

theorem decode_map (p : (T.hom a a).Hom2 f g) :
    decode u ((forward u).mapHom2 p) = p :=
  (congrArg (readBack (underlying u) (f := f) (g := g))
    (readBack_map (weakResolution u).2.into.homEquiv ((underlying u).toFun.mapHom2 p))).trans
    (readBack_map (underlying u) p)

theorem forward_injective {p q : (T.hom a a).Hom2 f g}
    (h : (forward u).mapHom2 p = (forward u).mapHom2 q) : p = q :=
  (decode_map u p).symm.trans ((congrArg (decode u (f := f) (g := g)) h).trans (decode_map u q))

#print axioms gpsBraidingCell
#print axioms forward
#print axioms backward
#print axioms decode_map
#print axioms forward_injective
end TriDHTT.CransPowers.Adjoint.Transport
