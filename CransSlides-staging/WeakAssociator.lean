import WeakTensorFrames

namespace TriDHTT.CransPowers.Adjoint.Transport.Frames
open Bridge Replace
set_option autoImplicit false

variable {B C : Bicategory} {T : Bin B} {M : GrayMonoid}
    {P : Pseudofunctor B M.homBicat} (e : Compare T (tensor M) P)
    {x y z : M.Obj}

def eqIso {a b : C.Obj} {f g : C.Hom a b} (h : f = g) : C.Iso2 f g := by cases h; exact ident _

abbrev assocM (M : GrayMonoid) (i j k : M.Obj) := M.eqToHom₁ (M.G.assoc₁ i j k)
abbrev unassocM (M : GrayMonoid) (i j k : M.Obj) := M.eqToHom₁ (M.G.assoc₁ i j k).symm

structure Associator (T : Bin B) where
  to : ∀ a b c, B.Hom (mul T (mul T a b) c) (mul T a (mul T b c))
  adj : ∀ a b c, BicatAdjEquiv B (to a b c)

abbrev stageL (a b c : B.Obj) :=
  M.comp₁ (joiner e (mul T a b) c) (act (tensor M) (joiner e a b) (M.id₁ (P.mapObj c)))
abbrev stageR (a b c : B.Obj) :=
  M.comp₁ (joiner e a (mul T b c)) (act (tensor M) (M.id₁ (P.mapObj a)) (joiner e b c))

abbrev Omega (s : Associator T) :=
  ∀ a b c : B.Obj, M.homBicat.Iso2 (M.comp₁ (P.mapHom (s.to a b c)) (stageL e a b c))
    (M.comp₁ (joiner e a (mul T b c))
      (M.comp₁ (act (tensor M) (M.id₁ (P.mapObj a)) (joiner e b c))
        (assocM M (P.mapObj a) (P.mapObj b) (P.mapObj c))))

def leftFace (a : Frame P x) (b : Frame P y) (c : Frame P z) :
    M.homBicat.Iso2 (fuse e (fuse e a b) c).arr
      (M.comp₁ (stageL e a.obj b.obj c.obj) (act (tensor M) (act (tensor M) a.arr b.arr) c.arr)) :=
  flip (chain (M.homBicat.assoc _ _ _)
    (postI _ (chain (together (tensor M) (joiner e a.obj b.obj) (act (tensor M) a.arr b.arr)
      (M.id₁ _) c.arr) (parallel (tensor M) (ident _) (M.homBicat.leftUnitor c.arr)))))

def rightFace (a : Frame P x) (b : Frame P y) (c : Frame P z) :
    M.homBicat.Iso2 (fuse e a (fuse e b c)).arr
      (M.comp₁ (stageR e a.obj b.obj c.obj) (act (tensor M) a.arr (act (tensor M) b.arr c.arr))) :=
  flip (chain (M.homBicat.assoc _ _ _)
    (postI _ (chain (together (tensor M) (M.id₁ _) a.arr (joiner e b.obj c.obj)
      (act (tensor M) b.arr c.arr)) (parallel (tensor M) (M.homBicat.leftUnitor a.arr) (ident _)))))

variable (s : Associator T) (o : Omega e s)
include o in
def reassoc (a : Frame P x) (b : Frame P y) (c : Frame P z) :
    Shows (fuse e (fuse e a b) c) (fuse e a (fuse e b c))
      (s.to a.obj b.obj c.obj) (assocM M x y z) := by
  let k := chain (o a.obj b.obj c.obj) (flip (M.homBicat.assoc _ _ _))
  let h : M.homBicat.Iso2
      (M.comp₁ (assocM M (P.mapObj a.obj) (P.mapObj b.obj) (P.mapObj c.obj))
        (act (tensor M) (act (tensor M) a.arr b.arr) c.arr))
      (M.comp₁ (act (tensor M) a.arr (act (tensor M) b.arr c.arr)) (assocM M x y z)) :=
    eqIso (C := M.homBicat) (M.G.assoc_homEq a.arr b.arr c.arr)
  exact chain (preI (rightFace e a b c) _) (chain (M.homBicat.assoc _ _ _)
    (chain (postI _ (flip h)) (chain (flip (M.homBicat.assoc _ _ _))
      (chain (preI (flip k) _) (chain (M.homBicat.assoc _ _ _) (postI _ (flip (leftFace e a b c))))))))

theorem undo {i j : M.Obj} (h : i = j) :
    M.comp₁ (M.eqToHom₁ h) (M.eqToHom₁ h.symm) = M.id₁ j := by
  cases h; exact M.hom2Cat.id_comp₁ _

def backwards {a : Frame P x} {b : Frame P y} {p : B.Hom a.obj b.obj}
    {f : M.Hom x y} (d : BicatAdjEquiv B p) (g : M.Hom y x)
    (h : M.comp₁ f g = M.id₁ y) (m : Shows a b p f) : Shows b a d.inv g := by
  let v := mapAdj P d
  let k : M.homBicat.Iso2 (M.comp₁ (P.mapHom p) (P.mapHom d.inv)) (M.id₁ _) :=
    ⟨_,_,v.counit_inv_hom,v.counit_hom_inv⟩
  exact cancelL v (chain (flip (M.homBicat.assoc _ _ _)) (chain (preI (flip m) g)
    (chain (M.homBicat.assoc _ _ _) (chain (postI _ (eqIso (C := M.homBicat) h))
      (chain (M.homBicat.rightUnitor _) (flip (contract k b.arr)))))))

include o in
def reassocInv (a : Frame P x) (b : Frame P y) (c : Frame P z) :
    Shows (fuse e a (fuse e b c)) (fuse e (fuse e a b) c)
      (s.adj a.obj b.obj c.obj).inv (unassocM M x y z) :=
  backwards (s.adj _ _ _) _ (undo (M := M) (M.G.assoc₁ _ _ _)) (reassoc e s o a b c)

#print axioms reassoc
#print axioms reassocInv
end TriDHTT.CransPowers.Adjoint.Transport.Frames
