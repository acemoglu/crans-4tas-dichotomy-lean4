import WeakAssociator

/-! Transport of both block cells from a weak tensor, with its actual
associator and its chosen inverse. This is the component-level result.
The modification equations on those cells are a separate question. -/
namespace TriDHTT.CransPowers.Adjoint.Transport.Frames
open Bridge
set_option autoImplicit false

variable {B : Bicategory} {T : Bin B} (s : Associator T) (r : Crossing T)

def firstRoute (x y z : B.Obj) :=
  B.comp₁ (s.to z x y)
    (B.comp₁ (act T (cross r x z) (B.id₁ y))
      (B.comp₁ (s.adj x z y).inv
        (B.comp₁ (act T (B.id₁ x) (cross r y z)) (s.to x y z))))

def secondRoute (x y z : B.Obj) :=
  B.comp₁ (s.adj y z x).inv
    (B.comp₁ (act T (B.id₁ y) (cross r x z))
      (B.comp₁ (s.to y x z)
        (B.comp₁ (act T (cross r x y) (B.id₁ z)) (s.adj x y z).inv)))

structure Hexagons where
  first : ∀ x y z : B.Obj, B.Iso2 (cross r (mul T x y) z) (firstRoute s r x y z)
  second : ∀ x y z : B.Obj, B.Iso2 (cross r x (mul T y z)) (secondRoute s r x y z)

variable {M : GrayMonoid} {F : Pseudofunctor B M.homBicat}
    {x y z : M.Obj} {e : Compare T (tensor M) F}

def underL (e : Compare T (tensor M) F) (a : Frame F x) {b : Frame F y} {c : Frame F z}
    {p : B.Hom b.obj c.obj} {f : M.Hom y z} (h : Shows b c p f) :
    Shows (fuse e a b) (fuse e a c) (act T (B.id₁ a.obj) p) (M.whiskerL x f) := by
  have i := fork (S := M.hom2Cat) e (idle a) h
  have k : act (tensor M) (M.id₁ x) f = M.whiskerL x f := M.G.interSrc_id_left x f
  erw [k] at i
  exact i

def underR (e : Compare T (tensor M) F) {a : Frame F x} {b : Frame F y}
    {p : B.Hom a.obj b.obj} {f : M.Hom x y} (h : Shows a b p f) (c : Frame F z) :
    Shows (fuse e a c) (fuse e b c) (act T p (B.id₁ c.obj)) (M.whiskerR f z) := by
  have i := fork (S := M.hom2Cat) e h (idle c)
  have k : act (tensor M) f (M.id₁ z) = M.whiskerR f z := M.G.interSrc_id_right f z
  erw [k] at i
  exact i

variable (E : Biequivalence B M.homBicat) (χ : Compare T (tensor M) E.toFun)
    (o : Omega χ s)

include o in
def firstSquare (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    Shows (fuse χ (fuse χ a b) c) (fuse χ c (fuse χ a b))
      (firstRoute s r a.obj b.obj c.obj)
      (M.splitFirst (Raw.R (transfer E χ r)) x y z) :=
  seq (reassoc χ s o c a b)
    (seq (underR χ (onFrames E χ r a c) b)
      (seq (reassocInv χ s o a c b)
        (seq (underL χ a (onFrames E χ r b c)) (reassoc χ s o a b c))))

include o in
def secondSquare (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) :
    Shows (fuse χ a (fuse χ b c)) (fuse χ (fuse χ b c) a)
      (secondRoute s r a.obj b.obj c.obj)
      (M.splitSecond (Raw.R (transfer E χ r)) x y z) :=
  seq (reassocInv χ s o b c a)
    (seq (underL χ b (onFrames E χ r a c))
      (seq (reassoc χ s o b a c)
        (seq (underR χ (onFrames E χ r a b) c) (reassocInv χ s o a b c))))

include o in
def transportSplits (h : Hexagons s r) : SplitCells (M := M) (transfer E χ r) where
  first x y z := reflect (onFrames E χ r (fuse χ (base E x) (base E y)) (base E z))
    (firstSquare s r E χ o (base E x) (base E y) (base E z)) (h.first _ _ _)
  second x y z := reflect (onFrames E χ r (base E x) (fuse χ (base E y) (base E z)))
    (secondSquare s r E χ o (base E x) (base E y) (base E z)) (h.second _ _ _)

#print axioms firstSquare
#print axioms secondSquare
#print axioms transportSplits
end TriDHTT.CransPowers.Adjoint.Transport.Frames
