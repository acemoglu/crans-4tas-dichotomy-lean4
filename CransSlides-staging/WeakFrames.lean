import WeakUnits

/-!
# Lifting arrows across a biequivalence

A frame at x consists of a source object a and an equivalence x → F a.
An arrow in the target is represented by a source arrow and an invertible
square. Frames can be changed without compatibility between the chosen
unit and counit of the biequivalence.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Frames
open Replace
set_option autoImplicit false

variable {B C : Bicategory} {x y z w : C.Obj}

def preI {f g : C.Hom y z} (i : C.Iso2 f g) (u : C.Hom x y) :
    C.Iso2 (C.comp₁ f u) (C.comp₁ g u) := horizontal i (ident u)
def postI (p : C.Hom y z) {u v : C.Hom x y} (i : C.Iso2 u v) :
    C.Iso2 (C.comp₁ p u) (C.comp₁ p v) := horizontal (ident p) i

def contract {p : C.Hom y z} {q : C.Hom z y} (i : C.Iso2 (C.comp₁ q p) (C.id₁ y))
    (f : C.Hom x y) : C.Iso2 (C.comp₁ q (C.comp₁ p f)) f :=
  chain (flip (C.assoc q p f)) (chain (preI i f) (C.leftUnitor f))

def contractR {p : C.Hom x y} {q : C.Hom y x} (i : C.Iso2 (C.comp₁ q p) (C.id₁ x))
    (f : C.Hom x z) : C.Iso2 (C.comp₁ (C.comp₁ f q) p) f :=
  chain (C.assoc f q p) (chain (postI f i) (C.rightUnitor f))

def cancelL {p : C.Hom y z} {a b : C.Hom x y} (e : BicatAdjEquiv C p)
    (i : C.Iso2 (C.comp₁ p a) (C.comp₁ p b)) : C.Iso2 a b :=
  let h : C.Iso2 (C.comp₁ e.inv p) (C.id₁ y) :=
    ⟨_,_,e.unit_hom_inv,e.unit_inv_hom⟩
  chain (flip (contract h a)) (chain (postI e.inv i) (contract h b))

def cancelR {p : C.Hom x y} {a b : C.Hom y z} (e : BicatAdjEquiv C p)
    (i : C.Iso2 (C.comp₁ a p) (C.comp₁ b p)) : C.Iso2 a b :=
  let h : C.Iso2 (C.comp₁ p e.inv) (C.id₁ y) :=
    ⟨_,_,e.counit_inv_hom,e.counit_hom_inv⟩
  chain (flip (contractR h a)) (chain (preI i e.inv) (contractR h b))

def naturalIso {F G : Pseudofunctor B C} (t : PseudonaturalTrans F G)
    {a b : B.Obj} (f : B.Hom a b) :
    C.Iso2 (C.comp₁ (t.app b) (F.mapHom f)) (C.comp₁ (G.mapHom f) (t.app a)) :=
  ⟨_,_,t.nat_inv_hom f,t.nat_hom_inv f⟩

/-- Compose two squares along the horizontal arrows. -/
def paste {a b c : C.Obj} {p : C.Hom x a} {q : C.Hom y b} {r : C.Hom z c}
    {g : C.Hom y z} {f : C.Hom x y} {u : C.Hom b c} {v : C.Hom a b}
    (i : C.Iso2 (C.comp₁ r g) (C.comp₁ u q))
    (j : C.Iso2 (C.comp₁ q f) (C.comp₁ v p)) :
    C.Iso2 (C.comp₁ r (C.comp₁ g f)) (C.comp₁ (C.comp₁ u v) p) :=
  chain (flip (C.assoc r g f)) (chain (preI i f)
    (chain (C.assoc u q f) (chain (postI u j) (flip (C.assoc u v p)))))

/-- Compare two paths around a rectangle by cancelling the last side. -/
def slide {a b c : C.Obj} {p : C.Hom x a} {q : C.Hom y b} {r : C.Hom y c}
    {g : C.Hom x y} {u : C.Hom a b} {v : C.Hom b c} {d : C.Hom a c}
    (i : C.Iso2 (C.comp₁ r g) (C.comp₁ d p))
    (j : C.Iso2 (C.comp₁ v q) r) (k : C.Iso2 (C.comp₁ v u) d)
    (e : BicatAdjEquiv C v) :
    C.Iso2 (C.comp₁ q g) (C.comp₁ u p) :=
  cancelL e (chain (flip (C.assoc _ _ _)) (chain (preI j g)
    (chain i (chain (preI (flip k) p) (C.assoc _ _ _)))))

structure Frame (F : Pseudofunctor B C) (x : C.Obj) where
  obj : B.Obj
  arr : C.Hom x (F.mapObj obj)
  adj : BicatAdjEquiv C arr

variable {F : Pseudofunctor B C}
abbrev Shows (a : Frame F x) (b : Frame F y) (u : B.Hom a.obj b.obj) (g : C.Hom x y) :=
  C.Iso2 (C.comp₁ b.arr g) (C.comp₁ (F.mapHom u) a.arr)

def seq {a : Frame F x} {b : Frame F y} {c : Frame F z}
    {u : B.Hom b.obj c.obj} {v : B.Hom a.obj b.obj} {g : C.Hom y z} {f : C.Hom x y}
    (i : Shows b c u g) (j : Shows a b v f) : Shows a c (B.comp₁ u v) (C.comp₁ g f) :=
  chain (paste i j) (preI (comp F u v) _)

def idle (a : Frame F x) : Shows a a (B.id₁ a.obj) (C.id₁ x) :=
  chain (C.rightUnitor _) (chain (flip (C.leftUnitor _)) (preI (unitor F _) _))

def reflect {a : Frame F x} {b : Frame F y} {u v : B.Hom a.obj b.obj} {f g : C.Hom x y}
    (i : Shows a b u f) (j : Shows a b v g) (k : B.Iso2 u v) : C.Iso2 f g :=
  cancelL b.adj (chain i (chain (preI (send F k) _) (flip j)))

def base (E : Biequivalence B C) (x : C.Obj) : Frame E.toFun x where
  obj := E.invFun.mapObj x
  arr := E.counit.invFun.app x
  adj := point E.counit.symm x

section
variable (E : Biequivalence B C) (a : Frame E.toFun x)

/-- The correction involves both chosen adjoint equivalences. -/
def corrected := C.comp₁ (E.counit.toFun.app (E.toFun.mapObj a.obj))
  (C.comp₁ (E.toFun.mapHom (E.unit.toFun.app a.obj)) a.arr)

def lift : B.Hom (base E x).obj a.obj :=
  B.comp₁ (E.unit.invFun.app a.obj) (E.invFun.mapHom (corrected E a))

def cover : C.Iso2 (C.comp₁ (E.toFun.mapHom (lift E a)) (base E x).arr) a.arr := by
  let h := E.toFun.mapHom (E.unit.toFun.app a.obj)
  let m := E.toFun.mapHom (E.unit.invFun.app a.obj)
  let t := E.counit.toFun.app (E.toFun.mapObj a.obj)
  let v := E.counit.invFun.app (E.toFun.mapObj a.obj)
  let u : C.Iso2 (C.comp₁ v t) (C.id₁ _) :=
    flip ⟨_,_,E.counit.unit.inv_hom _,E.counit.unit.hom_inv _⟩
  let d : C.Iso2 (C.comp₁ m h) (C.id₁ _) := flip (eta E.toFun (point E.unit a.obj))
  exact chain (preI (flip (comp E.toFun _ _)) _)
    (chain (C.assoc _ _ _) (chain (postI m (flip (naturalIso E.counit.invFun (corrected E a))))
      (chain (postI m (contract u (C.comp₁ h a.arr))) (contract d a.arr))))
end
#print axioms cover
end TriDHTT.CransPowers.Adjoint.Transport.Frames
