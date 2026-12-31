import WeakFullNaturality

/-! Biequivalences reflect the existence of cells. A braided comparison
transports this reflection to powers of the actual self-braiding. -/
namespace Miranda3125
open TriDHTT.CransPowers.Coherent.FreeBraid
set_option autoImplicit false
open TriDHTT TriDHTT.CransPowers TriDHTT.CransPowers.Bridge
open TriDHTT.CransPowers.Adjoint
open TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full



section Reflection
variable {A B : Bicategory} (e : Biequivalence A B) {x y : A.Obj}
  {f g : A.Hom x y}

/-- Pull a cell back by conjugating with the components of the unit.
This only uses the bicategorical equivalence data. -/
def pullCell (p : B.Hom2 (e.toFun.mapHom f) (e.toFun.mapHom g)) : A.Hom2 f g :=
  let t := e.unit.toFun
  let s := e.unit.invFun
  let q := A.vcomp (t.natInv g)
    (A.vcomp (A.hcomp (e.invFun.mapHom2 p) (A.id₂ (t.app x))) (t.natHom f))
  A.vcomp (A.leftUnitorHom g)
    (A.vcomp (A.hcomp (e.unit.unit.inv.app y) (A.id₂ g))
      (A.vcomp (A.assocInv (s.app y) (t.app y) g)
        (A.vcomp (A.hcomp (A.id₂ (s.app y)) q)
          (A.vcomp (A.assocHom (s.app y) (t.app y) f)
            (A.vcomp (A.hcomp (e.unit.unit.hom.app y) (A.id₂ f)) (A.leftUnitorInv f))))))

end Reflection


namespace Transport

variable {B : GrayMonoid} {a b c : B.Obj}
structure Both (B : GrayMonoid) {a b : B.Obj} (f g : B.Hom a b) : Type where
  forward : B.Hom2 f g
  backward : B.Hom2 g f

variable {f g h : B.Hom a b}
def same (f : B.Hom a b) : Both B f f := ⟨B.id₂ f, B.id₂ f⟩
def cast (e : f = g) : Both B f g := ⟨B.eqToHom₂ e, B.eqToHom₂ e.symm⟩
def Both.thenB (u : Both B f g) (v : Both B g h) : Both B f h :=
  ⟨B.vcomp v.forward u.forward, B.vcomp u.backward v.backward⟩
def hor {r s : B.Hom b c} (v : Both B r s) (u : Both B f g) :
    Both B (B.comp₁ r f) (B.comp₁ s g) :=
  ⟨B.hcomp v.forward u.forward, B.hcomp v.backward u.backward⟩

def iter (B : GrayMonoid) {a : B.Obj} (r : B.Hom a a) : Nat → B.Hom a a
  | 0 => B.id₁ a
  | k+1 => B.comp₁ r (iter B r k)

variable {A D : Braided} (e : Comparison A D) (x : A.Obj)

def braidPower (D : Braided) (a : D.Obj) := iter D.toGrayMonoid (D.R a a)

def slidePower (k : Nat) :
    Both D.toGrayMonoid (D.comp₁ (e.F.mapHom (braidPower A x k)) (e.t x x))
      (D.comp₁ (e.t x x) (braidPower D (e.F.mapObj x) k)) := by
  let T := e.t x x
  let r := A.R x x
  let s := D.R (e.F.mapObj x) (e.F.mapObj x)
  induction k with
  | zero =>
    exact (hor ⟨e.F.mapIdInv _, e.F.mapIdHom _⟩ (same T)).thenB
      (cast ((D.hom2Cat.id_comp₁ T).trans (D.hom2Cat.comp₁_id T).symm))
  | succ k ih =>
    let u := braidPower A x k
    let v := braidPower D (e.F.mapObj x) k
    let p : Both D.toGrayMonoid (e.F.mapHom (A.comp₁ r u))
        (D.comp₁ (e.F.mapHom r) (e.F.mapHom u)) :=
      ⟨e.F.mapCompInv r u, e.F.mapCompHom r u⟩
    let q : Both D.toGrayMonoid (D.comp₁ (e.F.mapHom r) T) (D.comp₁ T s) :=
      ⟨(e.b x x).inv, (e.b x x).hom⟩
    exact (((((hor p (same T)).thenB (cast (D.hom2Cat.assoc₁ _ _ _))).thenB
      (hor (same (e.F.mapHom r)) ih)).thenB (cast (D.hom2Cat.assoc₁ _ _ _).symm)).thenB
      (hor q (same v))).thenB (cast (D.hom2Cat.assoc₁ _ _ _))

def conjugate (k : Nat) :
    Both D.toGrayMonoid (e.F.mapHom (braidPower A x k))
      (D.comp₁ (D.comp₁ (e.t x x) (braidPower D (e.F.mapObj x) k)) (e.tInv x x)) := by
  let u := e.F.mapHom (braidPower A x k)
  let p : Both D.toGrayMonoid (D.id₁ _) (D.comp₁ (e.t x x) (e.tInv x x)) :=
    ⟨(e.tCounit x x).inv, (e.tCounit x x).hom⟩
  exact (((cast (D.hom2Cat.comp₁_id u).symm).thenB (hor (same u) p)).thenB
    (cast (D.hom2Cat.assoc₁ _ _ _).symm)).thenB (hor (slidePower e x k) (same _))

def reflectPowers {m k : Nat}
    (p : D.Hom2 (braidPower D (e.F.mapObj x) m) (braidPower D (e.F.mapObj x) k)) :
    A.Hom2 (braidPower A x m) (braidPower A x k) :=
  pullCell e.homEquiv (D.vcomp (conjugate e x k).backward
    (D.vcomp (D.whiskerR₁ (D.whiskerL₁ (e.t x x) p) (e.tInv x x))
      (conjugate e x m).forward))

end Transport
#print axioms Transport.reflectPowers
end Miranda3125
