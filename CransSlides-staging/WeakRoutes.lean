import WeakExpand

/-!
# Pastings in a weak bicategory with a tensor

A `Route` is a nonempty composable string of 1-cells, outermost first, bracketed to the
right. A cell between two routes is an ordinary 2-cell between their composites. This file
defines the operations on such cells that are used to state coherence laws in a weak
bicategory: whiskering by 1-cells on both sides, tensoring with an object on both sides,
and insertion or removal of a string that is isomorphic to an identity. All rebracketing
is done with the associators and unitors of the bicategory and the compositor of the tensor.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Weak
open Frames Replace Tracked
set_option autoImplicit false

/-- A nonempty composable string of 1-cells, outermost first. -/
inductive Route (B : Bicategory) : B.Obj → B.Obj → Type
  | one {a b : B.Obj} (f : B.Hom a b) : Route B a b
  | cons {a b c : B.Obj} (f : B.Hom b c) (p : Route B a b) : Route B a c

namespace Route
variable {B : Bicategory} {a b c d : B.Obj}

/-- The composite, bracketed to the right. -/
def eval {a : B.Obj} : {b : B.Obj} → Route B a b → B.Hom a b
  | _, one f => f
  | _, cons f p => B.comp₁ f p.eval

/-- Concatenation. -/
def append {a b : B.Obj} : {c : B.Obj} → Route B b c → Route B a b → Route B a c
  | _, one f, q => cons f q
  | _, cons f p, q => cons f (append p q)

/-- The composite of a concatenation. -/
def join {a b : B.Obj} : {c : B.Obj} → (p : Route B b c) → (q : Route B a b) →
    B.Iso2 (append p q).eval (B.comp₁ p.eval q.eval)
  | _, one _, _ => ident _
  | _, cons f p, q => chain (postI f (join p q)) (flip (B.assoc f p.eval q.eval))
end Route
open Route (one cons append)

section Cells
variable {B : Bicategory} {a b c d : B.Obj}

/-- A 2-cell between the composites of two routes. -/
abbrev Cell (p q : Route B a b) := B.Hom2 p.eval q.eval

/-- First `k`, then `l`. -/
def Cell.then {p q r : Route B a b} (k : Cell p q) (l : Cell q r) : Cell p r := B.vcomp l k
/-- Whisker by a 1-cell on the outside. -/
def Cell.after (f : B.Hom b c) {p q : Route B a b} (k : Cell p q) : Cell (cons f p) (cons f q) :=
  B.hcomp (B.id₂ f) k
/-- Whisker by a route on the inside. -/
def Cell.before {p q : Route B b c} (k : Cell p q) (r : Route B a b) :
    Cell (append p r) (append q r) :=
  B.vcomp (Route.join q r).inv (B.vcomp (B.hcomp k (B.id₂ r.eval)) (Route.join p r).hom)

/-- Insert a string that is isomorphic to an identity, before a 1-cell. -/
def Cell.insL {p : Route B b b} (k : B.Hom2 (B.id₁ b) p.eval) (f : B.Hom a b) :
    Cell (one f) (append p (one f)) :=
  B.vcomp (Route.join p (one f)).inv (B.vcomp (B.hcomp k (B.id₂ f)) (B.leftUnitorInv f))
/-- Insert a string that is isomorphic to an identity, after a 1-cell. -/
def Cell.insR (f : B.Hom a b) {p : Route B a a} (k : B.Hom2 (B.id₁ a) p.eval) :
    Cell (one f) (cons f p) := B.vcomp (B.hcomp (B.id₂ f) k) (B.rightUnitorInv f)
/-- Remove a string that is isomorphic to an identity, before a 1-cell. -/
def Cell.delL {p : Route B b b} (k : B.Hom2 p.eval (B.id₁ b)) (f : B.Hom a b) :
    Cell (append p (one f)) (one f) :=
  B.vcomp (B.leftUnitorHom f) (B.vcomp (B.hcomp k (B.id₂ f)) (Route.join p (one f)).hom)
/-- Remove a string that is isomorphic to an identity, after a 1-cell. -/
def Cell.delR (f : B.Hom a b) {p : Route B a a} (k : B.Hom2 p.eval (B.id₁ a)) :
    Cell (cons f p) (one f) := B.vcomp (B.rightUnitorHom f) (B.hcomp (B.id₂ f) k)
end Cells

section Tensor
variable {B : Bicategory} (T : Bin B)

/-- `a ⊗ f`. -/
abbrev wl (a : B.Obj) {b c : B.Obj} (f : B.Hom b c) : B.Hom (mul T a b) (mul T a c) :=
  act T (B.id₁ a) f
/-- `f ⊗ a`. -/
abbrev wr {b c : B.Obj} (f : B.Hom b c) (a : B.Obj) : B.Hom (mul T b a) (mul T c a) :=
  act T f (B.id₁ a)

/-- `a ⊗ –` preserves composition. -/
def wlComp (a : B.Obj) {b c d : B.Obj} (g : B.Hom c d) (f : B.Hom b c) :
    B.Hom2 (B.comp₁ (wl T a g) (wl T a f)) (wl T a (B.comp₁ g f)) :=
  B.vcomp (act₂ T (B.leftUnitorHom (B.id₁ a)) (B.id₂ (B.comp₁ g f)))
    (actComp T (B.id₁ a) (B.id₁ a) g f)
def wlCompInv (a : B.Obj) {b c d : B.Obj} (g : B.Hom c d) (f : B.Hom b c) :
    B.Hom2 (wl T a (B.comp₁ g f)) (B.comp₁ (wl T a g) (wl T a f)) :=
  B.vcomp (actCompInv T (B.id₁ a) (B.id₁ a) g f)
    (act₂ T (B.leftUnitorInv (B.id₁ a)) (B.id₂ (B.comp₁ g f)))
/-- `– ⊗ a` preserves composition. -/
def wrComp {b c d : B.Obj} (g : B.Hom c d) (f : B.Hom b c) (a : B.Obj) :
    B.Hom2 (B.comp₁ (wr T g a) (wr T f a)) (wr T (B.comp₁ g f) a) :=
  B.vcomp (act₂ T (B.id₂ (B.comp₁ g f)) (B.leftUnitorHom (B.id₁ a)))
    (actComp T g f (B.id₁ a) (B.id₁ a))
def wrCompInv {b c d : B.Obj} (g : B.Hom c d) (f : B.Hom b c) (a : B.Obj) :
    B.Hom2 (wr T (B.comp₁ g f) a) (B.comp₁ (wr T g a) (wr T f a)) :=
  B.vcomp (actCompInv T g f (B.id₁ a) (B.id₁ a))
    (act₂ T (B.id₂ (B.comp₁ g f)) (B.leftUnitorInv (B.id₁ a)))

/-- Tensor every 1-cell of a route with an object. -/
def tenL (a : B.Obj) {b : B.Obj} : {c : B.Obj} → Route B b c → Route B (mul T a b) (mul T a c)
  | _, one f => one (wl T a f)
  | _, cons f p => cons (wl T a f) (tenL a p)
def tenR (a : B.Obj) {b : B.Obj} : {c : B.Obj} → Route B b c → Route B (mul T b a) (mul T c a)
  | _, one f => one (wr T f a)
  | _, cons f p => cons (wr T f a) (tenR a p)

/-- Collect the tensors of a route into one. -/
def packL (a : B.Obj) {b : B.Obj} : {c : B.Obj} → (p : Route B b c) →
    B.Hom2 (tenL T a p).eval (wl T a p.eval)
  | _, one _ => B.id₂ _
  | _, cons f p => B.vcomp (wlComp T a f p.eval) (B.hcomp (B.id₂ (wl T a f)) (packL a p))
def openL (a : B.Obj) {b : B.Obj} : {c : B.Obj} → (p : Route B b c) →
    B.Hom2 (wl T a p.eval) (tenL T a p).eval
  | _, one _ => B.id₂ _
  | _, cons f p => B.vcomp (B.hcomp (B.id₂ (wl T a f)) (openL a p)) (wlCompInv T a f p.eval)
def packR (a : B.Obj) {b : B.Obj} : {c : B.Obj} → (p : Route B b c) →
    B.Hom2 (tenR T a p).eval (wr T p.eval a)
  | _, one _ => B.id₂ _
  | _, cons f p => B.vcomp (wrComp T f p.eval a) (B.hcomp (B.id₂ (wr T f a)) (packR a p))
def openR (a : B.Obj) {b : B.Obj} : {c : B.Obj} → (p : Route B b c) →
    B.Hom2 (wr T p.eval a) (tenR T a p).eval
  | _, one _ => B.id₂ _
  | _, cons f p => B.vcomp (B.hcomp (B.id₂ (wr T f a)) (openR a p)) (wrCompInv T f p.eval a)

variable {b c : B.Obj}
/-- `a ⊗ k`. -/
def Cell.tenL (a : B.Obj) {p q : Route B b c} (k : Cell p q) :
    Cell (tenL T a p) (tenL T a q) :=
  B.vcomp (openL T a q) (B.vcomp (act₂ T (B.id₂ (B.id₁ a)) k) (packL T a p))
/-- `k ⊗ a`. -/
def Cell.tenR {p q : Route B b c} (k : Cell p q) (a : B.Obj) :
    Cell (tenR T a p) (tenR T a q) :=
  B.vcomp (openR T a q) (B.vcomp (act₂ T k (B.id₂ (B.id₁ a))) (packR T a p))

/-- Tensor a cell that starts at an identity. -/
def unitTenL (a : B.Obj) {p : Route B b b} (k : B.Hom2 (B.id₁ b) p.eval) :
    B.Hom2 (B.id₁ (mul T a b)) (tenL T a p).eval :=
  B.vcomp (openL T a p) (B.vcomp (act₂ T (B.id₂ (B.id₁ a)) k) (actId T a b))
def unitTenR {p : Route B b b} (k : B.Hom2 (B.id₁ b) p.eval) (a : B.Obj) :
    B.Hom2 (B.id₁ (mul T b a)) (tenR T a p).eval :=
  B.vcomp (openR T a p) (B.vcomp (act₂ T k (B.id₂ (B.id₁ a))) (actId T b a))
/-- Tensor a cell that ends at an identity. -/
def counitTenL (a : B.Obj) {p : Route B b b} (k : B.Hom2 p.eval (B.id₁ b)) :
    B.Hom2 (tenL T a p).eval (B.id₁ (mul T a b)) :=
  B.vcomp (actIdInv T a b) (B.vcomp (act₂ T (B.id₂ (B.id₁ a)) k) (packL T a p))
def counitTenR {p : Route B b b} (k : B.Hom2 p.eval (B.id₁ b)) (a : B.Obj) :
    B.Hom2 (tenR T a p).eval (B.id₁ (mul T b a)) :=
  B.vcomp (actIdInv T b a) (B.vcomp (act₂ T k (B.id₂ (B.id₁ a))) (packR T a p))
end Tensor

/-! ### Notation for pastings -/
scoped infixr:67 " ∷ " => Route.cons
scoped notation "⟨" f "⟩ₑ" => Route.one f
scoped infixl:55 " ≫ " => Cell.then
scoped infixr:60 " ◁ " => Cell.after
scoped infixl:61 " ▷ " => Cell.before
end TriDHTT.CransPowers.Adjoint.Transport.Weak
