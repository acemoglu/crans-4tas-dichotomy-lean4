import WeakRoutes

/-!
# Raw coherence laws of a braiding on a weak tensor

The ten higher laws of a braided monoidal bicategory for the data of `WeakInput`: a weak
tensor `T`, its associator equivalence `A`, a pentagonator `π`, a braiding `r` and two
families of hexagon cells `h`. Everything is stated with the weak structure itself. No
strictness is assumed and no cell is suppressed: every associator, compositor and
pentagonator that occurs in a law is written down.

The laws are the naturality of the two hexagon families in each variable, i.e. the
modification equations, and the four laws B1 to B4.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Weak
open Frames Replace Tracked
open Route (one cons append)
set_option autoImplicit false

variable {B : Bicategory} {T : Bin B}

section Generators
variable (A : Assoc3 T) (π : Pentagon A) (r : Crossing T) (h : Hexagons A.fam r)

/-- The associator `(a ⊗ b) ⊗ c → a ⊗ (b ⊗ c)`. -/
abbrev al (a b c : B.Obj) : B.Hom (mul T (mul T a b) c) (mul T a (mul T b c)) :=
  A.toFun.app ((a, b), c)
/-- Its chosen inverse. -/
abbrev ai (a b c : B.Obj) : B.Hom (mul T a (mul T b c)) (mul T (mul T a b) c) :=
  A.invFun.app ((a, b), c)
/-- The braiding `a ⊗ b → b ⊗ a`. -/
abbrev br (a b : B.Obj) : B.Hom (mul T a b) (mul T b a) := r.toFun.app (a, b)

variable {a a' b b' c c' : B.Obj}

/-! ### Naturality of the associator and of its inverse in one variable -/
def nat₁ (u : B.Hom a a') (b c : B.Obj) :
    Cell (al A a' b c ∷ ⟨wr T (wr T u b) c⟩ₑ) (wr T u (mul T b c) ∷ ⟨al A a b c⟩ₑ) :=
  B.vcomp (B.hcomp (act₂ T (B.id₂ u) (actIdInv T b c)) (B.id₂ (al A a b c)))
    (A.toFun.natHom (a := ((a, b), c)) (b := ((a', b), c)) ((u, B.id₁ b), B.id₁ c))
def nat₁' (u : B.Hom a a') (b c : B.Obj) :
    Cell (wr T u (mul T b c) ∷ ⟨al A a b c⟩ₑ) (al A a' b c ∷ ⟨wr T (wr T u b) c⟩ₑ) :=
  B.vcomp (A.toFun.natInv (a := ((a, b), c)) (b := ((a', b), c)) ((u, B.id₁ b), B.id₁ c))
    (B.hcomp (act₂ T (B.id₂ u) (actId T b c)) (B.id₂ (al A a b c)))
def nat₂ (a : B.Obj) (v : B.Hom b b') (c : B.Obj) :
    Cell (al A a b' c ∷ ⟨wr T (wl T a v) c⟩ₑ) (wl T a (wr T v c) ∷ ⟨al A a b c⟩ₑ) :=
  A.toFun.natHom (a := ((a, b), c)) (b := ((a, b'), c)) ((B.id₁ a, v), B.id₁ c)
def nat₃ (a b : B.Obj) (w : B.Hom c c') :
    Cell (al A a b c' ∷ ⟨wl T (mul T a b) w⟩ₑ) (wl T a (wl T b w) ∷ ⟨al A a b c⟩ₑ) :=
  B.vcomp (A.toFun.natHom (a := ((a, b), c)) (b := ((a, b), c')) ((B.id₁ a, B.id₁ b), w))
    (B.hcomp (B.id₂ (al A a b c')) (act₂ T (actId T a b) (B.id₂ w)))
def inv₁ (u : B.Hom a a') (b c : B.Obj) :
    Cell (ai A a' b c ∷ ⟨wr T u (mul T b c)⟩ₑ) (wr T (wr T u b) c ∷ ⟨ai A a b c⟩ₑ) :=
  B.vcomp (A.invFun.natHom (a := ((a, b), c)) (b := ((a', b), c)) ((u, B.id₁ b), B.id₁ c))
    (B.hcomp (B.id₂ (ai A a' b c)) (act₂ T (B.id₂ u) (actId T b c)))
def inv₂ (a : B.Obj) (v : B.Hom b b') (c : B.Obj) :
    Cell (ai A a b' c ∷ ⟨wl T a (wr T v c)⟩ₑ) (wr T (wl T a v) c ∷ ⟨ai A a b c⟩ₑ) :=
  A.invFun.natHom (a := ((a, b), c)) (b := ((a, b'), c)) ((B.id₁ a, v), B.id₁ c)
def inv₃ (a b : B.Obj) (w : B.Hom c c') :
    Cell (ai A a b c' ∷ ⟨wl T a (wl T b w)⟩ₑ) (wl T (mul T a b) w ∷ ⟨ai A a b c⟩ₑ) :=
  B.vcomp (B.hcomp (act₂ T (actIdInv T a b) (B.id₂ w)) (B.id₂ (ai A a b c)))
    (A.invFun.natHom (a := ((a, b), c)) (b := ((a, b), c')) ((B.id₁ a, B.id₁ b), w))

/-! ### Unit and counit of the associator equivalence -/
def un (a b c : B.Obj) : B.Hom2 (B.id₁ _) (ai A a b c ∷ ⟨al A a b c⟩ₑ).eval :=
  A.unit.hom.app ((a, b), c)
def un' (a b c : B.Obj) : B.Hom2 (ai A a b c ∷ ⟨al A a b c⟩ₑ).eval (B.id₁ _) :=
  A.unit.inv.app ((a, b), c)
def co (a b c : B.Obj) : B.Hom2 (al A a b c ∷ ⟨ai A a b c⟩ₑ).eval (B.id₁ _) :=
  A.counit.hom.app ((a, b), c)
def co' (a b c : B.Obj) : B.Hom2 (B.id₁ _) (al A a b c ∷ ⟨ai A a b c⟩ₑ).eval :=
  A.counit.inv.app ((a, b), c)

/-! ### Naturality of the braiding in one variable -/
def br₁ (u : B.Hom a a') (c : B.Obj) :
    Cell (br r a' c ∷ ⟨wr T u c⟩ₑ) (wl T c u ∷ ⟨br r a c⟩ₑ) :=
  r.toFun.natHom (a := (a, c)) (b := (a', c)) (u, B.id₁ c)
def br₂ (a : B.Obj) (w : B.Hom c c') :
    Cell (br r a c' ∷ ⟨wl T a w⟩ₑ) (wr T w a ∷ ⟨br r a c⟩ₑ) :=
  r.toFun.natHom (a := (a, c)) (b := (a, c')) (B.id₁ a, w)
def br₂' (a : B.Obj) (w : B.Hom c c') :
    Cell (wr T w a ∷ ⟨br r a c⟩ₑ) (br r a c' ∷ ⟨wl T a w⟩ₑ) :=
  r.toFun.natInv (a := (a, c)) (b := (a, c')) (B.id₁ a, w)

/-! ### Interchange of 1-cells in different factors -/
variable (T) in
def ex (u : B.Hom a a') (v : B.Hom b b') :
    Cell (wr T u b' ∷ ⟨wl T a v⟩ₑ) (wl T a' v ∷ ⟨wr T u b⟩ₑ) :=
  B.vcomp (actCompInv T (B.id₁ a') u v (B.id₁ b))
    (B.vcomp (act₂ T (B.vcomp (B.leftUnitorInv u) (B.rightUnitorHom u))
        (B.vcomp (B.rightUnitorInv v) (B.leftUnitorHom v)))
      (actComp T u (B.id₁ a) (B.id₁ b') v))
variable (T) in
def ex' (u : B.Hom a a') (v : B.Hom b b') :
    Cell (wl T a' v ∷ ⟨wr T u b⟩ₑ) (wr T u b' ∷ ⟨wl T a v⟩ₑ) :=
  B.vcomp (actCompInv T u (B.id₁ a) (B.id₁ b') v)
    (B.vcomp (act₂ T (B.vcomp (B.rightUnitorInv u) (B.leftUnitorHom u))
        (B.vcomp (B.leftUnitorInv v) (B.rightUnitorHom v)))
      (actComp T (B.id₁ a') u v (B.id₁ b)))

/-! ### The pentagonator and the hexagon cells -/
def pe (k h g f : B.Obj) :
    Cell (wl T k (al A h g f) ∷ al A k (mul T h g) f ∷ ⟨wr T (al A k h g) f⟩ₑ)
      (al A k h (mul T g f) ∷ ⟨al A (mul T k h) g f⟩ₑ) := (π k h g f).hom
def pe' (k h g f : B.Obj) :
    Cell (al A k h (mul T g f) ∷ ⟨al A (mul T k h) g f⟩ₑ)
      (wl T k (al A h g f) ∷ al A k (mul T h g) f ∷ ⟨wr T (al A k h g) f⟩ₑ) := (π k h g f).inv

/-- The long side of the first hexagon. -/
abbrev path₁ (a b c : B.Obj) : Route B (mul T (mul T a b) c) (mul T c (mul T a b)) :=
  al A c a b ∷ wr T (br r a c) b ∷ ai A a c b ∷ wl T a (br r b c) ∷ ⟨al A a b c⟩ₑ
/-- The long side of the second hexagon. -/
abbrev path₂ (a b c : B.Obj) : Route B (mul T a (mul T b c)) (mul T (mul T b c) a) :=
  ai A b c a ∷ wl T b (br r a c) ∷ al A b a c ∷ wr T (br r a b) c ∷ ⟨ai A a b c⟩ₑ
variable {A r}
def he₁ (a b c : B.Obj) : Cell ⟨br r (mul T a b) c⟩ₑ (path₁ A r a b c) := (h.first a b c).hom
def he₁' (a b c : B.Obj) : Cell (path₁ A r a b c) ⟨br r (mul T a b) c⟩ₑ := (h.first a b c).inv
def he₂ (a b c : B.Obj) : Cell ⟨br r a (mul T b c)⟩ₑ (path₂ A r a b c) := (h.second a b c).hom
def he₂' (a b c : B.Obj) : Cell (path₂ A r a b c) ⟨br r a (mul T b c)⟩ₑ := (h.second a b c).inv
end Generators

/-! ### Mates of the pentagonator

The pentagonator with some associators moved to the other side as inverses. Each cell is a
pasting of the pentagonator with units and counits of the associator equivalence. -/
section Mates
variable {A : Assoc3 T} (π : Pentagon A) (a b c d : B.Obj)

def ma₁ : Cell (al A a b (mul T c d) ∷ al A (mul T a b) c d ∷ ⟨wr T (ai A a b c) d⟩ₑ)
    (wl T a (al A b c d) ∷ ⟨al A a (mul T b c) d⟩ₑ) :=
  (pe' A π a b c d ▷ ⟨wr T (ai A a b c) d⟩ₑ) ≫
    (_ ◁ Cell.delR (al A a (mul T b c) d) (counitTenR T (co A a b c) d))
def ma₂ : Cell (al A a (mul T b c) d ∷ ⟨wr T (al A a b c) d⟩ₑ)
    (wl T a (ai A b c d) ∷ al A a b (mul T c d) ∷ ⟨al A (mul T a b) c d⟩ₑ) :=
  (Cell.insL (unitTenL T a (un A b c d)) (al A a (mul T b c) d) ▷ ⟨wr T (al A a b c) d⟩ₑ) ≫
    (_ ◁ pe A π a b c d)
def ma₃ : Cell (al A (mul T a b) c d ∷ ⟨wr T (ai A a b c) d⟩ₑ)
    (ai A a b (mul T c d) ∷ wl T a (al A b c d) ∷ ⟨al A a (mul T b c) d⟩ₑ) :=
  (Cell.insL (un A a b (mul T c d)) (al A (mul T a b) c d) ▷ ⟨wr T (ai A a b c) d⟩ₑ) ≫
    (_ ◁ ma₁ π a b c d)
def ma₄ : Cell (al A a (mul T b c) d ∷ wr T (al A a b c) d ∷ ⟨ai A (mul T a b) c d⟩ₑ)
    (wl T a (ai A b c d) ∷ ⟨al A a b (mul T c d)⟩ₑ) :=
  (ma₂ π a b c d ▷ ⟨ai A (mul T a b) c d⟩ₑ) ≫
    (_ ◁ Cell.delR (al A a b (mul T c d)) (co A (mul T a b) c d))
def ma₅ : Cell (wr T (al A a b c) d ∷ ⟨ai A (mul T a b) c d⟩ₑ)
    (ai A a (mul T b c) d ∷ wl T a (ai A b c d) ∷ ⟨al A a b (mul T c d)⟩ₑ) :=
  (Cell.insL (un A a (mul T b c) d) (wr T (al A a b c) d) ▷ ⟨ai A (mul T a b) c d⟩ₑ) ≫
    (_ ◁ ma₄ π a b c d)
def ma₆ : Cell (al A (mul T a b) c d ∷ wr T (ai A a b c) d ∷ ⟨ai A a (mul T b c) d⟩ₑ)
    (ai A a b (mul T c d) ∷ ⟨wl T a (al A b c d)⟩ₑ) :=
  (ma₃ π a b c d ▷ ⟨ai A a (mul T b c) d⟩ₑ) ≫
    (_ ◁ Cell.delR (wl T a (al A b c d)) (co A a (mul T b c) d))
def ma₇ : Cell (al A (mul T a b) c d ∷ wr T (ai A a b c) d ∷ ai A a (mul T b c) d ∷
      ⟨wl T a (ai A b c d)⟩ₑ) ⟨ai A a b (mul T c d)⟩ₑ :=
  (ma₆ π a b c d ▷ ⟨wl T a (ai A b c d)⟩ₑ) ≫
    Cell.delR (ai A a b (mul T c d)) (counitTenL T a (co A b c d))
def ma₈ : Cell (ai A a b (mul T c d) ∷ ⟨wl T a (al A b c d)⟩ₑ)
    (al A (mul T a b) c d ∷ wr T (ai A a b c) d ∷ ⟨ai A a (mul T b c) d⟩ₑ) :=
  (_ ◁ Cell.insR (wl T a (al A b c d)) (co' A a (mul T b c) d)) ≫
    (_ ◁ _ ◁ (Cell.insR (al A a (mul T b c) d) (unitTenR T (co' A a b c) d) ▷
      ⟨ai A a (mul T b c) d⟩ₑ)) ≫
    (_ ◁ (pe A π a b c d ▷ (wr T (ai A a b c) d ∷ ⟨ai A a (mul T b c) d⟩ₑ))) ≫
    (Cell.delL (un' A a b (mul T c d)) (al A (mul T a b) c d) ▷
      (wr T (ai A a b c) d ∷ ⟨ai A a (mul T b c) d⟩ₑ))
def ma₉ : Cell (ai A a (mul T b c) d ∷ wl T a (ai A b c d) ∷ ⟨al A a b (mul T c d)⟩ₑ)
    (wr T (al A a b c) d ∷ ⟨ai A (mul T a b) c d⟩ₑ) :=
  (_ ◁ _ ◁ Cell.insR (al A a b (mul T c d)) (co' A (mul T a b) c d)) ≫
    (_ ◁ _ ◁ (pe' A π a b c d ▷ ⟨ai A (mul T a b) c d⟩ₑ)) ≫
    (_ ◁ (Cell.delL (counitTenL T a (un' A b c d)) (al A a (mul T b c) d) ▷
      (wr T (al A a b c) d ∷ ⟨ai A (mul T a b) c d⟩ₑ))) ≫
    (Cell.delL (un' A a (mul T b c) d) (wr T (al A a b c) d) ▷ ⟨ai A (mul T a b) c d⟩ₑ)
end Mates

/-! ### The structural cells between the two sides of B1, B2 and B3 -/
section Structural
variable {A : Assoc3 T} (π : Pentagon A) (r : Crossing T) (a b c d : B.Obj)

/-- Rebracket the pasted long sides of B1. The braidings only move past associators. -/
def shift₁ : Cell
    (wl T d (al A a b c) ∷ al A d (mul T a b) c ∷ wr T (al A d a b) c ∷
      wr T (wr T (br r a d) b) c ∷ wr T (ai A a d b) c ∷ wr T (wl T a (br r b d)) c ∷
      wr T (al A a b d) c ∷ ai A (mul T a b) d c ∷ wl T (mul T a b) (br r c d) ∷
      ⟨al A (mul T a b) c d⟩ₑ)
    (al A d a (mul T b c) ∷ wr T (br r a d) (mul T b c) ∷ ai A a d (mul T b c) ∷
      wl T a (al A d b c) ∷ wl T a (wr T (br r b d) c) ∷ wl T a (ai A b d c) ∷
      wl T a (wl T b (br r c d)) ∷ wl T a (al A b c d) ∷ al A a (mul T b c) d ∷
      ⟨wr T (al A a b c) d⟩ₑ) :=
  (pe A π d a b c ▷ _) ≫
    (_ ◁ (nat₁ A (br r a d) b c ▷ _)) ≫
    (_ ◁ _ ◁ (ma₃ π a d b c ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ (nat₂ A a (br r b d) c ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (ma₄ π a b d c ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (nat₃ A a b (br r c d) ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ pe' A π a b c d)

/-- Rebracket the pasted long sides of B2. -/
def shift₂ : Cell
    (wr T (al A b c d) a ∷ ai A (mul T b c) d a ∷ wl T (mul T b c) (br r a d) ∷
      al A (mul T b c) a d ∷ wr T (ai A b c a) d ∷ wr T (wl T b (br r a c)) d ∷
      wr T (al A b a c) d ∷ wr T (wr T (br r a b) c) d ∷ wr T (ai A a b c) d ∷
      ⟨ai A a (mul T b c) d⟩ₑ)
    (ai A b (mul T c d) a ∷ wl T b (ai A c d a) ∷ wl T b (wl T c (br r a d)) ∷
      wl T b (al A c a d) ∷ wl T b (wr T (br r a c) d) ∷ wl T b (ai A a c d) ∷
      al A b a (mul T c d) ∷ wr T (br r a b) (mul T c d) ∷ ai A a b (mul T c d) ∷
      ⟨wl T a (al A b c d)⟩ₑ) :=
  (ma₅ π b c d a ▷ _) ≫
    (_ ◁ _ ◁ (nat₃ A b c (br r a d) ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ (ma₁ π b c a d ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ (nat₂ A b (br r a c) d ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (ma₂ π b a c d ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (nat₁ A (br r a b) c d ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ ma₆ π a b c d)

/-- Rebracket the pasted long sides of B3. This cell contains one real interchange, of the
braidings `a ⊗ c → c ⊗ a` and `b ⊗ d → d ⊗ b`. -/
def shift₃ : Cell
    (al A (mul T c d) a b ∷ wr T (ai A c d a) b ∷ wr T (wl T c (br r a d)) b ∷
      wr T (al A c a d) b ∷ wr T (wr T (br r a c) d) b ∷ wr T (ai A a c d) b ∷
      ai A a (mul T c d) b ∷ wl T a (ai A c d b) ∷ wl T a (wl T c (br r b d)) ∷
      wl T a (al A c b d) ∷ wl T a (wr T (br r b c) d) ∷ wl T a (ai A b c d) ∷
      ⟨al A a b (mul T c d)⟩ₑ)
    (ai A c d (mul T a b) ∷ wl T c (al A d a b) ∷ wl T c (wr T (br r a d) b) ∷
      wl T c (ai A a d b) ∷ wl T c (wl T a (br r b d)) ∷ wl T c (al A a b d) ∷
      al A c (mul T a b) d ∷ wr T (al A c a b) d ∷ wr T (wr T (br r a c) b) d ∷
      wr T (ai A a c b) d ∷ wr T (wl T a (br r b c)) d ∷ wr T (al A a b c) d ∷
      ⟨ai A (mul T a b) c d⟩ₑ) :=
  (ma₃ π c d a b ▷ _) ≫
    (_ ◁ _ ◁ (nat₂ A c (br r a d) b ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ (ma₂ π c a d b ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (nat₁ A (br r a c) d b ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (ma₇ π a c d b ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (inv₃ A a c (br r b d) ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (ex T (br r a c) (br r b d) ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ (nat₃ A c a (br r b d) ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (ma₈ π a c b d ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (nat₁' A (br r a c) b d ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (pe' A π c a b d ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (inv₂ A a (br r b c) d ▷ _)) ≫
    (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ ma₉ π a b c d)
end Structural

/-! ### The laws -/
section Laws
variable (A : Assoc3 T) (π : Pentagon A) (r : Crossing T) (h : Hexagons A.fam r)

/-- The six raw naturality laws: the two hexagon families are modifications, that is, they
are natural in each of their three variables. -/
structure RawNatural : Prop where
  /-- The first hexagon is natural in its first variable. -/
  hex₁_nat₁ : ∀ {a a' : B.Obj} (u : B.Hom a a') (b c : B.Obj),
    br₁ r (wr T u b) c ≫ (_ ◁ he₁ h a b c) =
      (he₁ h a' b c ▷ ⟨wr T (wr T u b) c⟩ₑ) ≫ (_ ◁ _ ◁ _ ◁ _ ◁ nat₁ A u b c) ≫
        (_ ◁ _ ◁ _ ◁ (ex' T u (br r b c) ▷ _)) ≫ (_ ◁ _ ◁ (inv₁ A u c b ▷ _)) ≫
        (_ ◁ (Cell.tenR T (br₁ r u c) b ▷ _)) ≫ (nat₂ A c u b ▷ _)
  /-- The first hexagon is natural in its second variable. -/
  hex₁_nat₂ : ∀ (a : B.Obj) {b b' : B.Obj} (v : B.Hom b b') (c : B.Obj),
    br₁ r (wl T a v) c ≫ (_ ◁ he₁ h a b c) =
      (he₁ h a b' c ▷ ⟨wr T (wl T a v) c⟩ₑ) ≫ (_ ◁ _ ◁ _ ◁ _ ◁ nat₂ A a v c) ≫
        (_ ◁ _ ◁ _ ◁ (Cell.tenL T a (br₁ r v c) ▷ _)) ≫ (_ ◁ _ ◁ (inv₃ A a c v ▷ _)) ≫
        (_ ◁ (ex T (br r a c) v ▷ _)) ≫ (nat₃ A c a v ▷ _)
  /-- The first hexagon is natural in its third variable. -/
  hex₁_nat₃ : ∀ (a b : B.Obj) {c c' : B.Obj} (w : B.Hom c c'),
    br₂ r (mul T a b) w ≫ (_ ◁ he₁ h a b c) =
      (he₁ h a b c' ▷ ⟨wl T (mul T a b) w⟩ₑ) ≫ (_ ◁ _ ◁ _ ◁ _ ◁ nat₃ A a b w) ≫
        (_ ◁ _ ◁ _ ◁ (Cell.tenL T a (br₂ r b w) ▷ _)) ≫ (_ ◁ _ ◁ (inv₂ A a w b ▷ _)) ≫
        (_ ◁ (Cell.tenR T (br₂ r a w) b ▷ _)) ≫ (nat₁ A w a b ▷ _)
  /-- The second hexagon is natural in its first variable. -/
  hex₂_nat₁ : ∀ {a a' : B.Obj} (u : B.Hom a a') (b c : B.Obj),
    br₁ r u (mul T b c) ≫ (_ ◁ he₂ h a b c) =
      (he₂ h a' b c ▷ ⟨wr T u (mul T b c)⟩ₑ) ≫ (_ ◁ _ ◁ _ ◁ _ ◁ inv₁ A u b c) ≫
        (_ ◁ _ ◁ _ ◁ (Cell.tenR T (br₁ r u b) c ▷ _)) ≫ (_ ◁ _ ◁ (nat₂ A b u c ▷ _)) ≫
        (_ ◁ (Cell.tenL T b (br₁ r u c) ▷ _)) ≫ (inv₃ A b c u ▷ _)
  /-- The second hexagon is natural in its second variable. -/
  hex₂_nat₂ : ∀ (a : B.Obj) {b b' : B.Obj} (v : B.Hom b b') (c : B.Obj),
    br₂ r a (wr T v c) ≫ (_ ◁ he₂ h a b c) =
      (he₂ h a b' c ▷ ⟨wl T a (wr T v c)⟩ₑ) ≫ (_ ◁ _ ◁ _ ◁ _ ◁ inv₂ A a v c) ≫
        (_ ◁ _ ◁ _ ◁ (Cell.tenR T (br₂ r a v) c ▷ _)) ≫ (_ ◁ _ ◁ (nat₁ A v a c ▷ _)) ≫
        (_ ◁ (ex' T v (br r a c) ▷ _)) ≫ (inv₁ A v c a ▷ _)
  /-- The second hexagon is natural in its third variable. -/
  hex₂_nat₃ : ∀ (a b : B.Obj) {c c' : B.Obj} (w : B.Hom c c'),
    br₂ r a (wl T b w) ≫ (_ ◁ he₂ h a b c) =
      (he₂ h a b c' ▷ ⟨wl T a (wl T b w)⟩ₑ) ≫ (_ ◁ _ ◁ _ ◁ _ ◁ inv₃ A a b w) ≫
        (_ ◁ _ ◁ _ ◁ (ex T (br r a b) w ▷ _)) ≫ (_ ◁ _ ◁ (nat₃ A b a w ▷ _)) ≫
        (_ ◁ (Cell.tenL T b (br₂ r a w) ▷ _)) ≫ (inv₂ A b w a ▷ _)

/-- The ten raw coherence laws: the six naturality laws, and B1, B2, B3 and B4. -/
structure RawLaws : Prop extends RawNatural A r h where
  /-- B1: the two ways to pass one object across a product of three objects agree. -/
  hex₁_assoc : ∀ a b c d : B.Obj,
    br₁ r (al A a b c) d ≫
        (_ ◁ (he₁ h (mul T a b) c d ≫ (_ ◁ (Cell.tenR T (he₁ h a b d) c ▷ _)))) ≫
        shift₁ π r a b c d =
      (he₁ h a (mul T b c) d ≫ (_ ◁ _ ◁ _ ◁ (Cell.tenL T a (he₁ h b c d) ▷ _))) ▷
        ⟨wr T (al A a b c) d⟩ₑ
  /-- B2: the two ways to pass a product of three objects across one object agree. -/
  hex₂_assoc : ∀ a b c d : B.Obj,
    br₂ r a (al A b c d) ≫
        (_ ◁ (he₂ h a (mul T b c) d ≫ (_ ◁ _ ◁ _ ◁ (Cell.tenR T (he₂ h a b c) d ▷ _)))) ≫
        shift₂ π r a b c d =
      (he₂ h a b (mul T c d) ≫ (_ ◁ (Cell.tenL T b (he₂ h a c d) ▷ _))) ▷
        ⟨wl T a (al A b c d)⟩ₑ
  /-- B3: the two ways to exchange two products of two objects agree. -/
  hex_mixed : ∀ a b c d : B.Obj,
    he₁ h a b (mul T c d) ≫ (_ ◁ (Cell.tenR T (he₂ h a c d) b ▷ _)) ≫
        (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (Cell.tenL T a (he₂ h b c d) ▷ _)) ≫
        shift₃ π r a b c d =
      he₂ h (mul T a b) c d ≫ (_ ◁ (Cell.tenL T c (he₁ h a b d) ▷ _)) ≫
        (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (Cell.tenR T (he₁ h a b c) d ▷ _))
  /-- B4: the two proofs of the Yang–Baxter equation agree. -/
  yang_baxter : ∀ a b c : B.Obj,
    (he₁' h b a c ▷ (wr T (br r a b) c ∷ ⟨ai A a b c⟩ₑ)) ≫
        (br₁ r (br r a b) c ▷ ⟨ai A a b c⟩ₑ) ≫ (_ ◁ (he₁ h a b c ▷ ⟨ai A a b c⟩ₑ)) ≫
        (_ ◁ _ ◁ _ ◁ _ ◁ Cell.delR (wl T a (br r b c)) (co A a b c)) =
      (al A c b a ◁ wr T (br r b c) a ◁ he₂' h a b c) ≫
        (_ ◁ br₂' r a (br r b c)) ≫ (_ ◁ (he₂ h a c b ▷ ⟨wl T a (br r b c)⟩ₑ)) ≫
        (Cell.delL (co A c b a) (wl T c (br r a b)) ▷ _)
end Laws
end TriDHTT.CransPowers.Adjoint.Transport.Weak
