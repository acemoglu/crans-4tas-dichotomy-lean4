import CransDichotomy.WordReverse
/-!
# A criterion for constructing pseudonatural adjoint equivalences
The comparison is controlled by a faithful sign and its compositor.
Both directions still require actual cells.
-/
namespace TriDHTT.CransPowers.Coherent.Equiv
open Bridge Check GeneralWord Mark Reduction.Resolution Label Reverse WordBridge
set_option autoImplicit false
local infixr:60 " ⊕ₛ " => Bool.xor
private theorem twice (x y : Bool) : (x ⊕ₛ x ⊕ₛ y) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

local macro "bits" : tactic => `(tactic|
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, twice, Bool.xor_self,
    Bool.xor_false, Bool.false_xor, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true])


structure Chart (C : Bicategory) where
  val : ∀ {a b : C.Obj} {f g : C.Hom a b}, C.Hom2 f g → Bool
  mu : ∀ {a b d : C.Obj}, C.Hom b d → C.Hom a b → Bool
  inj : ∀ {a b : C.Obj} {f g : C.Hom a b} {u v : C.Hom2 f g}, val u = val v → u = v
  i : ∀ {a b : C.Obj} (f : C.Hom a b), val (C.id₂ f) = false
  v : ∀ {a b : C.Obj} {f g h : C.Hom a b} (u : C.Hom2 g h) (r : C.Hom2 f g),
    val (C.vcomp u r) = (val u ⊕ₛ val r)
  h : ∀ {a b d : C.Obj} {g g' : C.Hom b d} {f f' : C.Hom a b} (u : C.Hom2 g g') (r : C.Hom2 f f'),
    val (C.hcomp u r) = (val u ⊕ₛ val r ⊕ₛ mu g f ⊕ₛ mu g' f')
  l : ∀ {a b : C.Obj} (f : C.Hom a b), val (C.leftUnitorHom f) = false
  r : ∀ {a b : C.Obj} (f : C.Hom a b), val (C.rightUnitorHom f) = false
  li : ∀ {a b : C.Obj} (f : C.Hom a b), val (C.leftUnitorInv f) = false
  ri : ∀ {a b : C.Obj} (f : C.Hom a b), val (C.rightUnitorInv f) = false
  a : ∀ {x y z t : C.Obj} (g : C.Hom z t) (f : C.Hom y z) (u : C.Hom x y),
    val (C.assocHom g f u) = false
  ai : ∀ {x y z t : C.Obj} (g : C.Hom z t) (f : C.Hom y z) (u : C.Hom x y),
    val (C.assocInv g f u) = false
  ml : ∀ {a b : C.Obj} (f : C.Hom a b), mu (C.id₁ b) f = false
  mr : ∀ {a b : C.Obj} (f : C.Hom a b), mu f (C.id₁ a) = false

variable {B C : Bicategory} {F G : Pseudofunctor B C} {P : Chart C}
structure Flat (P : Chart C) {x y : C.Obj} (t : C.Hom x y) : Prop where
  l : ∀ {a} (u : C.Hom a x), P.mu t u = false
  r : ∀ {a} (u : C.Hom y a), P.mu u t = false
  outerL : ∀ {a b} (u : C.Hom a x) (v : C.Hom b a), P.mu (C.comp₁ t u) v = P.mu u v
  outerR : ∀ {a b} (u : C.Hom y a) (v : C.Hom a b), P.mu v (C.comp₁ u t) = P.mu v u
  middle : ∀ {a b} (u : C.Hom a x) (v : C.Hom y b), P.mu v (C.comp₁ t u) = P.mu (C.comp₁ v t) u

structure Square (P : Chart C) (F G : Pseudofunctor B C) where
  app : ∀ x, C.Hom (F.mapObj x) (G.mapObj x)
  flat : ∀ x, Flat P (app x)
  cell : ∀ {x y} (u : B.Hom x y),
    C.Iso2 (C.comp₁ (app y) (F.mapHom u)) (C.comp₁ (G.mapHom u) (app x))

abbrev Phase (B : Bicategory) := ∀ {x y : B.Obj}, B.Hom x y → Bool

structure Delta (P : Chart C) (F G : Pseudofunctor B C) (d : Phase B) : Prop where
  cells : ∀ {x y} {f g : B.Hom x y} (u : B.Hom2 f g),
    (P.val (G.mapHom2 u) ⊕ₛ d f) = (d g ⊕ₛ P.val (F.mapHom2 u))
  unit : ∀ x, P.val (G.mapIdHom x) = (d (B.id₁ x) ⊕ₛ P.val (F.mapIdHom x))
  comp : ∀ {x y z} (g : B.Hom y z) (f : B.Hom x y),
    (d (B.comp₁ g f) ⊕ₛ P.val (F.mapCompHom g f)) =
    (P.val (G.mapCompHom g f) ⊕ₛ d f ⊕ₛ d g ⊕ₛ P.mu (G.mapHom g) (G.mapHom f) ⊕ₛ
      P.mu (F.mapHom g) (F.mapHom f))

variable {d : Phase B}
theorem Delta.symm (e : Delta P F G d) : Delta P G F d where
  cells u := by
    have aux {a b c z : Bool} (p : (a ⊕ₛ b) = (c ⊕ₛ z)) : (z ⊕ₛ b) = (c ⊕ₛ a) := by
      have r := congrArg (fun u => u ⊕ₛ a ⊕ₛ z) p
      simp only [Bool.xor_left_comm,Bool.xor_comm,twice,Bool.xor_self,Bool.xor_false] at r ⊢
      exact r
    exact aux (e.cells u)
  unit x := by rw [e.unit,twice]
  comp g f := by
    have aux {a b c u v s t : Bool} (p : (a ⊕ₛ b) = (c ⊕ₛ u ⊕ₛ v ⊕ₛ s ⊕ₛ t)) :
        (a ⊕ₛ c) = (b ⊕ₛ u ⊕ₛ v ⊕ₛ t ⊕ₛ s) := by
      have r := congrArg (fun z => z ⊕ₛ b ⊕ₛ c) p
      simp only [Bool.xor_left_comm,Bool.xor_comm,twice] at r ⊢
      exact r
    exact aux (e.comp g f)

def trans (u : Square P F G) (e : Delta P F G d)
    (r : ∀ {x y} (f : B.Hom x y), P.val (u.cell f).hom = d f) : PseudonaturalTrans F G where
  app := u.app
  natHom f := (u.cell f).hom
  natInv f := (u.cell f).inv
  nat_inv_hom f := (u.cell f).inv_hom
  nat_hom_inv f := (u.cell f).hom_inv
  nat_naturality := by
    intro _ _ _ _ a
    apply P.inj
    simp only [P.v,P.h,P.i,(u.flat _).l,(u.flat _).r,r,Bool.xor_false,Bool.false_xor]
    exact e.cells a
  nat_id x := by
    apply P.inj
    simp only [P.v,P.h,P.i,P.li,P.r,(u.flat _).l,(u.flat _).r,r,Bool.xor_false,Bool.false_xor]
    exact e.unit x
  nat_comp := by
    intro x y z g f
    apply P.inj
    simp only [P.v,P.h,P.i,P.a,P.ai,(u.flat _).l,(u.flat _).r,r,
      (u.flat _).outerL,(u.flat _).outerR,(u.flat _).middle,Bool.xor_false,Bool.false_xor]
    rw [e.comp]
    bits


structure Pair (P : Chart C) (F G : Pseudofunctor B C) (d : Phase B) where
  a : Square P F G
  b : Square P G F
  delta : Delta P F G d
  sa : ∀ {x y} (f : B.Hom x y), P.val (a.cell f).hom = d f
  sb : ∀ {x y} (f : B.Hom x y), P.val (b.cell f).hom = d f
  eta : ∀ x, C.Iso2 (C.id₁ (F.mapObj x)) (C.comp₁ (b.app x) (a.app x))
  eps : ∀ x, C.Iso2 (C.id₁ (G.mapObj x)) (C.comp₁ (a.app x) (b.app x))
  zero : ∀ x, P.val (eta x).hom = false ∧ P.val (eps x).hom = false

namespace Pair
variable (u : Pair P F G d)
def rev : Pair P G F d where
  a := u.b
  b := u.a
  delta := u.delta.symm
  sa := u.sb
  sb := u.sa
  eta := u.eps
  eps := u.eta
  zero x := (u.zero x).symm

def go := trans u.a u.delta u.sa
def ret := trans u.b u.delta.symm u.sb

theorem invZero {x y : C.Obj} {a b : C.Hom x y} (i : C.Iso2 a b) (e : P.val i.hom = false) :
    P.val i.inv = false := by
  have h := P.v i.inv i.hom
  rw [i.inv_hom,P.i,e,Bool.xor_false] at h
  exact h.symm

theorem doubled {x y} (f : B.Hom x y) :
    P.val ((u.ret.vcomp u.go).natHom f) = false := by
  simp only [PseudonaturalTrans.vcomp,ret,go,trans]
  simp only [P.v,P.h,P.i,P.a,P.ai,(u.a.flat _).r,(u.b.flat _).l,u.sa,u.sb]
  bits

def unitMod : InvertibleModification (PseudonaturalTrans.id F) (u.ret.vcomp u.go) where
  hom := {
    app := fun x => (u.eta x).hom
    naturality := by
      intro x y f
      apply P.inj
      simp only [P.v,u.doubled,PseudonaturalTrans.id,P.l,P.ri]
      erw [P.h,P.h]
      dsimp only [PseudonaturalTrans.vcomp,go,ret,trans]
      erw [(u.zero x).1,(u.zero y).1,
        (u.a.flat x).outerR,(u.b.flat y).outerL,(u.a.flat y).l,(u.b.flat x).r]
      simp only [P.i,P.ml,P.mr,Bool.xor_false]
  }
  inv := {
    app := fun x => (u.eta x).inv
    naturality := by
      intro x y f
      apply P.inj
      simp only [P.v,u.doubled,PseudonaturalTrans.id,P.l,P.ri]
      erw [P.h,P.h]
      dsimp only [PseudonaturalTrans.vcomp,go,ret,trans]
      erw [invZero _ (u.zero x).1,invZero _ (u.zero y).1,
        (u.a.flat x).outerR,(u.b.flat y).outerL,(u.a.flat y).l,(u.b.flat x).r]
      simp only [P.i,P.ml,P.mr,Bool.xor_false]
  }
  inv_hom x := (u.eta x).inv_hom
  hom_inv x := (u.eta x).hom_inv

def adj : PseudonaturalAdjointEquiv F G where
  toFun := u.go
  invFun := u.ret
  unit := u.unitMod
  counit := u.rev.unitMod.symm
  triangle_left := by
    intro x
    apply P.inj
    simp only [InvertibleModification.symm,unitMod,rev,ret,go,trans]
    repeat' erw [P.v]
    erw [P.h,P.h]
    erw [P.l,P.ri,P.ai,(u.zero x).1,invZero _ (u.zero x).2]
    simp only [P.i,(u.a.flat _).l,(u.a.flat _).r,Bool.xor_false]
  triangle_right := by
    intro x
    apply P.inj
    simp only [InvertibleModification.symm,unitMod,rev,ret,go,trans]
    repeat' erw [P.v]
    erw [P.h,P.h]
    erw [P.li,P.r,P.a,(u.zero x).1,invZero _ (u.zero x).2]
    simp only [P.i,(u.b.flat _).l,(u.b.flat _).r,Bool.xor_false]
end Pair



section
variable {K : Strict2Cat} (p : Chart (Bicategory.ofStrict2Cat K))
local notation "T" => Bicategory.ofStrict2Cat K

theorem reflFlat (x : K.Obj) : Flat p (K.id₁ x) where
  l := p.ml
  r := p.mr
  outerL u v := congrArg (fun t => p.mu t v) (K.id_comp₁ u)
  outerR u v := congrArg (p.mu v) (K.comp₁_id u)
  middle u v := (congrArg (p.mu v) (K.id_comp₁ u)).trans
    (congrArg (fun t => p.mu t u) (K.comp₁_id v)).symm

def eqIso {x y : K.Obj} {a b : K.Hom x y} (h : a = b) : (T).Iso2 a b := by
  cases h
  exact ⟨K.id₂ _,K.id₂ _,K.id_vcomp _,K.id_vcomp _⟩

theorem eqIso_zero {x y : K.Obj} {a b : K.Hom x y} (h : a = b) :
    p.val (eqIso (K:=K) h).hom = false := by cases h; exact p.i _

def pad {x y : K.Obj} {a b : K.Hom x y} (i : (T).Iso2 a b) :
    (T).Iso2 (K.comp₁ (K.id₁ y) a) (K.comp₁ b (K.id₁ x)) := by
  rw [K.id_comp₁,K.comp₁_id]
  exact i

theorem pad_val {x y : K.Obj} {a b : K.Hom x y} (i : (T).Iso2 a b) :
    p.val (pad (K:=K) i).hom = p.val i.hom := by
  have aux (c e : K.Hom x y) (hc : c = a) (he : e = b) :
      p.val (show (T).Iso2 c e from by rw [hc,he]; exact i).hom = p.val i.hom := by
    cases hc; cases he; rfl
  exact aux _ _ (K.id_comp₁ a) (K.comp₁_id b)

def flip {x y : K.Obj} {a b : K.Hom x y} (i : (T).Iso2 a b) : (T).Iso2 b a :=
  ⟨i.inv,i.hom,i.hom_inv,i.inv_hom⟩

theorem flip_val {x y : K.Obj} {a b : K.Hom x y} (i : (T).Iso2 a b) :
    p.val (flip (K:=K) i).hom = p.val i.hom := by
  have e := p.v i.inv i.hom
  rw [i.inv_hom,p.i] at e
  have cancel {a b : Bool} (h : false = (a ⊕ₛ b)) : a = b := by
    cases a <;> cases b <;> first | rfl | contradiction
  exact cancel e

def sameObjects (f g : Pseudofunctor B (T)) (e : f.mapObj = g.mapObj)
    (i : ∀ {x y : B.Obj} (a : B.Hom x y),
      (T).Iso2 (f.mapHom a) (e.symm ▸ g.mapHom a : K.Hom (f.mapObj x) (f.mapObj y)))
    (d : Phase B) (h : Delta p f g d)
    (s : ∀ {x y : B.Obj} (a : B.Hom x y), p.val (i a).hom = d a) : Pair p f g d := by
  cases f; cases g
  dsimp only at e
  cases e
  exact {
    a := { app := fun _ => K.id₁ _, flat := fun _ => reflFlat p _, cell := fun a => pad (K:=K) (i a) }
    b := { app := fun _ => K.id₁ _, flat := fun _ => reflFlat p _, cell := fun a => pad (K:=K) (flip (K:=K) (i a)) }
    delta := h
    sa := fun a => (pad_val p (i a)).trans (s a)
    sb := fun a => (pad_val p _).trans ((flip_val p (i a)).trans (s a))
    eta := fun _ => eqIso (K:=K) (K.id_comp₁ _).symm
    eps := fun _ => eqIso (K:=K) (K.id_comp₁ _).symm
    zero := fun _ => ⟨eqIso_zero p _,eqIso_zero p _⟩ }
end



#print axioms Pair.adj
#print axioms sameObjects
end TriDHTT.CransPowers.Coherent.Equiv

