import Miranda3125.CransDiagramCheck

/-! The algebraic step from a locally thin bigroupoid to its fundamental
groupoid. No representatives of quotient classes are chosen. -/
namespace Miranda3125
open TriDHTT.CransPowers.Coherent.FreeBraid
set_option autoImplicit false
open TriDHTT TriDHTT.CransPowers TriDHTT.CransPowers.Bridge
open TriDHTT.CransPowers.Adjoint
open TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full

namespace Truncation

structure ThinGroupoids (B : Bicategory) : Prop where
  unique : ∀ {x y : B.Obj} {f g : B.Hom x y} (p q : B.Hom2 f g), p = q
  reverse : ∀ {x y : B.Obj} {f g : B.Hom x y}, B.Hom2 f g → Nonempty (B.Hom2 g f)

section
variable {B : Bicategory} (h : ThinGroupoids B) {x y z t : B.Obj}

def relation (x y : B.Obj) : Setoid (B.Hom x y) where
  r f g := Nonempty (B.Hom2 f g)
  iseqv := ⟨fun f => ⟨B.id₂ f⟩, fun ⟨p⟩ => h.reverse p,
    fun ⟨p⟩ ⟨q⟩ => ⟨B.vcomp q p⟩⟩

def Q (x y : B.Obj) := Quotient (relation h x y)
def q (f : B.Hom x y) : Q h x y := Quotient.mk _ f

theorem sound {f g : B.Hom x y} (p : B.Hom2 f g) : q h f = q h g :=
  Quotient.sound (show Nonempty (B.Hom2 f g) from ⟨p⟩)

def compose : Q h y z → Q h x y → Q h x z :=
  Quotient.lift₂ (fun g f => q h (B.comp₁ g f))
    (fun _ _ _ _ ⟨p⟩ ⟨r⟩ => sound h (B.hcomp p r))

structure Cell {X : Type} (f g : X) : Type where
  eq : f = g

theorem uniq {X : Type} {f g : X} (u v : Cell f g) : u = v := by cases u; cases v; rfl
local macro "onlyCell" : tactic => `(tactic| (intros; apply uniq))

def cat : Strict2Cat where
  Obj := B.Obj
  Hom := Q h
  Hom2 := Cell
  id₁ x := q h (B.id₁ x)
  comp₁ := compose h
  id_comp₁ f := by induction f using Quotient.inductionOn with | _ a => exact sound h (B.leftUnitorHom a)
  comp₁_id f := by induction f using Quotient.inductionOn with | _ a => exact sound h (B.rightUnitorHom a)
  assoc₁ f g r := by
    induction f using Quotient.inductionOn with | _ f =>
    induction g using Quotient.inductionOn with | _ g =>
    induction r using Quotient.inductionOn with | _ r =>
    exact sound h (B.assocHom f g r)
  id₂ _ := ⟨rfl⟩
  vcomp p r := ⟨r.eq.trans p.eq⟩
  hcomp p r := ⟨congr (congrArg (compose h) p.eq) r.eq⟩
  id_vcomp := by onlyCell
  vcomp_id := by onlyCell
  vcomp_assoc := by onlyCell
  hcomp_id := by onlyCell
  interchange := by onlyCell
  id_hcomp := by onlyCell
  hcomp_id_right := by onlyCell
  hcomp_assoc := by onlyCell

def project : Pseudofunctor B (Bicategory.ofStrict2Cat (cat h)) where
  mapObj x := x
  mapHom := q h
  mapHom2 p := ⟨sound h p⟩
  map_id₂ := by onlyCell
  map_vcomp := by onlyCell
  mapCompHom _ _ := ⟨rfl⟩
  mapCompInv _ _ := ⟨rfl⟩
  mapComp_inv_hom := by onlyCell
  mapComp_hom_inv := by onlyCell
  mapComp_natural := by onlyCell
  mapIdHom _ := ⟨rfl⟩
  mapIdInv _ := ⟨rfl⟩
  mapId_inv_hom := by onlyCell
  mapId_hom_inv := by onlyCell
  map_assoc := by onlyCell
  map_leftUnitor := by onlyCell
  map_rightUnitor := by onlyCell

/-- Surjectivity at dimensions 0 and 1 and bijectivity at dimension 2.
Existence here is propositional. No section of the quotient is needed. -/
def LocalTest {A D : Bicategory} (F : Pseudofunctor A D) : Prop :=
  (∀ y : D.Obj, ∃ x, F.mapObj x = y) ∧
  (∀ x y, ∀ u : D.Hom (F.mapObj x) (F.mapObj y), ∃ f : A.Hom x y, F.mapHom f = u) ∧
  (∀ {x y : A.Obj} {f g : A.Hom x y} (v : D.Hom2 (F.mapHom f) (F.mapHom g)),
    ∃ p : A.Hom2 f g, F.mapHom2 p = v ∧ ∀ r, F.mapHom2 r = v → p = r)

theorem truncation_local : LocalTest (project h) := by
  refine ⟨fun y => ⟨y,rfl⟩, ?_, ?_⟩
  · intro x y u
    change Q h x y at u
    induction u using Quotient.inductionOn with | _ f => exact ⟨f,rfl⟩
  · intro x y f g v
    have e : q h f = q h g := v.eq
    have p : Nonempty (B.Hom2 f g) := Quotient.exact e
    obtain ⟨w⟩ := p
    exact ⟨w, uniq _ _, fun r _ => h.unique w r⟩
end
local macro "onlyCell" : tactic => `(tactic| (intros; apply uniq))

variable {A : Braided} (h : ThinGroupoids A.homBicat) {x y z : A.Obj}

def leftQ (a : A.Obj) : Q h x y → Q h (A.tensor a x) (A.tensor a y) :=
  Quotient.lift (fun f => q h (A.whiskerL a f))
    (fun _ _ ⟨p⟩ => sound h (A.whiskerL2 a p))
def rightQ (a : A.Obj) : Q h x y → Q h (A.tensor x a) (A.tensor y a) :=
  Quotient.lift (fun f => q h (A.whiskerR f a))
    (fun _ _ ⟨p⟩ => sound h (A.whiskerR2 p a))

theorem castQ (e : x = y) :
    (cat h).eqToHom₁ e = q h (A.eqToHom₁ e) := by cases e; rfl

theorem castSquare {a b c d : A.Obj} (e : b = d) (i : a = c) (f : A.Hom a b) (g : A.Hom c d)
    (w : A.comp₁ (A.eqToHom₁ e) f = A.comp₁ g (A.eqToHom₁ i)) :
    compose h ((cat h).eqToHom₁ e) (q h f) = compose h (q h g) ((cat h).eqToHom₁ i) := by
  rw [castQ h e, castQ h i]
  exact congrArg (q h) w

def coreQ : GrayCore where
  Obj := Unit
  hom _ _ := cat h
  id₁ _ := A.unit
  comp₁ := A.tensor
  id_comp₁ := A.G.id_comp₁
  comp₁_id := A.G.comp₁_id
  assoc₁ := A.G.assoc₁
  whiskerL₂ := fun {_ _ _} a {_ _} f => leftQ h a f
  whiskerR₂ := fun {_ _ _ _ _} f a => rightQ h a f
  whiskerL₃ := fun {_ _ _} a {_ _ _ _} p => ⟨congrArg (leftQ h a) p.eq⟩
  whiskerR₃ := fun {_ _ _ _ _ _ _} p a => ⟨congrArg (rightQ h a) p.eq⟩
  whiskerL₂_id a b := congrArg (q h) (A.G.whiskerL₂_id a b)
  whiskerL₂_comp := by
    intros; rename_i g f
    induction g using Quotient.inductionOn with | _ g =>
    induction f using Quotient.inductionOn with | _ f =>
    exact congrArg (q h) (A.G.whiskerL₂_comp _ g f)
  whiskerR₂_id a b := congrArg (q h) (A.G.whiskerR₂_id a b)
  whiskerR₂_comp := by
    intros; rename_i g f a
    induction g using Quotient.inductionOn with | _ g =>
    induction f using Quotient.inductionOn with | _ f =>
    exact congrArg (q h) (A.G.whiskerR₂_comp g f a)
  id_whiskerL₂ f := by
    induction f using Quotient.inductionOn with | _ f =>
    exact castSquare h _ _ _ _ (A.G.id_whiskerL₂ f)
  whiskerR_id₂ f := by
    induction f using Quotient.inductionOn with | _ f =>
    exact castSquare h _ _ _ _ (A.G.whiskerR_id₂ f)
  comp_whiskerL₂ := by
    intros; rename_i f
    induction f using Quotient.inductionOn with | _ f =>
    exact castSquare h _ _ _ _ (A.G.comp_whiskerL₂ _ _ f)
  whiskerR_comp₂ := by
    intros; rename_i f a b
    induction f using Quotient.inductionOn with | _ f =>
    exact castSquare h _ _ _ _ (A.G.whiskerR_comp₂ f a b)
  whisker_mid₂ := by
    intros; rename_i f a
    induction f using Quotient.inductionOn with | _ f =>
    exact castSquare h _ _ _ _ (A.G.whisker_mid₂ _ f a)
  whiskerL₃_id := by onlyCell
  whiskerL₃_vcomp := by onlyCell
  whiskerL₃_hcomp := by onlyCell
  whiskerR₃_id := by onlyCell
  whiskerR₃_vcomp := by onlyCell
  whiskerR₃_hcomp := by onlyCell
  id_whiskerL₃ := by onlyCell
  whiskerR_id₃ := by onlyCell
  comp_whiskerL₃ := by onlyCell
  whiskerR_comp₃ := by onlyCell
  whisker_mid₃ := by onlyCell

theorem exchange {a b c d : A.Obj} (f : Q h a b) (g : Q h c d) :
    (coreQ h).interSrc (a := ()) (b := ()) (c := ()) f g =
    (coreQ h).interTgt (a := ()) (b := ()) (c := ()) f g := by
  induction f using Quotient.inductionOn with | _ f =>
  induction g using Quotient.inductionOn with | _ g =>
  exact sound h (A.inter f g)

def grayQ : GrayCategory where
  toGrayCore := coreQ h
  inter f g := ⟨exchange h f g⟩
  interInv f g := ⟨(exchange h f g).symm⟩
  inter_inv_comp := by onlyCell
  inter_comp_inv := by onlyCell
  inter_natural := by onlyCell
  inter_id_left := by onlyCell
  inter_id_right := by onlyCell
  inter_comp_left := by onlyCell
  inter_comp_right := by onlyCell
  inter_whiskerL := by onlyCell
  inter_whiskerR := by onlyCell
  inter_whiskerMid := by onlyCell

def N : GrayMonoid := ⟨grayQ h, ()⟩

def R (a b : A.Obj) := q h (A.R a b)

theorem first (a b c : A.Obj) :
    R h (A.tensor a b) c = (N h).splitFirst (R h) a b c := by
  unfold GrayMonoid.splitFirst
  have eq (x y : (N h).Obj) (e : x = y) : (N h).eqToHom₁ e = q h (A.eqToHom₁ e) := castQ h e
  simp only [eq]
  exact sound h (A.hex₁ a b c).hom

theorem second (a b c : A.Obj) :
    R h a (A.tensor b c) = (N h).splitSecond (R h) a b c := by
  unfold GrayMonoid.splitSecond
  have eq (x y : (N h).Obj) (e : x = y) : (N h).eqToHom₁ e = q h (A.eqToHom₁ e) := castQ h e
  simp only [eq]
  exact sound h (A.hex₂ a b c).hom

theorem moveL (u : Q h x y) (a : A.Obj) :
    (N h).comp₁ (R h y a) ((N h).whiskerR u a) = (N h).comp₁ ((N h).whiskerL a u) (R h x a) := by
  induction u using Quotient.inductionOn with | _ u => exact sound h (A.move₁ u a).hom

theorem moveR (a : A.Obj) (u : Q h x y) :
    (N h).comp₁ (R h a y) ((N h).whiskerL a u) = (N h).comp₁ ((N h).whiskerR u a) (R h a x) := by
  induction u using Quotient.inductionOn with | _ u => exact sound h (A.move₂ a u).hom

def isoQ {f g : Q h x y} (p : f = g) : (N h).homBicat.Iso2 f g :=
  ⟨⟨p⟩, ⟨p.symm⟩, uniq _ _, uniq _ _⟩
def strictQ {f g : Q h x y} (p : f = g) : (cat h).Iso2 f g :=
  ⟨⟨p⟩, ⟨p.symm⟩, uniq _ _, uniq _ _⟩

theorem canonical {f g : Q h x y} (p : Cell f g) :
    (cat h).IsEqToHom₂ p := ⟨p.eq, uniq _ _⟩

def braidQ : Braided where
  toGrayMonoid := N h
  R := R h
  S x y := q h (A.S x y)
  cup x y := strictQ h (sound h (A.cup x y).hom)
  capInv x y := strictQ h (sound h (A.capInv x y).hom)
  triangleR := by intros; unfold Zigzag; apply uniq
  triangleS := by intros; unfold Zigzag; apply uniq
  move₁ := fun u y => isoQ h (moveL h u y)
  move₂ := fun x {_ _} v => isoQ h (moveR h x v)
  hex₁ x y z := isoQ h (first h x y z)
  hex₂ x y z := isoQ h (second h x y z)
  R_unitL x := (congrArg (q h) (A.R_unitL x)).trans (castQ h _).symm
  R_unitR x := (congrArg (q h) (A.R_unitR x)).trans (castQ h _).symm
  move₁_nat2 := by onlyCell
  move₂_nat2 := by onlyCell
  move₁_id _ _ := canonical h _
  move₂_id _ _ := canonical h _
  move₁_comp := by onlyCell
  move₂_comp := by onlyCell
  move_interchange := by onlyCell

open Wire.Packed Boundary MirandaCheck

theorem agree {P Q : SetC (braidQ h)} (p : Meaningful P Q) : P = Q := by
  obtain ⟨_,_,_,_,u,v,_,_,e⟩ := p
  exact e.mpr (uniq u v)

def sharp : FullCrans4Tas where
  toBraided := braidQ h
  hex₁_unitL _ _ := canonical h _
  hex₁_unitM _ _ := canonical h _
  hex₁_unitR _ _ := canonical h _
  hex₂_unitL _ _ := canonical h _
  hex₂_unitM _ _ := canonical h _
  hex₂_unitR _ _ := canonical h _
  hex₁_nat₁ := fun {_ _} a b c => agree h (hex₁_nat₁_faces (braidQ h) a b c)
  hex₁_nat₂ := fun a {_ _} b c => agree h (hex₁_nat₂_faces (braidQ h) a b c)
  hex₁_nat₃ := fun a b {_ _} c => agree h (hex₁_nat₃_faces (braidQ h) a b c)
  hex₂_nat₁ := fun {_ _} a b c => agree h (hex₂_nat₁_faces (braidQ h) a b c)
  hex₂_nat₂ := fun a {_ _} b c => agree h (hex₂_nat₂_faces (braidQ h) a b c)
  hex₂_nat₃ := fun a b {_ _} c => agree h (hex₂_nat₃_faces (braidQ h) a b c)
  hex₁_assoc := fun a b c d => agree h (hex₁_assoc_faces (braidQ h) a b c d)
  hex₂_assoc := fun a b c d => agree h (hex₂_assoc_faces (braidQ h) a b c d)
  hex_mixed := fun a b c d => agree h (hex_mixed_faces (braidQ h) a b c d)
  yang_baxter := fun a b c => agree h (yang_baxter_faces (braidQ h) a b c)
  R_inv x y := sound h (A.cup x y).inv
  R_rev x y := sound h (A.capInv x y).inv
  first_strict := first h
  second_strict := second h
  hex₁_strict := by onlyCell
  hex₂_strict := by onlyCell
  mixed_sharp _ _ _ _ := canonical h _

/-- Strict braided projection on a common object type. The equations are
for actual arrows. In the locally discrete target all parallel comparison
2-cells agree, including interchangers, slides and hexagons. -/
structure ProjectionLaws : Prop where
  localTest : LocalTest (project h)
  unit : (sharp h).unit = A.unit
  tensor : ∀ x y : A.Obj, (sharp h).tensor x y = A.tensor x y
  id : ∀ x : A.Obj, q h (A.id₁ x) = (sharp h).id₁ x
  comp : ∀ {x y z : A.Obj} (g : A.Hom y z) (f : A.Hom x y),
    q h (A.comp₁ g f) = (sharp h).comp₁ (q h g) (q h f)
  left : ∀ (a : A.Obj) {x y : A.Obj} (f : A.Hom x y),
    q h (A.whiskerL a f) = (sharp h).whiskerL a (q h f)
  right : ∀ {x y : A.Obj} (f : A.Hom x y) (a : A.Obj),
    q h (A.whiskerR f a) = (sharp h).whiskerR (q h f) a
  crossing : ∀ x y, q h (A.R x y) = (sharp h).R x y
  inverse : ∀ x y, q h (A.S x y) = (sharp h).S x y
  discrete : ∀ {x y : (sharp h).Obj} {f g : (sharp h).Hom x y} (p : (sharp h).Hom2 f g),
    (sharp h).hom2Cat.IsEqToHom₂ p
  unique : ∀ {x y : (sharp h).Obj} {f g : (sharp h).Hom x y} (p r : (sharp h).Hom2 f g), p = r

theorem projection_laws : ProjectionLaws h where
  localTest := truncation_local h
  unit := rfl
  tensor _ _ := rfl
  id _ := rfl
  comp _ _ := rfl
  left := by intros; rfl
  right := by intros; rfl
  crossing _ _ := rfl
  inverse _ _ := rfl
  discrete := by intros; exact canonical h _
  unique := by onlyCell

#print axioms truncation_local
#print axioms sharp
#print axioms projection_laws
end Truncation
end Miranda3125
