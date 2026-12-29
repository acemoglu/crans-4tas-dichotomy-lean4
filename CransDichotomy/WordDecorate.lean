import CransDichotomy.WordBoundary
/-! # Adjoining a thin setoid factor to a braided Gray monoid -/
namespace TriDHTT.CransPowers.Coherent
open Bridge Check WordBridge
set_option autoImplicit false

namespace Decorate
open TestMonoid
variable {X : Type} (r : Setoid X) (A : BraidedGrayMonoid)
abbrev core : Strict2CatCore where
  Obj := A.Obj
  Hom x y := A.Hom x y × Arr X
  Hom2 f g := A.Hom2 f.1 g.1 × Thin r f.2 g.2
  id₁ x := ⟨A.id₁ x,.one⟩
  comp₁ g f := ⟨A.comp₁ g.1 f.1,TestMonoid.mul g.2 f.2⟩
  id_comp₁ f := Prod.ext (A.hom2Cat.id_comp₁ f.1) rfl
  comp₁_id f := Prod.ext (A.hom2Cat.comp₁_id f.1) (right f.2)
  assoc₁ f g h := Prod.ext (A.hom2Cat.assoc₁ f.1 g.1 h.1) (TestMonoid.assoc f.2 g.2 h.2)
  id₂ f := ⟨A.id₂ f.1,⟨rfl⟩⟩
  vcomp v u := ⟨A.vcomp v.1 u.1,⟨u.2.down.trans v.2.down⟩⟩
  hcomp v u := ⟨A.hcomp v.1 u.1,⟨(tag_mul r _ _).trans
    ((congr (congrArg TestMonoid.mul v.2.down) u.2.down).trans (tag_mul r _ _).symm)⟩⟩
  id_vcomp u := Prod.ext (A.hom2Cat.id_vcomp u.1) rfl
  vcomp_id u := Prod.ext (A.hom2Cat.vcomp_id u.1) rfl
  vcomp_assoc u v s := Prod.ext (A.hom2Cat.vcomp_assoc u.1 v.1 s.1) rfl
  hcomp_id u v := Prod.ext (A.hom2Cat.hcomp_id u.1 v.1) rfl
  interchange u v s t := Prod.ext (A.hom2Cat.interchange u.1 v.1 s.1 t.1) rfl

variable {r A}
theorem proj₁ {x y : A.Obj} (h : x = y) :
    ((core r A).eqToHom₁ h) = (A.eqToHom₁ h,Arr.one) := by cases h; rfl

theorem fst₁ {x y : A.Obj} (h : x = y) :
    ((core r A).eqToHom₁ h).1 = A.eqToHom₁ h := by cases h; rfl

theorem proj₂ {x y : A.Obj} {f g : (core r A).Hom x y} (h : f = g) :
    ((core r A).eqToHom₂ h).1 = A.eqToHom₂ (congrArg Prod.fst h) := by cases h; rfl

theorem ext {Y : Type} {p : Prop} {a b : Y × PLift p} (e : a.1 = b.1) : a = b :=
  Prod.ext e (Subsingleton.elim _ _)

theorem transfer {x y x' y' : A.Obj} {a b : A.Hom x y} {c d : A.Hom x' y'}
    {l l' : A.Hom y y'} {k k' : A.Hom x x'} {u : A.Hom2 a b} {v : A.Hom2 c d}
    {s : A.comp₁ l a = A.comp₁ c k} {t : A.comp₁ l b = A.comp₁ d k}
    {s' : A.comp₁ l' a = A.comp₁ c k'} {t' : A.comp₁ l' b = A.comp₁ d k'}
    (h : A.vcomp (A.eqToHom₂ t') (A.whiskerL₁ l' u) =
      A.vcomp (A.whiskerR₁ v k') (A.eqToHom₂ s'))
    (p : l = l') (q : k = k') :
    A.vcomp (A.eqToHom₂ t) (A.hcomp (A.id₂ l) u) =
      A.vcomp (A.hcomp v (A.id₂ k)) (A.eqToHom₂ s) := by
  subst l'; subst k'; exact h

variable (r A)
abbrev hom : Strict2Cat where
  toStrict2CatCore := core r A
  id_hcomp u := by
    apply ext
    simp only [core,proj₂]
    exact A.hom2Cat.id_hcomp u.1
  hcomp_id_right u := by
    apply ext
    simp only [core,proj₂]
    exact A.hom2Cat.hcomp_id_right u.1
  hcomp_assoc u v t := by
    apply ext
    simp only [core,proj₂]
    exact A.hom2Cat.hcomp_assoc u.1 v.1 t.1

local macro "projectCell" : tactic => `(tactic|
  (apply Decorate.ext
   simp only [Strict2Cat.whiskerL,Strict2Cat.whiskerR,Strict2CatCore.whiskerL,
     Strict2CatCore.whiskerR,Strict2Cat.eqToHom₂,Strict2Cat.eqToHom₁,hom,core,proj₂,fst₁]))

abbrev base : GrayCore where
  Obj := Unit
  hom _ _ := Decorate.hom r A
  id₁ _ := A.unit
  comp₁ := A.tensor
  id_comp₁ := A.G.id_comp₁
  comp₁_id := A.G.comp₁_id
  assoc₁ := A.G.assoc₁
  whiskerL₂ := fun {_ _ _} x {_ _} u => ⟨A.whiskerL x u.1,u.2⟩
  whiskerR₂ u x := ⟨A.whiskerR u.1 x,u.2⟩
  whiskerL₃ := fun {_ _ _} x {_ _ _ _} u => ⟨A.whiskerL2 x u.1,u.2⟩
  whiskerR₃ u x := ⟨A.whiskerR2 u.1 x,u.2⟩
  whiskerL₂_id x y := Prod.ext (A.G.whiskerL₂_id x y) rfl
  whiskerR₂_id x y := Prod.ext (A.G.whiskerR₂_id x y) rfl
  whiskerL₂_comp := fun {_ _ _} x {_ _ _} u v => Prod.ext (A.G.whiskerL₂_comp x u.1 v.1) rfl
  whiskerR₂_comp u v x := Prod.ext (A.G.whiskerR₂_comp u.1 v.1 x) rfl
  whiskerL₃_id := fun {_ _ _} x {_ _} u => ext (A.G.whiskerL₃_id x u.1)
  whiskerR₃_id u x := ext (A.G.whiskerR₃_id u.1 x)
  whiskerL₃_vcomp := by intros; apply ext; exact A.G.whiskerL₃_vcomp _ _ _
  whiskerR₃_vcomp u v x := ext (A.G.whiskerR₃_vcomp u.1 v.1 x)
  whiskerL₃_hcomp := by intros; projectCell; exact A.G.whiskerL₃_hcomp _ _ _
  whiskerR₃_hcomp u v x := by projectCell; exact A.G.whiskerR₃_hcomp u.1 v.1 x
  id_whiskerL₂ u := by
    simp only [Strict2Cat.eqToHom₁,hom,core,proj₁]
    exact Prod.ext (A.G.id_whiskerL₂ u.1) (right _).symm
  whiskerR_id₂ u := by
    simp only [Strict2Cat.eqToHom₁,hom,core,proj₁]
    exact Prod.ext (A.G.whiskerR_id₂ u.1) (right _).symm
  comp_whiskerL₂ := by
    intro _ _ _ _ a b _ _ u
    simp only [Strict2Cat.eqToHom₁,hom,core,proj₁]
    exact Prod.ext (A.G.comp_whiskerL₂ a b u.1) (right _).symm
  whiskerR_comp₂ u a b := by
    simp only [Strict2Cat.eqToHom₁,hom,core,proj₁]
    exact Prod.ext (A.G.whiskerR_comp₂ u.1 a b) (right _).symm
  whisker_mid₂ := by
    intro _ _ _ _ a _ _ u b
    simp only [Strict2Cat.eqToHom₁,hom,core,proj₁]
    exact Prod.ext (A.G.whisker_mid₂ a u.1 b) (right _).symm
  id_whiskerL₃ u := by projectCell; exact transfer (A:=A) (A.G.id_whiskerL₃ u.1) (fst₁ (r:=r) _) (fst₁ (r:=r) _)
  whiskerR_id₃ u := by projectCell; exact transfer (A:=A) (A.G.whiskerR_id₃ u.1) (fst₁ (r:=r) _) (fst₁ (r:=r) _)
  comp_whiskerL₃ := by
    intro _ _ _ _ a b _ _ _ _ u
    projectCell; exact transfer (A:=A) (A.G.comp_whiskerL₃ a b u.1) (fst₁ (r:=r) _) (fst₁ (r:=r) _)
  whiskerR_comp₃ u a b := by projectCell; exact transfer (A:=A) (A.G.whiskerR_comp₃ u.1 a b) (fst₁ (r:=r) _) (fst₁ (r:=r) _)
  whisker_mid₃ := by
    intro _ _ _ _ a _ _ _ _ u b
    projectCell; exact transfer (A:=A) (A.G.whisker_mid₃ a u.1 b) (fst₁ (r:=r) _) (fst₁ (r:=r) _)


abbrev gray : GrayCategory where
  toGrayCore := base r A
  inter u v := ⟨A.inter u.1 v.1,⟨congrArg (tag r) (comm u.2 v.2)⟩⟩
  interInv u v := ⟨A.interInv u.1 v.1,⟨congrArg (tag r) (comm v.2 u.2)⟩⟩
  inter_inv_comp u v := ext (A.G.inter_inv_comp u.1 v.1)
  inter_comp_inv u v := ext (A.G.inter_comp_inv u.1 v.1)
  inter_natural u v := ext (A.G.inter_natural u.1 v.1)
  inter_id_left := by
    intro _ _ _ g _ _ a
    projectCell
    exact A.G.inter_id_left g a.1
  inter_id_right b f := by projectCell; exact A.G.inter_id_right b.1 f
  inter_comp_left a b c := by projectCell; exact A.G.inter_comp_left a.1 b.1 c.1
  inter_comp_right a b c := by projectCell; exact A.G.inter_comp_right a.1 b.1 c.1
  inter_whiskerL := by
    intro _ _ _ _ h _ _ _ _ u v
    projectCell
    exact transfer (A:=A) (A.G.inter_whiskerL h u.1 v.1) (fst₁ (r:=r) _) (fst₁ (r:=r) _)
  inter_whiskerR u v h := by
    projectCell
    exact transfer (A:=A) (A.G.inter_whiskerR u.1 v.1 h) (fst₁ (r:=r) _) (fst₁ (r:=r) _)
  inter_whiskerMid := by
    intro _ _ _ _ _ _ u g _ _ v
    projectCell
    exact transfer (A:=A) (A.G.inter_whiskerMid u.1 g v.1) (fst₁ (r:=r) _) (fst₁ (r:=r) _)

#print axioms gray


abbrev m : GrayMonoid := ⟨gray r A,()⟩
def twist (x y : A.Obj) : (m r A).Hom (A.tensor x y) (A.tensor y x) := (A.R x y,.one)
theorem leftEq (x y z : A.Obj) :
    (m r A).splitFirst (twist r A) x y z = (A.splitFirst A.R x y z,Arr.one) := by
  simp only [GrayMonoid.splitFirst,GrayMonoid.eqToHom₁,
    GrayCore.eqToHom₂,Strict2Cat.eqToHom₁,m,gray,base,hom,core,proj₁]
  rfl
theorem rightEq (x y z : A.Obj) :
    (m r A).splitSecond (twist r A) x y z = (A.splitSecond A.R x y z,Arr.one) := by
  simp only [GrayMonoid.splitSecond,GrayMonoid.eqToHom₁,
    GrayCore.eqToHom₂,Strict2Cat.eqToHom₁,m,gray,base,hom,core,proj₁]
  rfl

variable {r A}
def pairIso {x y : A.Obj} {f g : (m r A).Hom x y}
    (e : A.homBicat.Iso2 f.1 g.1) (t : f.2 = g.2) :
    (m r A).homBicat.Iso2 f g :=
  ⟨⟨e.hom,⟨congrArg (tag r) t⟩⟩,⟨e.inv,⟨congrArg (tag r) t.symm⟩⟩,
    ext e.inv_hom,ext e.hom_inv⟩

def endIso {x y : A.Obj} {f g : A.Hom x y} {d : (m r A).Hom x y}
    (e : A.homBicat.Iso2 f g) (t : d = (g,Arr.one)) :
    (m r A).homBicat.Iso2 (f,Arr.one) d := by
  subst d; exact pairIso (A:=A) (r:=r) e rfl

variable (r A)
local macro "pc" : tactic => `(tactic|
  (apply Decorate.ext
   simp only [GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁,
     GrayMonoid.hom2Cat, GrayMonoid.eqToHom₂,Strict2Cat.whiskerL,Strict2Cat.whiskerR,
     Strict2CatCore.whiskerL,Strict2CatCore.whiskerR,Strict2Cat.eqToHom₂,
     m,gray,base,hom,core,proj₂]))

def product : BraidedGrayMonoid where
  toGrayMonoid := m r A
  R := twist r A
  S x y := (A.S x y,.one)
  R_inv x y := Prod.ext (A.R_inv x y) rfl
  R_rev x y := Prod.ext (A.R_rev x y) rfl
  move₁ u y := pairIso (A:=A) (r:=r) (A.move₁ u.1 y) (right u.2).symm
  move₂ := fun x {_ _} u => pairIso (A:=A) (r:=r) (A.move₂ x u.1) (right u.2).symm
  hex₁ x y z := endIso (A.hex₁ x y z) (leftEq r A x y z)
  hex₂ x y z := endIso (A.hex₂ x y z) (rightEq r A x y z)
  R_unitL x := (congrArg (fun v => (v,Arr.one)) (A.R_unitL x)).trans (proj₁ (r:=r) _).symm
  R_unitR x := (congrArg (fun v => (v,Arr.one)) (A.R_unitR x)).trans (proj₁ (r:=r) _).symm
  move₁_nat2 u y := ext (A.move₁_nat2 u.1 y)
  move₂_nat2 := fun x {_ _ _ _} u => ext (A.move₂_nat2 x u.1)
  move₁_id x y := by
    obtain ⟨e,h⟩ := A.move₁_id x y
    refine ⟨Prod.ext e rfl,?_⟩
    pc
    exact h
  move₂_id x y := by
    obtain ⟨e,h⟩ := A.move₂_id x y
    refine ⟨Prod.ext e rfl,?_⟩
    pc
    exact h
  move₁_comp u v y := by pc; exact A.move₁_comp u.1 v.1 y
  move₂_comp := by intro x _ _ _ u v; pc; exact A.move₂_comp x u.1 v.1
  move_interchange u v := by pc; exact A.move_interchange u.1 v.1

#print axioms product


variable {A} (F : Read A)

local notation "B" => product r A

def paint : Read (B) where
  mapObj := F.mapObj
  mapHom u := F.mapHom u.1
  mapHom2 v := F.mapHom2 v.1
  map_id₂ u := F.map_id₂ u.1
  map_vcomp u v := F.map_vcomp u.1 v.1
  mapCompHom u v := F.mapCompHom u.1 v.1
  mapCompInv u v := F.mapCompInv u.1 v.1
  mapComp_inv_hom u v := F.mapComp_inv_hom u.1 v.1
  mapComp_hom_inv u v := F.mapComp_hom_inv u.1 v.1
  mapComp_natural u v := F.mapComp_natural u.1 v.1
  mapIdHom := F.mapIdHom
  mapIdInv := F.mapIdInv
  mapId_inv_hom := F.mapId_inv_hom
  mapId_hom_inv := F.mapId_hom_inv
  map_assoc u v t := by
    simp only [Bicategory.ofStrict2Cat,product,m,gray,base,hom,core,Strict2Cat.eqToHom₂]
    erw [proj₂ (r:=r) (A:=A)]
    exact F.map_assoc u.1 v.1 t.1
  map_leftUnitor u := by
    simp only [Bicategory.ofStrict2Cat,product,m,gray,base,hom,core,Strict2Cat.eqToHom₂]
    erw [proj₂ (r:=r) (A:=A)]
    exact F.map_leftUnitor u.1
  map_rightUnitor u := by
    simp only [Bicategory.ofStrict2Cat,product,m,gray,base,hom,core,Strict2Cat.eqToHom₂]
    erw [proj₂ (r:=r) (A:=A)]
    exact F.map_rightUnitor u.1

theorem sign_end {x y : A.Obj} {f g : A.Hom x y} {d : (m r A).Hom x y}
    (e : A.homBicat.Iso2 f g) (t : d = (g,Arr.one)) :
    (F.mapHom2 (endIso (r:=r) e t).hom.1).1 = (F.mapHom2 e.hom).1 := by
  subst d; rfl

theorem first (x y z : A.Obj) :
    splitL (B) (paint r F) x y z = splitL A F x y z := by
  simp only [splitL,paint,product,GrayMonoid.eqToHom₁,GrayCore.eqToHom₂,
    GrayMonoid.comp₁, GrayMonoid.hom2Cat,Strict2Cat.eqToHom₁,m,gray,base,hom,core]
  erw [sign_end r F,fst₁ (A:=A) (r:=r)]
  rfl
theorem second (x y z : A.Obj) :
    splitR (B) (paint r F) x y z = splitR A F x y z := by
  simp only [splitR,paint,product,GrayMonoid.eqToHom₁,GrayCore.eqToHom₂,
    GrayMonoid.comp₁, GrayMonoid.hom2Cat,Strict2Cat.eqToHom₁,m,gray,base,hom,core]
  erw [sign_end r F,fst₁ (A:=A) (r:=r)]
  rfl



variable {F} (w : Laws A F)

include w in
theorem coherent : Laws (B) (paint r F) where
  faithful := by intro x y a b u v h; exact ext (w.faithful h)
  normal := w.normal
  left x _ _ u := w.left x u.1
  right u y := w.right u.1 y
  wl x _ _ _ _ u := w.wl x u.1
  wr u y := w.wr u.1 y
  cl x _ _ _ u v := w.cl x u.1 v.1
  cr u v x := w.cr u.1 v.1 x
  swap u v := w.swap u.1 v.1
  slideUnit u := w.slideUnit u.1
  splitUnit x y := by
    repeat' erw [first r F]
    repeat' erw [second r F]
    exact w.splitUnit x y
  axes u y z := by
    repeat' erw [first r F]
    repeat' erw [second r F]
    exact w.axes u.1 y z
  blocks x y z t := by
    repeat' erw [first r F]
    repeat' erw [second r F]
    exact w.blocks x y z t
  braid x y z := by
    repeat' erw [first r F]
    repeat' erw [second r F]
    exact w.braid x y z

#print axioms coherent

end Decorate
end TriDHTT.CransPowers.Coherent
