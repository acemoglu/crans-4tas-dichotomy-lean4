import JointProbe
import CransDichotomy.WordOddChoice
import CransDichotomy.WordDecorate
/-! # An obstruction to joint separation, with a nontrivial odd example -/
namespace TriDHTT.CransPowers.Coherent.Joint.Weight
open Bridge Check
set_option autoImplicit false

variable (A : BraidedGrayMonoid)
abbrev core : Strict2CatCore where
  Obj := A.Obj
  Hom := A.Hom
  Hom2 f g := A.Hom2 f g × Nat
  id₁ := A.id₁
  comp₁ := A.comp₁
  id_comp₁ := A.hom2Cat.id_comp₁
  comp₁_id := A.hom2Cat.comp₁_id
  assoc₁ := A.hom2Cat.assoc₁
  id₂ f := (A.id₂ f,0)
  vcomp v u := (A.vcomp v.1 u.1,v.2+u.2)
  hcomp v u := (A.hcomp v.1 u.1,v.2+u.2)
  id_vcomp u := Prod.ext (A.hom2Cat.id_vcomp u.1) (Nat.zero_add _)
  vcomp_id u := Prod.ext (A.hom2Cat.vcomp_id u.1) rfl
  vcomp_assoc u v s := Prod.ext (A.hom2Cat.vcomp_assoc u.1 v.1 s.1) (Nat.add_assoc _ _ _)
  hcomp_id u v := Prod.ext (A.hom2Cat.hcomp_id u v) rfl
  interchange u v s t := Prod.ext (A.hom2Cat.interchange u.1 v.1 s.1 t.1)
    (show (u.2+s.2)+(v.2+t.2) = (u.2+v.2)+(s.2+t.2) by omega)

theorem atEq {x y : A.Obj} {f g : A.Hom x y} (h : f = g) :
    (core A).eqToHom₂ h = (A.eqToHom₂ h,0) := by cases h; rfl

theorem cast₁ {x y : A.Obj} (h : x = y) :
    (core A).eqToHom₁ h = A.eqToHom₁ h := by cases h; rfl

abbrev hom : Strict2Cat where
  toStrict2CatCore := core A
  id_hcomp u := by
    apply Prod.ext <;> simp only [core,atEq,Nat.zero_add,Nat.add_zero]
    exact A.hom2Cat.id_hcomp (u.1)
  hcomp_id_right u := by
    apply Prod.ext <;> simp only [core,atEq,Nat.zero_add,Nat.add_zero]
    exact A.hom2Cat.hcomp_id_right (u.1)
  hcomp_assoc u v t := by
    apply Prod.ext <;> simp only [core,atEq,Nat.zero_add,Nat.add_zero,Nat.add_assoc]
    exact A.hom2Cat.hcomp_assoc (u.1) (v.1) (t.1)

local macro "point" : tactic => `(tactic|
  (apply Prod.ext <;> simp only [Nat.zero_add,Nat.add_zero,Nat.add_assoc,Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL,
    Strict2CatCore.whiskerR,Strict2Cat.eqToHom₂,hom,core,atEq]))

abbrev base : GrayCore where
  Obj := Unit
  hom _ _ := Weight.hom A
  id₁ _ := A.unit
  comp₁ := A.tensor
  id_comp₁ := A.G.id_comp₁
  comp₁_id := A.G.comp₁_id
  assoc₁ := A.G.assoc₁
  whiskerL₂ := A.whiskerL
  whiskerR₂ := A.whiskerR
  whiskerL₃ := fun {_ _ _} x {_ _ _ _} u => (A.whiskerL2 x u.1,u.2)
  whiskerR₃ u x := (A.whiskerR2 u.1 x,u.2)
  whiskerL₂_id := A.G.whiskerL₂_id
  whiskerR₂_id := A.G.whiskerR₂_id
  whiskerL₂_comp := A.G.whiskerL₂_comp
  whiskerR₂_comp := A.G.whiskerR₂_comp
  whiskerL₃_id := by intros; exact Prod.ext (A.G.whiskerL₃_id _ _) rfl
  whiskerR₃_id u x := Prod.ext (A.G.whiskerR₃_id u x) rfl
  whiskerL₃_vcomp := by intros; exact Prod.ext (A.G.whiskerL₃_vcomp _ _ _) rfl
  whiskerR₃_vcomp u v x := Prod.ext (A.G.whiskerR₃_vcomp (u.1) (v.1) x) rfl
  whiskerL₃_hcomp := by intros; point; exact A.G.whiskerL₃_hcomp _ _ _
  whiskerR₃_hcomp u v x := by point; exact A.G.whiskerR₃_hcomp (u.1) (v.1) x
  id_whiskerL₂ := by intros; simp only [Strict2Cat.eqToHom₁,hom,core,cast₁]; exact A.G.id_whiskerL₂ _
  whiskerR_id₂ := by intros; simp only [Strict2Cat.eqToHom₁,hom,core,cast₁]; exact A.G.whiskerR_id₂ _
  comp_whiskerL₂ := by intros; simp only [Strict2Cat.eqToHom₁,hom,core,cast₁]; exact A.G.comp_whiskerL₂ _ _ _
  whiskerR_comp₂ := by intros; simp only [Strict2Cat.eqToHom₁,hom,core,cast₁]; exact A.G.whiskerR_comp₂ _ _ _
  whisker_mid₂ := by intros; simp only [Strict2Cat.eqToHom₁,hom,core,cast₁]; exact A.G.whisker_mid₂ _ _ _
  id_whiskerL₃ u := by point; exact Decorate.transfer (A:=A) (A.G.id_whiskerL₃ (u.1)) (cast₁ A _) (cast₁ A _)
  whiskerR_id₃ u := by point; exact Decorate.transfer (A:=A) (A.G.whiskerR_id₃ (u.1)) (cast₁ A _) (cast₁ A _)
  comp_whiskerL₃ := by
    intro _ _ _ _ a b _ _ _ _ u
    point; exact Decorate.transfer (A:=A) (A.G.comp_whiskerL₃ a b (u.1)) (cast₁ A _) (cast₁ A _)
  whiskerR_comp₃ u a b := by point; exact Decorate.transfer (A:=A) (A.G.whiskerR_comp₃ (u.1) a b) (cast₁ A _) (cast₁ A _)
  whisker_mid₃ := by
    intro _ _ _ _ a _ _ _ _ u b
    point; exact Decorate.transfer (A:=A) (A.G.whisker_mid₃ a (u.1) b) (cast₁ A _) (cast₁ A _)

abbrev gray : GrayCategory where
  toGrayCore := base A
  inter u v := (A.inter u v,0)
  interInv u v := (A.interInv u v,0)
  inter_inv_comp u v := Prod.ext (A.G.inter_inv_comp u v) rfl
  inter_comp_inv u v := Prod.ext (A.G.inter_comp_inv u v) rfl
  inter_natural u v := Prod.ext (A.G.inter_natural u.1 v.1) ((Nat.add_comm v.2 u.2).trans (Nat.zero_add _).symm)
  inter_id_left := by
    intro _ _ _ g _ _ a
    point
    exact A.G.inter_id_left g a
  inter_id_right b f := by point; exact A.G.inter_id_right b f
  inter_comp_left a b c := by point; exact A.G.inter_comp_left a b c
  inter_comp_right a b c := by point; exact A.G.inter_comp_right a b c
  inter_whiskerL := by
    intro _ _ _ _ h _ _ _ _ u v
    point
    exact Decorate.transfer (A:=A) (A.G.inter_whiskerL h u v) (cast₁ A _) (cast₁ A _)
  inter_whiskerR u v h := by
    point
    exact Decorate.transfer (A:=A) (A.G.inter_whiskerR u v h) (cast₁ A _) (cast₁ A _)
  inter_whiskerMid := by
    intro _ _ _ _ _ _ u g _ _ v
    point
    exact Decorate.transfer (A:=A) (A.G.inter_whiskerMid u g v) (cast₁ A _) (cast₁ A _)
#print axioms gray

abbrev m : GrayMonoid := ⟨gray A, ()⟩
theorem leftEq (x y z : A.Obj) :
    (m A).splitFirst A.R x y z = A.splitFirst A.R x y z := by
  simp only [GrayMonoid.splitFirst,GrayMonoid.eqToHom₁,GrayCore.eqToHom₂,
    Strict2Cat.eqToHom₁,m,gray,base,hom,core,cast₁]
theorem rightEq (x y z : A.Obj) :
    (m A).splitSecond A.R x y z = A.splitSecond A.R x y z := by
  simp only [GrayMonoid.splitSecond,GrayMonoid.eqToHom₁,GrayCore.eqToHom₂,
    Strict2Cat.eqToHom₁,m,gray,base,hom,core,cast₁]

def diag {x y : A.Obj} {f g : A.Hom x y}
    (e : A.homBicat.Iso2 f g) : (m A).homBicat.Iso2 f g :=
  ⟨(e.hom,0),(e.inv,0),Prod.ext e.inv_hom rfl,Prod.ext e.hom_inv rfl⟩
def diagCast {x y : A.Obj} {f g h : A.Hom x y} (e : A.homBicat.Iso2 f g) (t : h = g) :
    (m A).homBicat.Iso2 f h := by
  subst h; exact diag A e

local macro "atPoint" : tactic => `(tactic|
  (apply Prod.ext <;> simp only [Nat.zero_add,Nat.add_zero,Nat.add_assoc,GrayMonoid.vcomp, GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁,
     GrayMonoid.hom2Cat, GrayMonoid.eqToHom₂,Strict2Cat.whiskerL,Strict2Cat.whiskerR,
     Strict2CatCore.whiskerL,Strict2CatCore.whiskerR,Strict2Cat.eqToHom₂,
     m,gray,base,hom,core,atEq,diag,GrayMonoid.inter,GrayMonoid.whiskerL2,GrayMonoid.whiskerR2]))

def weighted : BraidedGrayMonoid where
  toGrayMonoid := m A
  R := A.R
  S := A.S
  R_inv := A.R_inv
  R_rev := A.R_rev
  move₁ u y := diag A (A.move₁ u y)
  move₂ := fun x {_ _} u => diag A (A.move₂ x u)
  hex₁ x y z := diagCast A (A.hex₁ x y z) (leftEq A x y z)
  hex₂ x y z := diagCast A (A.hex₂ x y z) (rightEq A x y z)
  R_unitL x := (A.R_unitL x).trans (cast₁ A _).symm
  R_unitR x := (A.R_unitR x).trans (cast₁ A _).symm
  move₁_nat2 u y := Prod.ext (A.move₁_nat2 u.1 y) (by change u.2+0+0 = 0+(0+u.2); simp)
  move₂_nat2 := fun x {_ _ _ _} u => Prod.ext (A.move₂_nat2 x u.1) (by change u.2+0+0 = 0+(0+u.2); simp)
  move₁_id x y := by
    obtain ⟨e,h⟩ := A.move₁_id x y
    refine ⟨e,?_⟩
    atPoint
    exact h
  move₂_id x y := by
    obtain ⟨e,h⟩ := A.move₂_id x y
    refine ⟨e,?_⟩
    atPoint
    exact h
  move₁_comp u v y := by atPoint; exact A.move₁_comp u v y
  move₂_comp := by intro x _ _ _ u v; atPoint; exact A.move₂_comp x u v
  move_interchange u v := by atPoint; exact A.move_interchange u v

variable {A} (F : Read A)
local notation "B" => weighted A

def project : Read (B) where
  mapObj := F.mapObj
  mapHom := F.mapHom
  mapHom2 v := F.mapHom2 (v.1)
  map_id₂ u := F.map_id₂ u
  map_vcomp u v := F.map_vcomp (u.1) (v.1)
  mapCompHom := F.mapCompHom
  mapCompInv := F.mapCompInv
  mapComp_inv_hom := F.mapComp_inv_hom
  mapComp_hom_inv := F.mapComp_hom_inv
  mapComp_natural u v := F.mapComp_natural (u.1) (v.1)
  mapIdHom := F.mapIdHom
  mapIdInv := F.mapIdInv
  mapId_inv_hom := F.mapId_inv_hom
  mapId_hom_inv := F.mapId_hom_inv
  map_assoc u v t := by
    simp only [Bicategory.ofStrict2Cat,weighted,m,gray,base,hom,core,Strict2Cat.eqToHom₂]
    erw [atEq A]
    exact F.map_assoc u v t
  map_leftUnitor u := by
    simp only [Bicategory.ofStrict2Cat,weighted,m,gray,base,hom,core,Strict2Cat.eqToHom₂]
    erw [atEq A]
    exact F.map_leftUnitor u
  map_rightUnitor u := by
    simp only [Bicategory.ofStrict2Cat,weighted,m,gray,base,hom,core,Strict2Cat.eqToHom₂]
    erw [atEq A]
    exact F.map_rightUnitor u


variable {F}
theorem probe (p : Probe A F) : Probe (B) (project F) where
  normal := p.normal
  left := p.left
  right := p.right
  wl x _ _ _ _ u := p.wl x u.1
  wr u x := p.wr u.1 x
  cl := p.cl
  cr := p.cr
  swap := p.swap

theorem square (s : Separates A) {x y : A.Obj} {u : A.Hom x y} (p : A.Hom2 u u) :
    A.vcomp p p = A.id₂ u := by
  apply s.reflect
  intro G _
  exact (congrArg Subtype.val (G.map_vcomp p p)).trans
    ((Bool.xor_self _).trans (congrArg Subtype.val (G.map_id₂ u)).symm)

theorem transported {T : BraidedGrayMonoid} (s : Separates T)
    (E : Biequivalence A.homBicat T.homBicat) {x y : A.Obj} {u : A.Hom x y}
    (p : A.Hom2 u u) : A.vcomp p p = A.id₂ u := by
  have h : E.toFun.mapHom2 (A.vcomp p p) = E.toFun.mapHom2 (A.id₂ u) :=
    (E.toFun.map_vcomp p p).trans
      ((square s _).trans (E.toFun.map_id₂ u).symm)
  exact mapHom2_injective_of_unit E.unit (congrArg (fun v => E.invFun.mapHom2 v) h)

variable (A)
def tick : (B).Hom2 ((B).id₁ (B).unit) ((B).id₁ (B).unit) :=
  (A.id₂ (A.id₁ A.unit),1)

theorem notSeparated : ¬ Separates (B) := by
  intro h
  have e : (2 : Nat) = 0 := congrArg Prod.snd (square h (tick A))
  contradiction

theorem noSeparatedProxy {T : BraidedGrayMonoid}
    (s : Separates T) (E : Biequivalence (B).homBicat T.homBicat) : False := by
  have e : (2 : Nat) = 0 := congrArg Prod.snd (transported s E (tick A))
  contradiction

abbrev four := target 2 (by decide)
abbrev fourRead := targetRead 2 (by decide)
theorem odd : OddChoice.Odd (weighted four) (project fourRead) := by
  let x := generator 2 (by decide)
  refine ⟨x,rfl,rfl,?_⟩
  rintro ⟨e,h⟩
  let v := (weighted four).R x x
  have z : ((project fourRead).mapHom2 ((weighted four).inter v v)).1 = false := by
    rw [h]; exact Mark.eqSign _ e
  exact Bool.false_ne_true z.symm

#print axioms weighted
#print axioms square
#print axioms transported
#print axioms notSeparated
#print axioms noSeparatedProxy
#print axioms odd
end TriDHTT.CransPowers.Coherent.Joint.Weight

