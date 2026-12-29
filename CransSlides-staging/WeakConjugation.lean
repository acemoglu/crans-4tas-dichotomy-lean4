import WeakPost

/-! Conjugating a pseudonatural braiding across a tensor comparison.
No strictness of the source tensor, the biequivalence or its compositor
is required. The target bicategory is the hom of a Gray category. -/
namespace TriDHTT.CransPowers.Adjoint.Transport
set_option autoImplicit false

variable {B C D : Bicategory}

abbrev swap (T : Pseudofunctor (B.prod B) C) : Pseudofunctor (B.prod B) C where
  mapObj x := T.mapObj (x.2,x.1)
  mapHom {a b} f := @T.mapHom (a.2,a.1) (b.2,b.1) (f.2,f.1)
  mapHom2 {a b i j} u := @T.mapHom2 (a.2,a.1) (b.2,b.1) (i.2,i.1) (j.2,j.1) (u.2,u.1)
  map_id₂ {a b} f := @T.map_id₂ (a.2,a.1) (b.2,b.1) (f.2,f.1)
  map_vcomp {a b i j k} v u := @T.map_vcomp (a.2,a.1) (b.2,b.1) (i.2,i.1) (j.2,j.1) (k.2,k.1) (v.2,v.1) (u.2,u.1)
  mapCompHom {a b c} g f := @T.mapCompHom (a.2,a.1) (b.2,b.1) (c.2,c.1) (g.2,g.1) (f.2,f.1)
  mapCompInv {a b c} g f := @T.mapCompInv (a.2,a.1) (b.2,b.1) (c.2,c.1) (g.2,g.1) (f.2,f.1)
  mapComp_inv_hom {a b c} g f := @T.mapComp_inv_hom (a.2,a.1) (b.2,b.1) (c.2,c.1) (g.2,g.1) (f.2,f.1)
  mapComp_hom_inv {a b c} g f := @T.mapComp_hom_inv (a.2,a.1) (b.2,b.1) (c.2,c.1) (g.2,g.1) (f.2,f.1)
  mapComp_natural {a b c i j k l} v u := @T.mapComp_natural (a.2,a.1) (b.2,b.1) (c.2,c.1) (i.2,i.1) (j.2,j.1) (k.2,k.1) (l.2,l.1) (v.2,v.1) (u.2,u.1)
  mapIdHom a := T.mapIdHom (a.2,a.1)
  mapIdInv a := T.mapIdInv (a.2,a.1)
  mapId_inv_hom a := T.mapId_inv_hom (a.2,a.1)
  mapId_hom_inv a := T.mapId_hom_inv (a.2,a.1)
  map_assoc {a b c d} h g f := @T.map_assoc (a.2,a.1) (b.2,b.1) (c.2,c.1) (d.2,d.1) (h.2,h.1) (g.2,g.1) (f.2,f.1)
  map_leftUnitor {a b} f := @T.map_leftUnitor (a.2,a.1) (b.2,b.1) (f.2,f.1)
  map_rightUnitor {a b} f := @T.map_rightUnitor (a.2,a.1) (b.2,b.1) (f.2,f.1)

def swapped {F G : Pseudofunctor (B.prod B) C} (t : PseudonaturalTrans F G) :
    PseudonaturalTrans (swap F) (swap G) where
  app a := t.app (a.2,a.1)
  natHom {a b} f := @t.natHom (a.2,a.1) (b.2,b.1) (f.2,f.1)
  natInv {a b} f := @t.natInv (a.2,a.1) (b.2,b.1) (f.2,f.1)
  nat_inv_hom {a b} f := @t.nat_inv_hom (a.2,a.1) (b.2,b.1) (f.2,f.1)
  nat_hom_inv {a b} f := @t.nat_hom_inv (a.2,a.1) (b.2,b.1) (f.2,f.1)
  nat_naturality {a b i j} u := @t.nat_naturality (a.2,a.1) (b.2,b.1) (i.2,i.1) (j.2,j.1) (u.2,u.1)
  nat_id a := t.nat_id (a.2,a.1)
  nat_comp {a b c} g f := @t.nat_comp (a.2,a.1) (b.2,b.1) (c.2,c.1) (g.2,g.1) (f.2,f.1)

def swapAdj {F G : Pseudofunctor (B.prod B) C} (t : PseudonaturalAdjointEquiv F G) :
    PseudonaturalAdjointEquiv (swap F) (swap G) :=
  psNatAdjointEquivOfPointwise (swapped t.toFun) (fun a => point t (a.2,a.1))

def pre {F G : Pseudofunctor B C} (t : PseudonaturalAdjointEquiv F G) (K : Pseudofunctor D B) :
    PseudonaturalAdjointEquiv (F.comp K) (G.comp K) :=
  psNatAdjointEquivOfPointwise (t.toFun.whiskerR K) (fun a => point t (K.mapObj a))

def double {F G : Pseudofunctor B C} (t : PseudonaturalTrans F G) :
    PseudonaturalTrans (F.prod F) (G.prod G) where
  app a := (t.app a.1,t.app a.2)
  natHom f := (t.natHom f.1,t.natHom f.2)
  natInv f := (t.natInv f.1,t.natInv f.2)
  nat_inv_hom f := Prod.ext (t.nat_inv_hom f.1) (t.nat_inv_hom f.2)
  nat_hom_inv f := Prod.ext (t.nat_hom_inv f.1) (t.nat_hom_inv f.2)
  nat_naturality u := Prod.ext (t.nat_naturality u.1) (t.nat_naturality u.2)
  nat_id a := Prod.ext (t.nat_id a.1) (t.nat_id a.2)
  nat_comp g f := Prod.ext (t.nat_comp g.1 f.1) (t.nat_comp g.2 f.2)

def pair {x y a b : B.Obj} {f : B.Hom x y} {g : B.Hom a b}
    (u : BicatAdjEquiv B f) (v : BicatAdjEquiv B g) :
    BicatAdjEquiv (B.prod B) (x := (x,a)) (y := (y,b)) (f,g) where
  inv := (u.inv,v.inv)
  unitHom := (u.unitHom,v.unitHom)
  unitInv := (u.unitInv,v.unitInv)
  unit_inv_hom := Prod.ext u.unit_inv_hom v.unit_inv_hom
  unit_hom_inv := Prod.ext u.unit_hom_inv v.unit_hom_inv
  counitHom := (u.counitHom,v.counitHom)
  counitInv := (u.counitInv,v.counitInv)
  counit_inv_hom := Prod.ext u.counit_inv_hom v.counit_inv_hom
  counit_hom_inv := Prod.ext u.counit_hom_inv v.counit_hom_inv
  triL := Prod.ext u.triL v.triL
  triR := Prod.ext u.triR v.triR

def join {S : Strict2Cat} {F G H : Pseudofunctor B (Bicategory.ofStrict2Cat S)}
    (s : PseudonaturalAdjointEquiv F G) (t : PseudonaturalAdjointEquiv G H) :
    PseudonaturalAdjointEquiv F H :=
  psNatAdjointEquivOfPointwise (t.toFun.vcomp s.toFun)
    (fun a => BicatAdjEquiv.s2Comp (S := S) (point t a) (point s a))

section
variable (K : Pseudofunctor (C.prod C) C) (E : Biequivalence B C)

theorem pairComp {a b c d : C.Obj} {p q r : C.Hom a b} {u v w : C.Hom c d}
    (h : C.Hom2 q r) (i : C.Hom2 v w) (j : C.Hom2 p q) (k : C.Hom2 u v) :
    K.mapHom2 (a := (a,c)) (b := (b,d)) (f := (p,u)) (g := (r,w))
      (C.vcomp h j,C.vcomp i k) =
    C.vcomp (K.mapHom2 (a := (a,c)) (b := (b,d)) (f := (q,v)) (g := (r,w)) (h,i))
      (K.mapHom2 (a := (a,c)) (b := (b,d)) (f := (p,u)) (g := (q,v)) (j,k)) :=
  K.map_vcomp (a := (a,c)) (b := (b,d)) (f := (p,u)) (g := (q,v)) (h := (r,w)) (h,i) (j,k)

/-- Apply the target tensor to two counit components. The pseudofunctor
composition on the source is rebracketed to meet the tensor comparison. -/
def cap : PseudonaturalTrans
    ((K.comp (E.toFun.prod E.toFun)).comp (E.invFun.prod E.invFun)) K where
  app a := K.mapHom (E.counit.toFun.app a.1,E.counit.toFun.app a.2)
  natHom f := (post K (double E.counit.toFun)).natHom f
  natInv f := (post K (double E.counit.toFun)).natInv f
  nat_inv_hom f := (post K (double E.counit.toFun)).nat_inv_hom f
  nat_hom_inv f := (post K (double E.counit.toFun)).nat_hom_inv f
  nat_naturality u := (post K (double E.counit.toFun)).nat_naturality u
  nat_id a := by
    have h := (post K (double E.counit.toFun)).nat_id a
    dsimp only [Pseudofunctor.comp,Pseudofunctor.prod,Pseudofunctor.id] at h ⊢
    erw [pairComp K] at h
    simp only [K.map_id₂,C.id_vcomp,C.vcomp_assoc] at h
    exact h
  nat_comp g f := by
    have h := (post K (double E.counit.toFun)).nat_comp g f
    dsimp only [Pseudofunctor.comp,Pseudofunctor.prod,Pseudofunctor.id] at h ⊢
    erw [pairComp K] at h
    simp only [K.map_id₂,C.id_vcomp,C.vcomp_assoc] at h
    exact h

def capAdj : PseudonaturalAdjointEquiv
    ((K.comp (E.toFun.prod E.toFun)).comp (E.invFun.prod E.invFun)) K :=
  psNatAdjointEquivOfPointwise (cap K E)
    (fun a => mapAdj K (pair (point E.counit a.1) (point E.counit a.2)))
end

abbrev Crossing (T : Pseudofunctor (B.prod B) B) := PseudonaturalAdjointEquiv T (swap T)

variable {S : Strict2Cat} (T : Pseudofunctor (B.prod B) B)
    (K : Pseudofunctor ((Bicategory.ofStrict2Cat S).prod (Bicategory.ofStrict2Cat S))
      (Bicategory.ofStrict2Cat S))
    (E : Biequivalence B (Bicategory.ofStrict2Cat S))
    (χ : PseudonaturalAdjointEquiv (K.comp (E.toFun.prod E.toFun)) (E.toFun.comp T))
include χ in
def conjugate (r : Crossing T) : Crossing K :=
  let d := join (capAdj K E).symm (pre χ (E.invFun.prod E.invFun))
  join (join d (pre (postAdj E.toFun r) (E.invFun.prod E.invFun))) (swapAdj d).symm

#print axioms conjugate
end TriDHTT.CransPowers.Adjoint.Transport
