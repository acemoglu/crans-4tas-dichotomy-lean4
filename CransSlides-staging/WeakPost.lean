import WeakMapAdj
namespace TriDHTT.CransPowers.Adjoint.Transport
set_option autoImplicit false
variable {D B C : Bicategory} {F G : Pseudofunctor D B} (K : Pseudofunctor B C)
    (t : PseudonaturalTrans F G)

theorem reflect {x y : B.Obj} {f g : B.Hom x y} {a b : C.Hom (K.mapObj x) (K.mapObj y)}
    {s : C.Hom2 a (K.mapHom f)} {d : C.Iso2 b (K.mapHom g)}
    {p q : B.Hom2 f g} {u v : C.Hom2 a b}
    (l : Square K s d.hom p u) (r : Square K s d.hom q v) (e : p = q) : u = v := by
  subst q
  have h := congrArg (C.vcomp d.inv) (l.symm.trans r)
  rw [← C.vcomp_assoc,d.inv_hom,C.id_vcomp,← C.vcomp_assoc,d.inv_hom,C.id_vcomp] at h
  exact h

theorem byComp {x y z : B.Obj} (g : B.Hom y z) (f : B.Hom x y)
    {g' : B.Hom y z} {f' : B.Hom x y}
    {p : B.Hom2 g g'} {q : B.Hom2 f f'} :
    Square K (K.mapCompHom g f) (K.mapCompHom g' f') (B.hcomp p q)
      (C.hcomp (K.mapHom2 p) (K.mapHom2 q)) := K.mapComp_natural _ _

def face {a b : D.Obj} (f : D.Hom a b) :
    C.Iso2 (C.comp₁ (K.mapHom (t.app b)) (K.mapHom (F.mapHom f)))
      (C.comp₁ (K.mapHom (G.mapHom f)) (K.mapHom (t.app a))) :=
  chain (comp K _ _) (chain (send K ⟨_,_,t.nat_inv_hom f,t.nat_hom_inv f⟩) (flip (comp K _ _)))

theorem faceS {a b : D.Obj} (f : D.Hom a b) :
    Square K (K.mapCompHom (t.app b) (F.mapHom f)) (K.mapCompHom (G.mapHom f) (t.app a))
      (t.natHom f) (face K t f).hom := by
  unfold Square
  dsimp only [face,chain,send,flip,comp]
  rw [← C.vcomp_assoc,← C.vcomp_assoc,K.mapComp_hom_inv,C.id_vcomp]

variable {x y z w : B.Obj}
theorem leftInv (f : B.Hom x y) :
    Square K (C.id₂ (K.mapHom f))
      (C.vcomp (K.mapCompHom (B.id₁ y) f) (C.hcomp (K.mapIdHom y) (C.id₂ (K.mapHom f))))
      (B.leftUnitorInv f) (C.leftUnitorInv (K.mapHom f)) :=
  reverse K (B.leftUnitor f) (C.leftUnitor _) (left K f)

theorem rightHom (f : B.Hom x y) :
    Square K (C.vcomp (K.mapCompHom f (B.id₁ x)) (C.hcomp (C.id₂ (K.mapHom f)) (K.mapIdHom x)))
      (C.id₂ (K.mapHom f)) (B.rightUnitorHom f) (C.rightUnitorHom (K.mapHom f)) := by
  unfold Square; rw [K.map_rightUnitor,C.id_vcomp]

theorem assocHom (h : B.Hom z w) (g : B.Hom y z) (f : B.Hom x y) :
    Square K
      (C.vcomp (K.mapCompHom (B.comp₁ h g) f) (C.hcomp (K.mapCompHom h g) (C.id₂ (K.mapHom f))))
      (C.vcomp (K.mapCompHom h (B.comp₁ g f)) (C.hcomp (C.id₂ (K.mapHom h)) (K.mapCompHom g f)))
      (B.assocHom h g f) (C.assocHom (K.mapHom h) (K.mapHom g) (K.mapHom f)) :=
  (K.map_assoc h g f).trans (C.vcomp_assoc _ _ _).symm

theorem build {x y : B.Obj} {f g : B.Hom x y} (u : B.Hom2 f g)
    {a : C.Hom (K.mapObj x) (K.mapObj y)} (s : C.Hom2 a (K.mapHom f)) :
    Square K s (C.id₂ (K.mapHom g)) u (C.vcomp (K.mapHom2 u) s) :=
  (C.id_vcomp _).symm

theorem leftFrame {x y z : B.Obj} {g g' : B.Hom y z} (f : B.Hom x y)
    {a : C.Hom (K.mapObj y) (K.mapObj z)} {s : C.Hom2 a (K.mapHom g)}
    {p : B.Hom2 g g'} {u : C.Hom2 a (K.mapHom g')}
    (h : Square K s (C.id₂ (K.mapHom g')) p u) :
    Square K (C.vcomp (K.mapCompHom _ _) (C.hcomp s (C.id₂ (K.mapHom f)))) (K.mapCompHom g' f)
      (B.hcomp p (B.id₂ f)) (C.hcomp u (C.id₂ (K.mapHom f))) := by
  have k := horiz h (same K f)
  rw [C.hcomp_id,C.vcomp_id] at k
  exact k

theorem rightFrame {x y z : B.Obj} (g : B.Hom y z) {f f' : B.Hom x y}
    {a : C.Hom (K.mapObj x) (K.mapObj y)} {s : C.Hom2 a (K.mapHom f)}
    {p : B.Hom2 f f'} {u : C.Hom2 a (K.mapHom f')}
    (h : Square K s (C.id₂ (K.mapHom f')) p u) :
    Square K (C.vcomp (K.mapCompHom _ _) (C.hcomp (C.id₂ (K.mapHom g)) s)) (K.mapCompHom g f')
      (B.hcomp (B.id₂ g) p) (C.hcomp (C.id₂ (K.mapHom g)) u) := by
  have k := horiz (same K g) h
  rw [C.hcomp_id,C.vcomp_id] at k
  exact k

def post : PseudonaturalTrans (K.comp F) (K.comp G) where
  app a := K.mapHom (t.app a)
  natHom f := (face K t f).hom
  natInv f := (face K t f).inv
  nat_inv_hom f := (face K t f).inv_hom
  nat_hom_inv f := (face K t f).hom_inv
  nat_naturality {a b f g} α := by
    have h := byComp K (G.mapHom f) (t.app a) (p := G.mapHom2 α) (q := B.id₂ _)
    have k := byComp K (t.app b) (F.mapHom f) (p := B.id₂ _) (q := F.mapHom2 α)
    rw [K.map_id₂] at h k
    exact reflect K (d := comp K _ _) (vert h (faceS K t f)) (vert (faceS K t g) k)
      (t.nat_naturality α)
  nat_id a := reflect K (d := comp K _ _)
    (vert (leftFrame K _ (build K (G.mapIdHom a) (K.mapIdHom _)))
      (vert (leftInv K _) (rightHom K _)))
    (vert (faceS K t _) (rightFrame K _ (build K (F.mapIdHom a) (K.mapIdHom _)))) (t.nat_id a)
  nat_comp g f := reflect K (d := comp K _ _)
    (vert (faceS K t _) (rightFrame K _ (build K (F.mapCompHom g f) (K.mapCompHom _ _))))
    (vert (leftFrame K _ (build K (G.mapCompHom g f) (K.mapCompHom _ _)))
      (vert (assocInv K _ _ _) (vert (horiz (same K _) (faceS K t f))
        (vert (assocHom K _ _ _) (vert (horiz (faceS K t g) (same K _)) (assocInv K _ _ _))))))
    (t.nat_comp g f)

def point (e : PseudonaturalAdjointEquiv F G) (a : D.Obj) :
    BicatAdjEquiv B (e.toFun.app a) where
  inv := e.invFun.app a
  unitHom := e.unit.hom.app a
  unitInv := e.unit.inv.app a
  unit_inv_hom := e.unit.inv_hom a
  unit_hom_inv := e.unit.hom_inv a
  counitHom := e.counit.hom.app a
  counitInv := e.counit.inv.app a
  counit_inv_hom := e.counit.inv_hom a
  counit_hom_inv := e.counit.hom_inv a
  triL := e.triangle_left a
  triR := e.triangle_right a

def postAdj (e : PseudonaturalAdjointEquiv F G) :
    PseudonaturalAdjointEquiv (K.comp F) (K.comp G) :=
  psNatAdjointEquivOfPointwise (post K e.toFun) (fun a => mapAdj K (point e a))

#print axioms postAdj
end TriDHTT.CransPowers.Adjoint.Transport
