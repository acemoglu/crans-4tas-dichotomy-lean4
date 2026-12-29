import TriDHTT.Coherence.GPSLocalBiequivEnd

/-! Transport of an adjoint equivalence by a weak pseudofunctor.
Track both sides of the left triangle, including every compositor. -/
namespace TriDHTT.CransPowers.Adjoint.Transport
set_option autoImplicit false
variable {B C : Bicategory} {x y z w : B.Obj}

def flip {f g : B.Hom x y} (i : B.Iso2 f g) : B.Iso2 g f :=
  ⟨i.inv,i.hom,i.hom_inv,i.inv_hom⟩

def chain {f g h : B.Hom x y} (i : B.Iso2 f g) (j : B.Iso2 g h) : B.Iso2 f h where
  hom := B.vcomp j.hom i.hom
  inv := B.vcomp i.inv j.inv
  inv_hom := by rw [B.vcomp_assoc,← B.vcomp_assoc j.inv,j.inv_hom,B.id_vcomp,i.inv_hom]
  hom_inv := by rw [B.vcomp_assoc,← B.vcomp_assoc i.hom,i.hom_inv,B.id_vcomp,j.hom_inv]

variable (F : Pseudofunctor B C)
def send {f g : B.Hom x y} (i : B.Iso2 f g) : C.Iso2 (F.mapHom f) (F.mapHom g) where
  hom := F.mapHom2 i.hom
  inv := F.mapHom2 i.inv
  inv_hom := by rw [← F.map_vcomp,i.inv_hom,F.map_id₂]
  hom_inv := by rw [← F.map_vcomp,i.hom_inv,F.map_id₂]

def unitor (x : B.Obj) : C.Iso2 (C.id₁ (F.mapObj x)) (F.mapHom (B.id₁ x)) :=
  ⟨_,_,F.mapId_inv_hom x,F.mapId_hom_inv x⟩
def comp (g : B.Hom y z) (f : B.Hom x y) :
    C.Iso2 (C.comp₁ (F.mapHom g) (F.mapHom f)) (F.mapHom (B.comp₁ g f)) :=
  ⟨_,_,F.mapComp_inv_hom g f,F.mapComp_hom_inv g f⟩

def Square {f g : B.Hom x y} {a b : C.Hom (F.mapObj x) (F.mapObj y)}
    (s : C.Hom2 a (F.mapHom f)) (t : C.Hom2 b (F.mapHom g))
    (u : B.Hom2 f g) (v : C.Hom2 a b) : Prop :=
  C.vcomp (F.mapHom2 u) s = C.vcomp t v

variable {F}
theorem vert {f g h : B.Hom x y} {a b c : C.Hom (F.mapObj x) (F.mapObj y)}
    {s : C.Hom2 a (F.mapHom f)} {t : C.Hom2 b (F.mapHom g)} {r : C.Hom2 c (F.mapHom h)}
    {p : B.Hom2 g h} {q : B.Hom2 f g} {u : C.Hom2 b c} {v : C.Hom2 a b}
    (k : Square F t r p u) (l : Square F s t q v) :
    Square F s r (B.vcomp p q) (C.vcomp u v) := by
  unfold Square at *
  rw [F.map_vcomp,C.vcomp_assoc,l,← C.vcomp_assoc,k,C.vcomp_assoc]

theorem horiz {g g' : B.Hom y z} {f f' : B.Hom x y}
    {a b : C.Hom (F.mapObj y) (F.mapObj z)} {c d : C.Hom (F.mapObj x) (F.mapObj y)}
    {s : C.Hom2 a (F.mapHom g)} {t : C.Hom2 b (F.mapHom g')}
    {r : C.Hom2 c (F.mapHom f)} {m : C.Hom2 d (F.mapHom f')}
    {p : B.Hom2 g g'} {q : B.Hom2 f f'} {u : C.Hom2 a b} {v : C.Hom2 c d}
    (k : Square F s t p u) (l : Square F r m q v) :
    Square F (C.vcomp (F.mapCompHom g f) (C.hcomp s r))
      (C.vcomp (F.mapCompHom g' f') (C.hcomp t m)) (B.hcomp p q) (C.hcomp u v) := by
  unfold Square at *
  rw [← C.vcomp_assoc,F.mapComp_natural,C.vcomp_assoc,C.interchange,k,l,← C.interchange,
    ← C.vcomp_assoc]

variable (F)
theorem same (f : B.Hom x y) : Square F (C.id₂ (F.mapHom f)) (C.id₂ (F.mapHom f))
    (B.id₂ f) (C.id₂ (F.mapHom f)) := by unfold Square; rw [F.map_id₂]

theorem reverse {f g : B.Hom x y} {a b : C.Hom (F.mapObj x) (F.mapObj y)}
    {s : C.Hom2 a (F.mapHom f)} {t : C.Hom2 b (F.mapHom g)}
    (u : B.Iso2 f g) (v : C.Iso2 a b) (h : Square F s t u.hom v.hom) :
    Square F t s u.inv v.inv := by
  unfold Square at *
  have k := congrArg (fun m => C.vcomp (F.mapHom2 u.inv) (C.vcomp m v.inv)) h
  rw [← C.vcomp_assoc (F.mapHom2 u.inv),← C.vcomp_assoc,← F.map_vcomp,u.inv_hom,
    F.map_id₂,C.id_vcomp,C.vcomp_assoc _ v.hom,v.hom_inv,C.vcomp_id] at k
  exact k.symm

theorem left (f : B.Hom x y) :
    Square F (C.vcomp (F.mapCompHom (B.id₁ y) f) (C.hcomp (F.mapIdHom y) (C.id₂ (F.mapHom f))))
      (C.id₂ (F.mapHom f)) (B.leftUnitorHom f) (C.leftUnitorHom (F.mapHom f)) := by
  unfold Square; rw [F.map_leftUnitor,C.id_vcomp]

theorem rightInv (f : B.Hom x y) :
    Square F (C.id₂ (F.mapHom f))
      (C.vcomp (F.mapCompHom f (B.id₁ x)) (C.hcomp (C.id₂ (F.mapHom f)) (F.mapIdHom x)))
      (B.rightUnitorInv f) (C.rightUnitorInv (F.mapHom f)) := by
  apply reverse F (B.rightUnitor f) (C.rightUnitor _)
  unfold Square
  exact (F.map_rightUnitor _).trans (C.id_vcomp _).symm

theorem assocInv (h : B.Hom z w) (g : B.Hom y z) (f : B.Hom x y) :
    Square F
      (C.vcomp (F.mapCompHom h (B.comp₁ g f)) (C.hcomp (C.id₂ (F.mapHom h)) (F.mapCompHom g f)))
      (C.vcomp (F.mapCompHom (B.comp₁ h g) f) (C.hcomp (F.mapCompHom h g) (C.id₂ (F.mapHom f))))
      (B.assocInv h g f) (C.assocInv (F.mapHom h) (F.mapHom g) (F.mapHom f)) := by
  apply reverse F (B.assoc h g f) (C.assoc _ _ _)
  exact (F.map_assoc h g f).trans (C.vcomp_assoc _ _ _).symm

variable {f : B.Hom x y}
def eta (e : BicatAdjEquiv B f) :
    C.Iso2 (C.id₁ (F.mapObj x)) (C.comp₁ (F.mapHom e.inv) (F.mapHom f)) :=
  chain (unitor F x) (chain (send F ⟨_,_,e.unit_inv_hom,e.unit_hom_inv⟩)
    (flip (comp F e.inv f)))
def eps (e : BicatAdjEquiv B f) :
    C.Iso2 (C.comp₁ (F.mapHom f) (F.mapHom e.inv)) (C.id₁ (F.mapObj y)) :=
  chain (comp F f e.inv) (chain (send F ⟨_,_,e.counit_inv_hom,e.counit_hom_inv⟩)
    (flip (unitor F y)))

theorem eta_square (e : BicatAdjEquiv B f) :
    Square F (F.mapIdHom x) (F.mapCompHom e.inv f) e.unitHom (eta F e).hom := by
  unfold Square
  dsimp only [eta,chain,flip,unitor,send,comp]
  rw [← C.vcomp_assoc,← C.vcomp_assoc,F.mapComp_hom_inv,C.id_vcomp]

theorem eps_square (e : BicatAdjEquiv B f) :
    Square F (F.mapCompHom f e.inv) (F.mapIdHom y) e.counitHom (eps F e).hom := by
  unfold Square
  dsimp only [eps,chain,flip,unitor,send,comp]
  rw [← C.vcomp_assoc,← C.vcomp_assoc,F.mapId_hom_inv,C.id_vcomp]

def mapAdj (e : BicatAdjEquiv B f) : BicatAdjEquiv C (F.mapHom f) := by
  refine BicatAdjEquiv.mkOfTriL (F.mapHom e.inv) _ _ (eta F e).inv_hom (eta F e).hom_inv
    _ _ (eps F e).inv_hom (eps F e).hom_inv ?_
  have k := vert (left F f) (vert (horiz (eps_square F e) (same F f))
    (vert (assocInv F f e.inv f) (vert (horiz (same F f) (eta_square F e)) (rightInv F f))))
  unfold Square at k
  rw [e.triL,F.map_id₂,C.id_vcomp,C.id_vcomp] at k
  exact k.symm

#print axioms mapAdj
end TriDHTT.CransPowers.Adjoint.Transport
