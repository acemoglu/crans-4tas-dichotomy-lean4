import MixSharp
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}


structure Chart (p : Hom1 A x y) where
  dst : A.Hom (foldObj A x) (foldObj A y)
  iso : IsoA A (eval A p) dst

variable {p p' p'' : Hom1 A x y} {q q' : Hom1 A y z} {r : Hom1 A w x}
def base (p : Hom1 A x y) : Chart p := ⟨_,isoA_id A _⟩
def braid (x y : List A.Obj) : Chart (freeR A x y) := ⟨_,evalR_iso x y⟩

def pairIso {a b c : A.Obj} {g h : A.Hom b c} {f l : A.Hom a b}
    (P : IsoA A g h) (Q : IsoA A f l) : IsoA A (A.comp₁ g f) (A.comp₁ h l) where
  hom := A.hcomp P.hom Q.hom
  inv := A.hcomp P.inv Q.inv
  inv_hom := by
    exact (A.hom2Cat.interchange P.inv P.hom Q.inv Q.hom).trans
      (by rw [P.inv_hom,Q.inv_hom]; exact A.hom2Cat.hcomp_id _ _)
  hom_inv := by
    exact (A.hom2Cat.interchange P.hom P.inv Q.hom Q.inv).trans
      (by rw [P.hom_inv,Q.hom_inv]; exact A.hom2Cat.hcomp_id _ _)

def join (Q : Chart q) (P : Chart p) : Chart (comp1 A q p) :=
  ⟨_,isoA_trans A (eval_comp A q p) (pairIso Q.iso P.iso)⟩

def face (P : Chart p) := pack (A := A) P.iso.hom

theorem joinFace (Q : Chart q) (P : Chart p) :
    face (join Q P) = V (H (face Q) (face P)) (mu A q p) :=
  (pv _ _).trans (both (ph _ _) rfl)

theorem simple (q : Hom1 A y z) (p : Hom1 A x y) :
    face (join (base q) (base p)) = mu A q p := by
  rw [joinFace]
  change V (H (I _) (I _)) (pack _) = _
  rw [hh,← pv]
  exact vl rfl _

def paint (P : Chart p) (Q : Chart p') (u : A.Hom2 (eval A p) (eval A p')) :=
  conj (isoA_symm A P.iso) (isoA_symm A Q.iso) u

def Shows (P : Chart p) (Q : Chart p') (u : A.Hom2 (eval A p) (eval A p')) (U : SetC A) :=
  pack (paint P Q u) = U

variable {P : Chart p} {Q : Chart p'} {R : Chart p''} {S : Chart q} {T : Chart q'}
  {u : A.Hom2 (eval A p) (eval A p')} {v : A.Hom2 (eval A p') (eval A p'')}
  {t : A.Hom2 (eval A q) (eval A q')} {U V' : SetC A}

theorem Shows.square (h : Shows P Q u U) :
    Square (face P) (face Q) (pack u) U := by
  unfold Shows at h
  subst U
  unfold Square face
  rw [← pv,← pv]
  apply congrArg (pack (A := A))
  change _ = A.hom2Cat.vcomp (A.hom2Cat.vcomp Q.iso.hom (A.hom2Cat.vcomp u P.iso.inv)) P.iso.hom
  rw [A.hom2Cat.vcomp_assoc,A.hom2Cat.vcomp_assoc,P.iso.inv_hom,A.hom2Cat.vcomp_id]

theorem display {a b : A.Obj} {f g : A.Hom a b} (d : A.Hom2 f g) (e : pack d = U) (h : Square (face P) (face Q) (pack u) U)
    : Shows P Q u U := by
  subst U
  unfold Square face at h
  rw [← pv] at h
  have s := (show V (pack d) (pack P.iso.hom) (.of (A.vcomp Q.iso.hom u)) from
    h ▸ (show pack (A.vcomp Q.iso.hom u) (.of _) from rfl))
  obtain ⟨_,_,_,_,_,t,_,h₂,h₁,_⟩ := s
  unfold pack at h₁
  cases h₁
  unfold pack at h₂
  cases h₂
  unfold Shows
  change pack (A.vcomp Q.iso.hom (A.vcomp u P.iso.inv)) = _
  rw [pv, pv, ← va, ← pv,h,va,← pv]
  refine (both rfl (congrArg (pack (A := A)) P.iso.hom_inv)).trans ?_
  rw [← pv]
  exact vr _ rfl

theorem Shows.vertical (h : Shows P Q u U) (l : Shows Q R v V') :
    Shows P R (A.vcomp v u) (V V' U) := by
  unfold Shows paint at *
  rw [← conj_comp,pv,h,l]

theorem Shows.same (h : Shows P Q u U)
    {u' : A.Hom2 (eval A p) (eval A p')} (k : Shows P Q u' U) : u = u' :=
  cancel Q.iso (h.square.trans k.square.symm)

theorem Shows.horizontal (l : Shows S T t V') (h : Shows P Q u U) :
    Shows (join S P) (join T Q) (freeHcomp t u) (H V' U) := by
  unfold Shows at *
  rw [← h,← l,← ph]
  apply congrArg (pack (A := A))
  change A.hom2Cat.vcomp (A.hom2Cat.vcomp (A.hcomp T.iso.hom Q.iso.hom) (eval_comp A q' p').hom)
    (A.hom2Cat.vcomp (A.hom2Cat.vcomp (eval_comp A q' p').inv
      (A.hom2Cat.vcomp (A.hcomp t u) (eval_comp A q p).hom))
      (A.hom2Cat.vcomp (eval_comp A q p).inv (A.hcomp S.iso.inv P.iso.inv))) = _
  rw [A.hom2Cat.vcomp_assoc,A.hom2Cat.vcomp_assoc,A.hom2Cat.vcomp_assoc,
    ← A.hom2Cat.vcomp_assoc (eval_comp A q p).hom,
    (eval_comp A q p).hom_inv,A.hom2Cat.id_vcomp,← A.hom2Cat.vcomp_assoc (eval_comp A q' p').hom,
    (eval_comp A q' p').hom_inv,A.hom2Cat.id_vcomp]
  erw [A.hom2Cat.interchange,A.hom2Cat.interchange]
  rfl

theorem fixed (P : Chart p) : Shows P P (A.id₂ (eval A p)) (I P.dst) :=
  congrArg (pack (A := A)) (conj_id (isoA_symm A P.iso))

theorem bare (u : A.Hom2 (eval A p) (eval A p')) :
    Shows (base p) (base p') u (pack u) :=
  trivial_conj _ _ _ rfl rfl

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
