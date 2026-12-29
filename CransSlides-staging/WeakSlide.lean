import WeakGray
import WeakBridge
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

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

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

variable {q : Hom1 A y z} {p : Hom1 A x y} {r : Hom1 A w x}

theorem outR {a b c : A.Obj} {f g : A.Hom a b} {l m n : A.Hom b c}
    (u : A.Hom2 m n) (v : A.Hom2 l m) (t : A.Hom2 f g) :
    H (V (pack u) (pack v)) (pack t) =
    V (H (pack u) (pack t)) (H (pack v) (I f)) := by
  rw [← pv,← ph,← ph,← ph,← pv]
  apply congrArg (pack (A := A))
  exact (congrArg (A.hcomp (A.vcomp u v)) (A.hom2Cat.vcomp_id t).symm).trans
    (A.hom2Cat.interchange u v t (A.id₂ f)).symm

theorem outL {a b c : A.Obj} {f g h : A.Hom a b} {l m : A.Hom b c}
    (u : A.Hom2 l m) (v : A.Hom2 g h) (t : A.Hom2 f g) :
    H (pack u) (V (pack v) (pack t)) =
    V (H (pack u) (pack v)) (H (I l) (pack t)) := by
  rw [← pv,← ph,← ph,← ph,← pv]
  apply congrArg (pack (A := A))
  exact (congrArg (fun d => A.hcomp d (A.vcomp v t)) (A.hom2Cat.vcomp_id u).symm).trans
    (A.hom2Cat.interchange u (A.id₂ l) v t).symm

theorem align (Q : Chart q) (P : Chart p) (R : Chart r) :
    face (join (join Q P) R) = face (join Q (join P R)) := by
  simp only [joinFace]
  unfold face mu
  rw [← ph,← ph]
  rw [outR,outL,ph,ph,ha,va,va]
  exact both rfl (mixed A q p r)

theorem link {P Q R S T U X Y : SetC A}
    (h : Square P Q T U) (e : Q = R) (k : Square R S X Y) :
    Square P S (V X T) (V Y U) := by subst R; exact stack h k

theorem finish {a b c d : A.Hom (foldObj A x) (foldObj A y)}
    {s t : A.Hom2 a b} {P Q U V' X Y : SetC A} (F : IsoA A c d)
    (eb : c = b) (ef : pack (A := A) F.hom = Q)
    (h : Square P Q X U) (k : Square P Q Y V') (e : U = V')
    (ex : pack s = X) (ey : pack t = Y) : s = t := by
  subst U; subst X; subst Y; subst Q
  exact cancelAt F eb (Eq.trans h (Eq.symm k))

theorem crossing (g : Hom1 A x y) (f : Hom1 A i j) :
    Shows (join (base (whiskerR1 A g j)) (base (whiskerL1 A x f)))
      (join (base (whiskerL1 A y f)) (base (whiskerR1 A g i))) (freeInter g f)
      (pack (A.inter (eval A g) (eval A f))) := by
  apply display _ rfl
  rw [simple,simple]
  exact baseSquare g f

#print axioms align
#print axioms crossing

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

def asIso {a b : A.Obj} {f g : A.Hom a b} (s : A.homBicat.Iso2 f g) : IsoA A f g :=
  ⟨s.hom,s.inv,s.inv_hom,s.hom_inv⟩

variable {p q : Hom1 A x y}
def pull (P : Chart p) (Q : Chart q) (s : IsoA A P.dst Q.dst) :=
  isoA_trans A (isoA_trans A P.iso s) (isoA_symm A Q.iso)

theorem realize (P : Chart p) (Q : Chart q) (s : IsoA A P.dst Q.dst) :
    pack (A := A) (paint P Q (pull P Q s).hom) = pack s.hom := by
  apply display _ rfl
  exact sq _ _ _

abbrev src₁ (p : Hom1 A x y) (i : List A.Obj) :=
  join (braid y i) (base (whiskerR1 A p i))
abbrev dst₁ (p : Hom1 A x y) (i : List A.Obj) :=
  join (base (whiskerL1 A i p)) (braid x i)
def mid₁ (p : Hom1 A x y) (i : List A.Obj) : IsoA A (src₁ p i).dst (dst₁ p i).dst :=
  isoA_trans A (isoA_eq A (by
    change A.comp₁ (reidxA A _ _ _) (eval A (whiskerR1 A p i)) = _
    rw [eval_whiskerR,reidxA_comp]))
    (isoA_trans A (isoA_reidx A (foldObj_append A x i).symm (foldObj_append A i y).symm
      (asIso (A.move₁ (eval A p) (foldObj A i)))) (isoA_eq A (by
        change _ = A.comp₁ (eval A (whiskerL1 A i p)) (reidxA A _ _ _)
        rw [eval_whiskerL,reidxA_comp])))
abbrev slide₁ (p : Hom1 A x y) (i : List A.Obj) := pull (src₁ p i) (dst₁ p i) (mid₁ p i)
theorem step₁ (p : Hom1 A x y) (i : List A.Obj) :
    Shows (src₁ p i) (dst₁ p i) (slide₁ p i).hom
      (pack (A := A) (A.move₁ (eval A p) (foldObj A i)).hom) := by
  refine (realize _ _ (mid₁ p i)).trans ?_
  unfold mid₁
  rw [eql,eqr,reP]
  rfl

abbrev src₂ (p : Hom1 A x y) (i : List A.Obj) :=
  join (braid i y) (base (whiskerL1 A i p))
abbrev dst₂ (p : Hom1 A x y) (i : List A.Obj) :=
  join (base (whiskerR1 A p i)) (braid i x)
def mid₂ (p : Hom1 A x y) (i : List A.Obj) : IsoA A (src₂ p i).dst (dst₂ p i).dst :=
  isoA_trans A (isoA_eq A (by
    change A.comp₁ (reidxA A _ _ _) (eval A (whiskerL1 A i p)) = _
    rw [eval_whiskerL,reidxA_comp]))
    (isoA_trans A (isoA_reidx A (foldObj_append A i x).symm (foldObj_append A y i).symm
      (asIso (A.move₂ (foldObj A i) (eval A p)))) (isoA_eq A (by
        change _ = A.comp₁ (eval A (whiskerR1 A p i)) (reidxA A _ _ _)
        rw [eval_whiskerR,reidxA_comp])))
abbrev slide₂ (p : Hom1 A x y) (i : List A.Obj) := pull (src₂ p i) (dst₂ p i) (mid₂ p i)
theorem step₂ (p : Hom1 A x y) (i : List A.Obj) :
    Shows (src₂ p i) (dst₂ p i) (slide₂ p i).hom
      (pack (A := A) (A.move₂ (foldObj A i) (eval A p)).hom) := by
  refine (realize _ _ (mid₂ p i)).trans ?_
  unfold mid₂
  rw [eql,eqr,reP]
  rfl

#print axioms step₁
#print axioms step₂

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

theorem dest (x y : List A.Obj) :
    I (A := A) (braid x y).dst = I (A.R (foldObj A x) (foldObj A y)) :=
  reI _ _ _

theorem imageL {p q : Hom1 A x y} (i : List A.Obj) (t : A.Hom2 (eval A p) (eval A q)) :
    pack (freeWhiskerL2 i t) = pack (A.whiskerL2 (foldObj A i) t) :=
  Side.left.imageTwo i t
theorem imageR {p q : Hom1 A x y} (i : List A.Obj) (t : A.Hom2 (eval A p) (eval A q)) :
    pack (freeWhiskerR2 t i) = pack (A.whiskerR2 t (foldObj A i)) :=
  Side.right.imageTwo i t

theorem natural₁ {p q : Hom1 A x y} (t : A.Hom2 (eval A p) (eval A q)) (i : List A.Obj) :
    A.vcomp (freeHcomp (freeWhiskerL2 i t) (A.id₂ (eval A (freeR A x i)))) (slide₁ p i).hom =
    A.vcomp (slide₁ q i).hom (freeHcomp (A.id₂ (eval A (freeR A y i))) (freeWhiskerR2 t i)) := by
  have h := (step₁ p i).vertical ((bare (freeWhiskerL2 i t)).horizontal (fixed (braid x i)))
  have k := ((fixed (braid y i)).horizontal (bare (freeWhiskerR2 t i))).vertical (step₁ q i)
  apply h.same
  refine Eq.trans k ?_
  rw [dest, dest, imageL, imageR,← ph,← ph,← pv,← pv]
  exact congrArg (pack (A := A)) (A.move₁_nat2 t (foldObj A i)).symm

theorem natural₂ {p q : Hom1 A x y} (t : A.Hom2 (eval A p) (eval A q)) (i : List A.Obj) :
    A.vcomp (freeHcomp (freeWhiskerR2 t i) (A.id₂ (eval A (freeR A i x)))) (slide₂ p i).hom =
    A.vcomp (slide₂ q i).hom (freeHcomp (A.id₂ (eval A (freeR A i y))) (freeWhiskerL2 i t)) := by
  have h := (step₂ p i).vertical ((bare (freeWhiskerR2 t i)).horizontal (fixed (braid i x)))
  have k := ((fixed (braid i y)).horizontal (bare (freeWhiskerL2 i t))).vertical (step₂ q i)
  apply h.same
  refine Eq.trans k ?_
  rw [dest, dest, imageL, imageR,← ph,← ph,← pv,← pv]
  exact congrArg (pack (A := A)) (A.move₂_nat2 (foldObj A i) t).symm

#print axioms natural₁
#print axioms natural₂

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

theorem leftId {p : Hom1 A x y} (P : Chart p) :
    face (join (base (id1 A y)) P) = face P := by
  rw [joinFace,mu_left]
  change V (H (I (A.id₁ _)) (pack _)) (I _) = _
  rw [← ph]
  exact (both (hl rfl P.iso.hom) rfl).trans ((pv _ _).symm.trans (vr _ rfl))

theorem rightId {p : Hom1 A x y} (P : Chart p) :
    face (join P (base (id1 A x))) = face P := by
  rw [joinFace,mu_right]
  change V (H (pack _) (I (A.id₁ _))) (I _) = _
  rw [pre_id,← pv]
  exact vr _ rfl

theorem idle {p q : Hom1 A x y} {P : Chart p} {Q : Chart q}
    {u : A.Hom2 (eval A p) (eval A q)} {a b : A.Obj} {f g : A.Hom a b}
    {t : A.Hom2 f g} (h : Shows P Q u (pack t)) (e : face P = face Q)
    (k : A.hom2Cat.IsEqToHom₂ t) (d : p = q) :
    (strict A).IsEqToHom₂ (f := p) (g := q) u := by
  obtain ⟨rfl,rfl⟩ := k
  refine ⟨d,?_⟩
  subst q
  have l := h.square
  unfold Square at l
  rw [← e] at l
  have w := (show V (face P) (pack u) = face P from by
    rw [l]
    have e' := plainAny (u := paint P Q u) (d := f) h
    obtain ⟨d,r⟩ := e'
    change pack (paint P Q u) = I f at h
    change V (I f) _ = _
    rw [← h,r]
    exact (pv _ _).symm.trans (vl d _))
  exact cancel P.iso (w.trans ((pv _ _).symm.trans (vr _ rfl)).symm)

theorem idle₁ (x i : List A.Obj) :
    (strict A).IsEqToHom₂ (f := comp1 A (freeR A x i) (whiskerR1 A (id1 A x) i))
      (g := comp1 A (whiskerL1 A i (id1 A x)) (freeR A x i)) (slide₁ (id1 A x) i).hom := by
  refine idle (step₁ _ _) ?_ (A.move₁_id _ _) ?_
  · unfold src₁ dst₁
    rw [whiskerR1_id,whiskerL1_id,leftId,rightId]
  · rw [whiskerR1_id,whiskerL1_id,id_comp1,comp1_id]

theorem idle₂ (i x : List A.Obj) :
    (strict A).IsEqToHom₂ (f := comp1 A (freeR A i x) (whiskerL1 A i (id1 A x)))
      (g := comp1 A (whiskerR1 A (id1 A x) i) (freeR A i x)) (slide₂ (id1 A x) i).hom := by
  refine idle (step₂ _ _) ?_ (A.move₂_id _ _) ?_
  · unfold src₂ dst₂
    rw [whiskerR1_id,whiskerL1_id,leftId,rightId]
  · rw [whiskerR1_id,whiskerL1_id,id_comp1,comp1_id]

#print axioms idle₁
#print axioms idle₂

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

variable {p : Hom1 A x y} {q : Hom1 A y z} {r : Hom1 A w x}

theorem divideL {a b c : A.Obj} {f g : A.Hom a b} {l m : A.Hom b c}
    (u : A.Hom2 l m) (t : A.Hom2 f g) :
    H (pack u) (pack t) = V (H (I m) (pack t)) (H (pack u) (I f)) := by
  rw [← ph,← ph,← ph,← pv]
  apply congrArg (pack (A := A))
  refine Eq.trans ?_ (A.hom2Cat.interchange (A.id₂ m) u t (A.id₂ f)).symm
  rw [A.hom2Cat.id_vcomp,A.hom2Cat.vcomp_id]
theorem divideR {a b c : A.Obj} {f g : A.Hom a b} {l m : A.Hom b c}
    (u : A.Hom2 l m) (t : A.Hom2 f g) :
    H (pack u) (pack t) = V (H (pack u) (I g)) (H (I l) (pack t)) := by
  rw [← ph,← ph,← ph,← pv]
  apply congrArg (pack (A := A))
  refine Eq.trans ?_ (A.hom2Cat.interchange u (A.id₂ l) (A.id₂ g) t).symm
  rw [A.hom2Cat.id_vcomp,A.hom2Cat.vcomp_id]

theorem expandL (Q : Chart q) (p : Hom1 A x y) (r : Hom1 A w x) :
    face (join Q (join (base p) (base r))) =
    V (H (I Q.dst) (mu A p r)) (face (join Q (base (comp1 A p r)))) := by
  rw [joinFace,simple,joinFace]
  exact (both (divideL Q.iso.hom (eval_comp A p r).hom) rfl).trans (va _ _ _)

theorem expandR (q : Hom1 A y z) (p : Hom1 A x y) (R : Chart r) :
    face (join (join (base q) (base p)) R) =
    V (H (mu A q p) (I R.dst)) (face (join (base (comp1 A q p)) R)) := by
  rw [joinFace,simple,joinFace]
  exact (both (divideR (eval_comp A q p).hom R.iso.hom) rfl).trans (va _ _ _)

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

theorem combine₁ (g : Hom1 A y z) (f : Hom1 A x y) (i : List A.Obj) :
    Square
      (face (join (src₁ g i) (base (whiskerR1 A f i))))
      (face (join (base (whiskerL1 A i g)) (dst₁ f i)))
      (pack (A := A) (slide₁ (comp1 A g f) i).hom)
      (V (H (I (base (whiskerL1 A i g)).dst) (pack (A := A) (A.move₁ (eval A f) (foldObj A i)).hom))
         (H (pack (A := A) (A.move₁ (eval A g) (foldObj A i)).hom) (I (base (whiskerR1 A f i)).dst))) := by
  have n := congrArg (pack (A := A)) (A.move₁_nat2 (eval_comp A g f).hom (foldObj A i))
  have c := congrArg (pack (A := A)) (A.move₁_comp (eval A g) (eval A f) (foldObj A i))
  have r (g : Hom1 A y z) (f : Hom1 A x y) :
      mu A (whiskerR1 A g i) (whiskerR1 A f i) = pack (A.whiskerR2 (eval_comp A g f).hom (foldObj A i)) :=
    Side.right.tensor_mu i g f
  have l (g : Hom1 A y z) (f : Hom1 A x y) :
      mu A (whiskerL1 A i g) (whiskerL1 A i f) = pack (A.whiskerL2 (foldObj A i) (eval_comp A g f).hom) :=
    Side.left.tensor_mu i g f
  unfold src₁ dst₁
  rw [align,← align (base _) (base _) (braid _ _),expandL,expandR]
  have s := (step₁ (comp1 A g f) i).square
  unfold src₁ dst₁ at s
  conv at s => arg 1; rw [whiskerR1_comp]
  conv at s => arg 2; rw [whiskerL1_comp]
  refine widen s ?_
  unfold Square
  rw [dest,dest,r,l]
  change V _ _ = V (V (H (I (eval A (whiskerL1 A i g))) _) (H _ (I (eval A (whiskerR1 A f i))))) _
  rw [eval_whiskerL,eval_whiskerR,reI,reI]
  erw [← ph,← ph,← ph,← ph,← pv]
  refine n.trans ?_
  rw [vl,vr,pv _ (A.vcomp _ _),vl] at c
  exact (pv _ _).trans (both c rfl)

theorem combine₂ (g : Hom1 A y z) (f : Hom1 A x y) (i : List A.Obj) :
    Square
      (face (join (src₂ g i) (base (whiskerL1 A i f))))
      (face (join (base (whiskerR1 A g i)) (dst₂ f i)))
      (pack (A := A) (slide₂ (comp1 A g f) i).hom)
      (V (H (I (base (whiskerR1 A g i)).dst) (pack (A := A) (A.move₂ (foldObj A i) (eval A f)).hom))
         (H (pack (A := A) (A.move₂ (foldObj A i) (eval A g)).hom) (I (base (whiskerL1 A i f)).dst))) := by
  have n := congrArg (pack (A := A)) (A.move₂_nat2 (foldObj A i) (eval_comp A g f).hom)
  have c := congrArg (pack (A := A)) (A.move₂_comp (foldObj A i) (eval A g) (eval A f))
  have r (g : Hom1 A y z) (f : Hom1 A x y) :
      mu A (whiskerL1 A i g) (whiskerL1 A i f) = pack (A.whiskerL2 (foldObj A i) (eval_comp A g f).hom) :=
    Side.left.tensor_mu i g f
  have l (g : Hom1 A y z) (f : Hom1 A x y) :
      mu A (whiskerR1 A g i) (whiskerR1 A f i) = pack (A.whiskerR2 (eval_comp A g f).hom (foldObj A i)) :=
    Side.right.tensor_mu i g f
  unfold src₂ dst₂
  rw [align,← align (base _) (base _) (braid _ _),expandL,expandR]
  have s := (step₂ (comp1 A g f) i).square
  unfold src₂ dst₂ at s
  conv at s => arg 1; rw [whiskerL1_comp]
  conv at s => arg 2; rw [whiskerR1_comp]
  refine widen s ?_
  unfold Square
  rw [dest,dest,r,l]
  change V _ _ = V (V (H (I (eval A (whiskerR1 A g i))) _) (H _ (I (eval A (whiskerL1 A i f))))) _
  rw [eval_whiskerR,eval_whiskerL,reI,reI]
  erw [← ph,← ph,← ph,← ph,← pv]
  refine n.trans ?_
  rw [vl,vr,pv _ (A.vcomp _ _),vl] at c
  exact (pv _ _).trans (both c rfl)

#print axioms combine₁
#print axioms combine₂

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

theorem comp₁ {x x' x'' : (monoid A).Obj}
    (g : (monoid A).Hom x' x'') (f : (monoid A).Hom x x') (y : (monoid A).Obj) :
    (monoid A).vcomp
        ((monoid A).eqToHom₂
          ((congrArg (fun z => (monoid A).comp₁ z (freeR A x y)) ((gray A).whiskerL₂_comp y g f)).trans
            ((monoid A).hom2Cat.assoc₁ _ _ _)))
      ((monoid A).vcomp (slide₁ ((monoid A).comp₁ g f) y).hom
        ((monoid A).eqToHom₂
          (((monoid A).hom2Cat.assoc₁ (freeR A x'' y) _ _).trans
            (congrArg ((monoid A).comp₁ (freeR A x'' y)) ((gray A).whiskerR₂_comp g f y).symm)))) =
    (monoid A).vcomp ((monoid A).whiskerL₁ ((monoid A).whiskerL y g) (slide₁ f y).hom)
      ((monoid A).vcomp ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _))
        ((monoid A).whiskerR₁ (slide₁ g y).hom ((monoid A).whiskerR f y))) := by
  have h := combine₁ g f y
  have k := link ((step₁ g y).horizontal (fixed (base (whiskerR1 A f y)))).square
    (align _ _ _) ((fixed (base (whiskerL1 A y g))).horizontal (step₁ f y)).square
  apply cancel (A := A) (join (base (whiskerL1 A y g)) (dst₁ f y)).iso
  refine Eq.trans (both rfl ((eraseL (plainTransport _) _).trans (eraseR _ (plainTransport _)))) ?_
  refine (Eq.trans h (Eq.symm k)).trans ?_
  exact both rfl ((pv _ _).trans (both rfl (eraseL (plainTransport _) _))).symm

theorem comp₂ (x : (monoid A).Obj) {y y' y'' : (monoid A).Obj}
    (g : (monoid A).Hom y' y'') (f : (monoid A).Hom y y') :
    (monoid A).vcomp
        ((monoid A).eqToHom₂
          ((congrArg (fun z => (monoid A).comp₁ z (freeR A x y)) ((gray A).whiskerR₂_comp g f x)).trans
            ((monoid A).hom2Cat.assoc₁ _ _ _)))
      ((monoid A).vcomp (slide₂ ((monoid A).comp₁ g f) x).hom
        ((monoid A).eqToHom₂
          (((monoid A).hom2Cat.assoc₁ (freeR A x y'') _ _).trans
            (congrArg ((monoid A).comp₁ (freeR A x y'')) ((gray A).whiskerL₂_comp x g f).symm)))) =
    (monoid A).vcomp ((monoid A).whiskerL₁ ((monoid A).whiskerR g x) (slide₂ f x).hom)
      ((monoid A).vcomp ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _))
        ((monoid A).whiskerR₁ (slide₂ g x).hom ((monoid A).whiskerL x f))) := by
  have h := combine₂ g f x
  have k := link ((step₂ g x).horizontal (fixed (base (whiskerL1 A x f)))).square
    (align _ _ _) ((fixed (base (whiskerR1 A g x))).horizontal (step₂ f x)).square
  apply cancel (A := A) (join (base (whiskerR1 A g x)) (dst₂ f x)).iso
  refine Eq.trans (both rfl ((eraseL (plainTransport _) _).trans (eraseR _ (plainTransport _)))) ?_
  refine (Eq.trans h (Eq.symm k)).trans ?_
  exact both rfl ((pv _ _).trans (both rfl (eraseL (plainTransport _) _))).symm

#print axioms comp₁
#print axioms comp₂

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

theorem strip {a b : A.Obj} {c d e f g h l m : A.Hom a b}
    (s : A.Hom2 l m) {t : A.Hom2 h l} (u : A.Hom2 g h)
    {v : A.Hom2 f g} (p : A.Hom2 e f) {q : A.Hom2 d e} (r : A.Hom2 c d)
    (ht : Plain t) (hv : Plain v) (hq : Plain q) :
    pack (A.vcomp s (A.vcomp t (A.vcomp u (A.vcomp v (A.vcomp p (A.vcomp q r)))))) =
    V (pack s) (V (pack u) (V (pack p) (pack r))) := by
  rw [pv,eraseL ht,pv,eraseL hv,pv,eraseL hq]

theorem cube {x x' y y' : (monoid A).Obj}
    (u : (monoid A).Hom x x') (v : (monoid A).Hom y y') :
    (monoid A).vcomp ((monoid A).whiskerR₁ ((monoid A).inter v u) (freeR A x y))
      ((monoid A).vcomp ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _).symm)
        ((monoid A).vcomp ((monoid A).whiskerL₁ ((monoid A).whiskerR v x') (slide₁ u y).hom)
          ((monoid A).vcomp ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _))
            ((monoid A).vcomp ((monoid A).whiskerR₁ (slide₂ v x').hom ((monoid A).whiskerR u y))
              ((monoid A).vcomp ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _).symm)
                ((monoid A).whiskerL₁ (freeR A x' y') ((monoid A).inter u v))))))) =
    (monoid A).vcomp ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _).symm)
      ((monoid A).vcomp ((monoid A).whiskerL₁ ((monoid A).whiskerL y' u) (slide₂ v x).hom)
        ((monoid A).vcomp ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _))
          ((monoid A).vcomp ((monoid A).whiskerR₁ (slide₁ u y').hom ((monoid A).whiskerL x v))
            ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _).symm)))) := by
  have a := ((fixed (braid x' y')).horizontal (crossing u v)).square
  have b := ((step₂ v x').horizontal (fixed (base (whiskerR1 A u y)))).square
  have c := ((fixed (base (whiskerR1 A v x'))).horizontal (step₁ u y)).square
  have d := ((crossing v u).horizontal (fixed (braid x y))).square
  have e := ((step₁ u y').horizontal (fixed (base (whiskerL1 A x v)))).square
  have f := ((fixed (base (whiskerL1 A y' u))).horizontal (step₂ v x)).square
  have l := link (link (link a (align _ _ _).symm b) (align _ _ _) c) (align _ _ _).symm d
  have r := link e (align _ _ _) f
  apply cancel (A := A) (join (join (base (whiskerL1 A y' u)) (base (whiskerR1 A v x))) (braid x y)).iso
  refine (both rfl (strip _ _ _ _ (plainTransport _) (plainTransport _) (plainTransport _))).trans ?_
  refine Eq.trans l ?_
  refine Eq.trans ?_ (both rfl (eraseGrid _ _ (plainTransport _) (plainTransport _) (plainTransport _))).symm
  unfold Square src₁ dst₂ at r
  rw [← align (base _) (base _) (braid _ _),align (braid _ _) (base _) (base _)] at r
  refine Eq.trans ?_ r.symm
  refine both ?_ rfl
  have h := congrArg (pack (A := A)) (A.move_interchange (eval A u) (eval A v))
  rw [strip _ _ _ _ (plainEq _) (plainEq _) (plainEq _),
    eraseGrid _ _ (plainEq _) (plainEq _) (plainEq _)] at h
  rw [dest,dest]
  simp only [base,eval_whiskerL,eval_whiskerR,reI]
  simp only [I,← ph]
  exact h

#print axioms cube

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

def iso {p q : Hom1 A x y} (s : IsoA A (eval A p) (eval A q)) :
    (B A).Iso2 p q := ⟨s.hom,s.inv,s.inv_hom,s.hom_inv⟩

def canonical {p q : Hom1 A x y} (e : p = q) : (B A).Iso2 p q where
  hom := (core A).eqToHom₂ e
  inv := (core A).eqToHom₂ e.symm
  inv_hom := by cases e; exact (core A).id_vcomp _
  hom_inv := by cases e; exact (core A).id_vcomp _

variable (A)
/-- The unit word calculations reuse the arrow proofs of FreeAltCrans4Tas. -/
abbrev strictBraiding : BraidedGrayMonoid where
  toGrayMonoid := monoid A
  R := freeR A
  S := freeS A
  R_inv := freeR_inv A
  R_rev := freeR_rev A
  move₁ := fun {_ _} u y => iso (slide₁ u y)
  move₂ := fun x {_ _} v => iso (slide₂ v x)
  hex₁ x y z := canonical (first A x y z)
  hex₂ x y z := canonical (second A x y z)
  R_unitL x := by
    have heq1 : ∀ {a b : List A.Obj} (e : a = b),
        (core A).eqToHom₁ e = Hom1.pure (e ▸ Braid.id a) := by
      intro _ _ e; cases e; rfl
    change Hom1.pure (Braid.R [] x) = (core A).eqToHom₁ _
    rw [heq1]; apply congrArg Hom1.pure; apply Braid.ext
    have hw_eq : ∀ {a b : List A.Obj} (e : a = b), (e ▸ Braid.id a : Braid a b).word = [] := by
      intro _ _ e; cases e; rfl
    rw [hw_eq]; rfl
  R_unitR x := by
    have heq1 : ∀ {a b : List A.Obj} (e : a = b),
        (core A).eqToHom₁ e = Hom1.pure (e ▸ Braid.id a) := by
      intro _ _ e; cases e; rfl
    change Hom1.pure (Braid.R x []) = (core A).eqToHom₁ _
    rw [heq1]; apply congrArg Hom1.pure; apply Braid.ext
    have hw_eq : ∀ {a b : List A.Obj} (e : a = b), (e ▸ Braid.id a : Braid a b).word = [] := by
      intro _ _ e; cases e; rfl
    rw [hw_eq]
    have h0 : ∀ n : Nat, tileR n 0 = [] := by
      intro n; induction n with
      | zero => rfl
      | succ k ih =>
        simp only [tileR, tileR1, ih]; rfl
    change nf (tileR x.length 0) = []
    rw [h0]; rfl
  move₁_nat2 := natural₁
  move₂_nat2 := fun x {_ _ _ _} t => natural₂ t x
  move₁_id := idle₁
  move₂_id := idle₂
  move₁_comp := comp₁
  move₂_comp := fun x {_ _ _} g f => comp₂ x g f
  move_interchange := cube

abbrev braided : Braided := weaken (strictBraiding A)

def sharp : StandardCrans4Tas where
  toBraidedGrayMonoid := strictBraiding A
  first_strict := first A
  second_strict := second A
  hex₁_strict _ _ _ := rfl
  hex₂_strict _ _ _ := rfl
  mixed_sharp := Sharp.mixed_sharp A

#print axioms braided
#print axioms sharp

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
