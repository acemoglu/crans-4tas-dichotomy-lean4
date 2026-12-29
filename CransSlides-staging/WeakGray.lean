import WeakTensor
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

namespace Cubical
open TensorRight
variable {x y z : List A.Obj} {p q : Hom1 A x y}
theorem padL (e : y = z) (t : A.Hom2 (eval A p) (eval A q)) :
    pack (freeHcomp (A.id₂ (eval A ((core A).eqToHom₁ e))) t) = pack t := by
  cases e
  exact h_left t
theorem padR (e : z = x) (t : A.Hom2 (eval A p) (eval A q)) :
    pack (freeHcomp t (A.id₂ (eval A ((core A).eqToHom₁ e)))) = pack t := by
  cases e
  exact h_right t

theorem left (a : List A.Obj) (t : A.Hom2 (eval A p) (eval A q)) :
    pack (freeWhiskerL2 a t) = L (foldObj A a) (pack t) :=
  (Side.left.imageTwo a t).trans (pl _ _)

theorem right (a : List A.Obj) (t : A.Hom2 (eval A p) (eval A q)) :
    pack (freeWhiskerR2 t a) = R a (pack t) :=
  (Side.right.imageTwo a t).trans (pr _ _)

theorem rUnit (t : A.Hom2 (eval A p) (eval A q)) :
    R [] (pack t) = pack t := by
  rw [← pr]
  have k := congrArg (pack (A := A)) (A.G.whiskerR_id₃ t)
  exact (hl _ _).symm.trans ((vl _ _).symm.trans (k.trans ((vr _ _).trans (hr _ _))))

theorem rr (a b : List A.Obj) (t : A.Hom2 (eval A p) (eval A q)) :
    R b (R a (pack t)) = R (a ++ b) (pack t) := by
  rw [← pr,← pr,← pr,foldObj_append]
  have k := congrArg (pack (A := A)) (A.G.whiskerR_comp₃ t (foldObj A a) (foldObj A b))
  exact (hl _ _).symm.trans ((vl _ _).symm.trans (k.trans ((vr _ _).trans (hr _ _))))

variable (A)
abbrev grayCore : GrayCore where
  Obj := Unit
  hom _ _ := strict A
  id₁ _ := []
  comp₁ := List.append
  id_comp₁ _ := rfl
  comp₁_id x := List.append_nil x
  assoc₁ x y z := List.append_assoc x y z
  whiskerL₂ := fun {_ _ _} a {_ _} p => whiskerL1 A a p
  whiskerL₂_id _ _ := congrArg Hom1.pure (Braid.ext rfl)
  whiskerL₂_comp := fun {_ _ _} a {_ _ _} g f => whiskerL1_comp A a g f
  whiskerL₃ := fun {_ _ _} a {_ _ _ _} u => freeWhiskerL2 a u
  whiskerL₃_id a := Side.left.two_id a
  whiskerL₃_vcomp a := Side.left.two_vertical a
  whiskerL₃_hcomp a := Side.left.tensor_horizontal a
  whiskerR₂ := fun {_ _ _ _ _} p a => whiskerR1 A p a
  whiskerR₂_id _ _ := congrArg Hom1.pure (Braid.ext rfl)
  whiskerR₂_comp g f a := whiskerR1_comp A g f a
  whiskerR₃ := fun {_ _ _ _ _ _ _} u a => freeWhiskerR2 u a
  whiskerR₃_id f a := Side.right.two_id a f
  whiskerR₃_vcomp v u a := Side.right.two_vertical a v u
  whiskerR₃_hcomp v u a := Side.right.tensor_horizontal a v u
  id_whiskerL₂ := by
    intro _ _ _ _ p
    rw [whiskerL1_nil]
    exact (id_comp1 A p).trans (comp1_id A p).symm
  whiskerR_id₂ := by
    intro _ _ _ _ p
    rw [whiskerR1_nil]
    exact reidx1_eq_conj_symm (List.append_nil _) (List.append_nil _) p
  comp_whiskerL₂ := by
    intro _ _ _ _ a b _ _ p
    change comp1 A ((core A).eqToHom₁ _) (whiskerL1 A (a ++ b) p) = _
    rw [whiskerL1_append]
    exact reidx1_eq_conj_symm (List.append_assoc a b _) (List.append_assoc a b _) _
  whiskerR_comp₂ := by
    intro _ _ _ _ _ _ p a b
    change comp1 A ((core A).eqToHom₁ _) (whiskerR1 A (whiskerR1 A p a) b) =
           comp1 A (whiskerR1 A p (a ++ b)) ((core A).eqToHom₁ _)
    rw [whiskerR1_append]
    exact reidx1_eq_conj_symm (List.append_assoc _ a b) (List.append_assoc _ a b) _
  whisker_mid₂ := by
    intro _ _ _ _ a _ _ p b
    change comp1 A ((core A).eqToHom₁ _) (whiskerR1 A (whiskerL1 A a p) b) =
           comp1 A (whiskerL1 A a (whiskerR1 A p b)) ((core A).eqToHom₁ _)
    rw [whisker_mid1]
    exact reidx1_eq_conj_symm (List.append_assoc a _ b) (List.append_assoc a _ b) _
  id_whiskerL₃ t := by
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    refine Eq.trans ?_ ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)
    exact (left [] t).trans (TensorLeft.unit A t)
  whiskerR_id₃ t := by
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    refine Eq.trans ?_ ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)
    exact (right [] t).trans (rUnit t)
  comp_whiskerL₃ a b := by
    intro _ _ _ _ t
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    refine Eq.trans ?_ ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)
    rw [left,left,left]
    exact (congrArg (fun d => L d (pack (A := A) t)) (foldObj_append A a b)).trans (ll _ _ _).symm
  whiskerR_comp₃ t a b := by
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    refine Eq.trans ?_ ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)
    rw [right,right,right,rr]
    rfl
  whisker_mid₃ a := by
    intro _ _ _ _ t b
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    refine Eq.trans ?_ ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)
    rw [right,left,left,right,mid]

#print axioms grayCore

end Cubical

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

namespace Cubical
variable {x y z w : List A.Obj} {i j k l : A.Obj}

def cross (g : Hom1 A x y) (f : Hom1 A z w) :
    A.Hom2 (A.comp₁ (eval A (whiskerR1 A g w)) (eval A (whiskerL1 A x f)))
      (A.comp₁ (eval A (whiskerL1 A y f)) (eval A (whiskerR1 A g z))) :=
  A.vcomp (A.eqToHom₂ (by rw [eval_whiskerL,eval_whiskerR,reidxA_comp]))
    (A.vcomp (move (foldObj_append A x z).symm (foldObj_append A y w).symm
       (A.inter (eval A g) (eval A f))) (A.eqToHom₂ (by rw [eval_whiskerL,eval_whiskerR,reidxA_comp])))

def uncross (g : Hom1 A x y) (f : Hom1 A z w) :
    A.Hom2 (A.comp₁ (eval A (whiskerL1 A y f)) (eval A (whiskerR1 A g z)))
      (A.comp₁ (eval A (whiskerR1 A g w)) (eval A (whiskerL1 A x f))) :=
  A.vcomp (A.eqToHom₂ (by rw [eval_whiskerL,eval_whiskerR,reidxA_comp]))
    (A.vcomp (move (foldObj_append A x z).symm (foldObj_append A y w).symm
       (A.G.interInv (eval A g) (eval A f))) (A.eqToHom₂ (by rw [eval_whiskerL,eval_whiskerR,reidxA_comp])))

theorem readCross (g : Hom1 A x y) (f : Hom1 A z w) :
    pack (cross g f) = pack (A.inter (eval A g) (eval A f)) :=
  (vl _ _).trans ((vr _ _).trans (shift_cell _ _ _))

theorem readUncross (g : Hom1 A x y) (f : Hom1 A z w) :
    pack (uncross g f) = pack (A := A) (A.G.interInv (eval A g) (eval A f)) :=
  (vl _ _).trans ((vr _ _).trans (shift_cell _ _ _))

abbrev src (g : Hom1 A x y) (f : Hom1 A z w) :=
  eval_comp A (whiskerR1 A g w) (whiskerL1 A x f)
abbrev tgt (g : Hom1 A x y) (f : Hom1 A z w) :=
  eval_comp A (whiskerL1 A y f) (whiskerR1 A g z)

theorem asConj {a b c d e f : A.Hom i j} (p : IsoA A a b) (q : IsoA A e f)
    (h : b = c) (k : d = f) (u : A.Hom2 c d) :
    A.vcomp q.inv (A.vcomp (A.eqToHom₂ k) (A.vcomp u (A.vcomp (A.eqToHom₂ h) p.hom))) =
    conj p q (A.vcomp (A.eqToHom₂ k) (A.vcomp u (A.eqToHom₂ h))) := by
  apply inj
  unfold conj
  rw [pv,pv _ (A.vcomp (A.vcomp _ _) _),vl]
  exact both rfl (by rw [pv,vl,pv,vl,vr])

theorem inter (g : Hom1 A x y) (f : Hom1 A z w) :
    freeInter g f = conj (src g f) (tgt g f) (cross g f) := by
  unfold freeInter cross
  exact asConj _ _ _ _ _

theorem interInv (g : Hom1 A x y) (f : Hom1 A z w) :
    freeInterInv g f = conj (tgt g f) (src g f) (uncross g f) := by
  unfold freeInterInv uncross
  exact asConj _ _ _ _ _

theorem cross_inv (g : Hom1 A x y) (f : Hom1 A z w) :
    A.vcomp (freeInterInv g f) (freeInter g f) = A.id₂ (eval A
      (comp1 A (whiskerR1 A g w) (whiskerL1 A x f))) := by
  rw [inter,interInv,conj_comp,← conj_id (src g f)]
  apply congrArg (conj (src g f) (src g f))
  apply inj
  rw [pv,readCross,readUncross,← pv]
  refine (congrArg (pack (A := A)) (A.G.inter_inv_comp _ _)).trans ?_
  change I (A.comp₁ _ _) = I (A.comp₁ _ _)
  rw [eval_whiskerL,eval_whiskerR,reidxA_comp,reI]

theorem inv_cross (g : Hom1 A x y) (f : Hom1 A z w) :
    A.vcomp (freeInter g f) (freeInterInv g f) = A.id₂ (eval A
      (comp1 A (whiskerL1 A y f) (whiskerR1 A g z))) := by
  rw [inter,interInv,conj_comp,← conj_id (tgt g f)]
  apply congrArg (conj (tgt g f) (tgt g f))
  apply inj
  rw [pv,readCross,readUncross,← pv]
  refine (congrArg (pack (A := A)) (A.G.inter_comp_inv _ _)).trans ?_
  change I (A.comp₁ _ _) = I (A.comp₁ _ _)
  rw [eval_whiskerL,eval_whiskerR,reidxA_comp,reI]

theorem natural {g g' : Hom1 A x y} {f f' : Hom1 A z w}
    (v : A.Hom2 (eval A g) (eval A g')) (u : A.Hom2 (eval A f) (eval A f')) :
    A.vcomp (freeHcomp (freeWhiskerL2 y u) (freeWhiskerR2 v z)) (freeInter g f) =
    A.vcomp (freeInter g' f') (freeHcomp (freeWhiskerR2 v w) (freeWhiskerL2 x u)) := by
  rw [inter,inter,fh,fh,conj_comp,conj_comp]
  apply congrArg (conj (src g f) (tgt g' f'))
  apply inj
  rw [pv,pv,ph,ph,readCross,readCross,left,left,right,right,← pl,← pl,
    ← TensorRight.pr,← TensorRight.pr,← ph,← ph,← pv,← pv]
  exact congrArg (pack (A := A)) (A.G.inter_natural v u)

#print axioms cross_inv
#print axioms inv_cross
#print axioms natural

theorem idleL (x : List A.Obj) (f : Hom1 A z w) :
    Plain (freeInter (id1 A x) f) := by
  rw [inter]
  have l : Plain (A := A) (src (id1 A x) f).hom := by
    unfold src
    rw [whiskerR1_id]
    exact clean_idL _
  have r : Plain (A := A) (tgt (id1 A x) f).hom := by
    unfold tgt
    rw [whiskerR1_id]
    exact clean_idR _
  exact plainV (plainInv _ r) (plainV
    (plainAny ((readCross _ _).trans (unit_l (foldObj A x) (eval A f)))) l)

theorem idleR (g : Hom1 A x y) (z : List A.Obj) :
    Plain (freeInter g (id1 A z)) := by
  rw [inter]
  have l : Plain (A := A) (src g (id1 A z)).hom := by
    unfold src
    rw [whiskerL1_id]
    exact clean_idR _
  have r : Plain (A := A) (tgt g (id1 A z)).hom := by
    unfold tgt
    rw [whiskerL1_id]
    exact clean_idL _
  exact plainV (plainInv _ r) (plainV
    (plainAny ((readCross _ _).trans (unit_r (eval A g) (foldObj A z)))) l)

#print axioms idleL
#print axioms idleR

end Cubical

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

namespace Cubical
variable {x y z w : List A.Obj} {i j k l : A.Obj}

theorem congrConj {a b c d : A.Hom i j} {f g h r : A.Hom k l}
    {p : IsoA A a b} {q : IsoA A c d} {s : IsoA A f g} {t : IsoA A h r}
    {u : A.Hom2 b d} {v : A.Hom2 g r}
    (hp : pack (A := A) p.hom = pack s.hom) (hq : pack (A := A) q.hom = pack t.hom)
    (e : pack u = pack v) : pack (conj p q u) = pack (conj s t v) := by
  rw [conj_image,conj_image,inverse _ _ hq,hp,e]

theorem shiftMu {x' y' z' : List A.Obj} (a : x = x') (b : y = y') (c : z = z')
    (g : Hom1 A y z) (f : Hom1 A x y) :
    mu A (reidx1 A b c g) (reidx1 A a b f) = mu A g f := by cases a; cases b; cases c; rfl

theorem shiftInter {p q : A.Obj} (a : i = p) (b : j = q)
    (g : A.Hom i j) (f : A.Hom k l) :
    pack (A.inter (reidxA A a b g) f) = pack (A.inter g f) := by cases a; cases b; rfl

theorem cellConj (s : Side) (a : List A.Obj) {b c d e : A.Hom i j}
    (p : IsoA A b c) (q : IsoA A d e) (u : A.Hom2 c e) :
    s.cell a (conj p q u) = conj (s.actIso a p) (s.actIso a q) (s.cell a u) := by
  unfold conj
  rw [Side.sv,Side.sv]; rfl

theorem cellCross (s : Side) (a : List A.Obj) (g : Hom1 A x y) (f : Hom1 A z w) :
    pack (s.cell a (cross g f)) = pack (s.cell a (A.inter (eval A g) (eval A f))) := by
  have e := readCross g f
  have aux : ∀ {i j k l : A.Obj} {b c : A.Hom i j} {d r : A.Hom k l}
      {u : A.Hom2 b c} {v : A.Hom2 d r}, pack u = pack v → pack (s.cell a u) = pack (s.cell a v) := by
    intro i j k l b c d r u v h
    have m : pack v (.of u) := h ▸ (show pack u (.of u) from rfl)
    change Box.of u = Box.of v at m
    cases m; rfl
  exact aux e

theorem leftInter (a : List A.Obj) (g : Hom1 A x y) (f : Hom1 A z w) :
    pack (freeInter (whiskerL1 A a g) f) = pack (freeWhiskerL2 a (freeInter g f)) := by
  refine Eq.trans ?_ (Side.left.imageTwo a (freeInter g f)).symm
  rw [inter,inter,cellConj]
  apply congrConj
  · change mu A (whiskerR1 A (whiskerL1 A a g) w) (whiskerL1 A (a ++ x) f) = _
    rw [whisker_mid1,whiskerL1_append,shiftMu]
    exact Side.left.tensor_mu a _ _
  · change mu A (whiskerL1 A (a ++ y) f) (whiskerR1 A (whiskerL1 A a g) z) = _
    rw [whisker_mid1,whiskerL1_append,shiftMu]
    exact Side.left.tensor_mu a _ _
  · rw [readCross,cellCross,eval_whiskerL,shiftInter]
    have k := congrArg (pack (A := A)) (A.G.inter_whiskerL (foldObj A a) (eval A g) (eval A f))
    exact (hl _ _).symm.trans ((vl _ _).symm.trans (k.trans ((vr _ _).trans (hr _ _))))

theorem rightInter (a : List A.Obj) (g : Hom1 A x y) (f : Hom1 A z w) :
    pack (freeWhiskerR2 (freeInter g f) a) = pack (freeInter g (whiskerR1 A f a)) := by
  refine (Side.right.imageTwo a (freeInter g f)).trans ?_
  rw [inter,inter,cellConj]
  apply congrConj
  · refine (Side.right.tensor_mu a _ _).symm.trans ?_
    change mu A (whiskerR1 A (whiskerR1 A g w) a) (whiskerR1 A (whiskerL1 A x f) a) = _
    rw [whiskerR1_append,whisker_mid1,shiftMu]
  · refine (Side.right.tensor_mu a _ _).symm.trans ?_
    change mu A (whiskerR1 A (whiskerL1 A y f) a) (whiskerR1 A (whiskerR1 A g z) a) = _
    rw [whiskerR1_append,whisker_mid1,shiftMu]
  · rw [readCross,cellCross,eval_whiskerR,TensorRight.reInter,TensorRight.wi]
    exact TensorRight.pr _ _

theorem middleInter (a : List A.Obj) (g : Hom1 A x y) (f : Hom1 A z w) :
    pack (freeInter (whiskerR1 A g a) f) = pack (freeInter g (whiskerL1 A a f)) := by
  rw [inter,inter]
  apply congrConj
  · change mu A (whiskerR1 A (whiskerR1 A g a) w) (whiskerL1 A (x ++ a) f) = _
    rw [whiskerR1_append,whiskerL1_append,shiftMu]
  · change mu A (whiskerL1 A (y ++ a) f) (whiskerR1 A (whiskerR1 A g a) z) = _
    rw [whiskerR1_append,whiskerL1_append,shiftMu]
  · rw [readCross,readCross,eval_whiskerR,eval_whiskerL,shiftInter,TensorRight.reInter]
    have k := congrArg (pack (A := A)) (A.G.inter_whiskerMid (eval A g) (foldObj A a) (eval A f))
    exact (hl _ _).symm.trans ((vl _ _).symm.trans (k.trans ((vr _ _).trans (hr _ _))))

#print axioms leftInter
#print axioms rightInter
#print axioms middleInter

end Cubical

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

namespace Cubical
variable {i j : A.Obj} {a b c d : A.Hom i j}

theorem va (P Q T : SetC A) : V (V P Q) T = V P (V Q T) := by
  funext z; apply propext; constructor
  · rintro ⟨i,j,f,g,h,p,t,⟨i',j',a,b,c,u,v,hp,hq,k⟩,ht,rfl⟩
    cases k
    exact ⟨_,_,_,_,_,_,_,hp,⟨_,_,_,_,_,_,_,hq,ht,rfl⟩,
      congrArg (Box.of (A := A)) (A.hom2Cat.vcomp_assoc _ _ _)⟩
  · rintro ⟨i,j,f,g,h,u,p,hp,⟨i',j',a,b,c,v,t,hq,ht,k⟩,rfl⟩
    cases k
    exact ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,hp,hq,rfl⟩,ht,
      congrArg (Box.of (A := A)) (A.hom2Cat.vcomp_assoc _ _ _).symm⟩

theorem cancel (q : IsoA A b c) {s t : A.Hom2 a b}
    (h : V (pack (A := A) q.hom) (pack s) = V (pack q.hom) (pack t)) : s = t := by
  rw [← pv,← pv] at h
  have m := congrArg (A.hom2Cat.vcomp q.inv) (inj h)
  change A.hom2Cat.vcomp q.inv (A.hom2Cat.vcomp q.hom s) =
    A.hom2Cat.vcomp q.inv (A.hom2Cat.vcomp q.hom t) at m
  rwa [← A.hom2Cat.vcomp_assoc,← A.hom2Cat.vcomp_assoc,q.inv_hom,
    A.hom2Cat.id_vcomp,A.hom2Cat.id_vcomp] at m

def Square (p q t u : SetC A) := V q t = V u p

theorem sq (p : IsoA A a b) (q : IsoA A c d) (t : A.Hom2 b d) :
    Square (pack p.hom) (pack q.hom) (pack (conj p q t)) (pack t) := by
  unfold Square
  rw [← pv,← pv]
  apply congrArg (pack (A := A))
  change A.hom2Cat.vcomp q.hom (A.hom2Cat.vcomp q.inv (A.hom2Cat.vcomp t p.hom)) = _
  rw [← A.hom2Cat.vcomp_assoc,q.hom_inv,A.hom2Cat.id_vcomp]

variable {P Q T U X Y M N : SetC A}
theorem stack (h : Square P Q T U) (k : Square Q M X Y) :
    Square P M (V X T) (V Y U) := by
  unfold Square at *
  rw [← va,k,va,h,va]

theorem widen (h : Square P Q T U) (k : Square X Y U N) :
    Square (V X P) (V Y Q) T N := by
  unfold Square at *
  rw [va,h,← va,k,va]

theorem cancelAt (q : IsoA A b c) (e : b = d) {s t : A.Hom2 a d}
    (h : V (pack (A := A) q.hom) (pack s) = V (pack q.hom) (pack t)) : s = t := by
  cases e; exact cancel q h

variable {x y z w m : List A.Obj}
abbrev frame (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :=
  pack (A := A) (left3 A a b c).hom

theorem frameL (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :
    frame a b c = V (H (mu A a b) (I (eval A c))) (mu A (comp1 A a b) c) :=
  (compose _ _ _).trans (both (liftR _ _ _) rfl)
theorem frameR (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :
    frame a b c = V (H (I (eval A a)) (mu A b c)) (mu A a (comp1 A b c)) :=
  (frameL _ _ _).trans (mixed A a b c)

theorem baseSquare (g : Hom1 A x y) (f : Hom1 A z w) :
    Square (mu A (whiskerR1 A g w) (whiskerL1 A x f))
      (mu A (whiskerL1 A y f) (whiskerR1 A g z)) (pack (freeInter g f))
      (pack (A.inter (eval A g) (eval A f))) := by
  rw [inter,← readCross g f]
  exact sq _ _ _

theorem after (g : Hom1 A x y) (f : Hom1 A z w) (p : Hom1 A (y ++ w) m) :
    Square (frame p (whiskerR1 A g w) (whiskerL1 A x f))
      (frame p (whiskerL1 A y f) (whiskerR1 A g z))
      (pack (freeHcomp (A.id₂ (eval A p)) (freeInter g f)))
      (H (I (eval A p)) (pack (A.inter (eval A g) (eval A f)))) := by
  rw [inter,fh,conjL,conj_trans,← readCross g f]
  unfold frame
  rw [three_hom,three_hom]
  erw [← ph]
  exact sq _ _ _

theorem before (g : Hom1 A x y) (f : Hom1 A z w) (p : Hom1 A m (x ++ z)) :
    Square (frame (whiskerR1 A g w) (whiskerL1 A x f) p)
      (frame (whiskerL1 A y f) (whiskerR1 A g z) p)
      (pack (freeHcomp (freeInter g f) (A.id₂ (eval A p))))
      (H (pack (A.inter (eval A g) (eval A f))) (I (eval A p))) := by
  rw [inter,fh,conjR,conj_trans,← readCross g f]
  erw [← ph]
  exact sq _ _ _

theorem rowNat (g : Hom1 A y m) (b : Hom1 A x y) (f : Hom1 A z w) :
    Square
      (H (mu A (whiskerR1 A g w) (whiskerR1 A b w)) (I (eval A (whiskerL1 A x f))))
      (H (I (eval A (whiskerL1 A m f))) (mu A (whiskerR1 A g z) (whiskerR1 A b z)))
      (pack (A.inter (eval A (comp1 A g b)) (eval A f)))
      (V (H (pack (A.inter (eval A g) (eval A f))) (I (eval A (whiskerR1 A b z))))
         (H (I (eval A (whiskerR1 A g w))) (pack (A.inter (eval A b) (eval A f))))) := by
  have k := congrArg (pack (A := A)) (A.G.inter_natural (eval_comp A g b).hom (A.id₂ (eval A f)))
  rw [A.G.whiskerL₃_id,A.G.whiskerL₃_id,A.G.inter_comp_left] at k
  have r (t : List A.Obj) : mu A (whiskerR1 A g t) (whiskerR1 A b t) =
      pack (A.whiskerR2 (eval_comp A g b).hom (foldObj A t)) := Side.right.tensor_mu t g b
  unfold Square
  rw [r,r,eval_whiskerL,eval_whiskerL,eval_whiskerR,eval_whiskerR,reI,reI,reI,reI,← row_image]
  erw [← ph,← ph,← pv,← pv]
  exact k

theorem colNat (g : Hom1 A x y) (b : Hom1 A w m) (f : Hom1 A z w) :
    Square
      (H (I (eval A (whiskerR1 A g m))) (mu A (whiskerL1 A x b) (whiskerL1 A x f)))
      (H (mu A (whiskerL1 A y b) (whiskerL1 A y f)) (I (eval A (whiskerR1 A g z))))
      (pack (A.inter (eval A g) (eval A (comp1 A b f))))
      (V (H (I (eval A (whiskerL1 A y b))) (pack (A.inter (eval A g) (eval A f))))
         (H (pack (A.inter (eval A g) (eval A b))) (I (eval A (whiskerL1 A x f))))) := by
  have k := congrArg (pack (A := A)) (A.G.inter_natural (A.id₂ (eval A g)) (eval_comp A b f).hom)
  rw [A.G.whiskerR₃_id,A.G.whiskerR₃_id,A.G.inter_comp_right] at k
  have r (t : List A.Obj) : mu A (whiskerL1 A t b) (whiskerL1 A t f) =
      pack (A.whiskerL2 (foldObj A t) (eval_comp A b f).hom) := Side.left.tensor_mu t b f
  unfold Square
  rw [r,r,eval_whiskerL,eval_whiskerL,eval_whiskerR,eval_whiskerR,reI,reI,reI,reI,← col_image]
  erw [← ph,← ph,← pv,← pv]
  exact k

theorem rowSquare (g : Hom1 A y m) (b : Hom1 A x y) (f : Hom1 A z w) :
    V (frame (whiskerL1 A m f) (whiskerR1 A g z) (whiskerR1 A b z))
      (pack (freeInter (comp1 A g b) f)) =
    V (frame (whiskerL1 A m f) (whiskerR1 A g z) (whiskerR1 A b z))
      (V (pack (freeHcomp (freeInter g f) (A.id₂ (eval A (whiskerR1 A b z)))))
         (pack (freeHcomp (A.id₂ (eval A (whiskerR1 A g w))) (freeInter b f)))) := by
  have h := widen (baseSquare (comp1 A g b) f) (rowNat g b f)
  simp only [whiskerR1_comp,← frameL,← frameR] at h
  exact Eq.trans h (show _ = _ from
    stack (after b f (whiskerR1 A g w)) (before g f (whiskerR1 A b z))).symm

theorem colSquare (g : Hom1 A x y) (b : Hom1 A w m) (f : Hom1 A z w) :
    V (frame (whiskerL1 A y b) (whiskerL1 A y f) (whiskerR1 A g z))
      (pack (freeInter g (comp1 A b f))) =
    V (frame (whiskerL1 A y b) (whiskerL1 A y f) (whiskerR1 A g z))
      (V (pack (freeHcomp (A.id₂ (eval A (whiskerL1 A y b))) (freeInter g f)))
         (pack (freeHcomp (freeInter g b) (A.id₂ (eval A (whiskerL1 A x f)))))) := by
  have h := widen (baseSquare g (comp1 A b f)) (colNat g b f)
  simp only [whiskerL1_comp,← frameR,← frameL] at h
  exact Eq.trans h (show _ = _ from
    stack (before g b (whiskerL1 A x f)) (after g f (whiskerL1 A y b))).symm

theorem eraseGrid {e r : A.Hom i j} (f : A.Hom2 b c) (g : A.Hom2 d e)
    {s : A.Hom2 a b} {t : A.Hom2 c d} {u : A.Hom2 e r}
    (hs : Plain s) (ht : Plain t) (hu : Plain u) :
    pack (A.vcomp u (A.vcomp g (A.vcomp t (A.vcomp f s)))) =
    V (pack g) (pack f) := by
  rw [eraseL hu,pv,eraseL ht,eraseR _ hs]

#print axioms rowSquare
#print axioms colSquare

end Cubical

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

open Cubical
variable (A)

/-- The full one-object Gray category on alternating arrows,
using the original FreeAlt cells, without sign data. -/
abbrev gray : GrayCategory where
  toGrayCore := grayCore A
  inter := fun {_ _ _ _ _ _ _} g f => freeInter g f
  interInv := fun {_ _ _ _ _ _ _} g f => freeInterInv g f
  inter_inv_comp := cross_inv
  inter_comp_inv := inv_cross
  inter_natural := natural
  inter_id_left := by
    intro _ _ _ x _ _ f
    exact Plain.eq (plainV (plainTransport _) (idleL x f)) (plainTransport _)
  inter_id_right g z := Plain.eq (plainV (plainTransport _) (idleR g z)) (plainTransport _)
  inter_comp_left := by
    intro _ _ _ x y m z w g b f
    apply cancelAt (left3 A (whiskerL1 A m f) (whiskerR1 A g z) (whiskerR1 A b z))
      (congrArg (eval A) ((grayCore A).interTgt_comp_left (a := ()) (b := ()) (c := ()) g b f))
    exact (rowSquare g b f).trans
      (both rfl (eraseGrid _ _ (plainTransport _) (plainTransport _) (plainTransport _)).symm)
  inter_comp_right := by
    intro _ _ _ x y z w m g b f
    apply cancelAt (left3 A (whiskerL1 A y b) (whiskerL1 A y f) (whiskerR1 A g z))
      (congrArg (eval A) ((assoc1 A (whiskerL1 A y b) (whiskerL1 A y f)
        (whiskerR1 A g z)).trans ((grayCore A).interTgt_comp_right
          (a := ()) (b := ()) (c := ()) g b f)))
    exact (colSquare g b f).trans
      (both rfl (eraseGrid _ _ (plainTransport _) (plainTransport _) (plainTransport _)).symm)
  inter_whiskerL := by
    intro _ _ _ _ a _ _ _ _ g f
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    exact (leftInter a g f).trans ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)
  inter_whiskerR g f a := by
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    exact (rightInter a g f).trans ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)
  inter_whiskerMid := by
    intro _ _ _ _ _ _ g a _ _ f
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    exact (middleInter a g f).trans ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)

abbrev monoid : GrayMonoid := ⟨gray A, ()⟩

def underlyingBiequiv : Biequivalence A.homBicat (monoid A).homBicat := homBiequiv A

#print axioms gray
#print axioms monoid
#print axioms underlyingBiequiv

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

/-! The two equality laws at the level of arrows. These are adapted
from the arrow arguments of FreeAltCrans4Tas for Mixed.monoid. -/
section
variable (A)
theorem first (x y z : List A.Obj) :
    freeR A ((monoid A).tensor x y) z = (monoid A).splitFirst (freeR A) x y z := by
  have h := Braid.first_strict x y z
  have heq1 : ∀ {a b : List A.Obj} (e : a = b),
      (monoid A).eqToHom₁ e = Hom1.pure (e ▸ Braid.id a) := by
    intro _ _ e; cases e; rfl
  unfold GrayMonoid.splitFirst
  rw [heq1, heq1, heq1]
  change Hom1.pure _ = Hom1.pure _
  apply congrArg Hom1.pure
  apply Braid.ext
  have hw_eq : ∀ {a b : List A.Obj} (e : a = b), (e ▸ Braid.id a : Braid a b).word = [] := by
    intro _ _ e; cases e; rfl
  have hw_reidx : ∀ {a₁ a₂ b₁ b₂ : List A.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂) (p : Braid a₁ b₁),
      (Braid.reidx ha hb p).word = p.word := by
    intro _ _ _ _ ha hb p; cases ha; cases hb; rfl
  have hw_comp : ∀ {a b c : List A.Obj} (p : Braid b c) (q : Braid a b),
      (p.comp q).word = appNF p.word q.word := fun _ _ => rfl
  simp only [hw_comp, hw_eq, appNF, appNF_nil_right]
  rw [appNF_idempotent (Braid.whiskerL x (Braid.R y z)).isNF]
  have h' := congrArg Braid.word h
  simp only [hw_reidx, hw_comp] at h'
  exact h'

theorem second (x y z : List A.Obj) :
    freeR A x ((monoid A).tensor y z) = (monoid A).splitSecond (freeR A) x y z := by
  have h := Braid.second_strict x y z
  have heq1 : ∀ {a b : List A.Obj} (e : a = b),
      (monoid A).eqToHom₁ e = Hom1.pure (e ▸ Braid.id a) := by
    intro _ _ e; cases e; rfl
  unfold GrayMonoid.splitSecond
  rw [heq1, heq1, heq1]
  change Hom1.pure _ = Hom1.pure _
  apply congrArg Hom1.pure
  apply Braid.ext
  have hw_eq : ∀ {a b : List A.Obj} (e : a = b), (e ▸ Braid.id a : Braid a b).word = [] := by
    intro _ _ e; cases e; rfl
  have hw_reidx : ∀ {a₁ a₂ b₁ b₂ : List A.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂) (p : Braid a₁ b₁),
      (Braid.reidx ha hb p).word = p.word := by
    intro _ _ _ _ ha hb p; cases ha; cases hb; rfl
  have hw_comp : ∀ {a b c : List A.Obj} (p : Braid b c) (q : Braid a b),
      (p.comp q).word = appNF p.word q.word := fun _ _ => rfl
  simp only [hw_comp, hw_eq, appNF, appNF_nil_right]
  rw [appNF_idempotent ((Braid.R x y).whiskerR z).isNF]
  have h' := congrArg Braid.word h
  simp only [hw_reidx, hw_comp] at h'
  exact h'

theorem blocks (a b c d : List A.Obj) :
    comp1 A (whiskerR1 A (freeR A a c) (d ++ b)) (whiskerL1 A (a ++ c) (freeR A b d)) =
    comp1 A (whiskerL1 A (c ++ a) (freeR A b d)) (whiskerR1 A (freeR A a c) (b ++ d)) :=
  congrArg Hom1.pure (Braid.mixed_sharp a b c d)

#print axioms first
#print axioms second
#print axioms blocks
end


end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

namespace Sharp
open Wire Coherent.Diamond Cubical
variable {x y z w : List A.Obj} {i j k l : A.Obj}

theorem replaceLeft {m n : A.Obj} {u : A.Hom i j} {v : A.Hom m n}
    (e : I u = I v) (f : A.Hom k l) : pack (A.inter u f) = pack (A.inter v f) := by
  have s : I v (.of (A.id₂ u)) := e ▸ (show I u (.of (A.id₂ u)) from rfl)
  change Box.of (A.id₂ u) = Box.of (A.id₂ v) at s
  cases s; rfl

theorem replaceRight {m n : A.Obj} {u : A.Hom i j} {v : A.Hom m n}
    (g : A.Hom k l) (e : I u = I v) : pack (A.inter g u) = pack (A.inter g v) := by
  have s : I v (.of (A.id₂ u)) := e ▸ (show I u (.of (A.id₂ u)) from rfl)
  change Box.of (A.id₂ u) = Box.of (A.id₂ v) at s
  cases s; rfl

theorem leftTile (a : A.Obj) (g : A.Hom i j) (f : A.Hom k l) :
    pack (A.inter (A.whiskerL a g) f) = L a (pack (A.inter g f)) := by
  have d := congrArg (pack (A := A)) (A.G.inter_whiskerL a g f)
  exact (hl _ _).symm.trans ((vl _ _).symm.trans
    (d.trans ((vr _ _).trans ((hr _ _).trans (pl _ _)))))

theorem midTile (a : A.Obj) (g : A.Hom i j) (f : A.Hom k l) :
    pack (A.inter (A.whiskerR g a) f) = pack (A.inter g (A.whiskerL a f)) := by
  have d := congrArg (pack (A := A)) (A.G.inter_whiskerMid g a f)
  exact (hl _ _).symm.trans ((vl _ _).symm.trans (d.trans ((vr _ _).trans (hr _ _))))

variable (A)
theorem tile (x z : List A.Obj) (m n : Nat) (s t : Bool)
    (k : m + 2 ≤ x.length + n) (p : m + 1 < x.length) :
    pack (A.inter (evalStep A m s x) (evalStep A n t z)) =
    C A k s t (x ++ z) := by
  induction m generalizing x with
  | zero =>
    obtain _|⟨a,_|⟨b,x⟩⟩ := x
    · exact (Nat.not_succ_le_zero _ p).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ p)).elim
    refine (replaceLeft (S_zero A s a b x) _).trans ((midTile _ _ _).trans ?_)
    have d := (TensorLeft.riseS A x z n t).trans (L_I _ _)
    refine (replaceRight _ d.symm).trans ?_
    refine (C_zero A (x.length+n) s t a b (x ++ z)).symm.trans ?_
    exact TensorLeft.idx A _ rfl (by simp only [List.length_cons,Nat.succ_add]) _ _ s t
  | succ m ih =>
    obtain _|⟨a,x⟩ := x
    · exact (Nat.not_succ_le_zero _ p).elim
    have v : m+1 < x.length := Nat.lt_of_succ_lt_succ p
    have r : m+2 ≤ x.length+n := by omega
    refine (replaceLeft ((S_cons A m s a x).trans (L_I _ _)) _).trans ((leftTile _ _ _).trans ?_)
    rw [ih x r v]
    refine (C_cons A r s t a (x ++ z)).symm.trans ?_
    exact TensorLeft.idx A _ rfl (Nat.succ_add x.length n).symm _ _ s t

#print axioms tile

def atom (x : List A.Obj) (b : Step) (h : b.1 < x.length - 1) :
    Braid x (swapAt b.1 x) :=
  ⟨[b],trivial,by intro c m; rw [List.mem_singleton] at m; subst c; exact h,rfl⟩

theorem atomTile (x z : List A.Obj) (b c : Step) (h : b.1 < x.length - 1)
    (d : c.1 < z.length - 1) (k : Far (shiftStep x.length c) b) :
    pack (A.inter (evalB A (atom A x b h)) (evalB A (atom A z c d))) =
    see (edge A (x ++ z) (.swap k [])) := by
  refine (replaceLeft ((val_braid A _).trans (S_one A _ b)) _).trans ?_
  refine (replaceRight _ ((val_braid A _).trans (S_one A _ c))).trans ?_
  refine (tile A x z b.1 c.1 b.2 c.2 k (by omega)).trans ?_
  refine Eq.trans ?_ (cross_pad A (x ++ z) none k []).symm
  exact (pre_id (evalStep_comm_lt A (a := b.1) (b := x.length+c.1) k b.2 c.2 (x ++ z)).hom).symm

theorem compareEdge (g : Braid y w) (f : Braid x y) (g' : Braid z w) (f' : Braid x z)
    (e : Edge (g'.word ++ f'.word) (g.word ++ f.word)) :
    g.comp f = g'.comp f' ∧ pack (A := A) (evalB_comp A g' f').hom =
      V (see (edge A x e)) (pack (evalB_comp A g f).hom) := by
  obtain ⟨p,h⟩ := braid_witness A g f
  obtain ⟨q,k⟩ := braid_witness A g' f'
  have m : (g.comp f).word = (g'.comp f').word :=
    (appNF_idempotent (g.comp f).isNF).symm.trans
      ((nf_path p).symm.trans ((nf_edge e).symm.trans ((nf_path q).trans
        (appNF_idempotent (g'.comp f').isNF))))
  refine ⟨Braid.ext m, k.trans ?_⟩
  rw [h]
  exact (compare_paths A x rfl m.symm q (.next e p)).trans (see_seq _ _)

theorem atomEdge (x z : List A.Obj) (b c : Step) (h : b.1 < x.length - 1)
    (d : c.1 < z.length - 1) :
    let g := atom A x b h
    let f := atom A z c d
    (g.whiskerR (swapAt c.1 z)).comp (f.whiskerL x) =
      (f.whiskerL (swapAt b.1 x)).comp (g.whiskerR z) ∧
    pack (A := A) (tgt (.pure g) (.pure f)).hom =
      V (pack (A.inter (evalB A g) (evalB A f))) (pack (src (.pure g) (.pure f)).hom) := by
  intro g f
  have k : Far (shiftStep x.length c) b := by
    change b.1 + 2 ≤ x.length + c.1
    omega
  have E : Edge ((f.whiskerL (swapAt b.1 x)).word ++ (g.whiskerR z).word)
      ((g.whiskerR (swapAt c.1 z)).word ++ (f.whiskerL x).word) := by
    change Edge [shiftStep (swapAt b.1 x).length c,b] [b,shiftStep x.length c]
    rw [swapAt_length]
    exact .swap k []
  obtain ⟨eq,im⟩ := compareEdge A (g.whiskerR (swapAt c.1 z)) (f.whiskerL x)
    (f.whiskerL (swapAt b.1 x)) (g.whiskerR z) E
  have r : see (edge A (x ++ z) E) = see (edge A (x ++ z) (.swap k [])) := by
    have s := compare_paths A (x ++ z) (by
      change [shiftStep (swapAt b.1 x).length c,b] = [shiftStep x.length c,b]
      rw [swapAt_length]) rfl (.next E (.stop _)) (.next (.swap k []) (.stop _))
    erw [path,path,path,path,Link.right,Link.right] at s
    exact s
  rw [r,← atomTile A x z b c h d k] at im
  exact ⟨eq,im⟩

theorem atomSharp (x z : List A.Obj) (b c : Step) (h : b.1 < x.length - 1)
    (d : c.1 < z.length - 1) :
    let g : Hom1 A _ _ := .pure (atom A x b h)
    let f : Hom1 A _ _ := .pure (atom A z c d)
    (strict A).IsEqToHom₂ (freeInter g f) := by
  intro g f
  obtain ⟨e,hp⟩ := atomEdge A x z b c h d
  refine ⟨congrArg Hom1.pure e,?_⟩
  apply cancel (tgt g f)
  refine Eq.trans (baseSquare g f) ?_
  refine Eq.trans hp.symm ?_
  exact (eraseR _ (plainTransport _)).symm.trans (pv _ _)

#print axioms atomSharp

end Sharp

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

namespace Sharp
open Wire Coherent.Diamond Cubical
variable {x y z w m : List A.Obj}

theorem generators (A : Braided)
    (P : ∀ {x y : List A.Obj}, Braid x y → Prop)
    (nil : ∀ x, P (Braid.id x))
    (single : ∀ (x : List A.Obj) (b : Step) (h : b.1 < x.length - 1), P (atom A x b h))
    (comp : ∀ {x y z} (g : Braid y z) (f : Braid x y), P g → P f → P (g.comp f))
    {x y : List A.Obj} (g : Braid x y) : P g := by
  obtain ⟨u,n,v,h⟩ := g
  induction u generalizing y with
  | nil =>
    cases h
    exact nil x
  | cons b t ih =>
    cases h
    have d : Below (x.length - 1) t := fun a k => v a (List.mem_cons_of_mem _ k)
    have e : b.1 < (applyWord t x).length - 1 := by
      rw [applyWord_length]
      exact v b (List.mem_cons_self ..)
    let r : Braid x (applyWord t x) := ⟨t,isNF_tail n,d,rfl⟩
    have same : Braid.mk (b :: t) n v (rfl : applyWord (b :: t) x = _) =
        (atom A (applyWord t x) b e).comp r := by
      apply Braid.ext
      change b :: t = ins b t
      have k := appNF_idempotent n
      rw [nf,appNF_idempotent (isNF_tail n)] at k
      exact k.symm
    rw [same]
    exact comp _ _ (single _ _ _) (ih _ _ rfl)

section
variable (G : GrayCategory) (o : G.Obj)
  {a b c d e : G.Hom₁ o o}

def Flat (g : G.Hom₂ a b) (f : G.Hom₂ d e) := (G.hom o o).IsEqToHom₂ (G.inter g f)

theorem flatLeft (g : G.Hom₂ b c) (b' : G.Hom₂ a b) (f : G.Hom₂ d e)
    (s : Flat G o g f) (t : Flat G o b' f) :
    Flat G o ((G.hom o o).comp₁ g b') f := by
  unfold Flat at *
  rw [G.inter_comp_left]
  exact ((G.hom o o).isEqToHom₂_eqToHom₂ _).vcomp
    ((s.hcomp ((G.hom o o).isEqToHom₂_id₂ _)).vcomp
      (((G.hom o o).isEqToHom₂_eqToHom₂ _).vcomp
        ((((G.hom o o).isEqToHom₂_id₂ _).hcomp t).vcomp ((G.hom o o).isEqToHom₂_eqToHom₂ _))))

theorem flatRight (g : G.Hom₂ d e) (b' : G.Hom₂ b c) (f : G.Hom₂ a b)
    (s : Flat G o g b') (t : Flat G o g f) :
    Flat G o g ((G.hom o o).comp₁ b' f) := by
  unfold Flat at *
  rw [G.inter_comp_right]
  exact ((G.hom o o).isEqToHom₂_eqToHom₂ _).vcomp
    ((((G.hom o o).isEqToHom₂_id₂ _).hcomp t).vcomp
      (((G.hom o o).isEqToHom₂_eqToHom₂ _).vcomp
        ((s.hcomp ((G.hom o o).isEqToHom₂_id₂ _)).vcomp ((G.hom o o).isEqToHom₂_eqToHom₂ _))))
end

abbrev inert (p : Hom1 A x y) (q : Hom1 A z w) :=
  (strict A).IsEqToHom₂ (freeInter p q)

theorem zeroL (x : List A.Obj) (p : Hom1 A z w) : inert (id1 A x) p := by
  have e := (grayCore A).interSrc_id_left (a := ()) (b := ()) (c := ()) x p
  have d := (grayCore A).interTgt_id_left (a := ()) (b := ()) (c := ()) x p
  exact ⟨e.trans d.symm, Plain.eq (idleL _ _) (plainTransport _)⟩
theorem zeroR (p : Hom1 A x y) (z : List A.Obj) : inert p (id1 A z) := by
  have e := (grayCore A).interSrc_id_right (a := ()) (b := ()) (c := ()) p z
  have d := (grayCore A).interTgt_id_right (a := ()) (b := ()) (c := ()) p z
  exact ⟨e.trans d.symm, Plain.eq (idleR _ _) (plainTransport _)⟩

theorem joinL (p : Hom1 A y m) (q : Hom1 A x y) (r : Hom1 A z w)
    (h : inert p r) (k : inert q r) : inert (comp1 A p q) r :=
  flatLeft (gray A) () p q r h k
theorem joinR (p : Hom1 A x y) (q : Hom1 A w m) (r : Hom1 A z w)
    (h : inert p q) (k : inert p r) : inert p (comp1 A q r) :=
  flatRight (gray A) () p q r h k

variable (A)
theorem pureInter {x y z w : List A.Obj} (g : Braid x y) (f : Braid z w) :
    inert (A := A) (.pure g) (.pure f) := by
  refine generators A (fun g => inert (A := A) (.pure g) (.pure f))
    (fun _ => zeroL _ _) ?_ (fun g b h k => joinL (.pure g) (.pure b) _ h k) g
  intro i b h
  refine generators A (fun f => inert (A := A) (.pure (atom A i b h)) (.pure f))
    (fun _ => zeroR _ _) (fun j c d => atomSharp A i j b c h d)
    (fun g f v u => joinR _ (.pure g) (.pure f) v u) f

theorem mixed_sharp (a b c d : List A.Obj) :
    (monoid A).hom2Cat.IsEqToHom₂ ((monoid A).inter (freeR A a c) (freeR A b d)) :=
  pureInter A (Braid.R a c) (Braid.R b d)

#print axioms pureInter
#print axioms mixed_sharp


end Sharp

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
