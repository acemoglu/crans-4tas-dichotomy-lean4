import MixGrayCore
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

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

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

