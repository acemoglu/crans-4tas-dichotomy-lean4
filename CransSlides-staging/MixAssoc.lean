import MixCalculus
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

variable (A) {w x y z : List A.Obj}
theorem ca {i j k m : A.Obj} (h : A.Hom k m) (g : A.Hom j k) (f : A.Hom i j) :
    A.comp₁ (A.comp₁ h g) f = A.comp₁ h (A.comp₁ g f) := A.hom2Cat.assoc₁ h g f
abbrev mu (g : Hom1 A y z) (f : Hom1 A x y) := pack (A := A) (eval_comp A g f).hom

theorem mu_pp (g : Braid y z) (f : Braid x y) :
    mu A (.pure g) (.pure f) = pack (A := A) (evalB_comp A g f).hom := rfl

theorem mu_ps (g : Braid y z) (f : Braid x y) {i : List A.Obj}
    (u : A.Hom (foldObj A i) (foldObj A x)) (r : Hom1 A w i) :
    mu A (.pure g) (.step f u r) =
    H (pack (A := A) (evalB_comp A g f).hom) (I (A.comp₁ u (eval A r))) := by
  unfold mu
  erw [eval_comp,eqr,liftR]

theorem mu_s (g : Braid y z) (u : A.Hom (foldObj A x) (foldObj A y))
    (r : Hom1 A w x) {i : List A.Obj} (f : Hom1 A i w) :
    mu A (.step g u r) f = H (I (evalB A g)) (H (I u) (mu A r f)) := by
  unfold mu
  erw [eval_comp,eqr,liftL,liftL]

theorem mixed (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :
    V (H (mu A a b) (I (eval A c))) (mu A (comp1 A a b) c) =
    V (H (I (eval A a)) (mu A b c)) (mu A a (comp1 A b c)) := by
  induction a with
  | pure a =>
    cases b with
    | pure b =>
      cases c with
      | pure c => exact assoc_image A a b c
      | step c u r =>
        simp only [comp1,mu_pp,mu_ps,eval]
        rw [pastR,pastL,assoc_image]
    | step b u r =>
      simp only [comp1,mu_ps,mu_s,eval]
      erw [ha,hh,ca A u,← ph (A.id₂ u),commute,← ha,hh]
  | step a u r ih =>
    simp only [comp1,mu_s,eval]
    erw [← ha,hh,← ha,hh,← ha,hh,← ca A (evalB A a) u,nestR,nestL,ih]


theorem mu_left (f : Hom1 A x y) : mu A (id1 A y) f = I (eval A f) := by
  cases f with
  | pure b =>
    unfold id1
    rw [mu_pp,leftUnit]
    erw [identity, Braid.id_comp]
    rfl
  | step b u r =>
    unfold id1
    rw [mu_ps,leftUnit]
    erw [identity, Braid.id_comp,hh]
    rfl

theorem mu_right (f : Hom1 A x y) : mu A f (id1 A x) = I (eval A f) := by
  induction f with
  | pure b =>
    unfold id1
    rw [mu_pp,rightUnit]
    erw [identity, Braid.comp_id]
    rfl
  | step b u r ih =>
    rw [mu_s,ih,hh,hh]
    rfl

theorem eval_comp_assoc (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :
    A.vcomp (A.eqToHom₂ (ca A (eval A a) (eval A b) (eval A c)))
      (A.vcomp (A.whiskerR₁ (eval_comp A a b).hom (eval A c)) (eval_comp A (comp1 A a b) c).hom) =
    A.vcomp (A.whiskerL₁ (eval A a) (eval_comp A b c).hom)
      (A.vcomp (eval_comp A a (comp1 A b c)).hom
        (A.eqToHom₂ (congrArg (eval A) (assoc1 A a b c)))) := by
  apply inj
  refine (vl _ _).trans ((pv _ _).trans ?_)
  refine (both (ph _ _) rfl).trans ((mixed A a b c).trans ?_)
  exact (both (ph _ _).symm (vr _ _).symm).trans (pv _ _).symm

#print axioms eval_comp_assoc
#print axioms mu_left
#print axioms mu_right

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

