import WeakAlternating

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

variable {x y z w : A.Obj} {a b c : A.Hom x y} {f g h : A.Hom y z}
  {p q : A.Hom z w}

theorem ha (u : A.Hom2 p q) (v : A.Hom2 f g) (t : A.Hom2 a b) :
    H (H (pack u) (pack v)) (pack t) = H (pack u) (H (pack v) (pack t)) := by
  rw [← ph, ← ph, ← ph, ← ph]
  have k := congrArg (pack (A := A)) (A.hom2Cat.hcomp_assoc u v t)
  exact (vl _ _).symm.trans (k.trans (vr _ _))

theorem viaL (f : A.Hom y z) (v : A.Hom2 b c) (u : A.Hom2 a b) :
    V (H (I f) (pack v)) (H (I f) (pack u)) = H (I f) (V (pack v) (pack u)) := by
  have k := A.hom2Cat.interchange (A.id₂ f) (A.id₂ f) v u
  rw [A.hom2Cat.id_vcomp] at k
  rw [I,← ph,← ph,← pv,← pv,← ph]
  exact congrArg (pack (A := A)) k

theorem viaR (v : A.Hom2 g h) (u : A.Hom2 f g) (a : A.Hom x y) :
    V (H (pack v) (I a)) (H (pack u) (I a)) = H (V (pack v) (pack u)) (I a) := by
  have k := A.hom2Cat.interchange v u (A.id₂ a) (A.id₂ a)
  rw [A.hom2Cat.id_vcomp] at k
  rw [I,← ph,← ph,← pv,← pv,← ph]
  exact congrArg (pack (A := A)) k

theorem commute (v : A.Hom2 f g) (u : A.Hom2 a b) :
    V (H (pack v) (I b)) (H (I f) (pack u)) =
    V (H (I g) (pack u)) (H (pack v) (I a)) := by
  have m := A.hom2Cat.interchange v (A.id₂ f) (A.id₂ b) u
  have n := A.hom2Cat.interchange (A.id₂ g) v u (A.id₂ a)
  rw [A.hom2Cat.id_vcomp,A.hom2Cat.vcomp_id] at m n
  simp only [I,← ph,← pv]
  exact congrArg (pack (A := A)) (m.trans n.symm)

theorem pastR (u : A.Hom2 f g) (b : A.Hom x y) {d : A.Hom x z} (v : A.Hom2 d (A.comp₁ f b)) (t : A.Hom w x) :
    V (H (pack u) (I (A.comp₁ b t))) (H (pack v) (I t)) =
    H (V (H (pack u) (I b)) (pack v)) (I t) := by
  rw [← hh, I, I, ← ha, ← ph u, viaR]

theorem pastL (p : A.Hom y z) (v : A.Hom2 a b) {d : A.Hom x z} (u : A.Hom2 d (A.comp₁ p a)) (t : A.Hom w x) :
    V (H (I p) (H (pack v) (I t))) (H (pack u) (I t)) =
    H (V (H (I p) (pack v)) (pack u)) (I t) := by
  rw [I, I, ← ha, ← ph (A.id₂ p), viaR]

theorem nestL (g : A.Hom y z) (v : A.Hom2 a b) {d : A.Hom x z} (u : A.Hom2 d (A.comp₁ g a)) (p : A.Hom z w) :
    V (H (I (A.comp₁ p g)) (pack v)) (H (I p) (pack u)) =
    H (I p) (V (H (I g) (pack v)) (pack u)) := by
  rw [← hh, I, I, ha, ← ph (A.id₂ g), viaL]

theorem nestR (u : A.Hom2 f g) (a : A.Hom x y) {d : A.Hom x z}
    (v : A.Hom2 d (A.comp₁ f a)) (p : A.Hom z w) :
    V (H (H (I p) (pack u)) (I a)) (H (I p) (pack v)) =
    H (I p) (V (H (pack u) (I a)) (pack v)) := by
  rw [I, I, ha, ← ph u, viaL]

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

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

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

variable {x y : A.Obj} {a b c d e : A.Hom x y}

theorem inverse {i j : A.Obj} {f g : A.Hom i j}
    (p : IsoA A a b) (q : IsoA A f g) (k : pack (A := A) p.hom = pack q.hom) :
    pack (A := A) p.inv = pack q.inv := by
  have s : pack (A := A) q.hom (.of p.hom) := k ▸ (show pack (A := A) p.hom (.of p.hom) from rfl)
  obtain ⟨u,v,r,t⟩ := p
  obtain ⟨w,z,l,m⟩ := q
  change Box.of (A := A) u = Box.of w at s
  cases s
  have h : v = z := by
    rw [← A.hom2Cat.vcomp_id v,← m,← A.hom2Cat.vcomp_assoc,r,A.hom2Cat.id_vcomp]
  exact congrArg (pack (A := A)) h

def conj (p : IsoA A a b) (q : IsoA A c d) (u : A.Hom2 b d) : A.Hom2 a c :=
  A.vcomp q.inv (A.vcomp u p.hom)

theorem conj_comp (p : IsoA A a b) (q : IsoA A c d) {f : A.Hom x y}
    (r : IsoA A e f) (v : A.Hom2 d f) (u : A.Hom2 b d) :
    A.vcomp (conj q r v) (conj p q u) = conj p r (A.vcomp v u) := by
  change A.hom2Cat.vcomp (A.hom2Cat.vcomp r.inv (A.hom2Cat.vcomp v q.hom))
    (A.hom2Cat.vcomp q.inv (A.hom2Cat.vcomp u p.hom)) =
    A.hom2Cat.vcomp r.inv (A.hom2Cat.vcomp (A.hom2Cat.vcomp v u) p.hom)
  rw [A.hom2Cat.vcomp_assoc,A.hom2Cat.vcomp_assoc,← A.hom2Cat.vcomp_assoc q.hom,
    q.hom_inv,A.hom2Cat.id_vcomp,A.hom2Cat.vcomp_assoc]

theorem conj_id (p : IsoA A a b) :
    conj p p (A.id₂ b) = A.id₂ a := by
  change A.hom2Cat.vcomp p.inv (A.hom2Cat.vcomp (A.hom2Cat.id₂ b) p.hom) = _
  rw [A.hom2Cat.id_vcomp,p.inv_hom]

theorem conj_trans {f : A.Hom x y} (p : IsoA A a b) (q : IsoA A c d)
    (s : IsoA A b e) (t : IsoA A d f) (u : A.Hom2 e f) :
    conj p q (conj s t u) = conj (isoA_trans A p s) (isoA_trans A q t) u := by
  change A.hom2Cat.vcomp q.inv (A.hom2Cat.vcomp
    (A.hom2Cat.vcomp t.inv (A.hom2Cat.vcomp u s.hom)) p.hom) =
    A.hom2Cat.vcomp (A.hom2Cat.vcomp q.inv t.inv)
      (A.hom2Cat.vcomp u (A.hom2Cat.vcomp s.hom p.hom))
  simp only [A.hom2Cat.vcomp_assoc]

theorem conj_image (p : IsoA A a b) (q : IsoA A c d) (u : A.Hom2 b d) :
    pack (conj p q u) = V (pack q.inv) (V (pack u) (pack p.hom)) := by
  unfold conj
  rw [pv,pv]

variable {z : A.Obj}
theorem conjL {f g : A.Hom y z} (p : IsoA A a b) (q : IsoA A c d)
    (v : A.Hom2 f g) (u : A.Hom2 b d) :
    A.hcomp v (conj p q u) =
    conj (isoA_whiskerL₁ A f p) (isoA_whiskerL₁ A g q) (A.hcomp v u) := by
  change A.hom2Cat.hcomp v (A.hom2Cat.vcomp q.inv (A.hom2Cat.vcomp u p.hom)) =
    A.hom2Cat.vcomp (A.hom2Cat.hcomp (A.hom2Cat.id₂ g) q.inv)
     (A.hom2Cat.vcomp (A.hom2Cat.hcomp v u) (A.hom2Cat.hcomp (A.hom2Cat.id₂ f) p.hom))
  rw [A.hom2Cat.interchange,A.hom2Cat.interchange,A.hom2Cat.id_vcomp,A.hom2Cat.vcomp_id]

theorem conjR {f g : A.Hom z x} (p : IsoA A a b) (q : IsoA A c d)
    (v : A.Hom2 b d) (u : A.Hom2 f g) :
    A.hcomp (conj p q v) u =
    conj (isoA_whiskerR₁ A p f) (isoA_whiskerR₁ A q g) (A.hcomp v u) := by
  change A.hom2Cat.hcomp (A.hom2Cat.vcomp q.inv (A.hom2Cat.vcomp v p.hom)) u =
    A.hom2Cat.vcomp (A.hom2Cat.hcomp q.inv (A.hom2Cat.id₂ g))
     (A.hom2Cat.vcomp (A.hom2Cat.hcomp v u) (A.hom2Cat.hcomp p.hom (A.hom2Cat.id₂ f)))
  rw [A.hom2Cat.interchange,A.hom2Cat.interchange,A.hom2Cat.id_vcomp,A.hom2Cat.vcomp_id]

theorem trivial_conj (p : IsoA A a b) (q : IsoA A c d) (u : A.Hom2 b d)
    (hp : pack (A := A) p.hom = I b) (hq : pack (A := A) q.hom = I d) :
    pack (conj p q u) = pack u := by
  have iq : pack (A := A) q.inv = I d := inverse q (isoA_id A d) hq
  rw [conj_image,iq,hp,I,I,← pv u,← pv]
  exact (vl rfl _).trans (vr u rfl)

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

variable (A) {w x y z : List A.Obj}
def left3 (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :=
  isoA_trans A (eval_comp A (comp1 A a b) c)
    (isoA_whiskerR₁ A (eval_comp A a b) (eval A c))
def right3 (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :=
  isoA_trans A (eval_comp A a (comp1 A b c))
    (isoA_whiskerL₁ A (eval A a) (eval_comp A b c))

theorem three_hom (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :
    pack (A := A) (left3 A a b c).hom = pack (right3 A a b c).hom := by
  unfold left3 right3
  rw [compose,compose,liftR,liftL]
  exact mixed A a b c

theorem three_inv (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :
    pack (A := A) (left3 A a b c).inv = pack (right3 A a b c).inv :=
  inverse _ _ (three_hom A a b c)

variable {A} {a a' : Hom1 A y z} {b b' : Hom1 A x y} {c c' : Hom1 A w x}
theorem fh (v : A.Hom2 (eval A a) (eval A a')) (u : A.Hom2 (eval A b) (eval A b')) :
    freeHcomp v u = conj (eval_comp A a b) (eval_comp A a' b') (A.hcomp v u) := rfl

theorem h_assoc (t : A.Hom2 (eval A a) (eval A a')) (v : A.Hom2 (eval A b) (eval A b'))
    (u : A.Hom2 (eval A c) (eval A c')) :
    pack (freeHcomp (freeHcomp t v) u) = pack (freeHcomp t (freeHcomp v u)) := by
  simp only [fh,conjR,conjL,conj_trans]
  change pack (conj (left3 A a b c) (left3 A a' b' c') (A.hcomp (A.hcomp t v) u)) =
    pack (conj (right3 A a b c) (right3 A a' b' c') (A.hcomp t (A.hcomp v u)))
  simp only [conj_image,three_inv,three_hom,ph,ha]

theorem h_left (u : A.Hom2 (eval A c) (eval A c')) :
    pack (freeHcomp (A.id₂ (eval A (id1 A x))) u) = pack u := by
  rw [fh]
  refine (trivial_conj _ _ _ ?_ ?_).trans (hl rfl u)
  · exact (mu_left A c).trans (congrArg (I (A := A)) (A.hom2Cat.id_comp₁ (eval A c)).symm)
  · exact (mu_left A c').trans (congrArg (I (A := A)) (A.hom2Cat.id_comp₁ (eval A c')).symm)

theorem h_right (u : A.Hom2 (eval A c) (eval A c')) :
    pack (freeHcomp u (A.id₂ (eval A (id1 A w)))) = pack u := by
  rw [fh]
  refine (trivial_conj _ _ _ ?_ ?_).trans (hr u rfl)
  · exact (mu_right A c).trans (congrArg (I (A := A)) (A.hom2Cat.comp₁_id (eval A c)).symm)
  · exact (mu_right A c').trans (congrArg (I (A := A)) (A.hom2Cat.comp₁_id (eval A c')).symm)

theorem h_id (a : Hom1 A y z) (b : Hom1 A x y) :
    freeHcomp (A.id₂ (eval A a)) (A.id₂ (eval A b)) = A.id₂ (eval A (comp1 A a b)) := by
  have h : A.hcomp (A.id₂ (eval A a)) (A.id₂ (eval A b)) =
      A.id₂ (A.comp₁ (eval A a) (eval A b)) := A.hom2Cat.hcomp_id _ _
  rw [fh,h,conj_id]

theorem h_inter {a'' : Hom1 A y z} {b'' : Hom1 A x y}
    (v' : A.Hom2 (eval A a') (eval A a'')) (v : A.Hom2 (eval A a) (eval A a'))
    (u' : A.Hom2 (eval A b') (eval A b'')) (u : A.Hom2 (eval A b) (eval A b')) :
    A.vcomp (freeHcomp v' u') (freeHcomp v u) = freeHcomp (A.vcomp v' v) (A.vcomp u' u) := by
  have h : A.vcomp (A.hcomp v' u') (A.hcomp v u) =
      A.hcomp (A.vcomp v' v) (A.vcomp u' u) := A.hom2Cat.interchange _ _ _ _
  rw [fh,fh,fh,conj_comp,h]

variable (A)
abbrev core : Strict2CatCore where
  Obj := List A.Obj
  Hom := Hom1 A
  Hom2 p q := A.Hom2 (eval A p) (eval A q)
  id₁ := id1 A
  comp₁ := comp1 A
  id_comp₁ := id_comp1 A
  comp₁_id := comp1_id A
  assoc₁ := assoc1 A
  id₂ p := A.id₂ (eval A p)
  vcomp := A.vcomp
  id_vcomp u := A.hom2Cat.id_vcomp u
  vcomp_id u := A.hom2Cat.vcomp_id u
  vcomp_assoc u v r := A.hom2Cat.vcomp_assoc u v r
  hcomp := freeHcomp
  hcomp_id := h_id
  interchange := h_inter

theorem transport {p q : Hom1 A x y} (e : p = q) :
    (core A).eqToHom₂ e = A.eqToHom₂ (congrArg (eval A) e) := by cases e; rfl

abbrev strict : Strict2Cat where
  toStrict2CatCore := core A
  id_hcomp u := by
    simp only [transport]
    exact inj ((vl _ _).trans ((h_left u).trans (vr _ _).symm))
  hcomp_id_right u := by
    simp only [transport]
    exact inj ((vl _ _).trans ((h_right u).trans (vr _ _).symm))
  hcomp_assoc t v u := by
    simp only [transport]
    exact inj ((vl _ _).trans ((h_assoc t v u).trans (vr _ _).symm))

#print axioms h_assoc
#print axioms h_inter
#print axioms strict

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

variable (A) {x y z w : List A.Obj}
abbrev B := Bicategory.ofStrict2Cat (strict A)

theorem nat_inv {a a' : Hom1 A y z} {b b' : Hom1 A x y}
    (v : A.Hom2 (eval A a) (eval A a')) (u : A.Hom2 (eval A b) (eval A b')) :
    A.vcomp (freeHcomp v u) (eval_comp A a b).inv =
      A.vcomp (eval_comp A a' b').inv (A.hcomp v u) := by
  change A.hom2Cat.vcomp (A.hom2Cat.vcomp _ (A.hom2Cat.vcomp (A.hcomp v u)
    (eval_comp A a b).hom)) (eval_comp A a b).inv = _
  rw [A.hom2Cat.vcomp_assoc,A.hom2Cat.vcomp_assoc,(eval_comp A a b).hom_inv,A.hom2Cat.vcomp_id]
theorem mul_inv (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :
    A.vcomp ((core A).eqToHom₂ (assoc1 A a b c))
      (A.vcomp (eval_comp A (comp1 A a b) c).inv
        (A.hcomp (eval_comp A a b).inv (A.id₂ (eval A c)))) =
    A.vcomp (eval_comp A a (comp1 A b c)).inv
      (A.vcomp (A.hcomp (A.id₂ (eval A a)) (eval_comp A b c).inv)
        (A.eqToHom₂ (ca A (eval A a) (eval A b) (eval A c)))) := by
  rw [transport]
  apply inj
  refine (vl _ _).trans ((three_inv A a b c).trans ?_)
  exact (pv _ _).trans ((both rfl (vr _ _).symm).trans (pv _ _).symm)

theorem unitInv {i j : A.Obj} {f g : A.Hom i j}
    (e : IsoA A f g) (p : A.Hom i j) (h : pack (A := A) e.hom = I p) (k : f = p) (m : g = p)
    {u : A.Hom2 g g} (hu : u = A.id₂ g) :
    A.vcomp (A.eqToHom₂ k) (A.vcomp e.inv u) = A.eqToHom₂ m := by
  subst u
  apply inj
  refine (vl _ _).trans ((vr _ rfl).trans ?_)
  exact (inverse e (isoA_id A p) h).trans ((identity m).trans (congrArg (I (A := A)) m)).symm

def E : Pseudofunctor (B A) A.homBicat where
  mapObj x := foldObj A x
  mapHom p := eval A p
  mapHom2 α := α
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapIdHom x := A.id₂ (A.id₁ (foldObj A x))
  mapIdInv x := A.id₂ (A.id₁ (foldObj A x))
  mapId_inv_hom x := A.hom2Cat.id_vcomp _
  mapId_hom_inv x := A.hom2Cat.id_vcomp _
  mapCompHom g f := (eval_comp A g f).inv
  mapCompInv g f := (eval_comp A g f).hom
  mapComp_inv_hom g f := (eval_comp A g f).hom_inv
  mapComp_hom_inv g f := (eval_comp A g f).inv_hom
  mapComp_natural := nat_inv A
  map_assoc := mul_inv A
  map_leftUnitor := fun {_ y} f => by
    have k := unitInv A (eval_comp A (id1 A y) f) (eval A f) (mu_left A f)
      (congrArg (eval A) (id_comp1 A f)) (A.hom2Cat.id_comp₁ _)
      (A.hom2Cat.hcomp_id (eval A (id1 A y)) (eval A f))
    rw [← transport A (id_comp1 A f)] at k
    exact k
  map_rightUnitor := fun {x _} f => by
    have k := unitInv A (eval_comp A f (id1 A x)) (eval A f) (mu_right A f)
      (congrArg (eval A) (comp1_id A f)) (A.hom2Cat.comp₁_id _)
      (A.hom2Cat.hcomp_id (eval A f) (eval A (id1 A x)))
    rw [← transport A (comp1_id A f)] at k
    exact k

#print axioms E

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

variable {x y z : A.Obj} {a b c : A.Hom x y} {f g : A.Hom y z}

/-- A cell that only transports an equality of its boundary arrows. -/
def Plain (u : A.Hom2 a b) : Prop := ∃ h : a = b, u = A.eqToHom₂ h
theorem Plain.eq {u v : A.Hom2 a b} (p : Plain u) (q : Plain v) : u = v := by
  obtain ⟨h,rfl⟩ := p
  obtain ⟨_,rfl⟩ := q
  rfl
theorem plainId (a : A.Hom x y) : Plain (A.id₂ a) := ⟨rfl,rfl⟩
theorem plainEq (h : a = b) : Plain (A.eqToHom₂ h) := ⟨h,rfl⟩
theorem plainV {u : A.Hom2 b c} {v : A.Hom2 a b} (p : Plain u) (q : Plain v) :
    Plain (A.vcomp u v) := by
  obtain ⟨rfl,rfl⟩ := p
  obtain ⟨rfl,rfl⟩ := q
  exact ⟨rfl,A.hom2Cat.id_vcomp _⟩
theorem plainH {u : A.Hom2 f g} {v : A.Hom2 a b} (p : Plain u) (q : Plain v) :
    Plain (A.hcomp u v) := by
  obtain ⟨rfl,rfl⟩ := p
  obtain ⟨rfl,rfl⟩ := q
  exact ⟨rfl,A.hom2Cat.hcomp_id _ _⟩
theorem eraseL {u : A.Hom2 b c} (p : Plain u) (v : A.Hom2 a b) :
    pack (A.vcomp u v) = pack v := by obtain ⟨_,rfl⟩ := p; exact vl _ _
theorem eraseR (u : A.Hom2 b c) {v : A.Hom2 a b} (q : Plain v) :
    pack (A.vcomp u v) = pack u := by obtain ⟨_,rfl⟩ := q; exact vr _ _
theorem plainInv (p : IsoA A a b) (h : Plain (A := A) p.hom) :
    Plain (A := A) p.inv := by
  obtain ⟨e,r⟩ := h
  exact ⟨e.symm,inj (inverse p (isoA_eq A e) (congrArg (pack (A := A)) r))⟩
theorem plainOf {u : A.Hom2 a b} {d : A.Hom x y} (h : pack u = I d) : Plain u := by
  have k : I d (.of u) := h ▸ (show pack u (.of u) from rfl)
  change Box.of (A := A) u = Box.of (A.id₂ d) at k
  cases k
  exact plainId _

variable {i j k l : List A.Obj}
def Clean (v : Hom1 A j k) (u : Hom1 A i j) := Plain (A := A) (eval_comp A v u).hom

def lift (f : A.Hom (foldObj A i) (foldObj A j)) : Hom1 A i j :=
  .step (Braid.id j) f (id1 A i)
theorem value (f : A.Hom (foldObj A i) (foldObj A j)) : eval A (lift f) = f :=
  (A.hom2Cat.id_comp₁ _).trans (A.hom2Cat.comp₁_id _)

theorem cleanL (f : A.Hom (foldObj A j) (foldObj A k)) (u : Hom1 A i j) :
    Clean (lift f) u := by
  apply plainOf (d := A.comp₁ (evalB A (Braid.id k)) (A.comp₁ f (eval A u)))
  change mu A (.step _ _ _) u = _
  rw [mu_s,mu_left,hh,hh]

theorem cleanR (v : Hom1 A j k) (f : A.Hom (foldObj A i) (foldObj A j)) :
    Clean v (lift f) := by
  induction v with
  | pure b =>
    unfold lift
    apply plainOf (d := A.comp₁ (evalB A b) (A.comp₁ f (eval A (id1 A i))))
    change mu A (.pure _) (.step _ _ _) = _
    rw [mu_ps,rightUnit]
    erw [identity,Braid.comp_id,hh]
  | step b u r ih =>
    obtain ⟨e,t⟩ := ih
    apply plainOf (d := A.comp₁ (evalB A b) (A.comp₁ u (eval A (comp1 A r (lift f)))))
    change mu A (.step _ _ _) _ = _
    rw [mu_s]
    unfold mu
    rw [t]
    erw [identity,hh,hh]

theorem clearH {p p' : Hom1 A j k} {q q' : Hom1 A i j}
    (s : Clean p q) (t : Clean p' q') (u : A.Hom2 (eval A p) (eval A p'))
    (v : A.Hom2 (eval A q) (eval A q')) :
    pack (freeHcomp u v) = H (pack u) (pack v) := by
  unfold freeHcomp
  exact (eraseL (plainInv _ t) _).trans ((eraseR _ s).trans (ph u v))

theorem plainF {p p' : Hom1 A j k} {q q' : Hom1 A i j}
    {u : A.Hom2 (eval A p) (eval A p')} {v : A.Hom2 (eval A q) (eval A q')}
    (s : Clean p q) (t : Clean p' q') (r : Plain u) (w : Plain v) :
    Plain (freeHcomp u v) := plainV (plainInv _ t) (plainV (plainH r w) s)

theorem clean_pre (f : A.Hom (foldObj A k) (foldObj A l))
    (g : Hom1 A j k) (u : Hom1 A i j) (h : Clean g u) :
    Clean (comp1 A (lift f) g) u := by
  have h' : Clean (comp1 A (id1 A k) g) u := (id_comp1 A g).symm ▸ h
  obtain ⟨e,t⟩ := h'
  apply plainOf (d := A.comp₁ (evalB A (Braid.id l))
    (A.comp₁ f (eval A (comp1 A (comp1 A (id1 A k) g) u))))
  change mu A (.step (Braid.id l) f (comp1 A (id1 A k) g)) u = _
  rw [mu_s]
  unfold mu
  rw [t]
  erw [identity,hh,hh]

theorem clean_idL (p : Hom1 A i j) : Clean (id1 A j) p := plainOf (mu_left A p)
theorem clean_idR (p : Hom1 A i j) : Clean p (id1 A i) := plainOf (mu_right A p)

theorem clean_post (p : Hom1 A k l) (f : A.Hom (foldObj A j) (foldObj A k))
    (u : Hom1 A i j) : Clean p (comp1 A (lift f) u) := by
  change Clean p (.step (Braid.id k) f (comp1 A (id1 A j) u))
  rw [id_comp1]
  induction p with
  | pure b =>
    apply plainOf (d := A.comp₁ (evalB A b) (A.comp₁ f (eval A u)))
    change mu A (.pure _) (.step _ _ _) = _
    rw [mu_ps,rightUnit]
    erw [identity,Braid.comp_id,hh]
  | step b v r ih =>
    obtain ⟨e,t⟩ := ih
    apply plainOf (d := A.comp₁ (evalB A b) (A.comp₁ v (eval A (comp1 A r (.step (Braid.id k) f u)))))
    change mu A (.step _ _ _) _ = _
    rw [mu_s]
    unfold mu
    rw [t]
    erw [identity,hh,hh]

theorem clean_end (p : Hom1 A k l) (f : A.Hom (foldObj A j) (foldObj A k))
    (u : Hom1 A i j) : Clean (comp1 A p (lift f)) u := by
  induction p with
  | pure b =>
    change Clean (.step (b.comp (Braid.id k)) f (id1 A j)) u
    apply plainOf (d := A.comp₁ (evalB A (b.comp (Braid.id k))) (A.comp₁ f (eval A u)))
    change mu A (.step _ _ _) u = _
    rw [mu_s,mu_left,hh,hh]
  | step b v r ih =>
    obtain ⟨e,t⟩ := ih
    apply plainOf (d := A.comp₁ (evalB A b) (A.comp₁ v (eval A (comp1 A (comp1 A r (lift f)) u))))
    change mu A (.step b v (comp1 A r (lift f))) _ = _
    rw [mu_s]
    unfold mu
    rw [t]
    erw [identity,hh,hh]

theorem plainTransport {p q : Hom1 A i j} (e : p = q) :
    Plain (A := A) ((core A).eqToHom₂ e) := by cases e; exact plainId _

theorem plainB {p q : Hom1 A i j} (e : p = q) :
    Plain (A := A) ((strict A).eqToHom₂ e) := plainTransport e

#print axioms cleanL
#print axioms cleanR
#print axioms clean_end
#print axioms clean_post

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

variable {x y z : A.Obj}
theorem sing (x : A.Obj) : foldObj A [x] = x := A.G.comp₁_id x

def j (u : A.Hom x y) : Hom1 A [x] [y] :=
  lift (reidxA A (sing x).symm (sing y).symm u)

theorem ej (u : A.Hom x y) :
    eval A (j u) = reidxA A (sing x).symm (sing y).symm u := value _

def move {x' y' : A.Obj} (e : x = x') (d : y = y') {u v : A.Hom x y} (t : A.Hom2 u v) :
    A.Hom2 (reidxA A e d u) (reidxA A e d v) := by cases e; cases d; exact t

theorem shift_cell {x' y' : A.Obj} (e : x = x') (d : y = y')
    {u v : A.Hom x y} (t : A.Hom2 u v) : pack (move e d t) = pack t := by cases e; cases d; rfl

def j₂ {u v : A.Hom x y} (t : A.Hom2 u v) : A.Hom2 (eval A (j u)) (eval A (j v)) :=
  A.vcomp (A.eqToHom₂ (ej v).symm)
    (A.vcomp (move (sing x).symm (sing y).symm t) (A.eqToHom₂ (ej u)))

theorem image_j {u v : A.Hom x y} (t : A.Hom2 u v) : pack (j₂ t) = pack t :=
  (vl _ _).trans ((vr _ _).trans (shift_cell _ _ _))

theorem plainJ {u v : A.Hom x y} {t : A.Hom2 u v} (p : Plain t) : Plain (j₂ t) := by
  obtain ⟨rfl,rfl⟩ := p
  exact plainOf ((image_j _).trans ((reI (sing x).symm (sing y).symm u).symm.trans
    (congrArg (I (A := A)) (ej u).symm)))

def ji (x : A.Obj) : IsoA A (eval A (id1 A [x])) (eval A (j (A.id₁ x))) :=
  isoA_eq A (by
    rw [ej]
    change A.id₁ _ = _
    exact (reidxA_id A (sing x).symm).symm)

def jc (g : A.Hom y z) (f : A.Hom x y) :
    IsoA A (eval A (comp1 A (j g) (j f))) (eval A (j (A.comp₁ g f))) :=
  isoA_trans A (eval_comp A (j g) (j f)) (isoA_eq A (by rw [ej,ej,ej,reidxA_comp]))

theorem jiPlain (x : A.Obj) : Plain (A := A) (ji x).hom := plainEq _
theorem jcPlain (g : A.Hom y z) (f : A.Hom x y) : Plain (A := A) (jc g f).hom :=
  plainV (plainEq _) (show Clean (j g) (j f) from cleanL _ _)

theorem jnat {g g' : A.Hom y z} {f f' : A.Hom x y}
    (v : A.Hom2 g g') (u : A.Hom2 f f') :
    A.vcomp (j₂ (A.hcomp v u)) (jc g f).hom =
      A.vcomp (jc g' f').hom (freeHcomp (j₂ v) (j₂ u)) := by
  apply inj
  rw [eraseR _ (jcPlain _ _),eraseL (jcPlain _ _),image_j,ph]
  refine Eq.trans ?_ (clearH (p := j g) (p' := j g') (q := j f) (q' := j f')
    (cleanL _ _) (cleanL _ _) _ _).symm
  rw [image_j,image_j]

macro "mix_plain" : tactic =>
  `(tactic| (repeat' first
    | apply jiPlain
    | apply jcPlain
    | apply plainJ
    | apply plainId
    | apply plainB
    | apply plainEq
    | apply plainV
    | apply plainH
    | apply plainF
    | apply clean_idL
    | apply clean_idR
    | apply cleanL
    | apply cleanR
    | apply clean_end
    | apply clean_post
    | apply clean_pre))

def J (A : Braided) : Pseudofunctor A.homBicat (B A) where
  mapObj x := [x]
  mapHom := j
  mapHom2 := j₂
  map_id₂ _ := inj ((image_j _).trans ((reI _ _ _).symm.trans (congrArg (I (A := A)) (ej _).symm)))
  map_vcomp v u := by
    apply inj (A := A)
    exact (image_j _).trans ((pv _ _).trans ((both (image_j v).symm (image_j u).symm).trans
      (pv _ _).symm))
  mapIdHom x := (ji x).hom
  mapIdInv x := (ji x).inv
  mapId_inv_hom x := (ji x).inv_hom
  mapId_hom_inv x := (ji x).hom_inv
  mapCompHom g f := (jc g f).hom
  mapCompInv g f := (jc g f).inv
  mapComp_inv_hom g f := (jc g f).inv_hom
  mapComp_hom_inv g f := (jc g f).hom_inv
  mapComp_natural := jnat
  map_assoc a b c := by
    apply Plain.eq (A := A)
    · apply plainV
      · apply plainJ; apply plainEq
      · apply plainV
        · apply jcPlain
        · apply plainF <;> mix_plain
    · apply plainV
      · apply jcPlain
      · apply plainV
        · apply plainF <;> mix_plain
        · exact plainB (assoc1 A (j a) (j b) (j c))
  map_leftUnitor f := by
    apply Plain.eq (A := A)
    · apply plainV
      · apply plainJ; apply plainEq
      · apply plainV
        · apply jcPlain
        · apply plainF <;> mix_plain
    · exact plainB (id_comp1 A (j f))
  map_rightUnitor f := by
    apply Plain.eq (A := A)
    · apply plainV
      · apply plainJ; apply plainEq
      · apply plainV
        · apply jcPlain
        · apply plainF <;> mix_plain
    · exact plainB (comp1_id A (j f))

#print axioms J

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
