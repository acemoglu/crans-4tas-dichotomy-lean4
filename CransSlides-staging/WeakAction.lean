import WeakMix
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

variable {x y z : A.Obj}
theorem lead (f : A.Hom x y) :
    A.comp₁ (A.eqToHom₁ (sing y).symm) f =
    A.comp₁ (eval A (j f)) (A.eqToHom₁ (sing x).symm) := by
  rw [ej]
  suffices ∀ {i k : A.Obj} (a : x = i) (b : y = k),
    A.comp₁ (A.eqToHom₁ b) f = A.comp₁ (reidxA A a b f) (A.eqToHom₁ a) from this _ _
  intro i k a b
  cases a; cases b
  exact (A.hom2Cat.id_comp₁ f).trans (A.hom2Cat.comp₁_id f).symm

theorem back (f : A.Hom x y) :
    A.comp₁ (A.eqToHom₁ (sing y)) (eval A (j f)) =
    A.comp₁ f (A.eqToHom₁ (sing x)) := by
  rw [ej]
  suffices ∀ {i k : A.Obj} (a : i = x) (b : k = y),
    A.comp₁ (A.eqToHom₁ b) (reidxA A a.symm b.symm f) =
    A.comp₁ f (A.eqToHom₁ a) from this _ _
  intro i k a b
  cases a; cases b
  exact (A.hom2Cat.id_comp₁ f).trans (A.hom2Cat.comp₁_id f).symm

theorem unit_nat {f g : A.Hom x y} (u : A.Hom2 f g) :
    A.vcomp (A.whiskerR₁ (j₂ u) (A.eqToHom₁ (sing x).symm)) (A.eqToHom₂ (lead f)) =
    A.vcomp (A.eqToHom₂ (lead g)) (A.whiskerL₁ (A.eqToHom₁ (sing y).symm) u) := by
  apply inj
  exact (vr _ _).trans ((hr _ _).trans ((image_j u).trans ((hl _ _).symm.trans (vl _ _).symm)))

theorem back_nat {f g : A.Hom x y} (u : A.Hom2 f g) :
    A.vcomp (A.whiskerR₁ u (A.eqToHom₁ (sing x))) (A.eqToHom₂ (back f)) =
    A.vcomp (A.eqToHom₂ (back g)) (A.whiskerL₁ (A.eqToHom₁ (sing y)) (j₂ u)) := by
  apply inj
  exact (vr _ _).trans ((hr _ _).trans ((image_j u).symm.trans ((hl _ _).symm.trans (vl _ _).symm)))

theorem ej_comp (g : A.Hom y z) (f : A.Hom x y) :
    Plain (A := A) (((E A).comp (J A)).mapCompHom g f) :=
  plainV (jcPlain g f) (plainInv _ (show Clean (j g) (j f) from cleanL _ _))

macro "mix_base" : tactic =>
  `(tactic| (repeat' first
    | apply plainId
    | apply plainEq
    | apply plainV
    | apply plainH
    | apply jiPlain
    | apply ej_comp))

variable (A)
def unitTo : PseudonaturalTrans (Pseudofunctor.id A.homBicat) ((E A).comp (J A)) where
  app x := A.eqToHom₁ (sing x).symm
  natHom u := A.eqToHom₂ (lead u)
  natInv u := A.eqToHom₂ (lead u).symm
  nat_inv_hom u := (isoA_eq A (lead u)).inv_hom
  nat_hom_inv u := (isoA_eq A (lead u)).hom_inv
  nat_naturality := unit_nat
  nat_id x := by apply Plain.eq (A := A) <;> mix_base
  nat_comp g f := by apply Plain.eq (A := A) <;> mix_base

def unitFrom : PseudonaturalTrans ((E A).comp (J A)) (Pseudofunctor.id A.homBicat) where
  app x := A.eqToHom₁ (sing x)
  natHom u := A.eqToHom₂ (back u)
  natInv u := A.eqToHom₂ (back u).symm
  nat_inv_hom u := (isoA_eq A (back u)).inv_hom
  nat_hom_inv u := (isoA_eq A (back u)).hom_inv
  nat_naturality := back_nat
  nat_id x := by apply Plain.eq (A := A) <;> mix_base
  nat_comp g f := by apply Plain.eq (A := A) <;> mix_base

theorem invpath {i k : A.Obj} (h : i = k) :
    A.id₁ i = A.comp₁ (A.eqToHom₁ h.symm) (A.eqToHom₁ h) := by
  cases h; exact (A.hom2Cat.id_comp₁ _).symm

def unitU : InvertibleModification (PseudonaturalTrans.id (Pseudofunctor.id A.homBicat))
    ((unitFrom A).vcomp (unitTo A)) where
  hom := { app := fun x => A.eqToHom₂ (invpath A (sing x).symm)
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_base }
  inv := { app := fun x => A.eqToHom₂ (invpath A (sing x).symm).symm
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_base }
  inv_hom x := (isoA_eq A (invpath A (sing x).symm)).inv_hom
  hom_inv x := (isoA_eq A (invpath A (sing x).symm)).hom_inv

def unitC : InvertibleModification ((unitTo A).vcomp (unitFrom A))
    (PseudonaturalTrans.id ((E A).comp (J A))) where
  hom := { app := fun x => A.eqToHom₂ (invpath A (sing x)).symm
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_base }
  inv := { app := fun x => A.eqToHom₂ (invpath A (sing x))
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_base }
  inv_hom x := (isoA_eq A (invpath A (sing x))).hom_inv
  hom_inv x := (isoA_eq A (invpath A (sing x))).inv_hom

def unitEquiv : PseudonaturalAdjointEquiv (Pseudofunctor.id A.homBicat) ((E A).comp (J A)) where
  toFun := unitTo A
  invFun := unitFrom A
  unit := unitU A
  counit := unitC A
  triangle_left x := by apply Plain.eq (A := A) <;> mix_base
  triangle_right x := by apply Plain.eq (A := A) <;> mix_base

#print axioms unitEquiv

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

variable {i k : A.Obj} {w x y z : List A.Obj}
def down (x : List A.Obj) : Hom1 A [foldObj A x] x := lift (A.eqToHom₁ (sing (foldObj A x)))
def up (x : List A.Obj) : Hom1 A x [foldObj A x] := lift (A.eqToHom₁ (sing (foldObj A x)).symm)

theorem eval_down (x : List A.Obj) : eval A (down x) = A.eqToHom₁ (sing (foldObj A x)) := value _
theorem eval_up (x : List A.Obj) : eval A (up x) = A.eqToHom₁ (sing (foldObj A x)).symm := value _

def joinIso {i' : List A.Obj} {p : Hom1 A y z} {r : Hom1 A x y}
    {q : Hom1 A i' z} {s : Hom1 A x i'}
    (h : A.comp₁ (eval A p) (eval A r) = A.comp₁ (eval A q) (eval A s)) :=
  isoA_trans A (eval_comp A p r)
    (isoA_trans A (isoA_eq A h) (isoA_symm A (eval_comp A q s)))

def dn (p : Hom1 A x y) : IsoA A (eval A (comp1 A (down y) (j (eval A p))))
    (eval A (comp1 A p (down x))) :=
  joinIso (by rw [eval_down,eval_down]; exact back (eval A p))
def un (p : Hom1 A x y) : IsoA A (eval A (comp1 A (up y) p))
    (eval A (comp1 A (j (eval A p)) (up x))) :=
  joinIso (by rw [eval_up,eval_up]; exact lead (eval A p))

theorem dnPlain (p : Hom1 A x y) : Plain (A := A) (dn p).hom :=
  plainV (plainV (plainInv _ (show Clean p (down x) from cleanR _ _)) (plainEq _))
    (show Clean (down y) (j (eval A p)) from cleanL _ _)
theorem unPlain (p : Hom1 A x y) : Plain (A := A) (un p).hom :=
  plainV (plainV (plainInv _ (show Clean (j (eval A p)) (up x) from cleanR _ _)) (plainEq _))
    (show Clean (up y) p from cleanL _ _)

theorem cutL {a b : Hom1 A x y} (p : Hom1 A y z) (e : foldObj A y = foldObj A z)
    (h : eval A p = A.eqToHom₁ e)
    (ha : Clean p a) (hb : Clean p b) (v : A.Hom2 (eval A a) (eval A b)) :
    pack (freeHcomp (A.id₂ (eval A p)) v) = pack v := by
  rw [clearH ha hb,h,← ph]
  exact hl _ _

theorem cutR {a b : Hom1 A y z} (p : Hom1 A x y) (e : foldObj A x = foldObj A y)
    (h : eval A p = A.eqToHom₁ e)
    (ha : Clean a p) (hb : Clean b p) (v : A.Hom2 (eval A a) (eval A b)) :
    pack (freeHcomp v (A.id₂ (eval A p))) = pack v := by
  rw [clearH ha hb,h,← ph]
  exact hr _ _

theorem dnNat {p q : Hom1 A x y} (v : A.Hom2 (eval A p) (eval A q)) :
    A.vcomp (freeHcomp v (A.id₂ (eval A (down x)))) (dn p).hom =
      A.vcomp (dn q).hom (freeHcomp (A.id₂ (eval A (down y))) (j₂ v)) := by
  apply inj
  rw [eraseR _ (dnPlain _),eraseL (dnPlain _),cutR _ _ (eval_down _) (cleanR _ _) (cleanR _ _),
    cutL _ _ (eval_down _) (cleanL _ _) (cleanL _ _),image_j]

theorem unNat {p q : Hom1 A x y} (v : A.Hom2 (eval A p) (eval A q)) :
    A.vcomp (freeHcomp (j₂ v) (A.id₂ (eval A (up x)))) (un p).hom =
      A.vcomp (un q).hom (freeHcomp (A.id₂ (eval A (up y))) v) := by
  apply inj
  rw [eraseR _ (unPlain _),eraseL (unPlain _),cutR _ _ (eval_up _) (cleanR _ _) (cleanR _ _),
    cutL _ _ (eval_up _) (cleanL _ _) (cleanL _ _),image_j]

theorem flatR {a b : A.Hom i k} {u : A.Hom2 a b}
    (h : Plain u) {o : A.Obj} (p : A.Hom o i) :
    Plain (A.whiskerR₁ u p) := plainH h (plainId p)
theorem flatL {a b : A.Hom i k} {u : A.Hom2 a b}
    (h : Plain u) {o : A.Obj} (p : A.Hom k o) :
    Plain (A.whiskerL₁ p u) := plainH (plainId p) h

theorem tail (g : Hom1 A y z) (f : Hom1 A x y) (p : Hom1 A w x)
    (e : foldObj A w = foldObj A x) (t : eval A p = A.eqToHom₁ e)
    (k : Clean f p) (m : Clean (comp1 A g f) p) :
    mu A g (comp1 A f p) = mu A g f := by
  have left : pack (A := A) (left3 A g f p).hom = mu A g f := by
    refine (eraseR (A.whiskerR₁ (eval_comp A g f).hom (eval A p)) m).trans ?_
    rw [t]
    exact hr _ _
  have right : pack (A := A) (right3 A g f p).hom = mu A g (comp1 A f p) :=
    eraseL (flatL k (eval A g)) _
  exact right.symm.trans ((three_hom A g f p).symm.trans left)

theorem head (p : Hom1 A y z) (g : Hom1 A x y) (f : Hom1 A w x)
    (e : foldObj A y = foldObj A z) (t : eval A p = A.eqToHom₁ e)
    (k : Clean p g) (m : Clean p (comp1 A g f)) :
    mu A (comp1 A p g) f = mu A g f := by
  have left : pack (A := A) (left3 A p g f).hom = mu A (comp1 A p g) f :=
    eraseL (flatR k (eval A f)) _
  have right : pack (A := A) (right3 A p g f).hom = mu A g f := by
    refine (eraseR (A.whiskerL₁ (eval A p) (eval_comp A g f).hom) m).trans ?_
    rw [t]
    exact hl _ _
  exact left.symm.trans ((three_hom A p g f).trans right)

abbrev JE (A : Braided) := (J A).comp (E A)

theorem jec (g : Hom1 A y z) (f : Hom1 A x y) :
    pack (A := A) ((JE A).mapCompHom g f) = pack (eval_comp A g f).inv :=
  (eraseR (j₂ (eval_comp A g f).inv) (jcPlain _ _)).trans (image_j _)

theorem dnStep (g : Hom1 A y z) (f : Hom1 A x y) :
    pack (freeHcomp (A.id₂ (eval A g)) (dn f).hom) = pack (A := A) (eval_comp A g f).inv := by
  have h : Clean g (comp1 A (down y) (j (eval A f))) := clean_post _ _ _
  unfold freeHcomp
  refine (eraseR _ (plainV (plainH (plainId _) (dnPlain f)) h)).trans ?_
  exact inverse _ _ (tail g f (down x) _ (eval_down _) (cleanR _ _) (cleanR _ _))

theorem unStep (g : Hom1 A y z) (f : Hom1 A x y) :
    pack (freeHcomp (un g).hom (A.id₂ (eval A f))) = mu A g f := by
  have h : Clean (comp1 A (j (eval A g)) (up y)) f := clean_end _ _ _
  unfold freeHcomp
  refine (eraseL (plainInv _ h) _).trans ((eraseL (plainH (unPlain g) (plainId _)) _).trans ?_)
  exact head (up z) g f _ (eval_up _) (cleanL _ _) (cleanL _ _)

#print axioms dnStep
#print axioms unStep

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

macro "mix_clear" : tactic =>
  `(tactic| (repeat' first
    | apply plainId
    | apply plainB
    | apply dnPlain
    | apply unPlain
    | apply plainF
    | apply jiPlain
    | apply plainJ
    | apply clean_idL
    | apply clean_idR
    | apply cleanL
    | apply cleanR
    | apply clean_end
    | apply clean_post
    | apply clean_pre
    | apply plainV
    | apply plainEq))

variable (A)
def counitTo : PseudonaturalTrans (JE A) (Pseudofunctor.id (B A)) where
  app := down
  natHom p := (dn p).hom
  natInv p := (dn p).inv
  nat_inv_hom p := (dn p).inv_hom
  nat_hom_inv p := (dn p).hom_inv
  nat_naturality := dnNat
  nat_id x := by apply Plain.eq (A := A) <;> mix_clear
  nat_comp := fun {x y z} g f => by
    apply inj (A := A)
    have l := cutL (down z) _ (eval_down z)
      (show Clean (down z) (comp1 A (j (eval A g)) (j (eval A f))) from cleanL _ _)
      (show Clean (down z) (j (eval A (comp1 A g f))) from cleanL _ _) ((JE A).mapCompHom g f)
    refine (eraseL (dnPlain _) _).trans (l.trans ((jec g f).trans ?_))
    symm
    refine (eraseL ?_ _).trans ((eraseL ?_ _).trans ((eraseR _ ?_).trans (dnStep g f)))
    all_goals mix_clear

#print axioms counitTo

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

variable {w x y z : List A.Obj}
theorem plainAny {i j i' j' : A.Obj} {a b : A.Hom i j} {u : A.Hom2 a b}
    {d : A.Hom i' j'} (h : pack u = I d) : Plain u := by
  have k : I d (.of u) := h ▸ (show pack u (.of u) from rfl)
  change Box.of (A := A) u = Box.of (A.id₂ d) at k
  cases k
  exact plainId _

theorem cancelPair {i j : A.Obj} {a b : A.Hom i j} (t : IsoA A a b) :
    V (pack (A := A) t.inv) (pack t.hom) = I a :=
  (pv _ _).symm.trans (congrArg (pack (A := A)) t.inv_hom)

theorem unLast (g : Hom1 A y z) (f : Hom1 A x y) :
    pack (freeHcomp (g := comp1 A (j (eval A g)) (j (eval A f)))
      (g' := j (eval A (comp1 A g f))) ((JE A).mapCompHom g f) (A.id₂ (eval A (up x)))) =
    pack (A := A) (eval_comp A g f).inv :=
  (cutR _ _ (eval_up _) (cleanR _ _) (cleanR _ _) _).trans (jec g f)

variable (A)
def counitInv : PseudonaturalTrans (Pseudofunctor.id (B A)) (JE A) where
  app := up
  natHom p := (un p).hom
  natInv p := (un p).inv
  nat_inv_hom p := (un p).inv_hom
  nat_hom_inv p := (un p).hom_inv
  nat_naturality := unNat
  nat_id x := by apply Plain.eq (A := A) <;> mix_clear
  nat_comp := fun {x y z} g f => by
    apply Plain.eq (A := A)
    · mix_clear
    · apply plainAny (d := eval A (comp1 A g f))
      refine (pv _ _).trans ((both (unLast g f) ?_).trans (cancelPair (eval_comp A g f)))
      refine (eraseL ?_ _).trans ((eraseL ?_ _).trans
        ((eraseL ?_ _).trans ((eraseR _ ?_).trans (unStep g f))))
      all_goals mix_clear

#print axioms counitInv

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

variable {x y : List A.Obj}
def cu (x : List A.Obj) : IsoA A (eval A (id1 A [foldObj A x]))
    (eval A (comp1 A (up x) (down x))) :=
  isoA_trans A (isoA_eq A (by rw [eval_up,eval_down]; exact invpath A (sing (foldObj A x))))
    (isoA_symm A (eval_comp A (up x) (down x)))

def cc (x : List A.Obj) : IsoA A (eval A (comp1 A (down x) (up x))) (eval A (id1 A x)) :=
  isoA_trans A (eval_comp A (down x) (up x))
    (isoA_eq A (by rw [eval_up,eval_down]; exact (invpath A (sing (foldObj A x)).symm).symm))

theorem cuPlain (x : List A.Obj) : Plain (A := A) (cu x).hom :=
  plainV (plainInv _ (show Clean (up x) (down x) from cleanL _ _)) (plainEq _)
theorem ccPlain (x : List A.Obj) : Plain (A := A) (cc x).hom :=
  plainV (plainEq _) (show Clean (down x) (up x) from cleanL _ _)
theorem cuiPlain (x : List A.Obj) : Plain (A := A) (cu x).inv := plainInv _ (cuPlain _)
theorem cciPlain (x : List A.Obj) : Plain (A := A) (cc x).inv := plainInv _ (ccPlain _)

macro "mix_end" : tactic =>
  `(tactic| (repeat' first
    | apply plainId
    | apply plainB
    | apply dnPlain
    | apply unPlain
    | apply plainF
    | apply cuPlain
    | apply ccPlain
    | apply cuiPlain
    | apply cciPlain
    | apply clean_idL
    | apply clean_idR
    | apply cleanL
    | apply cleanR
    | apply clean_end
    | apply clean_post
    | apply clean_pre
    | apply plainV
    | apply plainEq))

variable (A)
def counitU : InvertibleModification (PseudonaturalTrans.id (JE A))
    ((counitInv A).vcomp (counitTo A)) where
  hom := { app := fun x => (cu x).hom
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_end }
  inv := { app := fun x => (cu x).inv
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_end }
  inv_hom x := (cu x).inv_hom
  hom_inv x := (cu x).hom_inv

def counitC : InvertibleModification ((counitTo A).vcomp (counitInv A))
    (PseudonaturalTrans.id (Pseudofunctor.id (B A))) where
  hom := { app := fun x => (cc x).hom
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_end }
  inv := { app := fun x => (cc x).inv
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_end }
  inv_hom x := (cc x).inv_hom
  hom_inv x := (cc x).hom_inv

def counitEquiv : PseudonaturalAdjointEquiv (JE A) (Pseudofunctor.id (B A)) where
  toFun := counitTo A
  invFun := counitInv A
  unit := counitU A
  counit := counitC A
  triangle_left x := by apply Plain.eq (A := A) <;> mix_end
  triangle_right x := by apply Plain.eq (A := A) <;> mix_end

def homBiequiv : Biequivalence A.homBicat (B A) where
  toFun := J A
  invFun := E A
  unit := unitEquiv A
  counit := counitEquiv A

#print axioms counitEquiv
#print axioms homBiequiv

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed



/-! Reduction of compatibility with tensoring on either side to
compatibility on pairs of pure braids. -/
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

inductive Side where
  | left
  | right

namespace Side
variable (s : Side) (a : List A.Obj) {i j k : A.Obj} {x y z : List A.Obj}

def obj (i : A.Obj) : A.Obj := match s with
  | left => A.tensor (foldObj A a) i
  | right => A.tensor i (foldObj A a)
def arr (u : A.Hom i j) : A.Hom (s.obj a i) (s.obj a j) := by
  cases s
  · exact A.whiskerL (foldObj A a) u
  · exact A.whiskerR u (foldObj A a)
def cell {u v : A.Hom i j} (t : A.Hom2 u v) : A.Hom2 (s.arr a u) (s.arr a v) := by
  cases s
  · exact A.whiskerL2 (foldObj A a) t
  · exact A.whiskerR2 t (foldObj A a)
def word (x : List A.Obj) := match s with
  | left => a ++ x
  | right => x ++ a
def block (b : Braid x y) : Braid (s.word a x) (s.word a y) := by
  cases s
  · exact b.whiskerL a
  · exact b.whiskerR a
def arrow (p : Hom1 A x y) : Hom1 A (s.word a x) (s.word a y) := by
  cases s
  · exact whiskerL1 A a p
  · exact whiskerR1 A p a
def two {p q : Hom1 A x y} (u : A.Hom2 (eval A p) (eval A q)) :
    A.Hom2 (eval A (s.arrow a p)) (eval A (s.arrow a q)) := by
  cases s
  · exact freeWhiskerL2 a u
  · exact freeWhiskerR2 u a

theorem sid (f : A.Hom i j) : s.cell a (A.id₂ f) = A.id₂ (s.arr a f) := by
  cases s
  · exact A.G.whiskerL₃_id _ _
  · exact A.G.whiskerR₃_id _ _

theorem sv {u v w : A.Hom i j} (r : A.Hom2 v w) (t : A.Hom2 u v) :
    s.cell a (A.vcomp r t) = A.vcomp (s.cell a r) (s.cell a t) := by
  cases s
  · exact A.G.whiskerL₃_vcomp _ _ _
  · exact A.G.whiskerR₃_vcomp _ _ _

theorem sh {u v : A.Hom i j} {p q : A.Hom j k} (r : A.Hom2 p q) (t : A.Hom2 u v) :
    pack (s.cell a (A.hcomp r t)) = H (pack (s.cell a r)) (pack (s.cell a t)) := by
  cases s
  · have e := congrArg (pack (A := A)) (A.G.whiskerL₃_hcomp (foldObj A a) r t)
    exact (vl _ _).symm.trans (e.trans ((vr _ _).trans (ph _ _)))
  · have e := congrArg (pack (A := A)) (A.G.whiskerR₃_hcomp r t (foldObj A a))
    exact (vl _ _).symm.trans (e.trans ((vr _ _).trans (ph _ _)))

theorem comp (g : A.Hom j k) (f : A.Hom i j) :
    s.arr a (A.comp₁ g f) = A.comp₁ (s.arr a g) (s.arr a f) := by
  cases s
  · exact A.G.whiskerL₂_comp _ _ _
  · exact A.G.whiskerR₂_comp _ _ _

theorem endpt (x : List A.Obj) : s.obj a (foldObj A x) = foldObj A (s.word a x) := by
  cases s
  · exact (foldObj_append A a x).symm
  · exact (foldObj_append A x a).symm

theorem image (p : Hom1 A x y) :
    eval A (s.arrow a p) = reidxA A (s.endpt a x) (s.endpt a y) (s.arr a (eval A p)) := by
  cases s
  · exact eval_whiskerL A a p
  · exact eval_whiskerR A p a

theorem imageB (b : Braid x y) :
    evalB A (s.block a b) = reidxA A (s.endpt a x) (s.endpt a y) (s.arr a (evalB A b)) := by
  cases s
  · exact evalB_whiskerL A a b
  · exact evalB_whiskerR A b a

theorem imageTwo {p q : Hom1 A x y} (u : A.Hom2 (eval A p) (eval A q)) :
    pack (s.two a u) = pack (s.cell a u) := by
  cases s
  · exact (vl _ _).trans ((vr _ _).trans (shift_cell (foldObj_append A a x).symm
      (foldObj_append A a y).symm (A.whiskerL2 (foldObj A a) u)))
  · exact (vl _ _).trans ((vr _ _).trans (shift_cell (foldObj_append A x a).symm
      (foldObj_append A y a).symm (A.whiskerR2 u (foldObj A a))))

theorem two_id (p : Hom1 A x y) :
    s.two a (A.id₂ (eval A p)) = A.id₂ (eval A (s.arrow a p)) := by
  apply inj
  rw [imageTwo,sid,image]
  exact (reI _ _ _).symm

theorem two_vertical {p q r : Hom1 A x y}
    (v : A.Hom2 (eval A q) (eval A r)) (u : A.Hom2 (eval A p) (eval A q)) :
    s.two a (A.vcomp v u) = A.vcomp (s.two a v) (s.two a u) := by
  apply inj
  rw [imageTwo,sv,pv,pv,imageTwo,imageTwo]

theorem pure (b : Braid x y) : s.arrow a (.pure b) = .pure (s.block a b) := by cases s <;> rfl
theorem step {w : List A.Obj} (b : Braid y z) (u : A.Hom (foldObj A x) (foldObj A y))
    (r : Hom1 A w x) : s.arrow a (.step b u r) =
    .step (s.block a b) (reidxA A (s.endpt a x) (s.endpt a y) (s.arr a u)) (s.arrow a r) := by
  cases s <;> rfl

theorem compArrow (g : Hom1 A y z) (f : Hom1 A x y) :
    s.arrow a (comp1 A g f) = comp1 A (s.arrow a g) (s.arrow a f) := by
  cases s
  · exact whiskerL1_comp A a g f
  · exact whiskerR1_comp A g f a

theorem dropEq {u v w : A.Hom i j} (t : IsoA A u v) (e : v = w) :
    pack (s.cell a (isoA_trans A t (isoA_eq A e)).hom) = pack (s.cell a t.hom) := by
  cases e
  have q : (isoA_trans A t (isoA_eq A rfl)).hom = t.hom := A.hom2Cat.id_vcomp _
  rw [q]

def basis : Prop := ∀ {x y z : List A.Obj} (b : Braid y z) (c : Braid x y),
  pack (A := A) (evalB_comp A (s.block a b) (s.block a c)).hom =
    pack (s.cell a (evalB_comp A b c).hom)

theorem extension (e : s.basis a) (g : Hom1 A y z) (f : Hom1 A x y) :
    mu A (s.arrow a g) (s.arrow a f) = pack (s.cell a (eval_comp A g f).hom) := by
  induction g with
  | pure b =>
    cases f with
    | pure c =>
      rw [pure,pure]
      exact e b c
    | step c u r =>
      rw [pure,step,mu_ps,e,image,reidxA_comp,reI,eval_comp]
      erw [dropEq,sh,sid,comp s a u]
  | step b u r ih =>
    rw [step,mu_s,imageB,reI,reI,ih,eval_comp]
    erw [dropEq,sh,sh,sid,sid]

theorem reduction : s.basis a ↔ ∀ {x y z : List A.Obj} (g : Hom1 A y z) (f : Hom1 A x y),
    mu A (s.arrow a g) (s.arrow a f) = pack (s.cell a (eval_comp A g f).hom) := by
  refine ⟨fun e _ _ _ => s.extension a e, ?_⟩
  intro h x y z b c
  have t := h (.pure b) (.pure c)
  rw [pure,pure] at t
  exact t

def actIso {f g : A.Hom i j} (d : IsoA A f g) : IsoA A (s.arr a f) (s.arr a g) where
  hom := s.cell a d.hom
  inv := s.cell a d.inv
  inv_hom := (s.sv a d.inv d.hom).symm.trans
    ((congrArg (s.cell a) d.inv_hom).trans (s.sid a f))
  hom_inv := (s.sv a d.hom d.inv).symm.trans
    ((congrArg (s.cell a) d.hom_inv).trans (s.sid a g))

theorem two_horizontal (e : s.basis a) {g g' : Hom1 A y z} {f f' : Hom1 A x y}
    (v : A.Hom2 (eval A g) (eval A g')) (u : A.Hom2 (eval A f) (eval A f')) :
    A.vcomp ((core A).eqToHom₂ (s.compArrow a g' f')) (s.two a (freeHcomp v u)) =
      A.vcomp (freeHcomp (s.two a v) (s.two a u)) ((core A).eqToHom₂ (s.compArrow a g f)) := by
  have h := inverse (eval_comp A (s.arrow a g') (s.arrow a f'))
    (s.actIso a (eval_comp A g' f')) (s.extension a e g' f')
  apply inj
  refine (eraseL (plainTransport _) _).trans ((s.imageTwo a _).trans ?_)
  refine Eq.trans ?_ (eraseR _ (plainTransport _)).symm
  unfold freeHcomp
  rw [sv,sv,pv,pv,pv,pv,sh,ph,imageTwo,imageTwo]
  exact both h.symm (both rfl (s.extension a e g f).symm)

#print axioms two_id
#print axioms two_vertical
#print axioms reduction
#print axioms two_horizontal

end Side

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
