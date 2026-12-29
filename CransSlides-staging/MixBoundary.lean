import MixUnit
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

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

abbrev JE (A : BraidedGrayMonoid) := (J A).comp (E A)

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

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

