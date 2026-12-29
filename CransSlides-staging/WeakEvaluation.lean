import WeakSlide
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

variable {a b c d : A.Obj}

def toBicat {f g : A.Hom a b} (e : IsoA A f g) : A.homBicat.Iso2 f g :=
  ⟨e.hom,e.inv,e.inv_hom,e.hom_inv⟩

def PathArrow (f : A.Hom a b) : Prop := ∃ e : a = b, f = A.eqToHom₁ e
theorem pathId (a : A.Obj) : PathArrow (A.id₁ a) := ⟨rfl,rfl⟩
theorem pathEq (e : a = b) : PathArrow (A.eqToHom₁ e) := ⟨e,rfl⟩
theorem pathComp {f : A.Hom a b} {g : A.Hom b c} (l : PathArrow g) (r : PathArrow f) :
    PathArrow (A.comp₁ g f) := by
  obtain ⟨rfl,rfl⟩ := l
  obtain ⟨rfl,rfl⟩ := r
  exact ⟨rfl,A.hom2Cat.id_comp₁ _⟩
theorem pathL (a : A.Obj) {f : A.Hom b c} (h : PathArrow f) :
    PathArrow (A.whiskerL a f) := by
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨rfl,A.G.whiskerL₂_id _ _⟩
theorem pathR {f : A.Hom b c} (h : PathArrow f) (a : A.Obj) :
    PathArrow (A.whiskerR f a) := by
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨rfl,A.G.whiskerR₂_id _ _⟩

def pathIso {f g : A.Hom a b} (l : PathArrow f) (r : PathArrow g) :
    A.homBicat.Iso2 f g :=
  toBicat (isoA_eq A (by obtain ⟨_,rfl⟩ := l; obtain ⟨_,rfl⟩ := r; rfl))

theorem shiftArrow (e : a = c) (s : b = d) (u : A.Hom a b) :
    A.comp₁ (A.eqToHom₁ s) u = A.comp₁ (reidxA A e s u) (A.eqToHom₁ e) := by
  cases e; cases s
  exact (A.hom2Cat.id_comp₁ _).trans (A.hom2Cat.comp₁_id _).symm

abbrev ten (x y : List A.Obj) := A.eqToHom₁ (foldObj_append A x y).symm
abbrev rev (x y : List A.Obj) := A.eqToHom₁ (foldObj_append A x y)
theorem tenL (x : List A.Obj) (v : Hom1 A y z) :
    A.comp₁ (ten x z) (A.whiskerL (foldObj A x) (eval A v)) =
    A.comp₁ (eval A (whiskerL1 A x v)) (ten x y) := by
  rw [eval_whiskerL]; exact shiftArrow _ _ _
theorem tenR (u : Hom1 A y z) (x : List A.Obj) :
    A.comp₁ (ten z x) (A.whiskerR (eval A u) (foldObj A x)) =
    A.comp₁ (eval A (whiskerR1 A u x)) (ten y x) := by
  rw [eval_whiskerR]; exact shiftArrow _ _ _

abbrev padL (x : List A.Obj) (v : Hom1 A y z) := toBicat (isoA_eq A (tenL x v))
abbrev padR (u : Hom1 A y z) (x : List A.Obj) := toBicat (isoA_eq A (tenR u x))

def braidCell (x y : List A.Obj) :
    A.homBicat.Iso2 (A.comp₁ (ten y x) (A.R (foldObj A x) (foldObj A y)))
      (A.comp₁ (eval A (freeR A x y)) (ten x y)) :=
  toBicat (isoA_trans A (isoA_eq A (shiftArrow (foldObj_append A x y).symm
    (foldObj_append A y x).symm (A.R _ _)))
    (isoA_whiskerR₁ A (isoA_symm A (evalR_iso x y)) (ten x y)))

theorem readB (x y : List A.Obj) :
    pack (A := A) (braidCell x y).hom = pack (evalR_iso (A := A) x y).inv :=
  (vr _ _).trans (hr _ _)

#print axioms braidCell
#print axioms readB

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

theorem flatL (x : List A.Obj) (v : Hom1 A y z) :
    Plain (A := A) (padL x v).hom := plainEq _
theorem flatR (v : Hom1 A y z) (x : List A.Obj) :
    Plain (A := A) (padR v x).hom := plainEq _
theorem flatMap {u v : (braided A).Hom x y} (e : u = v) :
    Plain (A := A) ((E A).mapHom2 ((braided A).eqToHom₂ e)) := plainTransport e
theorem flatIdL (x y : List A.Obj) : Plain (A.whiskerL2 (foldObj A x) ((E A).mapIdHom y)) :=
  plainAny (congrArg (pack (A := A)) (A.G.whiskerL₃_id (foldObj A x) (A.id₁ (foldObj A y))))
theorem flatIdR (x y : List A.Obj) : Plain (A.whiskerR2 ((E A).mapIdHom x) (foldObj A y)) :=
  plainAny (congrArg (pack (A := A)) (A.G.whiskerR₃_id (A.id₁ (foldObj A x)) (foldObj A y)))
macro "slide_flat" : tactic =>
  `(tactic| (repeat' first
    | apply flatL
    | apply flatR
    | apply flatMap
    | apply flatIdL
    | apply flatIdR
    | apply plainId
    | apply plainEq
    | apply plainV
    | apply plainH))

theorem cellsL (x : (braided A).Obj) {y y' : (braided A).Obj} {v₁ v₂ : (braided A).Hom y y'} (α : (braided A).Hom2 v₁ v₂) :
    A.vcomp (A.whiskerR₁ ((E A).mapHom2 ((braided A).whiskerL2 x α)) (ten x y)) (padL x v₁).hom =
      A.vcomp (padL x v₂).hom (A.whiskerL₁ (ten x y') (A.whiskerL2 ((E A).mapObj x) ((E A).mapHom2 α))) := by
  apply inj (A := A)
  exact (eraseR _ (flatL _ _)).trans ((hr _ _).trans
    ((imageL x α).trans ((hl _ _).symm.trans (eraseL (flatL _ _) _).symm)))

theorem idL (x y : (braided A).Obj) :
    A.vcomp (A.whiskerR₁ ((E A).mapHom2 ((braided A).eqToHom₂ ((braided A).G.whiskerL₂_id x y))) (ten x y))
      (A.vcomp (padL x ((braided A).id₁ y)).hom
        (A.whiskerL₁ (ten x y)
          (A.vcomp (A.whiskerL2 ((E A).mapObj x) ((E A).mapIdHom y))
            (A.eqToHom₂ (A.G.whiskerL₂_id ((E A).mapObj x) ((E A).mapObj y)).symm)))) =
    A.vcomp (A.whiskerR₁ ((E A).mapIdHom ((braided A).tensor x y)) (ten x y))
      (A.eqToHom₂ ((A.hom2Cat.comp₁_id _).trans (A.hom2Cat.id_comp₁ _).symm)) := by
  apply Plain.eq (A := A) <;> slide_flat

theorem compL (x : (braided A).Obj) {a b d : (braided A).Obj} (g : (braided A).Hom b d) (f : (braided A).Hom a b) :
    A.vcomp (A.whiskerR₁ ((E A).mapHom2 ((braided A).eqToHom₂ ((braided A).G.whiskerL₂_comp x g f))) (ten x a))
      (A.vcomp (padL x ((braided A).comp₁ g f)).hom
        (A.vcomp (A.whiskerL₁ (ten x d) (A.whiskerL2 ((E A).mapObj x) ((E A).mapCompHom g f)))
          (A.whiskerL₁ (ten x d) (A.eqToHom₂ (A.G.whiskerL₂_comp ((E A).mapObj x) ((E A).mapHom g) ((E A).mapHom f)).symm)))) =
    A.vcomp (A.whiskerR₁ ((E A).mapCompHom ((braided A).whiskerL x g) ((braided A).whiskerL x f)) (ten x a))
      (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
        (A.vcomp (A.whiskerL₁ ((E A).mapHom ((braided A).whiskerL x g)) (padL x f).hom)
          (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _))
            (A.vcomp (A.whiskerR₁ (padL x g).hom (A.whiskerL ((E A).mapObj x) ((E A).mapHom f)))
              (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm))))) := by
  apply inj (A := A)
  refine (eraseL (plainH (flatMap _) (plainId _)) _).trans ?_
  refine (eraseL (flatL _ _) _).trans ?_
  refine (eraseR _ (plainH (plainId _) (plainEq _))).trans ?_
  refine (hl _ _).trans ?_
  refine Eq.trans ?_ (eraseR _ (by slide_flat)).symm
  refine Eq.trans ?_ (hr _ _).symm
  exact (inverse (eval_comp A _ _) (Side.left.actIso x (eval_comp A g f))
    (Side.left.tensor_mu x g f)).symm

#print axioms cellsL
#print axioms idL
#print axioms compL
theorem cellsR {x x' : (braided A).Obj} {u₁ u₂ : (braided A).Hom x x'} (β : (braided A).Hom2 u₁ u₂) (y : (braided A).Obj) :
    A.vcomp (A.whiskerR₁ ((E A).mapHom2 ((braided A).whiskerR2 β y)) (ten x y)) (padR u₁ y).hom =
      A.vcomp (padR u₂ y).hom (A.whiskerL₁ (ten x' y) (A.whiskerR2 ((E A).mapHom2 β) ((E A).mapObj y))) := by
  apply inj (A := A)
  exact (eraseR _ (flatR _ _)).trans ((hr _ _).trans
    ((imageR y β).trans ((hl _ _).symm.trans (eraseL (flatR _ _) _).symm)))

theorem idR (x y : (braided A).Obj) :
    A.vcomp (A.whiskerR₁ ((E A).mapHom2 ((braided A).eqToHom₂ ((braided A).G.whiskerR₂_id x y))) (ten x y))
      (A.vcomp (padR ((braided A).id₁ x) y).hom
        (A.whiskerL₁ (ten x y)
          (A.vcomp (A.whiskerR2 ((E A).mapIdHom x) ((E A).mapObj y))
            (A.eqToHom₂ (A.G.whiskerR₂_id ((E A).mapObj x) ((E A).mapObj y)).symm)))) =
    A.vcomp (A.whiskerR₁ ((E A).mapIdHom ((braided A).tensor x y)) (ten x y))
      (A.eqToHom₂ ((A.hom2Cat.comp₁_id _).trans (A.hom2Cat.id_comp₁ _).symm)) := by
  apply Plain.eq (A := A) <;> slide_flat

theorem compR {a b d : (braided A).Obj} (g : (braided A).Hom b d) (f : (braided A).Hom a b) (x : (braided A).Obj) :
    A.vcomp (A.whiskerR₁ ((E A).mapHom2 ((braided A).eqToHom₂ ((braided A).G.whiskerR₂_comp g f x))) (ten a x))
      (A.vcomp (padR ((braided A).comp₁ g f) x).hom
        (A.vcomp (A.whiskerL₁ (ten d x) (A.whiskerR2 ((E A).mapCompHom g f) ((E A).mapObj x)))
          (A.whiskerL₁ (ten d x) (A.eqToHom₂ (A.G.whiskerR₂_comp ((E A).mapHom g) ((E A).mapHom f) ((E A).mapObj x)).symm)))) =
    A.vcomp (A.whiskerR₁ ((E A).mapCompHom ((braided A).whiskerR g x) ((braided A).whiskerR f x)) (ten a x))
      (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
        (A.vcomp (A.whiskerL₁ ((E A).mapHom ((braided A).whiskerR g x)) (padR f x).hom)
          (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _))
            (A.vcomp (A.whiskerR₁ (padR g x).hom (A.whiskerR ((E A).mapHom f) ((E A).mapObj x)))
              (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm))))) := by
  apply inj (A := A)
  refine (eraseL (plainH (flatMap _) (plainId _)) _).trans ?_
  refine (eraseL (flatR _ _) _).trans ?_
  refine (eraseR _ (plainH (plainId _) (plainEq _))).trans ?_
  refine (hl _ _).trans ?_
  refine Eq.trans ?_ (eraseR _ (by slide_flat)).symm
  refine Eq.trans ?_ (hr _ _).symm
  exact (inverse (eval_comp A _ _) (Side.right.actIso x (eval_comp A g f))
    (Side.right.tensor_mu x g f)).symm

#print axioms cellsR
#print axioms idR
#print axioms compR

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

def returnFace {p : Hom1 A x y} (P : Chart p) := pack (A := A) P.iso.inv

theorem backSquare {p q : Hom1 A x y} {P : Chart p} {Q : Chart q}
    {u : A.Hom2 (eval A p) (eval A q)} {U : SetC A} (h : Shows P Q u U) :
    V (pack u) (returnFace P) = V (returnFace Q) U := by
  unfold Shows at h
  subst U
  unfold returnFace
  rw [← pv,← pv]
  apply congrArg (pack (A := A))
  change _ = A.hom2Cat.vcomp Q.iso.inv (A.hom2Cat.vcomp Q.iso.hom (A.hom2Cat.vcomp u P.iso.inv))
  rw [← A.hom2Cat.vcomp_assoc,Q.iso.inv_hom,A.hom2Cat.id_vcomp]

theorem backSimple (g : Hom1 A y z) (f : Hom1 A x y) :
    returnFace (join (base g) (base f)) = pack (A := A) (eval_comp A g f).inv :=
  inverse _ _ (simple g f)

theorem swap {x x' y y' : (braided A).Obj} (u : (braided A).Hom x x') (v : (braided A).Hom y y') :
    A.vcomp (A.whiskerR₁ ((E A).mapHom2 ((braided A).inter u v)) (ten x y))
      (A.vcomp (A.whiskerR₁ ((E A).mapCompHom ((braided A).whiskerR u y') ((braided A).whiskerL x v)) (ten x y))
        (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
          (A.vcomp (A.whiskerL₁ ((E A).mapHom ((braided A).whiskerR u y')) (padL x v).hom)
            (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _))
              (A.vcomp (A.whiskerR₁ (padR u y').hom (A.whiskerL ((E A).mapObj x) ((E A).mapHom v)))
                (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)))))) =
    A.vcomp (A.whiskerR₁ ((E A).mapCompHom ((braided A).whiskerL x' v) ((braided A).whiskerR u y)) (ten x y))
      (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
        (A.vcomp (A.whiskerL₁ ((E A).mapHom ((braided A).whiskerL x' v)) (padR u y).hom)
          (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _))
            (A.vcomp (A.whiskerR₁ (padL x' v).hom (A.whiskerR ((E A).mapHom u) ((E A).mapObj y)))
              (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
                (A.whiskerL₁ (ten x' y') (A.inter ((E A).mapHom u) ((E A).mapHom v)))))))) := by
  apply inj (A := A)
  refine (pv _ _).trans ?_
  refine (both (hr _ _) ((eraseR _ (by slide_flat)).trans (hr _ _))).trans ?_
  refine Eq.trans ?_ (pv _ _).symm
  refine Eq.trans ?_ (both (hr _ _) ((eraseL (plainEq _) _).trans
    ((eraseL (by slide_flat) _).trans ((eraseL (plainEq _) _).trans
       ((eraseL (by slide_flat) _).trans ((eraseL (plainEq _) _).trans (hl _ _))))))).symm
  have h := backSquare (crossing u v)
  rw [backSimple,backSimple] at h
  exact h

#print axioms backSquare
#print axioms swap

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

theorem backPair {p : Hom1 A x y} {q : Hom1 A y z} (Q : Chart q) (P : Chart p) :
    returnFace (join Q P) =
      V (pack (A := A) (eval_comp A q p).inv) (H (returnFace Q) (returnFace P)) :=
  (pv _ _).trans (both rfl (ph _ _))

theorem backL (a : List A.Obj) (p : Hom1 A x y) :
    returnFace (base (whiskerL1 A a p)) = I (A.whiskerL (foldObj A a) (eval A p)) := by
  change I (eval A (whiskerL1 A a p)) = _
  rw [eval_whiskerL,reI]
theorem backR (p : Hom1 A x y) (a : List A.Obj) :
    returnFace (base (whiskerR1 A p a)) = I (A.whiskerR (eval A p) (foldObj A a)) := by
  change I (eval A (whiskerR1 A p a)) = _
  rw [eval_whiskerR,reI]

theorem backB (x y : List A.Obj) :
    returnFace (A := A) (braid x y) = pack (A := A) (braidCell x y).hom :=
  (readB x y).symm

theorem b_move₁ {x x' : (braided A).Obj} (u : (braided A).Hom x x') (y : (braided A).Obj) :
    A.vcomp (A.whiskerR₁ ((E A).mapHom2 ((braided A).move₁ u y).hom) (ten x y))
      (A.vcomp (A.whiskerR₁ ((E A).mapCompHom ((braided A).R x' y) ((braided A).whiskerR u y)) (ten x y))
        (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
          (A.vcomp (A.whiskerL₁ ((E A).mapHom ((braided A).R x' y)) (padR u y).hom)
            (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _))
              (A.vcomp (A.whiskerR₁ (braidCell x' y).hom (A.whiskerR ((E A).mapHom u) ((E A).mapObj y)))
                (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)))))) =
    A.vcomp (A.whiskerR₁ ((E A).mapCompHom ((braided A).whiskerL y u) ((braided A).R x y)) (ten x y))
      (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
        (A.vcomp (A.whiskerL₁ ((E A).mapHom ((braided A).whiskerL y u)) (braidCell x y).hom)
          (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _))
            (A.vcomp (A.whiskerR₁ (padL y u).hom (A.R ((E A).mapObj x) ((E A).mapObj y)))
              (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
                (A.whiskerL₁ (ten y x') (A.move₁ ((E A).mapHom u) ((E A).mapObj y)).hom)))))) := by
  apply inj (A := A)
  refine (pv _ _).trans ?_
  refine (both (hr _ _) ((pv _ _).trans (both (hr _ _)
    ((eraseL (plainEq _) _).trans ((eraseL (by slide_flat) _).trans
      ((eraseL (plainEq _) _).trans ((eraseR _ (plainEq _)).trans (ph _ _)))))))).trans ?_
  refine Eq.trans ?_ (pv _ _).symm
  refine Eq.trans ?_ (both (hr _ _) ((eraseL (plainEq _) _).trans
    ((pv _ _).trans (both (ph _ _) ((eraseL (plainEq _) _).trans
       ((eraseL (by slide_flat) _).trans ((eraseL (plainEq _) _).trans (hl _ _)))))))).symm
  have h := backSquare (step₁ u y)
  unfold src₁ dst₁ at h
  rw [backPair,backPair,backR,backB,backB,va] at h
  exact h

#print axioms b_move₁

theorem b_move₂ (x : (braided A).Obj) {y y' : (braided A).Obj} (v : (braided A).Hom y y') :
    A.vcomp (A.whiskerR₁ ((E A).mapHom2 ((braided A).move₂ x v).hom) (ten x y))
      (A.vcomp (A.whiskerR₁ ((E A).mapCompHom ((braided A).R x y') ((braided A).whiskerL x v)) (ten x y))
        (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
          (A.vcomp (A.whiskerL₁ ((E A).mapHom ((braided A).R x y')) (padL x v).hom)
            (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _))
              (A.vcomp (A.whiskerR₁ (braidCell x y').hom (A.whiskerL ((E A).mapObj x) ((E A).mapHom v)))
                (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)))))) =
    A.vcomp (A.whiskerR₁ ((E A).mapCompHom ((braided A).whiskerR v x) ((braided A).R x y)) (ten x y))
      (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
        (A.vcomp (A.whiskerL₁ ((E A).mapHom ((braided A).whiskerR v x)) (braidCell x y).hom)
          (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _))
            (A.vcomp (A.whiskerR₁ (padR v x).hom (A.R ((E A).mapObj x) ((E A).mapObj y)))
              (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
                (A.whiskerL₁ (ten y' x) (A.move₂ ((E A).mapObj x) ((E A).mapHom v)).hom)))))) := by
  apply inj (A := A)
  refine (pv _ _).trans ?_
  refine (both (hr _ _) ((pv _ _).trans (both (hr _ _)
    ((eraseL (plainEq _) _).trans ((eraseL (by slide_flat) _).trans
      ((eraseL (plainEq _) _).trans ((eraseR _ (plainEq _)).trans (ph _ _)))))))).trans ?_
  refine Eq.trans ?_ (pv _ _).symm
  refine Eq.trans ?_ (both (hr _ _) ((eraseL (plainEq _) _).trans
    ((pv _ _).trans (both (ph _ _) ((eraseL (plainEq _) _).trans
       ((eraseL (by slide_flat) _).trans ((eraseL (plainEq _) _).trans (hl _ _)))))))).symm
  have h := backSquare (step₂ v x)
  unfold src₂ dst₂ at h
  rw [backPair,backPair,backL,backB,backB,va] at h
  exact h

#print axioms b_move₂

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

variable (A)

/-- Evaluation of alternating words. Its compositor is the inverse
of the actual normalization cell, not an equality of arrows. -/
def evaluation : Comparison (braided A) A where
  homEquiv := (underlyingBiequiv A).symm
  t := ten
  tInv := rev
  tUnit _ _ := pathIso (pathId _) (pathComp (pathEq _) (pathEq _))
  tCounit _ _ := pathIso (pathComp (pathEq _) (pathEq _)) (pathId _)
  l x _ _ v := padL x v
  r := padR
  swap := swap
  cellsL := fun x {_ _ _ _} t => cellsL x t
  cellsR := cellsR
  idL := idL
  idR := idR
  compL := fun x {_ _ _} g f => compL x g f
  compR := compR
  e := A.id₁ A.unit
  eInv := A.id₁ A.unit
  eUnit := pathIso (pathId _) (pathComp (pathId _) (pathId _))
  eCounit := pathIso (pathComp (pathId _) (pathId _)) (pathId _)
  a _ _ _ := pathIso (pathComp (pathEq _) (pathR (pathEq _) _))
    (pathComp (pathEq _) (pathComp (pathEq _) (pathComp (pathL _ (pathEq _)) (pathEq _))))
  lu _ := pathIso (pathComp (pathEq _) (pathR (pathId _) _)) (pathComp (pathEq _) (pathEq _))
  ru _ := pathIso (pathComp (pathEq _) (pathL _ (pathId _))) (pathComp (pathEq _) (pathEq _))
  b := braidCell
  b_move₁ := b_move₁
  b_move₂ := fun x {_ _} v => b_move₂ x v

def resolution : Σ C : StandardCrans4Tas, Comparison (weaken C.toBraidedGrayMonoid) A :=
  ⟨sharp A, evaluation A⟩

theorem exists_resolution :
    ∃ C : StandardCrans4Tas, Nonempty (Comparison (weaken C.toBraidedGrayMonoid) A) :=
  ⟨(resolution A).1, ⟨(resolution A).2⟩⟩

#print axioms evaluation
#print axioms resolution
#print axioms exists_resolution

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
