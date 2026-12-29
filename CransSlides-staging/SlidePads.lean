import SlideTensor
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}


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

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
