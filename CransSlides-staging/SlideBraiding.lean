import SlideSwap
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}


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

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
