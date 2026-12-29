import SlideCompare
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

theorem ends {p : Hom1 A y z} {q : Hom1 A x y} {t : Hom1 A w x}
    (h : Short q) : Clean (comp1 A p q) t := by
  obtain ⟨_,rfl⟩ := h
  exact clean_end _ _ _

theorem b_move₁ {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj) :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.move₁ u y).hom) (tensor x y))
      ((braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.R x' y) (A.whiskerR u y)) (tensor x y))
        ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
          ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.R x' y)) (rightCell u y).hom)
            ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
              ((braided A).vcomp ((braided A).whiskerR₁ (braidCmp x' y).hom ((braided A).whiskerR ((J A).mapHom u) ((J A).mapObj y)))
                ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)))))) =
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.whiskerL y u) (A.R x y)) (tensor x y))
      ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
        ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.whiskerL y u)) (braidCmp x y).hom)
          ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
            ((braided A).vcomp ((braided A).whiskerR₁ (leftCell y u).hom ((braided A).R ((J A).mapObj x) ((J A).mapObj y)))
              ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
                ((braided A).whiskerL₁ (tensor y x') ((braided A).move₁ ((J A).mapHom u) ((J A).mapObj y)).hom)))))) := by
  apply inj (A := A)
  refine (pv _ _).trans ?_
  refine (both ((cutS _).trans (image_j _)) ((eraseL (pushT (jcPlain _ _)) _).trans
    ((eraseL (plainB _) _).trans ((eraseL (pushJ _ (rFlat u y)) _).trans
      ((eraseL (plainB _) _).trans ((eraseR _ (plainB _)).trans
        (front x' y (shortR u [y])))))))).trans ?_
  refine Eq.trans ?_ (eraseL (pushT (jcPlain _ _)) _).symm
  refine Eq.trans ?_ (eraseL (plainB _) _).symm
  refine Eq.trans ?_ (pv _ _).symm
  refine Eq.trans ?_ (both (rear x y (shortL [y] u) (A.whiskerL y u) (nameL y u)) ((eraseL (plainB _) _).trans
    ((eraseL (plainF (ends (shortL [y] u)) (clean_end _ _ _) (lFlat y u) (plainId _)) _).trans
      ((eraseL (plainB _) _).trans (cutT _))))).symm
  have h := (step₁ (j u) [y]).square
  unfold Square at h
  rw [single₁ u y] at h
  exact h.symm

#print axioms b_move₁

theorem b_move₂ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.move₂ x v).hom) (tensor x y))
      ((braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.R x y') (A.whiskerL x v)) (tensor x y))
        ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
          ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.R x y')) (leftCell x v).hom)
            ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
              ((braided A).vcomp ((braided A).whiskerR₁ (braidCmp x y').hom ((braided A).whiskerL ((J A).mapObj x) ((J A).mapHom v)))
                ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)))))) =
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.whiskerR v x) (A.R x y)) (tensor x y))
      ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
        ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.whiskerR v x)) (braidCmp x y).hom)
          ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
            ((braided A).vcomp ((braided A).whiskerR₁ (rightCell v x).hom ((braided A).R ((J A).mapObj x) ((J A).mapObj y)))
              ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
                ((braided A).whiskerL₁ (tensor y' x) ((braided A).move₂ ((J A).mapObj x) ((J A).mapHom v)).hom)))))) := by
  apply inj (A := A)
  refine (pv _ _).trans ?_
  refine (both ((cutS _).trans (image_j _)) ((eraseL (pushT (jcPlain _ _)) _).trans
    ((eraseL (plainB _) _).trans ((eraseL (pushJ _ (lFlat x v)) _).trans
      ((eraseL (plainB _) _).trans ((eraseR _ (plainB _)).trans
        (front x y' (shortL [x] v)))))))).trans ?_
  refine Eq.trans ?_ (eraseL (pushT (jcPlain _ _)) _).symm
  refine Eq.trans ?_ (eraseL (plainB _) _).symm
  refine Eq.trans ?_ (pv _ _).symm
  refine Eq.trans ?_ (both (rear x y (shortR v [x]) (A.whiskerR v x) (nameR v x)) ((eraseL (plainB _) _).trans
    ((eraseL (plainF (ends (shortR v [x])) (clean_end _ _ _) (rFlat v x) (plainId _)) _).trans
      ((eraseL (plainB _) _).trans (cutT _))))).symm
  have h := (step₂ (j v) [x]).square
  unfold Square at h
  rw [single₂ x v] at h
  exact h.symm

#print axioms b_move₂

end Include

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
