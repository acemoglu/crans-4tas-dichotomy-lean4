import SlideCells
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

theorem pushJ {p q : Hom1 A x [a]} {u : A.Hom2 (eval A p) (eval A q)}
    (v : A.Hom a b) (h : Plain u) :
    Plain (freeHcomp (A.id₂ (eval A (j v))) u) :=
  plainF (cleanL _ _) (cleanL _ _) (plainId _) h

theorem pushShort {p q : Hom1 A y z} {u : A.Hom2 (eval A p) (eval A q)}
    {v : Hom1 A x y} (h : Plain u) (k : Short v) :
    Plain (freeHcomp u (A.id₂ (eval A v))) :=
  plainF (quickR k) (quickR k) h (plainId _)

theorem pushT {p q : Hom1 A [A.tensor a b] x} {u : A.Hom2 (eval A p) (eval A q)}
    (h : Plain u) : Plain (freeHcomp u (A.id₂ (eval A (tensor a b)))) :=
  plainF (cleanR _ _) (cleanR _ _) h (plainId _)

theorem swap {x x' y y' : A.Obj} (u : A.Hom x x') (v : A.Hom y y') :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.inter u v)) (tensor x y))
      ((braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.whiskerR u y') (A.whiskerL x v)) (tensor x y))
        ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
          ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.whiskerR u y')) (leftCell x v).hom)
            ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
              ((braided A).vcomp ((braided A).whiskerR₁ (rightCell u y').hom ((braided A).whiskerL ((J A).mapObj x) ((J A).mapHom v)))
                ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)))))) =
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.whiskerL x' v) (A.whiskerR u y)) (tensor x y))
      ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
        ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.whiskerL x' v)) (rightCell u y).hom)
          ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
            ((braided A).vcomp ((braided A).whiskerR₁ (leftCell x' v).hom ((braided A).whiskerR ((J A).mapHom u) ((J A).mapObj y)))
              ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
                ((braided A).whiskerL₁ (tensor x' y') ((braided A).inter ((J A).mapHom u) ((J A).mapHom v)))))))) := by
  apply inj (A := A)
  refine (eraseR _ (plainV (pushT (jcPlain _ _)) (plainV (plainB _)
    (plainV (pushJ _ (lFlat _ _)) (plainV (plainB _)
      (plainV (pushShort (rFlat _ _) (shortL _ _)) (plainB _))))))).trans ?_
  refine (cutS _).trans ((image_j _).trans ?_)
  refine Eq.trans ?_ (eraseL (pushT (jcPlain _ _)) _).symm
  refine Eq.trans ?_ (eraseL (plainB _) _).symm
  refine Eq.trans ?_ (eraseL (pushJ _ (rFlat _ _)) _).symm
  refine Eq.trans ?_ (eraseL (plainB _) _).symm
  refine Eq.trans ?_ (eraseL (pushShort (lFlat _ _) (shortR _ _)) _).symm
  refine Eq.trans ?_ (eraseL (plainB _) _).symm
  exact (readInter u v).symm.trans (cutT _).symm
#print axioms swap

end Include

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
