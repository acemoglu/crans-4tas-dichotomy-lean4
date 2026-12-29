import SlidePads
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}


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

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
