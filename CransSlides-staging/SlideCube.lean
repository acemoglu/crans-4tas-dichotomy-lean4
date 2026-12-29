import SlideLaws
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}


theorem strip {a b : A.Obj} {c d e f g h l m : A.Hom a b}
    (s : A.Hom2 l m) {t : A.Hom2 h l} (u : A.Hom2 g h)
    {v : A.Hom2 f g} (p : A.Hom2 e f) {q : A.Hom2 d e} (r : A.Hom2 c d)
    (ht : Plain t) (hv : Plain v) (hq : Plain q) :
    pack (A.vcomp s (A.vcomp t (A.vcomp u (A.vcomp v (A.vcomp p (A.vcomp q r)))))) =
    V (pack s) (V (pack u) (V (pack p) (pack r))) := by
  rw [pv,eraseL ht,pv,eraseL hv,pv,eraseL hq]

theorem cube {x x' y y' : (monoid A).Obj}
    (u : (monoid A).Hom x x') (v : (monoid A).Hom y y') :
    (monoid A).vcomp ((monoid A).whiskerR₁ ((monoid A).inter v u) (freeR A x y))
      ((monoid A).vcomp ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _).symm)
        ((monoid A).vcomp ((monoid A).whiskerL₁ ((monoid A).whiskerR v x') (slide₁ u y).hom)
          ((monoid A).vcomp ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _))
            ((monoid A).vcomp ((monoid A).whiskerR₁ (slide₂ v x').hom ((monoid A).whiskerR u y))
              ((monoid A).vcomp ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _).symm)
                ((monoid A).whiskerL₁ (freeR A x' y') ((monoid A).inter u v))))))) =
    (monoid A).vcomp ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _).symm)
      ((monoid A).vcomp ((monoid A).whiskerL₁ ((monoid A).whiskerL y' u) (slide₂ v x).hom)
        ((monoid A).vcomp ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _))
          ((monoid A).vcomp ((monoid A).whiskerR₁ (slide₁ u y').hom ((monoid A).whiskerL x v))
            ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _).symm)))) := by
  have a := ((fixed (braid x' y')).horizontal (crossing u v)).square
  have b := ((step₂ v x').horizontal (fixed (base (whiskerR1 A u y)))).square
  have c := ((fixed (base (whiskerR1 A v x'))).horizontal (step₁ u y)).square
  have d := ((crossing v u).horizontal (fixed (braid x y))).square
  have e := ((step₁ u y').horizontal (fixed (base (whiskerL1 A x v)))).square
  have f := ((fixed (base (whiskerL1 A y' u))).horizontal (step₂ v x)).square
  have l := link (link (link a (align _ _ _).symm b) (align _ _ _) c) (align _ _ _).symm d
  have r := link e (align _ _ _) f
  apply cancel (A := A) (join (join (base (whiskerL1 A y' u)) (base (whiskerR1 A v x))) (braid x y)).iso
  refine (both rfl (strip _ _ _ _ (plainTransport _) (plainTransport _) (plainTransport _))).trans ?_
  refine Eq.trans l ?_
  refine Eq.trans ?_ (both rfl (eraseGrid _ _ (plainTransport _) (plainTransport _) (plainTransport _))).symm
  unfold Square src₁ dst₂ at r
  rw [← align (base _) (base _) (braid _ _),align (braid _ _) (base _) (base _)] at r
  refine Eq.trans ?_ r.symm
  refine both ?_ rfl
  have h := congrArg (pack (A := A)) (A.move_interchange (eval A u) (eval A v))
  rw [strip _ _ _ _ (plainEq _) (plainEq _) (plainEq _),
    eraseGrid _ _ (plainEq _) (plainEq _) (plainEq _)] at h
  rw [dest,dest]
  simp only [base,eval_whiskerL,eval_whiskerR,reI]
  simp only [I,← ph]
  exact h

#print axioms cube

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
