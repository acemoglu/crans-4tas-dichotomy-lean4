import SlideCompose
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}


theorem comp₁ {x x' x'' : (monoid A).Obj}
    (g : (monoid A).Hom x' x'') (f : (monoid A).Hom x x') (y : (monoid A).Obj) :
    (monoid A).vcomp
        ((monoid A).eqToHom₂
          ((congrArg (fun z => (monoid A).comp₁ z (freeR A x y)) ((gray A).whiskerL₂_comp y g f)).trans
            ((monoid A).hom2Cat.assoc₁ _ _ _)))
      ((monoid A).vcomp (slide₁ ((monoid A).comp₁ g f) y).hom
        ((monoid A).eqToHom₂
          (((monoid A).hom2Cat.assoc₁ (freeR A x'' y) _ _).trans
            (congrArg ((monoid A).comp₁ (freeR A x'' y)) ((gray A).whiskerR₂_comp g f y).symm)))) =
    (monoid A).vcomp ((monoid A).whiskerL₁ ((monoid A).whiskerL y g) (slide₁ f y).hom)
      ((monoid A).vcomp ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _))
        ((monoid A).whiskerR₁ (slide₁ g y).hom ((monoid A).whiskerR f y))) := by
  have h := combine₁ g f y
  have k := link ((step₁ g y).horizontal (fixed (base (whiskerR1 A f y)))).square
    (align _ _ _) ((fixed (base (whiskerL1 A y g))).horizontal (step₁ f y)).square
  apply cancel (A := A) (join (base (whiskerL1 A y g)) (dst₁ f y)).iso
  refine Eq.trans (both rfl ((eraseL (plainTransport _) _).trans (eraseR _ (plainTransport _)))) ?_
  refine (Eq.trans h (Eq.symm k)).trans ?_
  exact both rfl ((pv _ _).trans (both rfl (eraseL (plainTransport _) _))).symm

theorem comp₂ (x : (monoid A).Obj) {y y' y'' : (monoid A).Obj}
    (g : (monoid A).Hom y' y'') (f : (monoid A).Hom y y') :
    (monoid A).vcomp
        ((monoid A).eqToHom₂
          ((congrArg (fun z => (monoid A).comp₁ z (freeR A x y)) ((gray A).whiskerR₂_comp g f x)).trans
            ((monoid A).hom2Cat.assoc₁ _ _ _)))
      ((monoid A).vcomp (slide₂ ((monoid A).comp₁ g f) x).hom
        ((monoid A).eqToHom₂
          (((monoid A).hom2Cat.assoc₁ (freeR A x y'') _ _).trans
            (congrArg ((monoid A).comp₁ (freeR A x y'')) ((gray A).whiskerL₂_comp x g f).symm)))) =
    (monoid A).vcomp ((monoid A).whiskerL₁ ((monoid A).whiskerR g x) (slide₂ f x).hom)
      ((monoid A).vcomp ((monoid A).eqToHom₂ ((monoid A).hom2Cat.assoc₁ _ _ _))
        ((monoid A).whiskerR₁ (slide₂ g x).hom ((monoid A).whiskerL x f))) := by
  have h := combine₂ g f x
  have k := link ((step₂ g x).horizontal (fixed (base (whiskerL1 A x f)))).square
    (align _ _ _) ((fixed (base (whiskerR1 A g x))).horizontal (step₂ f x)).square
  apply cancel (A := A) (join (base (whiskerR1 A g x)) (dst₂ f x)).iso
  refine Eq.trans (both rfl ((eraseL (plainTransport _) _).trans (eraseR _ (plainTransport _)))) ?_
  refine (Eq.trans h (Eq.symm k)).trans ?_
  exact both rfl ((pv _ _).trans (both rfl (eraseL (plainTransport _) _))).symm

#print axioms comp₁
#print axioms comp₂

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
