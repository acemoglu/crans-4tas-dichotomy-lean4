import MixBoundary
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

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

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

