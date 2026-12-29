import MixDown
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

variable {w x y z : List A.Obj}
theorem plainAny {i j i' j' : A.Obj} {a b : A.Hom i j} {u : A.Hom2 a b}
    {d : A.Hom i' j'} (h : pack u = I d) : Plain u := by
  have k : I d (.of u) := h ▸ (show pack u (.of u) from rfl)
  change Box.of (A := A) u = Box.of (A.id₂ d) at k
  cases k
  exact plainId _

theorem cancelPair {i j : A.Obj} {a b : A.Hom i j} (t : IsoA A a b) :
    V (pack (A := A) t.inv) (pack t.hom) = I a :=
  (pv _ _).symm.trans (congrArg (pack (A := A)) t.inv_hom)

theorem unLast (g : Hom1 A y z) (f : Hom1 A x y) :
    pack (freeHcomp (g := comp1 A (j (eval A g)) (j (eval A f)))
      (g' := j (eval A (comp1 A g f))) ((JE A).mapCompHom g f) (A.id₂ (eval A (up x)))) =
    pack (A := A) (eval_comp A g f).inv :=
  (cutR _ _ (eval_up _) (cleanR _ _) (cleanR _ _) _).trans (jec g f)

variable (A)
def counitInv : PseudonaturalTrans (Pseudofunctor.id (B A)) (JE A) where
  app := up
  natHom p := (un p).hom
  natInv p := (un p).inv
  nat_inv_hom p := (un p).inv_hom
  nat_hom_inv p := (un p).hom_inv
  nat_naturality := unNat
  nat_id x := by apply Plain.eq (A := A) <;> mix_clear
  nat_comp := fun {x y z} g f => by
    apply Plain.eq (A := A)
    · mix_clear
    · apply plainAny (d := eval A (comp1 A g f))
      refine (pv _ _).trans ((both (unLast g f) ?_).trans (cancelPair (eval_comp A g f)))
      refine (eraseL ?_ _).trans ((eraseL ?_ _).trans
        ((eraseL ?_ _).trans ((eraseR _ ?_).trans (unStep g f))))
      all_goals mix_clear

#print axioms counitInv

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

