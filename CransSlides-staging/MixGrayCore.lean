import MixTransport
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

namespace Cubical
open TensorRight
variable {x y z : List A.Obj} {p q : Hom1 A x y}
theorem padL (e : y = z) (t : A.Hom2 (eval A p) (eval A q)) :
    pack (freeHcomp (A.id₂ (eval A ((core A).eqToHom₁ e))) t) = pack t := by
  cases e
  exact h_left t
theorem padR (e : z = x) (t : A.Hom2 (eval A p) (eval A q)) :
    pack (freeHcomp t (A.id₂ (eval A ((core A).eqToHom₁ e)))) = pack t := by
  cases e
  exact h_right t

theorem left (a : List A.Obj) (t : A.Hom2 (eval A p) (eval A q)) :
    pack (freeWhiskerL2 a t) = L (foldObj A a) (pack t) :=
  (Side.left.imageTwo a t).trans (pl _ _)

theorem right (a : List A.Obj) (t : A.Hom2 (eval A p) (eval A q)) :
    pack (freeWhiskerR2 t a) = R a (pack t) :=
  (Side.right.imageTwo a t).trans (pr _ _)

theorem rUnit (t : A.Hom2 (eval A p) (eval A q)) :
    R [] (pack t) = pack t := by
  rw [← pr]
  have k := congrArg (pack (A := A)) (A.G.whiskerR_id₃ t)
  exact (hl _ _).symm.trans ((vl _ _).symm.trans (k.trans ((vr _ _).trans (hr _ _))))

theorem rr (a b : List A.Obj) (t : A.Hom2 (eval A p) (eval A q)) :
    R b (R a (pack t)) = R (a ++ b) (pack t) := by
  rw [← pr,← pr,← pr,foldObj_append]
  have k := congrArg (pack (A := A)) (A.G.whiskerR_comp₃ t (foldObj A a) (foldObj A b))
  exact (hl _ _).symm.trans ((vl _ _).symm.trans (k.trans ((vr _ _).trans (hr _ _))))


variable (A)
abbrev grayCore : GrayCore where
  Obj := Unit
  hom _ _ := strict A
  id₁ _ := []
  comp₁ := List.append
  id_comp₁ _ := rfl
  comp₁_id x := List.append_nil x
  assoc₁ x y z := List.append_assoc x y z
  whiskerL₂ := fun {_ _ _} a {_ _} p => whiskerL1 A a p
  whiskerL₂_id _ _ := congrArg Hom1.pure (Braid.ext rfl)
  whiskerL₂_comp := fun {_ _ _} a {_ _ _} g f => whiskerL1_comp A a g f
  whiskerL₃ := fun {_ _ _} a {_ _ _ _} u => freeWhiskerL2 a u
  whiskerL₃_id a := Side.left.two_id a
  whiskerL₃_vcomp a := Side.left.two_vertical a
  whiskerL₃_hcomp a := Side.left.tensor_horizontal a
  whiskerR₂ := fun {_ _ _ _ _} p a => whiskerR1 A p a
  whiskerR₂_id _ _ := congrArg Hom1.pure (Braid.ext rfl)
  whiskerR₂_comp g f a := whiskerR1_comp A g f a
  whiskerR₃ := fun {_ _ _ _ _ _ _} u a => freeWhiskerR2 u a
  whiskerR₃_id f a := Side.right.two_id a f
  whiskerR₃_vcomp v u a := Side.right.two_vertical a v u
  whiskerR₃_hcomp v u a := Side.right.tensor_horizontal a v u
  id_whiskerL₂ := by
    intro _ _ _ _ p
    rw [whiskerL1_nil]
    exact (id_comp1 A p).trans (comp1_id A p).symm
  whiskerR_id₂ := by
    intro _ _ _ _ p
    rw [whiskerR1_nil]
    exact reidx1_eq_conj_symm (List.append_nil _) (List.append_nil _) p
  comp_whiskerL₂ := by
    intro _ _ _ _ a b _ _ p
    change comp1 A ((core A).eqToHom₁ _) (whiskerL1 A (a ++ b) p) = _
    rw [whiskerL1_append]
    exact reidx1_eq_conj_symm (List.append_assoc a b _) (List.append_assoc a b _) _
  whiskerR_comp₂ := by
    intro _ _ _ _ _ _ p a b
    change comp1 A ((core A).eqToHom₁ _) (whiskerR1 A (whiskerR1 A p a) b) =
           comp1 A (whiskerR1 A p (a ++ b)) ((core A).eqToHom₁ _)
    rw [whiskerR1_append]
    exact reidx1_eq_conj_symm (List.append_assoc _ a b) (List.append_assoc _ a b) _
  whisker_mid₂ := by
    intro _ _ _ _ a _ _ p b
    change comp1 A ((core A).eqToHom₁ _) (whiskerR1 A (whiskerL1 A a p) b) =
           comp1 A (whiskerL1 A a (whiskerR1 A p b)) ((core A).eqToHom₁ _)
    rw [whisker_mid1]
    exact reidx1_eq_conj_symm (List.append_assoc a _ b) (List.append_assoc a _ b) _
  id_whiskerL₃ t := by
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    refine Eq.trans ?_ ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)
    exact (left [] t).trans (TensorLeft.unit A t)
  whiskerR_id₃ t := by
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    refine Eq.trans ?_ ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)
    exact (right [] t).trans (rUnit t)
  comp_whiskerL₃ a b := by
    intro _ _ _ _ t
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    refine Eq.trans ?_ ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)
    rw [left,left,left]
    exact (congrArg (fun d => L d (pack (A := A) t)) (foldObj_append A a b)).trans (ll _ _ _).symm
  whiskerR_comp₃ t a b := by
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    refine Eq.trans ?_ ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)
    rw [right,right,right,rr]
    rfl
  whisker_mid₃ a := by
    intro _ _ _ _ t b
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    refine Eq.trans ?_ ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)
    rw [right,left,left,right,mid]

#print axioms grayCore


end Cubical

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

