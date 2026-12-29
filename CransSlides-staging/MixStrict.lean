import MixConj
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

variable (A) {w x y z : List A.Obj}
def left3 (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :=
  isoA_trans A (eval_comp A (comp1 A a b) c)
    (isoA_whiskerR₁ A (eval_comp A a b) (eval A c))
def right3 (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :=
  isoA_trans A (eval_comp A a (comp1 A b c))
    (isoA_whiskerL₁ A (eval A a) (eval_comp A b c))

theorem three_hom (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :
    pack (A := A) (left3 A a b c).hom = pack (right3 A a b c).hom := by
  unfold left3 right3
  rw [compose,compose,liftR,liftL]
  exact mixed A a b c

theorem three_inv (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :
    pack (A := A) (left3 A a b c).inv = pack (right3 A a b c).inv :=
  inverse _ _ (three_hom A a b c)

variable {A} {a a' : Hom1 A y z} {b b' : Hom1 A x y} {c c' : Hom1 A w x}
theorem fh (v : A.Hom2 (eval A a) (eval A a')) (u : A.Hom2 (eval A b) (eval A b')) :
    freeHcomp v u = conj (eval_comp A a b) (eval_comp A a' b') (A.hcomp v u) := rfl

theorem h_assoc (t : A.Hom2 (eval A a) (eval A a')) (v : A.Hom2 (eval A b) (eval A b'))
    (u : A.Hom2 (eval A c) (eval A c')) :
    pack (freeHcomp (freeHcomp t v) u) = pack (freeHcomp t (freeHcomp v u)) := by
  simp only [fh,conjR,conjL,conj_trans]
  change pack (conj (left3 A a b c) (left3 A a' b' c') (A.hcomp (A.hcomp t v) u)) =
    pack (conj (right3 A a b c) (right3 A a' b' c') (A.hcomp t (A.hcomp v u)))
  simp only [conj_image,three_inv,three_hom,ph,ha]

theorem h_left (u : A.Hom2 (eval A c) (eval A c')) :
    pack (freeHcomp (A.id₂ (eval A (id1 A x))) u) = pack u := by
  rw [fh]
  refine (trivial_conj _ _ _ ?_ ?_).trans (hl rfl u)
  · exact (mu_left A c).trans (congrArg (I (A := A)) (A.hom2Cat.id_comp₁ (eval A c)).symm)
  · exact (mu_left A c').trans (congrArg (I (A := A)) (A.hom2Cat.id_comp₁ (eval A c')).symm)

theorem h_right (u : A.Hom2 (eval A c) (eval A c')) :
    pack (freeHcomp u (A.id₂ (eval A (id1 A w)))) = pack u := by
  rw [fh]
  refine (trivial_conj _ _ _ ?_ ?_).trans (hr u rfl)
  · exact (mu_right A c).trans (congrArg (I (A := A)) (A.hom2Cat.comp₁_id (eval A c)).symm)
  · exact (mu_right A c').trans (congrArg (I (A := A)) (A.hom2Cat.comp₁_id (eval A c')).symm)


theorem h_id (a : Hom1 A y z) (b : Hom1 A x y) :
    freeHcomp (A.id₂ (eval A a)) (A.id₂ (eval A b)) = A.id₂ (eval A (comp1 A a b)) := by
  have h : A.hcomp (A.id₂ (eval A a)) (A.id₂ (eval A b)) =
      A.id₂ (A.comp₁ (eval A a) (eval A b)) := A.hom2Cat.hcomp_id _ _
  rw [fh,h,conj_id]

theorem h_inter {a'' : Hom1 A y z} {b'' : Hom1 A x y}
    (v' : A.Hom2 (eval A a') (eval A a'')) (v : A.Hom2 (eval A a) (eval A a'))
    (u' : A.Hom2 (eval A b') (eval A b'')) (u : A.Hom2 (eval A b) (eval A b')) :
    A.vcomp (freeHcomp v' u') (freeHcomp v u) = freeHcomp (A.vcomp v' v) (A.vcomp u' u) := by
  have h : A.vcomp (A.hcomp v' u') (A.hcomp v u) =
      A.hcomp (A.vcomp v' v) (A.vcomp u' u) := A.hom2Cat.interchange _ _ _ _
  rw [fh,fh,fh,conj_comp,h]

variable (A)
abbrev core : Strict2CatCore where
  Obj := List A.Obj
  Hom := Hom1 A
  Hom2 p q := A.Hom2 (eval A p) (eval A q)
  id₁ := id1 A
  comp₁ := comp1 A
  id_comp₁ := id_comp1 A
  comp₁_id := comp1_id A
  assoc₁ := assoc1 A
  id₂ p := A.id₂ (eval A p)
  vcomp := A.vcomp
  id_vcomp u := A.hom2Cat.id_vcomp u
  vcomp_id u := A.hom2Cat.vcomp_id u
  vcomp_assoc u v r := A.hom2Cat.vcomp_assoc u v r
  hcomp := freeHcomp
  hcomp_id := h_id
  interchange := h_inter

theorem transport {p q : Hom1 A x y} (e : p = q) :
    (core A).eqToHom₂ e = A.eqToHom₂ (congrArg (eval A) e) := by cases e; rfl

abbrev strict : Strict2Cat where
  toStrict2CatCore := core A
  id_hcomp u := by
    simp only [transport]
    exact inj ((vl _ _).trans ((h_left u).trans (vr _ _).symm))
  hcomp_id_right u := by
    simp only [transport]
    exact inj ((vl _ _).trans ((h_right u).trans (vr _ _).symm))
  hcomp_assoc t v u := by
    simp only [transport]
    exact inj ((vl _ _).trans ((h_assoc t v u).trans (vr _ _).symm))

#print axioms h_assoc
#print axioms h_inter
#print axioms strict

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

