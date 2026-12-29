import MixStrict
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

variable (A) {x y z w : List A.Obj}
abbrev B := Bicategory.ofStrict2Cat (strict A)

theorem nat_inv {a a' : Hom1 A y z} {b b' : Hom1 A x y}
    (v : A.Hom2 (eval A a) (eval A a')) (u : A.Hom2 (eval A b) (eval A b')) :
    A.vcomp (freeHcomp v u) (eval_comp A a b).inv =
      A.vcomp (eval_comp A a' b').inv (A.hcomp v u) := by
  change A.hom2Cat.vcomp (A.hom2Cat.vcomp _ (A.hom2Cat.vcomp (A.hcomp v u)
    (eval_comp A a b).hom)) (eval_comp A a b).inv = _
  rw [A.hom2Cat.vcomp_assoc,A.hom2Cat.vcomp_assoc,(eval_comp A a b).hom_inv,A.hom2Cat.vcomp_id]
theorem mul_inv (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :
    A.vcomp ((core A).eqToHom₂ (assoc1 A a b c))
      (A.vcomp (eval_comp A (comp1 A a b) c).inv
        (A.hcomp (eval_comp A a b).inv (A.id₂ (eval A c)))) =
    A.vcomp (eval_comp A a (comp1 A b c)).inv
      (A.vcomp (A.hcomp (A.id₂ (eval A a)) (eval_comp A b c).inv)
        (A.eqToHom₂ (ca A (eval A a) (eval A b) (eval A c)))) := by
  rw [transport]
  apply inj
  refine (vl _ _).trans ((three_inv A a b c).trans ?_)
  exact (pv _ _).trans ((both rfl (vr _ _).symm).trans (pv _ _).symm)

theorem unitInv {i j : A.Obj} {f g : A.Hom i j}
    (e : IsoA A f g) (p : A.Hom i j) (h : pack (A := A) e.hom = I p) (k : f = p) (m : g = p)
    {u : A.Hom2 g g} (hu : u = A.id₂ g) :
    A.vcomp (A.eqToHom₂ k) (A.vcomp e.inv u) = A.eqToHom₂ m := by
  subst u
  apply inj
  refine (vl _ _).trans ((vr _ rfl).trans ?_)
  exact (inverse e (isoA_id A p) h).trans ((identity m).trans (congrArg (I (A := A)) m)).symm

def E : Pseudofunctor (B A) A.homBicat where
  mapObj x := foldObj A x
  mapHom p := eval A p
  mapHom2 α := α
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapIdHom x := A.id₂ (A.id₁ (foldObj A x))
  mapIdInv x := A.id₂ (A.id₁ (foldObj A x))
  mapId_inv_hom x := A.hom2Cat.id_vcomp _
  mapId_hom_inv x := A.hom2Cat.id_vcomp _
  mapCompHom g f := (eval_comp A g f).inv
  mapCompInv g f := (eval_comp A g f).hom
  mapComp_inv_hom g f := (eval_comp A g f).hom_inv
  mapComp_hom_inv g f := (eval_comp A g f).inv_hom
  mapComp_natural := nat_inv A
  map_assoc := mul_inv A
  map_leftUnitor := fun {_ y} f => by
    have k := unitInv A (eval_comp A (id1 A y) f) (eval A f) (mu_left A f)
      (congrArg (eval A) (id_comp1 A f)) (A.hom2Cat.id_comp₁ _)
      (A.hom2Cat.hcomp_id (eval A (id1 A y)) (eval A f))
    rw [← transport A (id_comp1 A f)] at k
    exact k
  map_rightUnitor := fun {x _} f => by
    have k := unitInv A (eval_comp A f (id1 A x)) (eval A f) (mu_right A f)
      (congrArg (eval A) (comp1_id A f)) (A.hom2Cat.comp₁_id _)
      (A.hom2Cat.hcomp_id (eval A f) (eval A (id1 A x)))
    rw [← transport A (comp1_id A f)] at k
    exact k

#print axioms E

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

