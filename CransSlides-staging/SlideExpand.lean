import SlideIdle
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}

variable {p : Hom1 A x y} {q : Hom1 A y z} {r : Hom1 A w x}

theorem divideL {a b c : A.Obj} {f g : A.Hom a b} {l m : A.Hom b c}
    (u : A.Hom2 l m) (t : A.Hom2 f g) :
    H (pack u) (pack t) = V (H (I m) (pack t)) (H (pack u) (I f)) := by
  rw [← ph,← ph,← ph,← pv]
  apply congrArg (pack (A := A))
  refine Eq.trans ?_ (A.hom2Cat.interchange (A.id₂ m) u t (A.id₂ f)).symm
  rw [A.hom2Cat.id_vcomp,A.hom2Cat.vcomp_id]
theorem divideR {a b c : A.Obj} {f g : A.Hom a b} {l m : A.Hom b c}
    (u : A.Hom2 l m) (t : A.Hom2 f g) :
    H (pack u) (pack t) = V (H (pack u) (I g)) (H (I l) (pack t)) := by
  rw [← ph,← ph,← ph,← pv]
  apply congrArg (pack (A := A))
  refine Eq.trans ?_ (A.hom2Cat.interchange u (A.id₂ l) (A.id₂ g) t).symm
  rw [A.hom2Cat.id_vcomp,A.hom2Cat.vcomp_id]

theorem expandL (Q : Chart q) (p : Hom1 A x y) (r : Hom1 A w x) :
    face (join Q (join (base p) (base r))) =
    V (H (I Q.dst) (mu A p r)) (face (join Q (base (comp1 A p r)))) := by
  rw [joinFace,simple,joinFace]
  exact (both (divideL Q.iso.hom (eval_comp A p r).hom) rfl).trans (va _ _ _)

theorem expandR (q : Hom1 A y z) (p : Hom1 A x y) (R : Chart r) :
    face (join (join (base q) (base p)) R) =
    V (H (mu A q p) (I R.dst)) (face (join (base (comp1 A q p)) R)) := by
  rw [joinFace,simple,joinFace]
  exact (both (divideR (eval_comp A q p).hom R.iso.hom) rfl).trans (va _ _ _)


end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
