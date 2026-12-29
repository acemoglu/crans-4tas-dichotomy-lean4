import SlideChart
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}

variable {q : Hom1 A y z} {p : Hom1 A x y} {r : Hom1 A w x}

theorem outR {a b c : A.Obj} {f g : A.Hom a b} {l m n : A.Hom b c}
    (u : A.Hom2 m n) (v : A.Hom2 l m) (t : A.Hom2 f g) :
    H (V (pack u) (pack v)) (pack t) =
    V (H (pack u) (pack t)) (H (pack v) (I f)) := by
  rw [← pv,← ph,← ph,← ph,← pv]
  apply congrArg (pack (A := A))
  exact (congrArg (A.hcomp (A.vcomp u v)) (A.hom2Cat.vcomp_id t).symm).trans
    (A.hom2Cat.interchange u v t (A.id₂ f)).symm

theorem outL {a b c : A.Obj} {f g h : A.Hom a b} {l m : A.Hom b c}
    (u : A.Hom2 l m) (v : A.Hom2 g h) (t : A.Hom2 f g) :
    H (pack u) (V (pack v) (pack t)) =
    V (H (pack u) (pack v)) (H (I l) (pack t)) := by
  rw [← pv,← ph,← ph,← ph,← pv]
  apply congrArg (pack (A := A))
  exact (congrArg (fun d => A.hcomp d (A.vcomp v t)) (A.hom2Cat.vcomp_id u).symm).trans
    (A.hom2Cat.interchange u (A.id₂ l) v t).symm

theorem align (Q : Chart q) (P : Chart p) (R : Chart r) :
    face (join (join Q P) R) = face (join Q (join P R)) := by
  simp only [joinFace]
  unfold face mu
  rw [← ph,← ph]
  rw [outR,outL,ph,ph,ha,va,va]
  exact both rfl (mixed A q p r)

theorem link {P Q R S T U X Y : SetC A}
    (h : Square P Q T U) (e : Q = R) (k : Square R S X Y) :
    Square P S (V X T) (V Y U) := by subst R; exact stack h k

theorem finish {a b c d : A.Hom (foldObj A x) (foldObj A y)}
    {s t : A.Hom2 a b} {P Q U V' X Y : SetC A} (F : IsoA A c d)
    (eb : c = b) (ef : pack (A := A) F.hom = Q)
    (h : Square P Q X U) (k : Square P Q Y V') (e : U = V')
    (ex : pack s = X) (ey : pack t = Y) : s = t := by
  subst U; subst X; subst Y; subst Q
  exact cancelAt F eb (Eq.trans h (Eq.symm k))

theorem crossing (g : Hom1 A x y) (f : Hom1 A i j) :
    Shows (join (base (whiskerR1 A g j)) (base (whiskerL1 A x f)))
      (join (base (whiskerL1 A y f)) (base (whiskerR1 A g i))) (freeInter g f)
      (pack (A.inter (eval A g) (eval A f))) := by
  apply display _ rfl
  rw [simple,simple]
  exact baseSquare g f

#print axioms align
#print axioms crossing

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
