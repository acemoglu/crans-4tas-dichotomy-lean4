import GridResults
import CransDichotomy.FreeAltCrans4Tas

namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

variable {x y z w : A.Obj} {a b c : A.Hom x y} {f g h : A.Hom y z}
  {p q : A.Hom z w}

theorem ha (u : A.Hom2 p q) (v : A.Hom2 f g) (t : A.Hom2 a b) :
    H (H (pack u) (pack v)) (pack t) = H (pack u) (H (pack v) (pack t)) := by
  rw [← ph, ← ph, ← ph, ← ph]
  have k := congrArg (pack (A := A)) (A.hom2Cat.hcomp_assoc u v t)
  exact (vl _ _).symm.trans (k.trans (vr _ _))

theorem viaL (f : A.Hom y z) (v : A.Hom2 b c) (u : A.Hom2 a b) :
    V (H (I f) (pack v)) (H (I f) (pack u)) = H (I f) (V (pack v) (pack u)) := by
  have k := A.hom2Cat.interchange (A.id₂ f) (A.id₂ f) v u
  rw [A.hom2Cat.id_vcomp] at k
  rw [I,← ph,← ph,← pv,← pv,← ph]
  exact congrArg (pack (A := A)) k

theorem viaR (v : A.Hom2 g h) (u : A.Hom2 f g) (a : A.Hom x y) :
    V (H (pack v) (I a)) (H (pack u) (I a)) = H (V (pack v) (pack u)) (I a) := by
  have k := A.hom2Cat.interchange v u (A.id₂ a) (A.id₂ a)
  rw [A.hom2Cat.id_vcomp] at k
  rw [I,← ph,← ph,← pv,← pv,← ph]
  exact congrArg (pack (A := A)) k

theorem commute (v : A.Hom2 f g) (u : A.Hom2 a b) :
    V (H (pack v) (I b)) (H (I f) (pack u)) =
    V (H (I g) (pack u)) (H (pack v) (I a)) := by
  have m := A.hom2Cat.interchange v (A.id₂ f) (A.id₂ b) u
  have n := A.hom2Cat.interchange (A.id₂ g) v u (A.id₂ a)
  rw [A.hom2Cat.id_vcomp,A.hom2Cat.vcomp_id] at m n
  simp only [I,← ph,← pv]
  exact congrArg (pack (A := A)) (m.trans n.symm)


theorem pastR (u : A.Hom2 f g) (b : A.Hom x y) {d : A.Hom x z} (v : A.Hom2 d (A.comp₁ f b)) (t : A.Hom w x) :
    V (H (pack u) (I (A.comp₁ b t))) (H (pack v) (I t)) =
    H (V (H (pack u) (I b)) (pack v)) (I t) := by
  rw [← hh, I, I, ← ha, ← ph u, viaR]

theorem pastL (p : A.Hom y z) (v : A.Hom2 a b) {d : A.Hom x z} (u : A.Hom2 d (A.comp₁ p a)) (t : A.Hom w x) :
    V (H (I p) (H (pack v) (I t))) (H (pack u) (I t)) =
    H (V (H (I p) (pack v)) (pack u)) (I t) := by
  rw [I, I, ← ha, ← ph (A.id₂ p), viaR]

theorem nestL (g : A.Hom y z) (v : A.Hom2 a b) {d : A.Hom x z} (u : A.Hom2 d (A.comp₁ g a)) (p : A.Hom z w) :
    V (H (I (A.comp₁ p g)) (pack v)) (H (I p) (pack u)) =
    H (I p) (V (H (I g) (pack v)) (pack u)) := by
  rw [← hh, I, I, ha, ← ph (A.id₂ g), viaL]

theorem nestR (u : A.Hom2 f g) (a : A.Hom x y) {d : A.Hom x z}
    (v : A.Hom2 d (A.comp₁ f a)) (p : A.Hom z w) :
    V (H (H (I p) (pack u)) (I a)) (H (I p) (pack v)) =
    H (I p) (V (H (pack u) (I a)) (pack v)) := by
  rw [I, I, ha, ← ph u, viaL]

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

