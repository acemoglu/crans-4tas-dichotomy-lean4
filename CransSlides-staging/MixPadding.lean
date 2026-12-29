import MixInter
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

namespace Cubical
variable {x y z w : List A.Obj} {i j k l : A.Obj}

theorem congrConj {a b c d : A.Hom i j} {f g h r : A.Hom k l}
    {p : IsoA A a b} {q : IsoA A c d} {s : IsoA A f g} {t : IsoA A h r}
    {u : A.Hom2 b d} {v : A.Hom2 g r}
    (hp : pack (A := A) p.hom = pack s.hom) (hq : pack (A := A) q.hom = pack t.hom)
    (e : pack u = pack v) : pack (conj p q u) = pack (conj s t v) := by
  rw [conj_image,conj_image,inverse _ _ hq,hp,e]

theorem shiftMu {x' y' z' : List A.Obj} (a : x = x') (b : y = y') (c : z = z')
    (g : Hom1 A y z) (f : Hom1 A x y) :
    mu A (reidx1 A b c g) (reidx1 A a b f) = mu A g f := by cases a; cases b; cases c; rfl

theorem shiftInter {p q : A.Obj} (a : i = p) (b : j = q)
    (g : A.Hom i j) (f : A.Hom k l) :
    pack (A.inter (reidxA A a b g) f) = pack (A.inter g f) := by cases a; cases b; rfl

theorem cellConj (s : Side) (a : List A.Obj) {b c d e : A.Hom i j}
    (p : IsoA A b c) (q : IsoA A d e) (u : A.Hom2 c e) :
    s.cell a (conj p q u) = conj (s.actIso a p) (s.actIso a q) (s.cell a u) := by
  unfold conj
  rw [Side.sv,Side.sv]; rfl

theorem cellCross (s : Side) (a : List A.Obj) (g : Hom1 A x y) (f : Hom1 A z w) :
    pack (s.cell a (cross g f)) = pack (s.cell a (A.inter (eval A g) (eval A f))) := by
  have e := readCross g f
  have aux : ∀ {i j k l : A.Obj} {b c : A.Hom i j} {d r : A.Hom k l}
      {u : A.Hom2 b c} {v : A.Hom2 d r}, pack u = pack v → pack (s.cell a u) = pack (s.cell a v) := by
    intro i j k l b c d r u v h
    have m : pack v (.of u) := h ▸ (show pack u (.of u) from rfl)
    change Box.of u = Box.of v at m
    cases m; rfl
  exact aux e

theorem leftInter (a : List A.Obj) (g : Hom1 A x y) (f : Hom1 A z w) :
    pack (freeInter (whiskerL1 A a g) f) = pack (freeWhiskerL2 a (freeInter g f)) := by
  refine Eq.trans ?_ (Side.left.imageTwo a (freeInter g f)).symm
  rw [inter,inter,cellConj]
  apply congrConj
  · change mu A (whiskerR1 A (whiskerL1 A a g) w) (whiskerL1 A (a ++ x) f) = _
    rw [whisker_mid1,whiskerL1_append,shiftMu]
    exact Side.left.tensor_mu a _ _
  · change mu A (whiskerL1 A (a ++ y) f) (whiskerR1 A (whiskerL1 A a g) z) = _
    rw [whisker_mid1,whiskerL1_append,shiftMu]
    exact Side.left.tensor_mu a _ _
  · rw [readCross,cellCross,eval_whiskerL,shiftInter]
    have k := congrArg (pack (A := A)) (A.G.inter_whiskerL (foldObj A a) (eval A g) (eval A f))
    exact (hl _ _).symm.trans ((vl _ _).symm.trans (k.trans ((vr _ _).trans (hr _ _))))

theorem rightInter (a : List A.Obj) (g : Hom1 A x y) (f : Hom1 A z w) :
    pack (freeWhiskerR2 (freeInter g f) a) = pack (freeInter g (whiskerR1 A f a)) := by
  refine (Side.right.imageTwo a (freeInter g f)).trans ?_
  rw [inter,inter,cellConj]
  apply congrConj
  · refine (Side.right.tensor_mu a _ _).symm.trans ?_
    change mu A (whiskerR1 A (whiskerR1 A g w) a) (whiskerR1 A (whiskerL1 A x f) a) = _
    rw [whiskerR1_append,whisker_mid1,shiftMu]
  · refine (Side.right.tensor_mu a _ _).symm.trans ?_
    change mu A (whiskerR1 A (whiskerL1 A y f) a) (whiskerR1 A (whiskerR1 A g z) a) = _
    rw [whiskerR1_append,whisker_mid1,shiftMu]
  · rw [readCross,cellCross,eval_whiskerR,TensorRight.reInter,TensorRight.wi]
    exact TensorRight.pr _ _

theorem middleInter (a : List A.Obj) (g : Hom1 A x y) (f : Hom1 A z w) :
    pack (freeInter (whiskerR1 A g a) f) = pack (freeInter g (whiskerL1 A a f)) := by
  rw [inter,inter]
  apply congrConj
  · change mu A (whiskerR1 A (whiskerR1 A g a) w) (whiskerL1 A (x ++ a) f) = _
    rw [whiskerR1_append,whiskerL1_append,shiftMu]
  · change mu A (whiskerL1 A (y ++ a) f) (whiskerR1 A (whiskerR1 A g a) z) = _
    rw [whiskerR1_append,whiskerL1_append,shiftMu]
  · rw [readCross,readCross,eval_whiskerR,eval_whiskerL,shiftInter,TensorRight.reInter]
    have k := congrArg (pack (A := A)) (A.G.inter_whiskerMid (eval A g) (foldObj A a) (eval A f))
    exact (hl _ _).symm.trans ((vl _ _).symm.trans (k.trans ((vr _ _).trans (hr _ _))))

#print axioms leftInter
#print axioms rightInter
#print axioms middleInter


end Cubical

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

