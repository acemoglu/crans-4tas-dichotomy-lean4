import SlideNat
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}


theorem leftId {p : Hom1 A x y} (P : Chart p) :
    face (join (base (id1 A y)) P) = face P := by
  rw [joinFace,mu_left]
  change V (H (I (A.id₁ _)) (pack _)) (I _) = _
  rw [← ph]
  exact (both (hl rfl P.iso.hom) rfl).trans ((pv _ _).symm.trans (vr _ rfl))

theorem rightId {p : Hom1 A x y} (P : Chart p) :
    face (join P (base (id1 A x))) = face P := by
  rw [joinFace,mu_right]
  change V (H (pack _) (I (A.id₁ _))) (I _) = _
  rw [pre_id,← pv]
  exact vr _ rfl

theorem idle {p q : Hom1 A x y} {P : Chart p} {Q : Chart q}
    {u : A.Hom2 (eval A p) (eval A q)} {a b : A.Obj} {f g : A.Hom a b}
    {t : A.Hom2 f g} (h : Shows P Q u (pack t)) (e : face P = face Q)
    (k : A.hom2Cat.IsEqToHom₂ t) (d : p = q) :
    (strict A).IsEqToHom₂ (f := p) (g := q) u := by
  obtain ⟨rfl,rfl⟩ := k
  refine ⟨d,?_⟩
  subst q
  have l := h.square
  unfold Square at l
  rw [← e] at l
  have w := (show V (face P) (pack u) = face P from by
    rw [l]
    have e' := plainAny (u := paint P Q u) (d := f) h
    obtain ⟨d,r⟩ := e'
    change pack (paint P Q u) = I f at h
    change V (I f) _ = _
    rw [← h,r]
    exact (pv _ _).symm.trans (vl d _))
  exact cancel P.iso (w.trans ((pv _ _).symm.trans (vr _ rfl)).symm)


theorem idle₁ (x i : List A.Obj) :
    (strict A).IsEqToHom₂ (f := comp1 A (freeR A x i) (whiskerR1 A (id1 A x) i))
      (g := comp1 A (whiskerL1 A i (id1 A x)) (freeR A x i)) (slide₁ (id1 A x) i).hom := by
  refine idle (step₁ _ _) ?_ (A.move₁_id _ _) ?_
  · unfold src₁ dst₁
    rw [whiskerR1_id,whiskerL1_id,leftId,rightId]
  · rw [whiskerR1_id,whiskerL1_id,id_comp1,comp1_id]

theorem idle₂ (i x : List A.Obj) :
    (strict A).IsEqToHom₂ (f := comp1 A (freeR A i x) (whiskerL1 A i (id1 A x)))
      (g := comp1 A (whiskerR1 A (id1 A x) i) (freeR A i x)) (slide₂ (id1 A x) i).hom := by
  refine idle (step₂ _ _) ?_ (A.move₂_id _ _) ?_
  · unfold src₂ dst₂
    rw [whiskerR1_id,whiskerL1_id,leftId,rightId]
  · rw [whiskerR1_id,whiskerL1_id,id_comp1,comp1_id]

#print axioms idle₁
#print axioms idle₂

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
