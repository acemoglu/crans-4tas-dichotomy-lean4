import SlideFlat
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

theorem jl {u v : A.Hom a b} (t : A.Hom2 u v) (c : A.Obj) :
    pack (freeWhiskerL2 [c] (j₂ t)) = pack (A.whiskerL2 c t) := by
  rw [left,image_j,sing,pl]
theorem jr {u v : A.Hom a b} (t : A.Hom2 u v) (c : A.Obj) :
    pack (freeWhiskerR2 (j₂ t) [c]) = pack (A.whiskerR2 t c) := by
  rw [right,image_j,← TensorRight.pr,sing]
theorem cellsL (x : A.Obj) {y y' : A.Obj} {v₁ v₂ : A.Hom y y'} (α : A.Hom2 v₁ v₂) :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.whiskerL2 x α)) (tensor x y)) (leftCell x v₁).hom =
      (braided A).vcomp (leftCell x v₂).hom ((braided A).whiskerL₁ (tensor x y') ((braided A).whiskerL2 ((J A).mapObj x) ((J A).mapHom2 α))) := by
  apply inj (A := A)
  exact (eraseR _ (lFlat _ _)).trans ((cutS _).trans ((image_j _).trans
    ((jl α x).symm.trans ((cutT _).symm.trans (eraseL (lFlat x v₂) (freeHcomp (A.id₂ (eval A (tensor x y'))) (freeWhiskerL2 [x] (j₂ α)))).symm))))
theorem cellsR {x x' : A.Obj} {u₁ u₂ : A.Hom x x'} (β : A.Hom2 u₁ u₂) (y : A.Obj) :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.whiskerR2 β y)) (tensor x y)) (rightCell u₁ y).hom =
      (braided A).vcomp (rightCell u₂ y).hom ((braided A).whiskerL₁ (tensor x' y) ((braided A).whiskerR2 ((J A).mapHom2 β) ((J A).mapObj y))) := by
  apply inj (A := A)
  exact (eraseR _ (rFlat _ _)).trans ((cutS _).trans ((image_j _).trans
    ((jr β y).symm.trans ((cutT _).symm.trans (eraseL (rFlat u₂ y) (freeHcomp (A.id₂ (eval A (tensor x' y))) (freeWhiskerR2 (j₂ β) [y]))).symm))))

theorem readInter (u : A.Hom a b) (v : A.Hom c d) :
    pack (freeInter (j u) (j v)) = pack (A.inter u v) := by
  rw [inter]
  refine (eraseL (plainInv _ (quickL (shortL _ _))) _).trans ?_
  refine (eraseR _ (quickL (shortR _ _))).trans ((readCross _ _).trans ?_)
  rw [ej,ej]
  suffices ∀ {a' b' c' d' : A.Obj} (h : a = a') (k : b = b') (m : c = c') (n : d = d'),
      pack (A.inter (reidxA A h k u) (reidxA A m n v)) = pack (A.inter u v) from this _ _ _ _
  intro _ _ _ _ h k m n; cases h; cases k; cases m; cases n; rfl

#print axioms cellsL
#print axioms cellsR
#print axioms readInter

end Include

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
