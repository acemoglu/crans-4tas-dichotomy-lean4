import SlideSquare
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

theorem faceClean {q : Hom1 A y z} {p : Hom1 A x y}
    (Q : Chart q) (P : Chart p) (h : Clean q p) :
    face (join Q P) = H (face Q) (face P) :=
  (eraseR _ h).trans (ph _ _)

theorem front (a b : A.Obj) {p : Hom1 A x ([a] ++ [b])} (h : Short p) :
    pack (freeHcomp (braidCmp a b).hom (A.id₂ (eval A p))) =
    face (join (braid [a] [b]) (base p)) := by
  refine (clearH (quickR h) (quickR h) _ _).trans ?_
  rw [faceClean _ _ (quickR h)]
  exact congrArg (fun u => H u (I (eval A p))) (cmpImage a b)

theorem rear (a b : A.Obj) {p : Hom1 A ([b] ++ [a]) x} (h : Short p)
    (v : A.Hom (A.tensor b a) c) (k : I (eval A p) = I v) :
    pack (freeHcomp (A.id₂ (eval A (j v))) (braidCmp a b).hom) =
    face (join (base p) (braid [a] [b])) := by
  refine (clearH (cleanL _ _) (cleanL _ _) _ _).trans ?_
  rw [faceClean _ _ (quickL h)]
  change H (I (eval A (j v))) _ = H (I (eval A p)) _
  rw [k,nameJ]
  exact congrArg (H (I v)) (cmpImage _ _)

theorem single₁ (u : A.Hom a b) (c : A.Obj) :
    pack (A := A) (A.move₁ (eval A (j u)) (foldObj A [c])).hom =
      pack (A := A) (A.move₁ u c).hom := by
  rw [ej,sing c]
  suffices ∀ {x y : A.Obj} (p : a = x) (q : b = y),
      pack (A := A) (A.move₁ (reidxA A p q u) c).hom = pack (A := A) (A.move₁ u c).hom from this _ _
  intro _ _ p q; cases p; cases q; rfl
theorem single₂ (a : A.Obj) (v : A.Hom b c) :
    pack (A := A) (A.move₂ (foldObj A [a]) (eval A (j v))).hom =
      pack (A := A) (A.move₂ a v).hom := by
  rw [ej,sing]
  suffices ∀ {x y : A.Obj} (p : b = x) (q : c = y),
      pack (A := A) (A.move₂ a (reidxA A p q v)).hom = pack (A := A) (A.move₂ a v).hom from this _ _
  intro _ _ p q; cases p; cases q; rfl

end Include

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
