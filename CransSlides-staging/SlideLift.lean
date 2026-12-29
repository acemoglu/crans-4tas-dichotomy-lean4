import SlideResolution
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}


theorem pair (a b : A.Obj) : foldObj A ([a] ++ [b]) = foldObj A [A.tensor a b] :=
  by rw [foldObj_append,sing,sing,sing]
abbrev tensor (a b : A.Obj) : Hom1 A ([a] ++ [b]) [A.tensor a b] := lift (A.eqToHom₁ (pair a b))
abbrev tensorInv (a b : A.Obj) : Hom1 A [A.tensor a b] ([a] ++ [b]) := lift (A.eqToHom₁ (pair a b).symm)
abbrev unit (A : BraidedGrayMonoid) : Hom1 A [] [A.unit] := lift (A.eqToHom₁ (sing A.unit).symm)
abbrev unitInv (A : BraidedGrayMonoid) : Hom1 A [A.unit] [] := lift (A.eqToHom₁ (sing A.unit))

theorem cutT {p q : Hom1 A x ([a] ++ [b])} (v : A.Hom2 (eval A p) (eval A q)) :
    pack (freeHcomp (A.id₂ (eval A (tensor a b))) v) = pack v :=
  cutL _ _ (value _) (cleanL _ _) (cleanL _ _) _
theorem cutS {p q : Hom1 A [A.tensor a b] x} (v : A.Hom2 (eval A p) (eval A q)) :
    pack (freeHcomp v (A.id₂ (eval A (tensor a b)))) = pack v :=
  cutR _ _ (value _) (cleanR _ _) (cleanR _ _) _

def Short (p : Hom1 A x y) := ∃ f, p = lift f
theorem shortL (x : List A.Obj) (f : A.Hom a b) : Short (whiskerL1 A x (j f)) := by
  unfold j lift
  rw [whiskerL1,braid_whiskerL_id,whiskerL1_id]
  exact ⟨_,rfl⟩
theorem shortR (f : A.Hom a b) (x : List A.Obj) : Short (whiskerR1 A (j f) x) := by
  unfold j lift
  rw [whiskerR1,braid_whiskerR_id,whiskerR1_id]
  exact ⟨_,rfl⟩
theorem quickL {p : Hom1 A y z} {q : Hom1 A x y} (h : Short p) : Clean p q := by
  obtain ⟨_,rfl⟩ := h
  exact cleanL _ _
theorem quickR {p : Hom1 A y z} {q : Hom1 A x y} (h : Short q) : Clean p q := by
  obtain ⟨_,rfl⟩ := h
  exact cleanR _ _

theorem cleanValue {p : Hom1 A y z} {q : Hom1 A x y} (h : Clean p q) :
    eval A (comp1 A p q) = A.comp₁ (eval A p) (eval A q) := by obtain ⟨e,_⟩ := h; exact e

theorem sameArrow {u v : A.Hom a b} (h : I u = I v) : u = v := by
  have k : I v (.of (A.id₂ u)) := h ▸ (show I u (.of _) from rfl)
  change Box.of (A := A) (A.id₂ u) = Box.of (A.id₂ v) at k
  cases k; rfl

theorem nameJ (f : A.Hom a b) : I (eval A (j f)) = I f := by rw [ej,reI]
theorem nameL (a : A.Obj) (v : A.Hom b c) :
    I (eval A (whiskerL1 A [a] (j v))) = I (A.whiskerL a v) := by
  rw [eval_whiskerL,reI,← L_I,nameJ,sing,L_I]
theorem nameR (u : A.Hom a b) (c : A.Obj) :
    I (eval A (whiskerR1 A (j u) [c])) = I (A.whiskerR u c) := by
  rw [eval_whiskerR,reI,ej]
  suffices ∀ {a' b' c' : A.Obj} (h : a = a') (k : b = b') (s : c' = c),
      I (A.whiskerR (reidxA A h k u) c') = I (A.whiskerR u c) from this _ _ (sing _)
  intro _ _ _ h k s; cases h; cases k; cases s; rfl

end Include

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
