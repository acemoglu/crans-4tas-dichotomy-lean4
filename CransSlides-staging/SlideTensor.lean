import SlideSharp
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}

variable {a b c d : A.Obj}

def toBicat {f g : A.Hom a b} (e : IsoA A f g) : A.homBicat.Iso2 f g :=
  ⟨e.hom,e.inv,e.inv_hom,e.hom_inv⟩

def PathArrow (f : A.Hom a b) : Prop := ∃ e : a = b, f = A.eqToHom₁ e
theorem pathId (a : A.Obj) : PathArrow (A.id₁ a) := ⟨rfl,rfl⟩
theorem pathEq (e : a = b) : PathArrow (A.eqToHom₁ e) := ⟨e,rfl⟩
theorem pathComp {f : A.Hom a b} {g : A.Hom b c} (l : PathArrow g) (r : PathArrow f) :
    PathArrow (A.comp₁ g f) := by
  obtain ⟨rfl,rfl⟩ := l
  obtain ⟨rfl,rfl⟩ := r
  exact ⟨rfl,A.hom2Cat.id_comp₁ _⟩
theorem pathL (a : A.Obj) {f : A.Hom b c} (h : PathArrow f) :
    PathArrow (A.whiskerL a f) := by
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨rfl,A.G.whiskerL₂_id _ _⟩
theorem pathR {f : A.Hom b c} (h : PathArrow f) (a : A.Obj) :
    PathArrow (A.whiskerR f a) := by
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨rfl,A.G.whiskerR₂_id _ _⟩

def pathIso {f g : A.Hom a b} (l : PathArrow f) (r : PathArrow g) :
    A.homBicat.Iso2 f g :=
  toBicat (isoA_eq A (by obtain ⟨_,rfl⟩ := l; obtain ⟨_,rfl⟩ := r; rfl))

theorem shiftArrow (e : a = c) (s : b = d) (u : A.Hom a b) :
    A.comp₁ (A.eqToHom₁ s) u = A.comp₁ (reidxA A e s u) (A.eqToHom₁ e) := by
  cases e; cases s
  exact (A.hom2Cat.id_comp₁ _).trans (A.hom2Cat.comp₁_id _).symm

abbrev ten (x y : List A.Obj) := A.eqToHom₁ (foldObj_append A x y).symm
abbrev rev (x y : List A.Obj) := A.eqToHom₁ (foldObj_append A x y)
theorem tenL (x : List A.Obj) (v : Hom1 A y z) :
    A.comp₁ (ten x z) (A.whiskerL (foldObj A x) (eval A v)) =
    A.comp₁ (eval A (whiskerL1 A x v)) (ten x y) := by
  rw [eval_whiskerL]; exact shiftArrow _ _ _
theorem tenR (u : Hom1 A y z) (x : List A.Obj) :
    A.comp₁ (ten z x) (A.whiskerR (eval A u) (foldObj A x)) =
    A.comp₁ (eval A (whiskerR1 A u x)) (ten y x) := by
  rw [eval_whiskerR]; exact shiftArrow _ _ _

abbrev padL (x : List A.Obj) (v : Hom1 A y z) := toBicat (isoA_eq A (tenL x v))
abbrev padR (u : Hom1 A y z) (x : List A.Obj) := toBicat (isoA_eq A (tenR u x))

def braidCell (x y : List A.Obj) :
    A.homBicat.Iso2 (A.comp₁ (ten y x) (A.R (foldObj A x) (foldObj A y)))
      (A.comp₁ (eval A (freeR A x y)) (ten x y)) :=
  toBicat (isoA_trans A (isoA_eq A (shiftArrow (foldObj_append A x y).symm
    (foldObj_append A y x).symm (A.R _ _)))
    (isoA_whiskerR₁ A (isoA_symm A (evalR_iso x y)) (ten x y)))

theorem readB (x y : List A.Obj) :
    pack (A := A) (braidCell x y).hom = pack (evalR_iso (A := A) x y).inv :=
  (vr _ _).trans (hr _ _)

#print axioms braidCell
#print axioms readB

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
