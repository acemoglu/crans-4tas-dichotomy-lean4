import SlidePaths
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

abbrev leftCell (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') :
    (braided A).homBicat.Iso2
      ((braided A).comp₁ (tensor x y') ((braided A).whiskerL ((J A).mapObj x) ((J A).mapHom v)))
      ((braided A).comp₁ ((J A).mapHom (A.whiskerL x v)) (tensor x y)) := l x v
abbrev rightCell {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj) :
    (braided A).homBicat.Iso2
      ((braided A).comp₁ (tensor x' y) ((braided A).whiskerR ((J A).mapHom u) ((J A).mapObj y)))
      ((braided A).comp₁ ((J A).mapHom (A.whiskerR u y)) (tensor x y)) := r u y
abbrev braidCmp (x y : A.Obj) :
    (braided A).homBicat.Iso2
      ((braided A).comp₁ (tensor y x) ((braided A).R ((J A).mapObj x) ((J A).mapObj y)))
      ((braided A).comp₁ ((J A).mapHom (A.R x y)) (tensor x y)) := cmp x y

theorem lFlat (a : A.Obj) (v : A.Hom b c) : Plain (A := A) (leftCell a v).hom := plainEq _
theorem rFlat (u : A.Hom a b) (c : A.Obj) : Plain (A := A) (rightCell u c).hom := plainEq _

theorem leftFlat {p q : Hom1 A x y} {u : A.Hom2 (eval A p) (eval A q)} (i : List A.Obj)
    (h : Plain u) : Plain (freeWhiskerL2 i u) := by
  obtain ⟨d,rfl⟩ := h
  refine plainAny (d := A.whiskerL (foldObj A i) (eval A p)) ((left _ _).trans ?_)
  exact (congrArg (L (foldObj A i)) (identity d)).trans (L_I _ _)
theorem rightFlat {p q : Hom1 A x y} {u : A.Hom2 (eval A p) (eval A q)} (i : List A.Obj)
    (h : Plain u) : Plain (freeWhiskerR2 u i) := by
  obtain ⟨d,rfl⟩ := h
  refine plainAny (d := A.whiskerR (eval A p) (foldObj A i)) ((imageR i _).trans ?_)
  suffices ∀ {f g : A.Hom (foldObj A x) (foldObj A y)} (e : f = g),
      pack (A.whiskerR2 (A.eqToHom₂ e) (foldObj A i)) = I (A.whiskerR f (foldObj A i)) from this d
  intro f g e; cases e; exact congrArg (pack (A := A)) (A.G.whiskerR₃_id _ _)

macro "incl_flat" : tactic =>
  `(tactic| (repeat' first
    | apply lFlat
    | apply rFlat
    | apply plainB
    | apply plainJ
    | apply plainId
    | apply jiPlain
    | apply jcPlain
    | apply plainEq
    | apply leftFlat
    | apply rightFlat
    | apply plainF
    | apply cleanL
    | apply cleanR
    | apply clean_idL
    | apply clean_idR
    | apply clean_end
    | apply clean_post
    | apply clean_pre
    | exact quickL (shortL _ _)
    | exact quickL (shortR _ _)
    | exact quickR (shortL _ _)
    | exact quickR (shortR _ _)
    | apply plainV))

theorem idL (x y : A.Obj) :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.eqToHom₂ (A.G.whiskerL₂_id x y))) (tensor x y))
      ((braided A).vcomp (leftCell x (A.id₁ y)).hom
        ((braided A).whiskerL₁ (tensor x y)
          ((braided A).vcomp ((braided A).whiskerL2 ((J A).mapObj x) ((J A).mapIdHom y))
            ((braided A).eqToHom₂ ((braided A).G.whiskerL₂_id ((J A).mapObj x) ((J A).mapObj y)).symm)))) =
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapIdHom (A.tensor x y)) (tensor x y))
      ((braided A).eqToHom₂ (((braided A).hom2Cat.comp₁_id _).trans ((braided A).hom2Cat.id_comp₁ _).symm)) := by
  apply Plain.eq (A := A) <;> incl_flat
#print axioms idL

theorem idR (x y : A.Obj) :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.eqToHom₂ (A.G.whiskerR₂_id x y))) (tensor x y))
      ((braided A).vcomp (rightCell (A.id₁ x) y).hom
        ((braided A).whiskerL₁ (tensor x y)
          ((braided A).vcomp ((braided A).whiskerR2 ((J A).mapIdHom x) ((J A).mapObj y))
            ((braided A).eqToHom₂ ((braided A).G.whiskerR₂_id ((J A).mapObj x) ((J A).mapObj y)).symm)))) =
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapIdHom (A.tensor x y)) (tensor x y))
      ((braided A).eqToHom₂ (((braided A).hom2Cat.comp₁_id _).trans ((braided A).hom2Cat.id_comp₁ _).symm)) := by
  apply Plain.eq (A := A) <;> incl_flat
#print axioms idR

theorem compL (x : A.Obj) {a b d : A.Obj} (g : A.Hom b d) (f : A.Hom a b) :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.eqToHom₂ (A.G.whiskerL₂_comp x g f))) (tensor x a))
      ((braided A).vcomp (leftCell x (A.comp₁ g f)).hom
        ((braided A).vcomp ((braided A).whiskerL₁ (tensor x d) ((braided A).whiskerL2 ((J A).mapObj x) ((J A).mapCompHom g f)))
          ((braided A).whiskerL₁ (tensor x d) ((braided A).eqToHom₂ ((braided A).G.whiskerL₂_comp ((J A).mapObj x) ((J A).mapHom g) ((J A).mapHom f)).symm)))) =
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.whiskerL x g) (A.whiskerL x f)) (tensor x a))
      ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
        ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.whiskerL x g)) (leftCell x f).hom)
          ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
            ((braided A).vcomp ((braided A).whiskerR₁ (leftCell x g).hom ((braided A).whiskerL ((J A).mapObj x) ((J A).mapHom f)))
              ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm))))) := by
  apply Plain.eq (A := A) <;> incl_flat
#print axioms compL

theorem compR {a b d : A.Obj} (g : A.Hom b d) (f : A.Hom a b) (x : A.Obj) :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.eqToHom₂ (A.G.whiskerR₂_comp g f x))) (tensor a x))
      ((braided A).vcomp (rightCell (A.comp₁ g f) x).hom
        ((braided A).vcomp ((braided A).whiskerL₁ (tensor d x) ((braided A).whiskerR2 ((J A).mapCompHom g f) ((J A).mapObj x)))
          ((braided A).whiskerL₁ (tensor d x) ((braided A).eqToHom₂ ((braided A).G.whiskerR₂_comp ((J A).mapHom g) ((J A).mapHom f) ((J A).mapObj x)).symm)))) =
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.whiskerR g x) (A.whiskerR f x)) (tensor a x))
      ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
        ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.whiskerR g x)) (rightCell f x).hom)
          ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
            ((braided A).vcomp ((braided A).whiskerR₁ (rightCell g x).hom ((braided A).whiskerR ((J A).mapHom f) ((J A).mapObj x)))
              ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm))))) := by
  apply Plain.eq (A := A) <;> incl_flat
#print axioms compR

end Include

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
