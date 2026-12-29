import SlideFrame
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}

def asIso {a b : A.Obj} {f g : A.Hom a b} (s : A.homBicat.Iso2 f g) : IsoA A f g :=
  ⟨s.hom,s.inv,s.inv_hom,s.hom_inv⟩

variable {p q : Hom1 A x y}
def pull (P : Chart p) (Q : Chart q) (s : IsoA A P.dst Q.dst) :=
  isoA_trans A (isoA_trans A P.iso s) (isoA_symm A Q.iso)

theorem realize (P : Chart p) (Q : Chart q) (s : IsoA A P.dst Q.dst) :
    pack (A := A) (paint P Q (pull P Q s).hom) = pack s.hom := by
  apply display _ rfl
  exact sq _ _ _

abbrev src₁ (p : Hom1 A x y) (i : List A.Obj) :=
  join (braid y i) (base (whiskerR1 A p i))
abbrev dst₁ (p : Hom1 A x y) (i : List A.Obj) :=
  join (base (whiskerL1 A i p)) (braid x i)
def mid₁ (p : Hom1 A x y) (i : List A.Obj) : IsoA A (src₁ p i).dst (dst₁ p i).dst :=
  isoA_trans A (isoA_eq A (by
    change A.comp₁ (reidxA A _ _ _) (eval A (whiskerR1 A p i)) = _
    rw [eval_whiskerR,reidxA_comp]))
    (isoA_trans A (isoA_reidx A (foldObj_append A x i).symm (foldObj_append A i y).symm
      (asIso (A.move₁ (eval A p) (foldObj A i)))) (isoA_eq A (by
        change _ = A.comp₁ (eval A (whiskerL1 A i p)) (reidxA A _ _ _)
        rw [eval_whiskerL,reidxA_comp])))
abbrev slide₁ (p : Hom1 A x y) (i : List A.Obj) := pull (src₁ p i) (dst₁ p i) (mid₁ p i)
theorem step₁ (p : Hom1 A x y) (i : List A.Obj) :
    Shows (src₁ p i) (dst₁ p i) (slide₁ p i).hom
      (pack (A := A) (A.move₁ (eval A p) (foldObj A i)).hom) := by
  refine (realize _ _ (mid₁ p i)).trans ?_
  unfold mid₁
  rw [eql,eqr,reP]
  rfl

abbrev src₂ (p : Hom1 A x y) (i : List A.Obj) :=
  join (braid i y) (base (whiskerL1 A i p))
abbrev dst₂ (p : Hom1 A x y) (i : List A.Obj) :=
  join (base (whiskerR1 A p i)) (braid i x)
def mid₂ (p : Hom1 A x y) (i : List A.Obj) : IsoA A (src₂ p i).dst (dst₂ p i).dst :=
  isoA_trans A (isoA_eq A (by
    change A.comp₁ (reidxA A _ _ _) (eval A (whiskerL1 A i p)) = _
    rw [eval_whiskerL,reidxA_comp]))
    (isoA_trans A (isoA_reidx A (foldObj_append A i x).symm (foldObj_append A y i).symm
      (asIso (A.move₂ (foldObj A i) (eval A p)))) (isoA_eq A (by
        change _ = A.comp₁ (eval A (whiskerR1 A p i)) (reidxA A _ _ _)
        rw [eval_whiskerR,reidxA_comp])))
abbrev slide₂ (p : Hom1 A x y) (i : List A.Obj) := pull (src₂ p i) (dst₂ p i) (mid₂ p i)
theorem step₂ (p : Hom1 A x y) (i : List A.Obj) :
    Shows (src₂ p i) (dst₂ p i) (slide₂ p i).hom
      (pack (A := A) (A.move₂ (foldObj A i) (eval A p)).hom) := by
  refine (realize _ _ (mid₂ p i)).trans ?_
  unfold mid₂
  rw [eql,eqr,reP]
  rfl

#print axioms step₁
#print axioms step₂

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
