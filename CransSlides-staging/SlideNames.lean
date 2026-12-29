import SlideLift
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

theorem over {f : A.Hom a b} (e : b = c) : I (A.comp₁ (A.eqToHom₁ e) f) = I f :=
  (hh _ _).symm.trans ((ph _ _).symm.trans (hl e _))
theorem under {f : A.Hom a b} (e : c = a) : I (A.comp₁ f (A.eqToHom₁ e)) = I f :=
  (hh _ _).symm.trans ((ph _ _).symm.trans (hr _ e))

theorem leftEq (a : A.Obj) (v : A.Hom b c) :
    eval A (comp1 A (tensor a c) (whiskerL1 A [a] (j v))) =
    eval A (comp1 A (j (A.whiskerL a v)) (tensor a b)) := by
  apply sameArrow
  rw [cleanValue (cleanL _ _),cleanValue (cleanR _ _)]
  rw [value,value,over,under,nameJ,nameL]
theorem rightEq (u : A.Hom a b) (c : A.Obj) :
    eval A (comp1 A (tensor b c) (whiskerR1 A (j u) [c])) =
    eval A (comp1 A (j (A.whiskerR u c)) (tensor a c)) := by
  apply sameArrow
  rw [cleanValue (cleanL _ _),cleanValue (cleanR _ _)]
  rw [value,value,over,under,nameJ,nameR]

abbrev l (a : A.Obj) (v : A.Hom b c) := iso (isoA_eq A (leftEq a v))
abbrev r (u : A.Hom a b) (c : A.Obj) := iso (isoA_eq A (rightEq u c))

theorem braidName (a b : A.Obj) :
    A.comp₁ (eval A (tensor b a)) (braid [a] [b]).dst =
    eval A (comp1 A (j (A.R a b)) (tensor a b)) := by
  apply sameArrow
  rw [cleanValue (cleanR _ _)]
  unfold tensor
  rw [value,value,over,under,nameJ,dest,sing,sing]

def bridge (a b : A.Obj) : IsoA A
    (eval A (comp1 A (tensor b a) (freeR A [a] [b])))
    (eval A (comp1 A (j (A.R a b)) (tensor a b))) :=
  isoA_trans A (isoA_eq A (cleanValue (cleanL _ _)))
    (isoA_trans A (isoA_whiskerL₁ A (eval A (tensor b a)) (evalR_iso [a] [b]))
      (isoA_eq A (braidName a b)))
abbrev cmp (a b : A.Obj) := iso (bridge a b)
theorem cmpImage (a b : A.Obj) :
    pack (A := A) (cmp a b).hom = face (braid [a] [b]) := by
  change pack (A := A) (bridge a b).hom = _
  unfold bridge tensor
  erw [eql,eqr,value]
  exact hl _ _

#print axioms cmp
#print axioms cmpImage

end Include

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide
