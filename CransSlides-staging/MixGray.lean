import MixPaste
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

open Cubical
variable (A)

/-- The full one-object Gray category on alternating arrows,
using the original FreeAlt cells, without sign data. -/
abbrev gray : GrayCategory where
  toGrayCore := grayCore A
  inter := fun {_ _ _ _ _ _ _} g f => freeInter g f
  interInv := fun {_ _ _ _ _ _ _} g f => freeInterInv g f
  inter_inv_comp := cross_inv
  inter_comp_inv := inv_cross
  inter_natural := natural
  inter_id_left := by
    intro _ _ _ x _ _ f
    exact Plain.eq (plainV (plainTransport _) (idleL x f)) (plainTransport _)
  inter_id_right g z := Plain.eq (plainV (plainTransport _) (idleR g z)) (plainTransport _)
  inter_comp_left := by
    intro _ _ _ x y m z w g b f
    apply cancelAt (left3 A (whiskerL1 A m f) (whiskerR1 A g z) (whiskerR1 A b z))
      (congrArg (eval A) ((grayCore A).interTgt_comp_left (a := ()) (b := ()) (c := ()) g b f))
    exact (rowSquare g b f).trans
      (both rfl (eraseGrid _ _ (plainTransport _) (plainTransport _) (plainTransport _)).symm)
  inter_comp_right := by
    intro _ _ _ x y z w m g b f
    apply cancelAt (left3 A (whiskerL1 A y b) (whiskerL1 A y f) (whiskerR1 A g z))
      (congrArg (eval A) ((assoc1 A (whiskerL1 A y b) (whiskerL1 A y f)
        (whiskerR1 A g z)).trans ((grayCore A).interTgt_comp_right
          (a := ()) (b := ()) (c := ()) g b f)))
    exact (colSquare g b f).trans
      (both rfl (eraseGrid _ _ (plainTransport _) (plainTransport _) (plainTransport _)).symm)
  inter_whiskerL := by
    intro _ _ _ _ a _ _ _ _ g f
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    exact (leftInter a g f).trans ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)
  inter_whiskerR g f a := by
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    exact (rightInter a g f).trans ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)
  inter_whiskerMid := by
    intro _ _ _ _ _ _ g a _ _ f
    apply inj (A := A)
    refine (eraseL (plainTransport _) _).trans ((padL _ _).trans ?_)
    exact (middleInter a g f).trans ((padR _ _).symm.trans (eraseR _ (plainTransport _)).symm)

abbrev monoid : GrayMonoid := ⟨gray A, ()⟩

def underlyingBiequiv : Biequivalence A.homBicat (monoid A).homBicat := homBiequiv A

#print axioms gray
#print axioms monoid
#print axioms underlyingBiequiv

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

