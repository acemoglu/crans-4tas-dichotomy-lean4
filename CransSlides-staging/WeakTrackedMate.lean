import WeakTrackedAssoc

/-!
# Cancellation, and squares for a chosen adjoint inverse

A represented cell is determined by the source cell that represents it. The square
built by `reflect` is represented by the cell that it was built from. For the inverse
of an equivalence, the unit and the counit are represented by identity cells.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Tracked
open Bridge Pasting Frames Replace
open Raw (SetC Box V H L pack I inj pv ph pl)
set_option autoImplicit false

section Cancel
variable {M : GrayMonoid} {x y z : M.Obj} {p : M.Hom x y} (e : BicatAdjEquiv M.homBicat p)

theorem unitPair : M.vcomp (e.unitInv : M.Hom2 _ _) e.unitHom = M.id₂ (M.id₁ x) := e.unit_inv_hom
theorem counitPair : M.vcomp (e.counitHom : M.Hom2 _ _) e.counitInv = M.id₂ (M.id₁ y) :=
  e.counit_hom_inv
theorem unitPair' : M.vcomp (e.unitHom : M.Hom2 _ _) e.unitInv = M.id₂ (M.comp₁ e.inv p) :=
  e.unit_hom_inv
theorem counitPair' : M.vcomp (e.counitInv : M.Hom2 _ _) e.counitHom = M.id₂ (M.comp₁ p e.inv) :=
  e.counit_inv_hom

include e in
theorem cancelOnL {u v : M.Hom z x} {s t : M.Hom2 u v}
    (h : M.hcomp (M.id₂ p) s = M.hcomp (M.id₂ p) t) : s = t := by
  have k : ∀ r : M.Hom2 u v, pack r = V (W Ctx.one (pack (e.unitInv : M.Hom2 _ _)) (Ctx.arr v))
      (V (W (Ctx.arr e.inv) (pack (M.hcomp (M.id₂ p) r)) Ctx.one)
        (W Ctx.one (pack (e.unitHom : M.Hom2 _ _)) (Ctx.arr u))) := fun r => by
    slide
  exact inj ((k s).trans ((congrArg (fun q => V (W Ctx.one (pack (e.unitInv : M.Hom2 _ _)) (Ctx.arr v))
      (V (W (Ctx.arr e.inv) (pack q) Ctx.one)
        (W Ctx.one (pack (e.unitHom : M.Hom2 _ _)) (Ctx.arr u)))) h).trans (k t).symm))

include e in
theorem cancelOnR {u v : M.Hom y z} {s t : M.Hom2 u v}
    (h : M.hcomp s (M.id₂ p) = M.hcomp t (M.id₂ p)) : s = t := by
  have k : ∀ r : M.Hom2 u v, pack r = V (W (Ctx.arr v) (pack (e.counitHom : M.Hom2 _ _)) Ctx.one)
      (V (W Ctx.one (pack (M.hcomp r (M.id₂ p))) (Ctx.arr e.inv))
        (W (Ctx.arr u) (pack (e.counitInv : M.Hom2 _ _)) Ctx.one)) := fun r => by
    slide
  exact inj ((k s).trans ((congrArg (fun q => V (W (Ctx.arr v) (pack (e.counitHom : M.Hom2 _ _)) Ctx.one)
      (V (W Ctx.one (pack q) (Ctx.arr e.inv))
        (W (Ctx.arr u) (pack (e.counitInv : M.Hom2 _ _)) Ctx.one))) h).trans (k t).symm))

/-- The triangle identity, solved for the whiskered unit. -/
theorem unitOn : M.hcomp (M.id₂ p) (e.unitHom : M.Hom2 _ _) =
    M.vcomp (M.eqToHom₂ (by path_eq)) (M.vcomp (M.hcomp (e.counitInv : M.Hom2 _ _) (M.id₂ p))
      (M.eqToHom₂ (by path_eq : M.comp₁ p (M.id₁ x) = M.comp₁ (M.id₁ y) p))) := by
  have k := congrArg (fun r : M.Hom2 p p => M.vcomp (M.hcomp (e.counitInv : M.Hom2 _ _) (M.id₂ p))
    (M.vcomp (M.homBicat.leftUnitorInv p) r)) e.triL
  slide [k]
theorem unitInvOn : M.hcomp (M.id₂ p) (e.unitInv : M.Hom2 _ _) =
    M.vcomp (M.eqToHom₂ (by path_eq)) (M.vcomp (M.hcomp (e.counitHom : M.Hom2 _ _) (M.id₂ p))
      (M.eqToHom₂ (by path_eq : M.comp₁ p (M.comp₁ e.inv p) = M.comp₁ (M.comp₁ p e.inv) p))) := by
  have k := congrArg (fun r : M.Hom2 p p => M.vcomp r (M.vcomp (M.homBicat.rightUnitorHom p)
    (M.hcomp (M.id₂ p) (e.unitInv : M.Hom2 _ _)))) e.triL
  slide [k]

theorem cancelL_spec {a b : M.Hom z x}
    (i : M.homBicat.Iso2 (M.comp₁ p a) (M.comp₁ p b)) :
    M.hcomp (M.id₂ p) ((cancelL e i).hom : M.Hom2 _ _) = (i.hom : M.Hom2 _ _) := by
  have h₁ : W (Ctx.arr p) (pack (e.unitInv : M.Hom2 _ _)) (Ctx.arr b) =
      W Ctx.one (pack (e.counitHom : M.Hom2 _ _)) (Ctx.arr p ⋄ Ctx.arr b) := by
    slide [unitInvOn e]
  have h₂ : W (Ctx.arr p) (pack (e.unitHom : M.Hom2 _ _)) (Ctx.arr a) =
      W Ctx.one (pack (e.counitInv : M.Hom2 _ _)) (Ctx.arr p ⋄ Ctx.arr a) := by
    slide [unitOn e]
  have k : pack (M.hcomp (M.id₂ p) ((cancelL e i).hom : M.Hom2 _ _)) =
      V (W (Ctx.arr p) (pack (e.unitInv : M.Hom2 _ _)) (Ctx.arr b))
        (V (W (Ctx.arr p ⋄ Ctx.arr e.inv) (pack (i.hom : M.Hom2 _ _)) Ctx.one)
          (W (Ctx.arr p) (pack (e.unitHom : M.Hom2 _ _)) (Ctx.arr a))) := by
    slide using Frames.cancelL, Frames.contract
  rw [h₁, h₂] at k
  refine inj (k.trans ?_)
  slide
/-- Move a unit across an equivalence, where it becomes a counit. -/
theorem W_unitOn (l r : Ctx M) : W (l ⋄ Ctx.arr p) (pack (e.unitHom : M.Hom2 _ _)) r =
    W l (pack (e.counitInv : M.Hom2 _ _)) (Ctx.arr p ⋄ r) := by
  have h : W (Ctx.arr p) (pack (e.unitHom : M.Hom2 _ _)) Ctx.one =
      W Ctx.one (pack (e.counitInv : M.Hom2 _ _)) (Ctx.arr p) := by slide [unitOn e]
  have k := set_in h l r
  rwa [W_W, W_W, Ctx.one_comp, Ctx.comp_one] at k
theorem W_unitInvOn (l r : Ctx M) : W (l ⋄ Ctx.arr p) (pack (e.unitInv : M.Hom2 _ _)) r =
    W l (pack (e.counitHom : M.Hom2 _ _)) (Ctx.arr p ⋄ r) := by
  have h : W (Ctx.arr p) (pack (e.unitInv : M.Hom2 _ _)) Ctx.one =
      W Ctx.one (pack (e.counitHom : M.Hom2 _ _)) (Ctx.arr p) := by slide [unitInvOn e]
  have k := set_in h l r
  rwa [W_W, W_W, Ctx.one_comp, Ctx.comp_one] at k
end Cancel

section Unique
variable {B : Bicategory} {M : GrayMonoid} {F : Pseudofunctor B M.homBicat} {x y z w : M.Obj}
  {a : Frame F x} {b : Frame F y} {c : Frame F z}

theorem Tr.unique {u v : B.Hom a.obj b.obj} {f g : M.Hom x y} {i : Shows a b u f}
    {j : Shows a b v g} {k : B.Hom2 u v} {s t : M.Hom2 f g} (h : Tr i j k s) (h' : Tr i j k t) :
    s = t := by
  refine cancelOnL b.adj ?_
  have e : M.vcomp j.hom (M.hcomp (M.id₂ b.arr) s) = M.vcomp j.hom (M.hcomp (M.id₂ b.arr) t) :=
    (h : _ = _).symm.trans h'
  have e' := congrArg (M.vcomp (j.inv : M.Hom2 _ _)) e
  slide [e']

/-- `reflect` builds the cell that is represented by a given source cell. -/
theorem Tr.reflect {u v : B.Hom a.obj b.obj} {f g : M.Hom x y} (i : Shows a b u f)
    (j : Shows a b v g) (k : B.Iso2 u v) : Tr i j k.hom (Frames.reflect i j k).hom := by
  unfold Tr
  have e := cancelL_spec b.adj (chain i (chain (preI (send F k) _) (flip j)))
  refine Eq.trans ?_ (congrArg (M.vcomp (j.hom : M.Hom2 _ _)) e).symm
  slide
end Unique
end TriDHTT.CransPowers.Adjoint.Transport.Tracked
