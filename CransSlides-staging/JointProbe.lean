import CransDichotomy.FreeBraidEval

/-! # Joint separation of actual 2-cells
A probe need not distinguish cells. Separation quantifies over all probes.
No choice of a distinguished probe or of a coordinate index is made. -/
namespace TriDHTT.CransPowers.Coherent.Joint
open Bridge Check Mark
set_option autoImplicit false
local infixr:60 " ⊕ₛ " => Bool.xor
structure Probe (A : BraidedGrayMonoid) (F : Read A) : Prop where
  normal : ∀ x, (F.mapIdHom x).1 = false
  left : ∀ x {y z} (f : A.Hom y z), F.mapHom (A.whiskerL x f) = F.mapHom f
  right : ∀ {y z} (f : A.Hom y z) x, F.mapHom (A.whiskerR f x) = F.mapHom f
  wl : ∀ x {y z} {f g : A.Hom y z} (v : A.Hom2 f g),
    (F.mapHom2 (A.whiskerL2 x v)).1 = (F.mapHom2 v).1
  wr : ∀ {y z} {f g : A.Hom y z} (v : A.Hom2 f g) x,
    (F.mapHom2 (A.whiskerR2 v x)).1 = (F.mapHom2 v).1
  cl : ∀ x {a b c} (g : A.Hom b c) (f : A.Hom a b),
    (F.mapCompHom (A.whiskerL x g) (A.whiskerL x f)).1 = (F.mapCompHom g f).1
  cr : ∀ {a b c} (g : A.Hom b c) (f : A.Hom a b) x,
    (F.mapCompHom (A.whiskerR g x) (A.whiskerR f x)).1 = (F.mapCompHom g f).1
  swap : ∀ {x x' y y'} (u : A.Hom x x') (v : A.Hom y y'),
    ((F.mapHom2 (A.inter u v)).1 ⊕ₛ (F.mapCompHom (A.whiskerR u y') (A.whiskerL x v)).1 ⊕ₛ
      (F.mapCompHom (A.whiskerL x' v) (A.whiskerR u y)).1) = (F.mapHom u && F.mapHom v)

structure Separates (A : BraidedGrayMonoid) : Prop where
  reflect : ∀ {x y} {u v : A.Hom x y} {s t : A.Hom2 u v},
    (∀ (F : Read A), Probe A F → (F.mapHom2 s).1 = (F.mapHom2 t).1) → s = t

variable {A : BraidedGrayMonoid} {F : Read A} {x y : A.Obj}
theorem ofCoordinates (w : Coordinates A F) : Separates A := by
  constructor
  intro _ _ _ _ _ _ h
  exact w.faithful (h F ⟨w.normal,w.left,w.right,w.wl,w.wr,w.cl,w.cr,w.swap⟩)

theorem probeLeft (w : Probe A F) (u : A.Hom x y) :
    (F.mapCompHom (A.id₁ y) u).1 = false := by
  have e : ((F.mapHom2 (A.eqToHom₂ (A.hom2Cat.id_comp₁ u))).1 ⊕ₛ
      (F.mapCompHom (A.id₁ y) u).1 ⊕ₛ (F.mapIdHom y).1 ⊕ₛ false) =
      (SuperGray.homCore.eqToHom₂ (SuperGray.homCore.id_comp₁ (F.mapHom u))).1 :=
    congrArg Subtype.val (F.map_leftUnitor u)
  simpa only [eqSign,w.normal,SuperGray.homCore_eqToHom₂,Bool.xor_false,Bool.false_xor] using e

theorem probeRight (w : Probe A F) (u : A.Hom x y) :
    (F.mapCompHom u (A.id₁ x)).1 = false := by
  have e : ((F.mapHom2 (A.eqToHom₂ (A.hom2Cat.comp₁_id u))).1 ⊕ₛ
      (F.mapCompHom u (A.id₁ x)).1 ⊕ₛ false ⊕ₛ (F.mapIdHom x).1) =
      (SuperGray.homCore.eqToHom₂ (SuperGray.homCore.comp₁_id (F.mapHom u))).1 :=
    congrArg Subtype.val (F.map_rightUnitor u)
  simpa only [eqSign,w.normal,SuperGray.homCore_eqToHom₂,Bool.xor_false,Bool.false_xor] using e

#print axioms ofCoordinates
end TriDHTT.CransPowers.Coherent.Joint

