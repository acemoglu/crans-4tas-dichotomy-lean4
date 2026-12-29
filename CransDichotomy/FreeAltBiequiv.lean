import CransDichotomy.FreeAltCrans4Tas
import CransDichotomy.WordOddChoice

/-!
# Choice-Free Braided Monoidal Biequivalence `A ≃ FreeAlt(A)`

For **every** braided Gray-monoid `A : BraidedGrayMonoid` with faithful Koszul
readout `F : Read A` satisfying `w : Laws A F`, we construct an **unconditional,
choice-free** braided monoidal biequivalence

  `freeAlt_braided_biequiv w : StandardBraidedMonoidalBiequiv A (freeAltCrans4Tas w).toBraidedGrayMonoid`

with:
- **ZERO** `Split` assumption,
- **ZERO** `Compatible` assumption,
- **ZERO** `Decidable` / `Enumerable` assumption,
- **ZERO** `Classical.choice`, `sorry`, `admit`, or `native_decide` (axioms strictly `⊆ [propext, Quot.sound]`).

As an explicit headline corollary, `odd_gate_resolved (P : Prop)` instantiates this
on the exact `OddChoice.odd (TestMonoid.gate P)` model for which `OddChoice.odd_gate`
proved `Nonempty (A_P ≃ W(A_P)) ↔ P ∨ ¬ P` in the rigid-quotient model `W`, showing
constructively that the choice / `LEM` / `LPO` obstruction is completely eliminated
by passing to the representative-preserving sharp Crans 4-tas `FreeAlt(A)`.
-/

namespace TriDHTT.CransPowers.Coherent.FreeAltBiequiv
open Bridge Check Mark Reduction.Resolution Label FreeBraid FreeAlt
set_option autoImplicit false
set_option linter.unusedSimpArgs false
local infixr:60 " ⊕ₛ " => Bool.xor

abbrev BModel {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F) : BraidedGrayMonoid :=
  (freeAltCrans4Tas w).toBraidedGrayMonoid

local macro "unfold_B_head" : tactic =>
  `(tactic| dsimp only [BModel, freeAltCrans4Tas, freeAltBraidedGrayMonoid, freeAltGrayMonoid,
    freeAltGrayCategory, freeAltGrayCore,
    GrayMonoid.homBicat, GrayMonoid.hom2Cat, GrayMonoid.vcomp, GrayMonoid.hcomp,
    GrayMonoid.id₂, GrayMonoid.eqToHom₂, GrayMonoid.whiskerL, GrayMonoid.whiskerR,
    GrayMonoid.whiskerL₁, GrayMonoid.whiskerR₁, GrayMonoid.whiskerL2, GrayMonoid.whiskerR2,
    GrayMonoid.inter] at *)

section BModelSimp
variable {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F)

theorem fnorm_core_vcomp {x y : List A.Obj} {p q r : Hom1 A x y}
    (v : A.Hom2 (eval A q) (eval A r)) (u : A.Hom2 (eval A p) (eval A q)) :
    fnorm F ((freeAltStrict2Cat w).vcomp v u) = (fnorm F v ⊕ₛ fnorm F u) :=
  fnorm_vcomp v u

theorem fnorm_core_hcomp {x y z : List A.Obj}
    {g₁ g₂ : Hom1 A y z} {f₁ f₂ : Hom1 A x y}
    (v : A.Hom2 (eval A g₁) (eval A g₂)) (u : A.Hom2 (eval A f₁) (eval A f₂)) :
    fnorm F ((freeAltStrict2Cat w).hcomp v u) =
      (fnorm F v ⊕ₛ fnorm F u ⊕ₛ
       Label.c (FreeAlt.pos F g₁) (FreeAlt.pos F f₁) ⊕ₛ
       Label.c (FreeAlt.pos F g₂) (FreeAlt.pos F f₂)) :=
  fnorm_freeHcomp w v u

theorem fnorm_core_id₂ {x y : List A.Obj} (p : Hom1 A x y) :
    fnorm F ((freeAltStrict2Cat w).id₂ p) = false :=
  fnorm_id p

theorem fnorm_s2_vcomp {x y : (freeAltStrict2Cat w).Obj} {p q r : (freeAltStrict2Cat w).Hom x y}
    (v : (freeAltStrict2Cat w).Hom2 q r) (u : (freeAltStrict2Cat w).Hom2 p q) :
    fnorm F ((freeAltStrict2Cat w).vcomp v u) = (fnorm F v ⊕ₛ fnorm F u) :=
  fnorm_vcomp v u

theorem fnorm_s2_hcomp {x y z : (freeAltStrict2Cat w).Obj}
    {g₁ g₂ : (freeAltStrict2Cat w).Hom y z} {f₁ f₂ : (freeAltStrict2Cat w).Hom x y}
    (v : (freeAltStrict2Cat w).Hom2 g₁ g₂) (u : (freeAltStrict2Cat w).Hom2 f₁ f₂) :
    fnorm F ((freeAltStrict2Cat w).hcomp v u) =
      (fnorm F v ⊕ₛ fnorm F u ⊕ₛ
       Label.c (FreeAlt.pos F g₁) (FreeAlt.pos F f₁) ⊕ₛ
       Label.c (FreeAlt.pos F g₂) (FreeAlt.pos F f₂)) :=
  fnorm_freeHcomp w v u

theorem fnorm_s2_id₂ {x y : (freeAltStrict2Cat w).Obj} (p : (freeAltStrict2Cat w).Hom x y) :
    fnorm F ((freeAltStrict2Cat w).id₂ p) = false :=
  fnorm_id p

theorem fnorm_s2_whiskerL {x y z : (freeAltStrict2Cat w).Obj}
    (g : (freeAltStrict2Cat w).Hom y z) {f₁ f₂ : (freeAltStrict2Cat w).Hom x y}
    (u : (freeAltStrict2Cat w).Hom2 f₁ f₂) :
    fnorm F ((freeAltStrict2Cat w).whiskerL g u) =
      (fnorm F u ⊕ₛ
       Label.c (FreeAlt.pos F g) (FreeAlt.pos F f₁) ⊕ₛ
       Label.c (FreeAlt.pos F g) (FreeAlt.pos F f₂)) := by
  change fnorm F ((freeAltStrict2Cat w).hcomp ((freeAltStrict2Cat w).id₂ g) u) = _
  rw [fnorm_s2_hcomp w, fnorm_s2_id₂ w, Bool.false_xor]

theorem fnorm_s2_whiskerR {x y z : (freeAltStrict2Cat w).Obj}
    {g₁ g₂ : (freeAltStrict2Cat w).Hom y z}
    (v : (freeAltStrict2Cat w).Hom2 g₁ g₂) (f : (freeAltStrict2Cat w).Hom x y) :
    fnorm F ((freeAltStrict2Cat w).whiskerR v f) =
      (fnorm F v ⊕ₛ
       Label.c (FreeAlt.pos F g₁) (FreeAlt.pos F f) ⊕ₛ
       Label.c (FreeAlt.pos F g₂) (FreeAlt.pos F f)) := by
  change fnorm F ((freeAltStrict2Cat w).hcomp v ((freeAltStrict2Cat w).id₂ f)) = _
  rw [fnorm_s2_hcomp w, fnorm_s2_id₂ w, Bool.false_xor]

theorem fnorm_s2_eqToHom₂ {x y : (freeAltStrict2Cat w).Obj}
    {p q : (freeAltStrict2Cat w).Hom x y} (h : p = q) :
    fnorm F ((freeAltStrict2Cat w).eqToHom₂ h) = false :=
  freeAltCore_eqToHom₂ w h

theorem fnorm_core_eqToHom₂ {x y : List A.Obj}
    {p q : Hom1 A x y} (h : p = q) :
    fnorm F ((freeAltStrict2Cat w).eqToHom₂ h) = false :=
  freeAltCore_eqToHom₂ w h

theorem fnorm_core_whiskerL {x y z : List A.Obj}
    (g : Hom1 A y z) {f₁ f₂ : Hom1 A x y}
    (u : A.Hom2 (eval A f₁) (eval A f₂)) :
    fnorm F ((freeAltStrict2Cat w).whiskerL g u) =
      (fnorm F u ⊕ₛ
       Label.c (FreeAlt.pos F g) (FreeAlt.pos F f₁) ⊕ₛ
       Label.c (FreeAlt.pos F g) (FreeAlt.pos F f₂)) := by
  change fnorm F ((freeAltStrict2Cat w).hcomp ((freeAltStrict2Cat w).id₂ g) u) = _
  rw [fnorm_core_hcomp w, fnorm_core_id₂ w, Bool.false_xor]

theorem fnorm_core_whiskerR {x y z : List A.Obj}
    {g₁ g₂ : Hom1 A y z}
    (v : A.Hom2 (eval A g₁) (eval A g₂)) (f : Hom1 A x y) :
    fnorm F ((freeAltStrict2Cat w).whiskerR v f) =
      (fnorm F v ⊕ₛ
       Label.c (FreeAlt.pos F g₁) (FreeAlt.pos F f) ⊕ₛ
       Label.c (FreeAlt.pos F g₂) (FreeAlt.pos F f)) := by
  change fnorm F ((freeAltStrict2Cat w).hcomp v ((freeAltStrict2Cat w).id₂ f)) = _
  rw [fnorm_core_hcomp w, fnorm_core_id₂ w, Bool.false_xor]

theorem fnorm_G_vcomp {x y : List A.Obj} {p q r : Hom1 A x y}
    (v : A.Hom2 (eval A q) (eval A r)) (u : A.Hom2 (eval A p) (eval A q)) :
    fnorm F ((A.G.hom A.o A.o).vcomp v u) = (fnorm F v ⊕ₛ fnorm F u) :=
  fnorm_vcomp v u

theorem fnorm_G_id₂ {x y : List A.Obj} (p : Hom1 A x y) :
    fnorm F ((A.G.hom A.o A.o).id₂ (eval A p)) = false :=
  fnorm_id p

theorem mapHom2_core_eqToHom₂ {x y : (freeAltStrict2CatCore w).Obj}
    {p q : (freeAltStrict2CatCore w).Hom x y} (h : p = q) :
    (F.mapHom2 ((freeAltStrict2CatCore w).eqToHom₂ h)).1 = false := by
  cases h; exact congrArg Subtype.val (F.map_id₂ (eval A p))

theorem mapHom2_s2_eqToHom₂ {x y : (freeAltStrict2Cat w).Obj}
    {p q : (freeAltStrict2Cat w).Hom x y} (h : p = q) :
    (F.mapHom2 ((freeAltStrict2Cat w).eqToHom₂ h)).1 = false := by
  cases h; exact congrArg Subtype.val (F.map_id₂ (eval A p))

theorem mapHom2_freeHcomp_raw {x y z : List A.Obj} {g₁ g₂ : Hom1 A y z} {f₁ f₂ : Hom1 A x y}
    (v : A.Hom2 (eval A g₁) (eval A g₂)) (u : A.Hom2 (eval A f₁) (eval A f₂)) :
    (F.mapHom2 (freeHcomp v u)).1 =
      ((F.mapHom2 (eval_comp A g₂ f₂).hom).1 ⊕ₛ
       (F.mapHom2 ((A.G.hom A.o A.o).hcomp v u)).1 ⊕ₛ
       (F.mapHom2 (eval_comp A g₁ f₁).hom).1) := by
  have h1 : (F.mapHom2 (A.vcomp (eval_comp A g₂ f₂).inv (A.vcomp (A.hcomp v u) (eval_comp A g₁ f₁).hom))).1 =
      ((F.mapHom2 (eval_comp A g₂ f₂).inv).1 ⊕ₛ (F.mapHom2 (A.vcomp (A.hcomp v u) (eval_comp A g₁ f₁).hom)).1) :=
    congrArg Subtype.val (F.map_vcomp _ _)
  have h2 : (F.mapHom2 (A.vcomp (A.hcomp v u) (eval_comp A g₁ f₁).hom)).1 =
      ((F.mapHom2 (A.hcomp v u)).1 ⊕ₛ (F.mapHom2 (eval_comp A g₁ f₁).hom).1) :=
    congrArg Subtype.val (F.map_vcomp _ _)
  have h3 : (F.mapHom2 (eval_comp A g₂ f₂).inv).1 = (F.mapHom2 (eval_comp A g₂ f₂).hom).1 :=
    mapHom2_isoA_symm F (eval_comp A g₂ f₂)
  exact h1.trans (by rw [h2, h3])

theorem mapHom2_isoA_inv {x y : A.Obj} {f g : A.Hom x y} (e : IsoA A f g) :
    (F.mapHom2 e.inv).1 = (F.mapHom2 e.hom).1 :=
  mapHom2_isoA_symm F e

theorem mapHom2_G_vcomp {x y : (A.G.hom A.o A.o).Obj} {p q r : (A.G.hom A.o A.o).Hom x y}
    (v : (A.G.hom A.o A.o).Hom2 q r) (u : (A.G.hom A.o A.o).Hom2 p q) :
    (F.mapHom2 ((A.G.hom A.o A.o).vcomp v u)).1 = ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1) :=
  congrArg Subtype.val (F.map_vcomp v u)

theorem mapHom2_G_id₂ {x y : (A.G.hom A.o A.o).Obj} (p : (A.G.hom A.o A.o).Hom x y) :
    (F.mapHom2 ((A.G.hom A.o A.o).id₂ p)).1 = false :=
  congrArg Subtype.val (F.map_id₂ p)

theorem mapHom2_G_eqToHom₂ {x y : (A.G.hom A.o A.o).Obj} {p q : (A.G.hom A.o A.o).Hom x y} (h : p = q) :
    (F.mapHom2 ((A.G.hom A.o A.o).eqToHom₂ h)).1 = false :=
  eqSign F h

theorem mapHom2_G_hcomp {x y z : (A.G.hom A.o A.o).Obj}
    {g g' : (A.G.hom A.o A.o).Hom y z} {f f' : (A.G.hom A.o A.o).Hom x y}
    (v : (A.G.hom A.o A.o).Hom2 g g') (u : (A.G.hom A.o A.o).Hom2 f f') :
    (F.mapHom2 ((A.G.hom A.o A.o).hcomp v u)).1 =
      ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1 ⊕ₛ
       (F.mapCompHom g f).1 ⊕ₛ (F.mapCompHom g' f').1) := by
  have hn := congrArg Subtype.val (F.mapComp_natural v u)
  change ((F.mapHom2 ((A.G.hom A.o A.o).hcomp v u)).1 ⊕ₛ (F.mapCompHom g f).1) =
         ((F.mapCompHom g' f').1 ⊕ₛ ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1)) at hn
  have h' := congrArg (fun b => b ⊕ₛ (F.mapCompHom g f).1) hn
  have h'' : (F.mapHom2 ((A.G.hom A.o A.o).hcomp v u)).1 =
      (((F.mapCompHom g' f').1 ⊕ₛ ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1)) ⊕ₛ (F.mapCompHom g f).1) := by
    simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h'
  rw [h'']; haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩; haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩; ac_rfl

theorem fnorm_B_vcomp {x y : (BModel w).hom2Cat.Obj} {p q r : (BModel w).hom2Cat.Hom x y}
    (v : (BModel w).hom2Cat.Hom2 q r) (u : (BModel w).hom2Cat.Hom2 p q) :
    fnorm F ((BModel w).hom2Cat.vcomp v u) = (fnorm F v ⊕ₛ fnorm F u) :=
  fnorm_vcomp v u

theorem fnorm_B_hcomp {x y z : (BModel w).hom2Cat.Obj}
    {g₁ g₂ : (BModel w).hom2Cat.Hom y z} {f₁ f₂ : (BModel w).hom2Cat.Hom x y}
    (v : (BModel w).hom2Cat.Hom2 g₁ g₂) (u : (BModel w).hom2Cat.Hom2 f₁ f₂) :
    fnorm F ((BModel w).hom2Cat.hcomp v u) =
      (fnorm F v ⊕ₛ fnorm F u ⊕ₛ
       Label.c (FreeAlt.pos F g₁) (FreeAlt.pos F f₁) ⊕ₛ
       Label.c (FreeAlt.pos F g₂) (FreeAlt.pos F f₂)) :=
  fnorm_freeHcomp w v u

theorem fnorm_B_id₂ {x y : (BModel w).hom2Cat.Obj} (p : (BModel w).hom2Cat.Hom x y) :
    fnorm F ((BModel w).hom2Cat.id₂ p) = false :=
  fnorm_id p

theorem fnorm_B_eqToHom₂ {x y : (BModel w).hom2Cat.Obj} {p q : (BModel w).hom2Cat.Hom x y} (h : p = q) :
    fnorm F ((BModel w).hom2Cat.eqToHom₂ h) = false :=
  freeAltCore_eqToHom₂ w h

theorem fnorm_B_whiskerL {x y z : (BModel w).hom2Cat.Obj}
    (g : (BModel w).hom2Cat.Hom y z) {f₁ f₂ : (BModel w).hom2Cat.Hom x y}
    (u : (BModel w).hom2Cat.Hom2 f₁ f₂) :
    fnorm F ((BModel w).hom2Cat.whiskerL g u) =
      (fnorm F u ⊕ₛ
       Label.c (FreeAlt.pos F g) (FreeAlt.pos F f₁) ⊕ₛ
       Label.c (FreeAlt.pos F g) (FreeAlt.pos F f₂)) := by
  change fnorm F ((BModel w).hom2Cat.hcomp ((BModel w).hom2Cat.id₂ g) u) = _
  rw [fnorm_B_hcomp, fnorm_B_id₂, Bool.false_xor]

theorem fnorm_B_whiskerR {x y z : (BModel w).hom2Cat.Obj}
    {g₁ g₂ : (BModel w).hom2Cat.Hom y z}
    (v : (BModel w).hom2Cat.Hom2 g₁ g₂) (f : (BModel w).hom2Cat.Hom x y) :
    fnorm F ((BModel w).hom2Cat.whiskerR v f) =
      (fnorm F v ⊕ₛ
       Label.c (FreeAlt.pos F g₁) (FreeAlt.pos F f) ⊕ₛ
       Label.c (FreeAlt.pos F g₂) (FreeAlt.pos F f)) := by
  change fnorm F ((BModel w).hom2Cat.hcomp v ((BModel w).hom2Cat.id₂ f)) = _
  rw [fnorm_B_hcomp, fnorm_B_id₂, Bool.false_xor]

private theorem mapHom2_A_eqToHom₂ {x y : A.hom2Cat.Obj} {p q : A.hom2Cat.Hom x y} (h : p = q) :
    (F.mapHom2 (A.hom2Cat.eqToHom₂ h)).1 = false := by
  cases h; exact congrArg Subtype.val (F.map_id₂ p)

private theorem mapHom2_A_core_eqToHom₂ {x y : A.hom2Cat.Obj} {p q : A.hom2Cat.Hom x y} (h : p = q) :
    (F.mapHom2 (A.hom2Cat.toStrict2CatCore.eqToHom₂ h)).1 = false := by
  cases h; exact congrArg Subtype.val (F.map_id₂ p)

private theorem mapHom2_A_hom2Cat_vcomp {x y : A.hom2Cat.Obj} {p q r : A.hom2Cat.Hom x y}
    (v : A.hom2Cat.Hom2 q r) (u : A.hom2Cat.Hom2 p q) :
    (F.mapHom2 (A.hom2Cat.vcomp v u)).1 = ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1) :=
  congrArg Subtype.val (F.map_vcomp v u)

private theorem mapHom2_A_hom2Cat_id₂ {x y : A.hom2Cat.Obj} (p : A.hom2Cat.Hom x y) :
    (F.mapHom2 (A.hom2Cat.id₂ p)).1 = false :=
  congrArg Subtype.val (F.map_id₂ p)

private theorem mapHom2_A_hom2Cat_hcomp {x y z : A.hom2Cat.Obj}
    {g g' : A.hom2Cat.Hom y z} {f f' : A.hom2Cat.Hom x y}
    (v : A.hom2Cat.Hom2 g g') (u : A.hom2Cat.Hom2 f f') :
    (F.mapHom2 (A.hom2Cat.hcomp v u)).1 =
      ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1 ⊕ₛ
       (F.mapCompHom g f).1 ⊕ₛ (F.mapCompHom g' f').1) := by
  have hn := congrArg Subtype.val (F.mapComp_natural v u)
  change ((F.mapHom2 (A.hom2Cat.hcomp v u)).1 ⊕ₛ (F.mapCompHom g f).1) =
         ((F.mapCompHom g' f').1 ⊕ₛ ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1)) at hn
  have h' := congrArg (fun b => b ⊕ₛ (F.mapCompHom g f).1) hn
  have h'' : (F.mapHom2 (A.hom2Cat.hcomp v u)).1 =
      (((F.mapCompHom g' f').1 ⊕ₛ ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1)) ⊕ₛ (F.mapCompHom g f).1) := by
    simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h'
  rw [h'']; haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩; haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩; ac_rfl

private theorem mapHom2_triangle_A {x y : A.hom2Cat.Obj}
    {p₁ p₂ p₃ p₄ p₅ p₆ : A.hom2Cat.Hom x y}
    (a : A.hom2Cat.Hom2 p₅ p₆) (b : A.hom2Cat.Hom2 p₄ p₅) (c : A.hom2Cat.Hom2 p₃ p₄)
    (d : A.hom2Cat.Hom2 p₂ p₃) (e : A.hom2Cat.Hom2 p₁ p₂) :
    (F.mapHom2 (A.hom2Cat.vcomp a (A.hom2Cat.vcomp b (A.hom2Cat.vcomp c (A.hom2Cat.vcomp d e))))).1 =
    ((F.mapHom2 a).1 ⊕ₛ (F.mapHom2 b).1 ⊕ₛ (F.mapHom2 c).1 ⊕ₛ (F.mapHom2 d).1 ⊕ₛ (F.mapHom2 e).1) := by
  rw [mapHom2_A_hom2Cat_vcomp, mapHom2_A_hom2Cat_vcomp, mapHom2_A_hom2Cat_vcomp, mapHom2_A_hom2Cat_vcomp]

private theorem fnorm_B_vcomp5 {x y : (BModel w).hom2Cat.Obj}
    {p₁ p₂ p₃ p₄ p₅ p₆ : (BModel w).hom2Cat.Hom x y}
    (a : (BModel w).hom2Cat.Hom2 p₅ p₆) (b : (BModel w).hom2Cat.Hom2 p₄ p₅)
    (c : (BModel w).hom2Cat.Hom2 p₃ p₄) (d : (BModel w).hom2Cat.Hom2 p₂ p₃)
    (e : (BModel w).hom2Cat.Hom2 p₁ p₂) :
    fnorm F ((BModel w).hom2Cat.vcomp a ((BModel w).hom2Cat.vcomp b
      ((BModel w).hom2Cat.vcomp c ((BModel w).hom2Cat.vcomp d e)))) =
    (fnorm F a ⊕ₛ fnorm F b ⊕ₛ fnorm F c ⊕ₛ fnorm F d ⊕ₛ fnorm F e) := by
  rw [fnorm_B_vcomp w, fnorm_B_vcomp w, fnorm_B_vcomp w, fnorm_B_vcomp w]

private theorem mod_ext {C D : Bicategory} {P Q : Pseudofunctor C D}
    {α β : PseudonaturalTrans P Q} {m₁ m₂ : Modification α β}
    (h : ∀ x, m₁.app x = m₂.app x) : m₁ = m₂ := by
  cases m₁; cases m₂; congr; funext x; exact h x

theorem mapHom2_AB_vcomp {x y : A.homBicat.Obj} {p q r : A.homBicat.Hom x y}
    (v : A.homBicat.Hom2 q r) (u : A.homBicat.Hom2 p q) :
    (F.mapHom2 (A.homBicat.vcomp v u)).1 = ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1) :=
  congrArg Subtype.val (F.map_vcomp v u)

theorem mapHom2_AB_id₂ {x y : A.homBicat.Obj} (p : A.homBicat.Hom x y) :
    (F.mapHom2 (A.homBicat.id₂ p)).1 = false :=
  congrArg Subtype.val (F.map_id₂ p)

theorem mapHom2_AB_hcomp {x y z : A.homBicat.Obj}
    {g g' : A.homBicat.Hom y z} {f f' : A.homBicat.Hom x y}
    (v : A.homBicat.Hom2 g g') (u : A.homBicat.Hom2 f f') :
    (F.mapHom2 (A.homBicat.hcomp v u)).1 =
      ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1 ⊕ₛ
       (F.mapCompHom g f).1 ⊕ₛ (F.mapCompHom g' f').1) :=
  mapHom2_G_hcomp v u

theorem mapHom2_AB_assoc_hom {a b c d : A.homBicat.Obj}
    (h : A.homBicat.Hom c d) (g : A.homBicat.Hom b c) (f : A.homBicat.Hom a b) :
    (F.mapHom2 (A.homBicat.assoc h g f).hom).1 = false :=
  eqSign F _

theorem mapHom2_AB_assoc_inv {a b c d : A.homBicat.Obj}
    (h : A.homBicat.Hom c d) (g : A.homBicat.Hom b c) (f : A.homBicat.Hom a b) :
    (F.mapHom2 (A.homBicat.assoc h g f).inv).1 = false :=
  eqSign F _

theorem mapHom2_AB_leftUnitor_hom {a b : A.homBicat.Obj} (f : A.homBicat.Hom a b) :
    (F.mapHom2 (A.homBicat.leftUnitor f).hom).1 = false :=
  eqSign F _

theorem mapHom2_AB_leftUnitor_inv {a b : A.homBicat.Obj} (f : A.homBicat.Hom a b) :
    (F.mapHom2 (A.homBicat.leftUnitor f).inv).1 = false :=
  eqSign F _

theorem mapHom2_AB_rightUnitor_hom {a b : A.homBicat.Obj} (f : A.homBicat.Hom a b) :
    (F.mapHom2 (A.homBicat.rightUnitor f).hom).1 = false :=
  eqSign F _

theorem mapHom2_AB_rightUnitor_inv {a b : A.homBicat.Obj} (f : A.homBicat.Hom a b) :
    (F.mapHom2 (A.homBicat.rightUnitor f).inv).1 = false :=
  eqSign F _

theorem fnorm_BB_vcomp {x y : (BModel w).homBicat.Obj} {p q r : (BModel w).homBicat.Hom x y}
    (v : (BModel w).homBicat.Hom2 q r) (u : (BModel w).homBicat.Hom2 p q) :
    fnorm F ((BModel w).homBicat.vcomp v u) = (fnorm F v ⊕ₛ fnorm F u) :=
  fnorm_vcomp v u

theorem fnorm_BB_hcomp {x y z : (BModel w).homBicat.Obj}
    {g₁ g₂ : (BModel w).homBicat.Hom y z} {f₁ f₂ : (BModel w).homBicat.Hom x y}
    (v : (BModel w).homBicat.Hom2 g₁ g₂) (u : (BModel w).homBicat.Hom2 f₁ f₂) :
    fnorm F ((BModel w).homBicat.hcomp v u) =
      (fnorm F v ⊕ₛ fnorm F u ⊕ₛ
       Label.c (FreeAlt.pos F g₁) (FreeAlt.pos F f₁) ⊕ₛ
       Label.c (FreeAlt.pos F g₂) (FreeAlt.pos F f₂)) :=
  fnorm_freeHcomp w v u

theorem fnorm_BB_id₂ {x y : (BModel w).homBicat.Obj} (p : (BModel w).homBicat.Hom x y) :
    fnorm F ((BModel w).homBicat.id₂ p) = false :=
  fnorm_id p

theorem fnorm_BB_assoc_hom {a b c d : (BModel w).homBicat.Obj}
    (h : (BModel w).homBicat.Hom c d) (g : (BModel w).homBicat.Hom b c) (f : (BModel w).homBicat.Hom a b) :
    fnorm F ((BModel w).homBicat.assoc h g f).hom = false :=
  freeAltCore_eqToHom₂ w _

theorem fnorm_BB_assoc_inv {a b c d : (BModel w).homBicat.Obj}
    (h : (BModel w).homBicat.Hom c d) (g : (BModel w).homBicat.Hom b c) (f : (BModel w).homBicat.Hom a b) :
    fnorm F ((BModel w).homBicat.assoc h g f).inv = false :=
  freeAltCore_eqToHom₂ w _

theorem fnorm_BB_leftUnitor_hom {a b : (BModel w).homBicat.Obj} (f : (BModel w).homBicat.Hom a b) :
    fnorm F ((BModel w).homBicat.leftUnitor f).hom = false :=
  freeAltCore_eqToHom₂ w _

theorem fnorm_BB_leftUnitor_inv {a b : (BModel w).homBicat.Obj} (f : (BModel w).homBicat.Hom a b) :
    fnorm F ((BModel w).homBicat.leftUnitor f).inv = false :=
  freeAltCore_eqToHom₂ w _

theorem fnorm_BB_rightUnitor_hom {a b : (BModel w).homBicat.Obj} (f : (BModel w).homBicat.Hom a b) :
    fnorm F ((BModel w).homBicat.rightUnitor f).hom = false :=
  freeAltCore_eqToHom₂ w _

theorem fnorm_BB_rightUnitor_inv {a b : (BModel w).homBicat.Obj} (f : (BModel w).homBicat.Hom a b) :
    fnorm F ((BModel w).homBicat.rightUnitor f).inv = false :=
  freeAltCore_eqToHom₂ w _

theorem mapHom2_BB_assoc_hom {a b c d : (BModel w).homBicat.Obj}
    (h : (BModel w).homBicat.Hom c d) (g : (BModel w).homBicat.Hom b c) (f : (BModel w).homBicat.Hom a b) :
    (F.mapHom2 ((BModel w).homBicat.assoc h g f).hom).1 = false :=
  mapHom2_s2_eqToHom₂ w _

theorem mapHom2_BB_leftUnitor_hom {a b : (BModel w).homBicat.Obj} (f : (BModel w).homBicat.Hom a b) :
    (F.mapHom2 ((BModel w).homBicat.leftUnitor f).hom).1 = false :=
  mapHom2_s2_eqToHom₂ w _

theorem mapHom2_BB_rightUnitor_hom {a b : (BModel w).homBicat.Obj} (f : (BModel w).homBicat.Hom a b) :
    (F.mapHom2 ((BModel w).homBicat.rightUnitor f).hom).1 = false :=
  mapHom2_s2_eqToHom₂ w _

theorem fnorm_s2_assoc_hom {a b c d : (freeAltStrict2Cat w).Obj}
    (h : (freeAltStrict2Cat w).Hom c d) (g : (freeAltStrict2Cat w).Hom b c) (f : (freeAltStrict2Cat w).Hom a b) :
    fnorm F ((Bicategory.ofStrict2Cat (freeAltStrict2Cat w)).assoc h g f).hom = false :=
  freeAltCore_eqToHom₂ w _

theorem fnorm_s2_assoc_inv {a b c d : (freeAltStrict2Cat w).Obj}
    (h : (freeAltStrict2Cat w).Hom c d) (g : (freeAltStrict2Cat w).Hom b c) (f : (freeAltStrict2Cat w).Hom a b) :
    fnorm F ((Bicategory.ofStrict2Cat (freeAltStrict2Cat w)).assoc h g f).inv = false :=
  freeAltCore_eqToHom₂ w _

theorem fnorm_s2_leftUnitor_hom {a b : (freeAltStrict2Cat w).Obj} (f : (freeAltStrict2Cat w).Hom a b) :
    fnorm F ((Bicategory.ofStrict2Cat (freeAltStrict2Cat w)).leftUnitor f).hom = false :=
  freeAltCore_eqToHom₂ w _

theorem fnorm_s2_leftUnitor_inv {a b : (freeAltStrict2Cat w).Obj} (f : (freeAltStrict2Cat w).Hom a b) :
    fnorm F ((Bicategory.ofStrict2Cat (freeAltStrict2Cat w)).leftUnitor f).inv = false :=
  freeAltCore_eqToHom₂ w _

theorem fnorm_s2_rightUnitor_hom {a b : (freeAltStrict2Cat w).Obj} (f : (freeAltStrict2Cat w).Hom a b) :
    fnorm F ((Bicategory.ofStrict2Cat (freeAltStrict2Cat w)).rightUnitor f).hom = false :=
  freeAltCore_eqToHom₂ w _

theorem fnorm_s2_rightUnitor_inv {a b : (freeAltStrict2Cat w).Obj} (f : (freeAltStrict2Cat w).Hom a b) :
    fnorm F ((Bicategory.ofStrict2Cat (freeAltStrict2Cat w)).rightUnitor f).inv = false :=
  freeAltCore_eqToHom₂ w _

end BModelSimp

local macro "simp_B_fnorm" w:ident : tactic =>
  `(tactic| (
    try unfold_B_head
    try simp only [fnorm_s2_vcomp $w, fnorm_s2_hcomp $w, fnorm_s2_id₂ $w, fnorm_s2_eqToHom₂ $w,
      fnorm_s2_whiskerL $w, fnorm_s2_whiskerR $w,
      fnorm_s2_assoc_hom $w, fnorm_s2_assoc_inv $w,
      fnorm_s2_leftUnitor_hom $w, fnorm_s2_leftUnitor_inv $w,
      fnorm_s2_rightUnitor_hom $w, fnorm_s2_rightUnitor_inv $w,
      fnorm_core_vcomp $w, fnorm_core_hcomp $w, fnorm_core_id₂ $w, fnorm_core_eqToHom₂ $w,
      fnorm_core_whiskerL $w, fnorm_core_whiskerR $w,
      fnorm_vcomp, fnorm_freeHcomp $w, fnorm_id, fnorm_G_vcomp, fnorm_G_id₂]))

local macro "unfold_B" : tactic =>
  `(tactic| (
    try simp only [fnorm_BB_assoc_hom w, fnorm_BB_assoc_inv w,
      fnorm_BB_leftUnitor_hom w, fnorm_BB_leftUnitor_inv w,
      fnorm_BB_rightUnitor_hom w, fnorm_BB_rightUnitor_inv w]
    unfold_B_head
    try simp only [fnorm_core_eqToHom₂ w, fnorm_s2_eqToHom₂ w, mapHom2_s2_eqToHom₂ w,
      fnorm_s2_assoc_hom w, fnorm_s2_assoc_inv w,
      fnorm_s2_leftUnitor_hom w, fnorm_s2_leftUnitor_inv w,
      fnorm_s2_rightUnitor_hom w, fnorm_s2_rightUnitor_inv w]
    try dsimp only [freeAltStrict2Cat, freeAltStrict2CatCore,
      Strict2CatCore.whiskerL, Strict2CatCore.whiskerR] at *))

section Core
variable {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F)

/-! ## 1. Helper 1-cells and 2-cell Sign Lemmas -/

/-- Lift a single arrow `u : A.Hom (foldObj A x) (foldObj A y)` into `Hom1 A x y`
with trivial flanking braids (`pos = nil`, `phase = false`, `eval = u` strictly!). -/
def liftHom {x y : List A.Obj} (u : A.Hom (foldObj A x) (foldObj A y)) : Hom1 A x y :=
  Hom1.step (Braid.id y) u (Hom1.pure (Braid.id x))

theorem eval_liftHom {x y : List A.Obj} (u : A.Hom (foldObj A x) (foldObj A y)) :
    eval A (liftHom u) = u := by
  change (A.G.hom A.o A.o).comp₁ ((A.G.hom A.o A.o).id₁ _)
    ((A.G.hom A.o A.o).comp₁ u ((A.G.hom A.o A.o).id₁ _)) = u
  rw [(A.G.hom A.o A.o).comp₁_id, (A.G.hom A.o A.o).id_comp₁]

@[simp] theorem pos_liftHom {x y : List A.Obj} (u : A.Hom (foldObj A x) (foldObj A y)) :
    pos F (liftHom u) = Label.nil := by
  change Label.plus Label.nil Label.nil = Label.nil
  exact Label.lz Label.nil

theorem phase_liftHom (w : Laws A F) {x y : List A.Obj} (u : A.Hom (foldObj A x) (foldObj A y)) :
    FreeAlt.phase F (liftHom u) = false := by
  change (false ⊕ₛ false ⊕ₛ Label.c Label.nil Label.nil ⊕ₛ
    (F.mapCompHom (A.id₁ (foldObj A y)) (A.comp₁ u (A.id₁ (foldObj A x)))).1 ⊕ₛ
    (F.mapCompHom u (A.id₁ (foldObj A x))).1) = false
  rw [Label.cz, leftUnit w, rightUnit w]; rfl

/-- Lift an object equality `foldObj A x = foldObj A y` to a 1-cell `Hom1 A x y`
evaluating to `reidxA A rfl h (A.id₁ (foldObj A x))`. -/
def eqArrow {x y : List A.Obj} (h : foldObj A x = foldObj A y) : Hom1 A x y :=
  liftHom (reidxA A rfl h (A.id₁ (foldObj A x)))

theorem eval_eqArrow {x y : List A.Obj} (h : foldObj A x = foldObj A y) :
    eval A (eqArrow h) = reidxA A rfl h (A.id₁ (foldObj A x)) :=
  eval_liftHom _

@[simp] theorem pos_eqArrow {x y : List A.Obj} (h : foldObj A x = foldObj A y) :
    pos F (eqArrow h) = Label.nil :=
  pos_liftHom _

theorem phase_eqArrow (w : Laws A F) {x y : List A.Obj} (h : foldObj A x = foldObj A y) :
    FreeAlt.phase F (eqArrow h) = false :=
  phase_liftHom w _

theorem mapHom_eqArrow {x y : List A.Obj} (h : foldObj A x = foldObj A y) :
    F.mapHom (eval A (eqArrow h)) = false := by
  rw [eval_eqArrow, mapHom_reidxA F]; exact mapHom_id F _

private theorem mapHom2_vcomp_A {x y : A.Obj} {p q r : A.Hom x y}
    (v : A.Hom2 q r) (u : A.Hom2 p q) :
    (F.mapHom2 (A.vcomp v u)).1 = ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1) :=
  congrArg Subtype.val (F.map_vcomp v u)

private theorem mapHom2_id_A {x y : A.Obj} (p : A.Hom x y) :
    (F.mapHom2 (A.id₂ p)).1 = false :=
  congrArg Subtype.val (F.map_id₂ p)

private theorem mapHom2_hcomp_A {x y z : A.Obj} {g g' : A.Hom y z} {f f' : A.Hom x y}
    (v : A.Hom2 g g') (u : A.Hom2 f f') :
    (F.mapHom2 (A.hcomp v u)).1 =
      ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1 ⊕ₛ
       (F.mapCompHom g f).1 ⊕ₛ (F.mapCompHom g' f').1) := by
  have hn := congrArg Subtype.val (F.mapComp_natural v u)
  change ((F.mapHom2 (A.hcomp v u)).1 ⊕ₛ (F.mapCompHom g f).1) =
         ((F.mapCompHom g' f').1 ⊕ₛ ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1)) at hn
  have h' := congrArg (fun b => b ⊕ₛ (F.mapCompHom g f).1) hn
  have h'' : (F.mapHom2 (A.hcomp v u)).1 =
      (((F.mapCompHom g' f').1 ⊕ₛ ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1)) ⊕ₛ (F.mapCompHom g f).1) := by
    simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h'
  rw [h'']; haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩; haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩; ac_rfl

private def reidxHom2A {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {f g : A.Hom x₁ y₁} (u : A.Hom2 f g) : A.Hom2 (reidxA A hx hy f) (reidxA A hx hy g) := by
  cases hx; cases hy; exact u

private theorem mapHom2_reidxHom2_A {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {f g : A.Hom x₁ y₁} (u : A.Hom2 f g) :
    (F.mapHom2 (reidxHom2A hx hy u)).1 = (F.mapHom2 u).1 := by
  cases hx; cases hy; rfl

private theorem mapCompHom_eqArrowL (w : Laws A F) {x y z : List A.Obj} (h : foldObj A y = foldObj A z)
    (f : A.Hom (foldObj A x) (foldObj A y)) :
    (F.mapCompHom (reidxA A rfl h (A.id₁ (foldObj A y))) f).1 = false := by
  have hsub : ∀ {p q r : A.Obj} (hq : q = r) (g : A.Hom p q),
      (F.mapCompHom (reidxA A rfl hq (A.id₁ q)) g).1 = false := by
    intro _ _ _ hq g; cases hq; exact leftUnit w g
  exact hsub h f

private theorem mapCompHom_eqArrowR (w : Laws A F) {x y z : List A.Obj} (g : A.Hom (foldObj A y) (foldObj A z))
    (h : foldObj A x = foldObj A y) :
    (F.mapCompHom g (reidxA A rfl h (A.id₁ (foldObj A x)))).1 = false := by
  have hsub : ∀ {p q r : A.Obj} (hp : p = q) (f : A.Hom q r),
      (F.mapCompHom f (reidxA A rfl hp (A.id₁ p))).1 = false := by
    intro _ _ _ hp f; cases hp; exact rightUnit w f
  exact hsub h g

private theorem mapCompHom_eval_eqArrowL (w : Laws A F) {x y z : List A.Obj} (h : foldObj A y = foldObj A z)
    (f : A.Hom (foldObj A x) (foldObj A y)) :
    (F.mapCompHom (eval A (eqArrow h)) f).1 = false := by
  rw [eval_eqArrow]; exact mapCompHom_eqArrowL w h f

private theorem mapCompHom_eval_eqArrowR (w : Laws A F) {x y z : List A.Obj} (g : A.Hom (foldObj A y) (foldObj A z))
    (h : foldObj A x = foldObj A y) :
    (F.mapCompHom g (eval A (eqArrow h))).1 = false := by
  rw [eval_eqArrow]; exact mapCompHom_eqArrowR w g h

private theorem comp_reidxIdL {p q r : A.Obj} (hq : q = r) (f : A.Hom p q) :
    A.comp₁ (reidxA A rfl hq (A.id₁ q)) f = reidxA A rfl hq f := by
  cases hq; exact A.hom2Cat.id_comp₁ f

private theorem comp_reidxIdR {p q r : A.Obj} (g : A.Hom q r) (hp : p = q) :
    A.comp₁ g (reidxA A rfl hp (A.id₁ p)) = reidxA A hp.symm rfl g := by
  cases hp; exact A.hom2Cat.comp₁_id g

private theorem reidxA_eq_of_eq {x y : A.Obj} {f g : A.Hom x y} (h : f = g) :
    (F.mapHom2 (A.hom2Cat.eqToHom₂ h)).1 = false :=
  eqSign F h

private theorem eqToHom₂_symm_vcomp {x y : A.Obj} {f g : A.Hom x y} (h : f = g) :
    A.hom2Cat.vcomp (A.hom2Cat.eqToHom₂ h.symm) (A.hom2Cat.eqToHom₂ h) = A.hom2Cat.id₂ f := by
  cases h; exact A.hom2Cat.id_vcomp _

private theorem eqToHom₂_vcomp_symm {x y : A.Obj} {f g : A.Hom x y} (h : f = g) :
    A.hom2Cat.vcomp (A.hom2Cat.eqToHom₂ h) (A.hom2Cat.eqToHom₂ h.symm) = A.hom2Cat.id₂ g := by
  cases h; exact A.hom2Cat.id_vcomp _

/-- Build an invertible 2-cell in `B.homBicat` whenever `eval A p = eval A q`. -/
def isoB_of_eval_eq {x y : List A.Obj} {p q : Hom1 A x y} (h : eval A p = eval A q) :
    (Bicategory.ofStrict2Cat (freeAltStrict2Cat w)).Iso2 p q where
  hom := A.hom2Cat.eqToHom₂ h
  inv := A.hom2Cat.eqToHom₂ h.symm
  inv_hom := eqToHom₂_symm_vcomp h
  hom_inv := eqToHom₂_vcomp_symm h

theorem fnorm_isoB_of_eval_eq {x y : List A.Obj} {p q : Hom1 A x y} (h : eval A p = eval A q) :
    fnorm F (isoB_of_eval_eq w h).hom = (FreeAlt.phase F p ⊕ₛ FreeAlt.phase F q) := by
  unfold isoB_of_eval_eq fnorm
  rw [eqSign F h, Bool.false_xor]

/-- Build an invertible 2-cell in `B.homBicat` from any `IsoA A (eval A p) (eval A q)`. -/
def isoB_of_isoA {x y : List A.Obj} {p q : Hom1 A x y} (e : IsoA A (eval A p) (eval A q)) :
    (Bicategory.ofStrict2Cat (freeAltStrict2Cat w)).Iso2 p q where
  hom := e.hom
  inv := e.inv
  inv_hom := e.inv_hom
  hom_inv := e.hom_inv

/-- Build an invertible 2-cell in `B.homBicat` between `comp1 g f` and `p` given `A.comp₁ (eval g) (eval f) = eval p`. -/
def isoB_comp_eq {x y z : List A.Obj} {g : Hom1 A y z} {f : Hom1 A x y} {p : Hom1 A x z}
    (h : A.comp₁ (eval A g) (eval A f) = eval A p) :
    (Bicategory.ofStrict2Cat (freeAltStrict2Cat w)).Iso2 (comp1 A g f) p :=
  isoB_of_isoA w (isoA_trans A (eval_comp A g f) (isoA_eq A h))

theorem fnorm_isoB_comp_eq {x y z : List A.Obj} {g : Hom1 A y z} {f : Hom1 A x y} {p : Hom1 A x z}
    (h : A.comp₁ (eval A g) (eval A f) = eval A p) :
    fnorm F (isoB_comp_eq w h).hom =
      (FreeAlt.phase F g ⊕ₛ FreeAlt.phase F f ⊕ₛ FreeAlt.phase F p ⊕ₛ Label.c (pos F g) (pos F f) ⊕ₛ
       (F.mapCompHom (eval A g) (eval A f)).1) := by
  unfold isoB_comp_eq isoB_of_isoA fnorm
  dsimp only
  rw [mapHom2_isoA_trans, mapHom2_isoA_eq, Bool.false_xor, eval_comp_norm F w g f]
  generalize FreeAlt.phase F (comp1 A g f) = a1
  generalize FreeAlt.phase F g = a2
  generalize FreeAlt.phase F f = a3
  generalize FreeAlt.phase F p = a4
  generalize Label.c (pos F g) (pos F f) = a5
  generalize (F.mapCompHom (eval A g) (eval A f)).1 = a6
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  have hL : ((a1 ⊕ₛ a2 ⊕ₛ a3 ⊕ₛ a5 ⊕ₛ a6) ⊕ₛ a1 ⊕ₛ a4) = (a1 ⊕ₛ a1 ⊕ₛ (a2 ⊕ₛ a3 ⊕ₛ a4 ⊕ₛ a5 ⊕ₛ a6)) := by ac_rfl
  rw [hL, hcancel]

/-- Build an invertible 2-cell in `B.homBicat` between `comp1 g₁ f₁` and `comp1 g₂ f₂`
given `A.comp₁ (eval g₁) (eval f₁) = A.comp₁ (eval g₂) (eval f₂)`. -/
def isoB_comp_comp {x y₁ y₂ z : List A.Obj}
    {g₁ : Hom1 A y₁ z} {f₁ : Hom1 A x y₁} {g₂ : Hom1 A y₂ z} {f₂ : Hom1 A x y₂}
    (h : A.comp₁ (eval A g₁) (eval A f₁) = A.comp₁ (eval A g₂) (eval A f₂)) :
    (Bicategory.ofStrict2Cat (freeAltStrict2Cat w)).Iso2 (comp1 A g₁ f₁) (comp1 A g₂ f₂) :=
  isoB_of_isoA w (isoA_trans A (eval_comp A g₁ f₁)
    (isoA_trans A (isoA_eq A h) (isoA_symm A (eval_comp A g₂ f₂))))

theorem fnorm_isoB_comp_comp {x y₁ y₂ z : List A.Obj}
    {g₁ : Hom1 A y₁ z} {f₁ : Hom1 A x y₁} {g₂ : Hom1 A y₂ z} {f₂ : Hom1 A x y₂}
    (h : A.comp₁ (eval A g₁) (eval A f₁) = A.comp₁ (eval A g₂) (eval A f₂)) :
    fnorm F (isoB_comp_comp w h).hom =
      (FreeAlt.phase F g₁ ⊕ₛ FreeAlt.phase F f₁ ⊕ₛ FreeAlt.phase F g₂ ⊕ₛ FreeAlt.phase F f₂ ⊕ₛ
       Label.c (pos F g₁) (pos F f₁) ⊕ₛ Label.c (pos F g₂) (pos F f₂) ⊕ₛ
       (F.mapCompHom (eval A g₁) (eval A f₁)).1 ⊕ₛ (F.mapCompHom (eval A g₂) (eval A f₂)).1) := by
  unfold isoB_comp_comp isoB_of_isoA fnorm
  dsimp only
  rw [mapHom2_isoA_trans, mapHom2_isoA_trans, mapHom2_isoA_eq, Bool.xor_false,
      mapHom2_isoA_symm F (eval_comp A g₂ f₂),
      eval_comp_norm F w g₁ f₁, eval_comp_norm F w g₂ f₂]
  generalize FreeAlt.phase F (comp1 A g₁ f₁) = p1
  generalize FreeAlt.phase F (comp1 A g₂ f₂) = p2
  generalize FreeAlt.phase F g₁ = a1
  generalize FreeAlt.phase F f₁ = a2
  generalize FreeAlt.phase F g₂ = a3
  generalize FreeAlt.phase F f₂ = a4
  generalize Label.c (pos F g₁) (pos F f₁) = c1
  generalize Label.c (pos F g₂) (pos F f₂) = c2
  generalize (F.mapCompHom (eval A g₁) (eval A f₁)).1 = m1
  generalize (F.mapCompHom (eval A g₂) (eval A f₂)).1 = m2
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  have hL : (((p2 ⊕ₛ a3 ⊕ₛ a4 ⊕ₛ c2 ⊕ₛ m2) ⊕ₛ (p1 ⊕ₛ a1 ⊕ₛ a2 ⊕ₛ c1 ⊕ₛ m1)) ⊕ₛ p1 ⊕ₛ p2) =
            (p1 ⊕ₛ p1 ⊕ₛ p2 ⊕ₛ p2 ⊕ₛ (a1 ⊕ₛ a2 ⊕ₛ a3 ⊕ₛ a4 ⊕ₛ c1 ⊕ₛ c2 ⊕ₛ m1 ⊕ₛ m2)) := by ac_rfl
  rw [hL, hcancel, hcancel]

/-! ## 2. Forward Pseudofunctor `J : A.homBicat → B.homBicat` and Reverse `E : B.homBicat → A.homBicat` -/

/-- Forward 1-cell map `J₁ : A.Hom x y → Hom1 A [x] [y]`. -/
theorem foldObj_singleton (x : A.Obj) : foldObj A [x] = x := A.G.comp₁_id x

def jHom {x y : A.Obj} (u : A.Hom x y) : Hom1 A [x] [y] :=
  liftHom (reidxA A (foldObj_singleton x).symm (foldObj_singleton y).symm u)

theorem eval_jHom {x y : A.Obj} (u : A.Hom x y) :
    eval A (jHom u) = reidxA A (foldObj_singleton x).symm (foldObj_singleton y).symm u :=
  eval_liftHom _

@[simp] theorem pos_jHom {x y : A.Obj} (u : A.Hom x y) :
    pos F (jHom u) = Label.nil :=
  pos_liftHom _

theorem phase_jHom (w : Laws A F) {x y : A.Obj} (u : A.Hom x y) :
    FreeAlt.phase F (jHom u) = false :=
  phase_liftHom w _

/-- Forward 2-cell map `J₂ : A.Hom2 u v → A.Hom2 (eval A (jHom u)) (eval A (jHom v))`. -/
def jHom2 {x y : A.Obj} {u v : A.Hom x y} (α : A.Hom2 u v) :
    A.Hom2 (eval A (jHom u)) (eval A (jHom v)) :=
  A.vcomp (A.hom2Cat.eqToHom₂ (eval_jHom v).symm)
    (A.vcomp (reidxHom2A (foldObj_singleton x).symm (foldObj_singleton y).symm α)
      (A.hom2Cat.eqToHom₂ (eval_jHom u)))

theorem fnorm_jHom2 (w : Laws A F) {x y : A.Obj} {u v : A.Hom x y} (α : A.Hom2 u v) :
    fnorm F (jHom2 α) = (F.mapHom2 α).1 := by
  unfold jHom2 fnorm
  rw [mapHom2_vcomp_A, mapHom2_vcomp_A, eqSign F, eqSign F,
      mapHom2_reidxHom2_A, phase_jHom w, phase_jHom w]
  simp only [Bool.false_xor, Bool.xor_false]

theorem mapCompHom_jHom {x y z : A.Obj} (g : A.Hom y z) (f : A.Hom x y) :
    (F.mapCompHom (eval A (jHom g)) (eval A (jHom f))).1 = (F.mapCompHom g f).1 := by
  rw [eval_jHom, eval_jHom, mapCompHom_reidxA F]

/-- Forward pseudofunctor `J : A.homBicat → (freeAltCrans4Tas w).homBicat`. -/
def J : Pseudofunctor A.homBicat (BModel w).homBicat where
  mapObj x := [x]
  mapHom u := jHom u
  mapHom2 α := jHom2 α
  map_id₂ u := by
    apply fnorm_inj w; unfold_B
    erw [fnorm_jHom2 w, mapHom2_id_A, fnorm_id]
  map_vcomp β α := by
    apply fnorm_inj w; unfold_B
    erw [fnorm_jHom2 w, fnorm_vcomp, fnorm_jHom2 w, fnorm_jHom2 w, mapHom2_vcomp_A]
  mapIdHom x := (isoB_of_eval_eq w (by
    rw [eval_jHom]; change A.id₁ (foldObj A [x]) = reidxA A _ _ (A.id₁ x)
    exact (reidxA_id A (foldObj_singleton x).symm).symm)).hom
  mapIdInv x := (isoB_of_eval_eq w (by
    rw [eval_jHom]; change A.id₁ (foldObj A [x]) = reidxA A _ _ (A.id₁ x)
    exact (reidxA_id A (foldObj_singleton x).symm).symm)).inv
  mapId_inv_hom x := (isoB_of_eval_eq w _).inv_hom
  mapId_hom_inv x := (isoB_of_eval_eq w _).hom_inv
  mapCompHom g f := (isoB_comp_eq w (by
    rw [eval_jHom, eval_jHom, eval_jHom, reidxA_comp])).hom
  mapCompInv g f := (isoB_comp_eq w (by
    rw [eval_jHom, eval_jHom, eval_jHom, reidxA_comp])).inv
  mapComp_inv_hom g f := (isoB_comp_eq w _).inv_hom
  mapComp_hom_inv g f := (isoB_comp_eq w _).hom_inv
  mapComp_natural β α := by
    apply fnorm_inj w; unfold_B
    simp only [fnorm_core_vcomp w, fnorm_core_hcomp w, fnorm_jHom2 w, fnorm_isoB_comp_eq w,
      pos_jHom, phase_jHom w, Label.cz, mapCompHom_jHom,
      mapHom2_hcomp_A, Bool.false_xor, Bool.xor_false]
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    generalize (F.mapCompHom _ _).1 = m1
    generalize (F.mapCompHom _ _).1 = m2
    generalize (F.mapHom2 α).1 = a
    generalize (F.mapHom2 β).1 = b
    have hL : ((b ⊕ₛ a ⊕ₛ m1 ⊕ₛ m2) ⊕ₛ m1) = (m1 ⊕ₛ m1 ⊕ₛ (m2 ⊕ₛ b ⊕ₛ a)) := by ac_rfl
    rw [hL, hcancel]
  map_assoc h g f := by
    apply fnorm_inj w; unfold_B
    simp only [fnorm_core_vcomp w, fnorm_core_hcomp w, fnorm_core_id₂ w, fnorm_jHom2 w, fnorm_isoB_comp_eq w,
      fnorm_core_eqToHom₂ w, pos_jHom, pos_comp1 F w, phase_jHom w, Label.zc, Label.lz,
      mapCompHom_jHom, mapHom2_G_eqToHom₂,
      Bool.false_xor, Bool.xor_false]
    exact assocSign F h g f
  map_leftUnitor f := by
    apply fnorm_inj w; unfold_B
    simp only [fnorm_core_vcomp w, fnorm_core_hcomp w, fnorm_core_id₂ w, fnorm_jHom2 w, fnorm_isoB_comp_eq w,
      pos_jHom, pos_id1, phase_jHom w, Label.cz, mapCompHom_jHom,
      leftUnit w, mapHom2_G_eqToHom₂, Bool.false_xor, Bool.xor_false]
    erw [fnorm_isoB_of_eval_eq w, fnorm_core_eqToHom₂ w, phase_id1, phase_jHom w]; rfl
  map_rightUnitor f := by
    apply fnorm_inj w; unfold_B
    simp only [fnorm_core_vcomp w, fnorm_core_hcomp w, fnorm_core_id₂ w, fnorm_jHom2 w, fnorm_isoB_comp_eq w,
      pos_jHom, pos_id1, phase_jHom w, Label.cz, mapCompHom_jHom,
      rightUnit w, mapHom2_G_eqToHom₂, Bool.false_xor, Bool.xor_false]
    erw [fnorm_isoB_of_eval_eq w, fnorm_core_eqToHom₂ w, phase_id1, phase_jHom w]; rfl

/-- **Choice-free reverse pseudofunctor `E : (freeAltCrans4Tas w).homBicat → A.homBicat`:**
`mapObj x = foldObj A x`, `mapHom p = eval A p` (0 axioms!), `mapHom2 α = α` (identity!). -/
def E : Pseudofunctor (BModel w).homBicat A.homBicat where
  mapObj x := foldObj A x
  mapHom p := eval A p
  mapHom2 α := α
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapIdHom x := A.hom2Cat.id₂ (A.hom2Cat.id₁ (foldObj A x))
  mapIdInv x := A.hom2Cat.id₂ (A.hom2Cat.id₁ (foldObj A x))
  mapId_inv_hom x := A.hom2Cat.id_vcomp _
  mapId_hom_inv x := A.hom2Cat.id_vcomp _
  mapCompHom g f := (eval_comp A g f).inv
  mapCompInv g f := (eval_comp A g f).hom
  mapComp_inv_hom g f := (eval_comp A g f).hom_inv
  mapComp_hom_inv g f := (eval_comp A g f).inv_hom
  mapComp_natural β α := by
    apply w.faithful; unfold_B
    simp only [mapHom2_G_vcomp, mapHom2_isoA_inv]
    erw [mapHom2_freeHcomp_raw]
    simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  map_assoc h g f := by
    apply w.faithful; unfold_B_head
    simp only [mapHom2_G_vcomp, mapHom2_G_hcomp, mapHom2_G_id₂, mapHom2_G_eqToHom₂, mapHom2_isoA_inv]
    erw [mapHom2_s2_eqToHom₂ w, eval_comp_norm F w (comp1 A h g) f, eval_comp_norm F w h g,
        eval_comp_norm F w h (comp1 A g f), eval_comp_norm F w g f,
        pos_comp1 F w, pos_comp1 F w, Label.cl, Label.cr]
    have hph : FreeAlt.phase F (comp1 A (comp1 A h g) f) = FreeAlt.phase F (comp1 A h (comp1 A g f)) := by
      rw [assoc1 A h g f]
    have ha := assocSign F (eval A h) (eval A g) (eval A f)
    rw [hph]
    simp only [Bool.false_xor, Bool.xor_false]
    generalize FreeAlt.phase F (comp1 A h (comp1 A g f)) = p0
    generalize FreeAlt.phase F (comp1 A h g) = phg
    generalize FreeAlt.phase F (comp1 A g f) = pgf
    generalize FreeAlt.phase F h = ph
    generalize FreeAlt.phase F g = pg
    generalize FreeAlt.phase F f = pf
    generalize Label.c (pos F h) (pos F g) = chg
    generalize Label.c (pos F g) (pos F f) = cgf
    generalize Label.c (pos F h) (pos F f) = chf
    generalize (F.mapCompHom (eval A (comp1 A h g)) (eval A f)).1 = m1
    generalize (F.mapCompHom (eval A h) (eval A (comp1 A g f))).1 = m2
    generalize (F.mapCompHom (eval A h) (eval A g)).1 = mhg at ha
    generalize (F.mapCompHom (eval A g) (eval A f)).1 = mgf at ha
    generalize (F.mapCompHom (A.comp₁ (eval A h) (eval A g)) (eval A f)).1 = mL at ha
    generalize (F.mapCompHom (eval A h) (A.comp₁ (eval A g) (eval A f))).1 = mR at ha
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    have hL : ((p0 ⊕ₛ phg ⊕ₛ pf ⊕ₛ (chf ⊕ₛ cgf) ⊕ₛ m1) ⊕ₛ ((phg ⊕ₛ ph ⊕ₛ pg ⊕ₛ chg ⊕ₛ mhg) ⊕ₛ mL ⊕ₛ m1)) =
              (phg ⊕ₛ phg ⊕ₛ m1 ⊕ₛ m1 ⊕ₛ (p0 ⊕ₛ ph ⊕ₛ pg ⊕ₛ pf ⊕ₛ chg ⊕ₛ cgf ⊕ₛ chf ⊕ₛ (mL ⊕ₛ mhg))) := by ac_rfl
    have hR : ((p0 ⊕ₛ ph ⊕ₛ pgf ⊕ₛ (chg ⊕ₛ chf) ⊕ₛ m2) ⊕ₛ ((pgf ⊕ₛ pg ⊕ₛ pf ⊕ₛ cgf ⊕ₛ mgf) ⊕ₛ mR ⊕ₛ m2)) =
              (pgf ⊕ₛ pgf ⊕ₛ m2 ⊕ₛ m2 ⊕ₛ (p0 ⊕ₛ ph ⊕ₛ pg ⊕ₛ pf ⊕ₛ chg ⊕ₛ cgf ⊕ₛ chf ⊕ₛ (mR ⊕ₛ mgf))) := by ac_rfl
    rw [hL, hR, ha]
    repeat rw [hcancel]
  map_leftUnitor f := by
    apply w.faithful; unfold_B_head
    simp only [mapHom2_G_vcomp, mapHom2_G_hcomp, mapHom2_G_id₂, mapHom2_A_hom2Cat_id₂,
        mapHom2_G_eqToHom₂, mapHom2_isoA_inv]
    erw [mapHom2_s2_eqToHom₂ w]
    have hph : FreeAlt.phase F (comp1 A (id1 A _) f) = FreeAlt.phase F f := by rw [id_comp1 A f]
    erw [eval_comp_norm F w (id1 A _) f, hph, phase_id1, pos_id1, Label.cz]
    have hlu : (F.mapCompHom (eval A (id1 A _)) (eval A f)).1 = false := leftUnit w (eval A f)
    erw [hlu, (A.G.hom A.o A.o).hcomp_id, mapHom2_G_id₂]
    simp only [Bool.false_xor, Bool.xor_false, Bool.xor_self]
  map_rightUnitor f := by
    apply w.faithful; unfold_B_head
    simp only [mapHom2_G_vcomp, mapHom2_G_hcomp, mapHom2_G_id₂, mapHom2_A_hom2Cat_id₂,
        mapHom2_G_eqToHom₂, mapHom2_isoA_inv]
    erw [mapHom2_s2_eqToHom₂ w]
    have hph : FreeAlt.phase F (comp1 A f (id1 A _)) = FreeAlt.phase F f := by rw [comp1_id A f]
    erw [eval_comp_norm F w f (id1 A _), hph, phase_id1, pos_id1, Label.zc]
    have hru : (F.mapCompHom (eval A f) (eval A (id1 A _))).1 = false := rightUnit w (eval A f)
    erw [hru, (A.G.hom A.o A.o).hcomp_id, mapHom2_G_id₂]
    simp only [Bool.false_xor, Bool.xor_false, Bool.xor_self]

/-! ## 3. Unit `Id_A ≃ E ∘ J` and Counit `J ∘ E ≃ Id_B` (`freeAltBiequiv`) -/

private theorem eqToHom₁_comp_A {x y z : A.hom2Cat.Obj} (h1 : x = y) (h2 : y = z) :
    A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ h2) (A.hom2Cat.eqToHom₁ h1) =
    A.hom2Cat.eqToHom₁ (h1.trans h2) := by
  cases h1; cases h2; exact A.hom2Cat.id_comp₁ _

private theorem eqToHom₁_nat_A {x y : A.hom2Cat.Obj} (u : A.hom2Cat.Hom x y) :
    A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ (foldObj_singleton y).symm) u =
    A.hom2Cat.comp₁ (eval A (jHom u)) (A.hom2Cat.eqToHom₁ (foldObj_singleton x).symm) := by
  rw [eval_jHom]
  have hsub : ∀ {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (f : A.Hom x₁ y₁),
      A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ hy) f = A.hom2Cat.comp₁ (reidxA A hx hy f) (A.hom2Cat.eqToHom₁ hx) := by
    intro _ _ _ _ hx hy f; cases hx; cases hy
    exact (A.hom2Cat.id_comp₁ f).trans (A.hom2Cat.comp₁_id f).symm
  exact hsub (foldObj_singleton x).symm (foldObj_singleton y).symm u

private theorem eqToHom₁_nat_inv_A {x y : A.hom2Cat.Obj} (u : A.hom2Cat.Hom x y) :
    A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ (foldObj_singleton y)) (eval A (jHom u)) =
    A.hom2Cat.comp₁ u (A.hom2Cat.eqToHom₁ (foldObj_singleton x)) := by
  rw [eval_jHom]
  have hsub : ∀ {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (f : A.Hom x₁ y₁),
      A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ hy.symm) (reidxA A hx hy f) = A.hom2Cat.comp₁ f (A.hom2Cat.eqToHom₁ hx.symm) := by
    intro _ _ _ _ hx hy f; cases hx; cases hy
    exact (A.hom2Cat.id_comp₁ f).trans (A.hom2Cat.comp₁_id f).symm
  exact hsub (foldObj_singleton x).symm (foldObj_singleton y).symm u

private theorem mapCompHom_eqToHom₁L (w : Laws A F) {x y z : A.hom2Cat.Obj}
    (h : y = z) (f : A.hom2Cat.Hom x y) :
    (F.mapCompHom (A.hom2Cat.eqToHom₁ h) f).1 = false := by
  cases h; exact leftUnit w f

private theorem mapCompHom_eqToHom₁R (w : Laws A F) {x y z : A.hom2Cat.Obj}
    (g : A.hom2Cat.Hom y z) (h : x = y) :
    (F.mapCompHom g (A.hom2Cat.eqToHom₁ h)).1 = false := by
  cases h; exact rightUnit w g

private theorem mapHom2_jHom2_raw (w : Laws A F) {x y : A.Obj} {u v : A.Hom x y} (α : A.Hom2 u v) :
    (F.mapHom2 (jHom2 α)).1 = (F.mapHom2 α).1 := by
  have h1 := fnorm_jHom2 w α
  unfold fnorm at h1
  rw [phase_jHom w, phase_jHom w, Bool.xor_false, Bool.xor_false] at h1
  exact h1

private theorem mapHom2_isoB_of_eval_eq_raw {x y : List A.Obj} {p q : Hom1 A x y}
    (h : eval A p = eval A q) : (F.mapHom2 (isoB_of_eval_eq w h).hom).1 = false :=
  eqSign F h

private theorem mapHom2_isoB_comp_eq_raw {x y z : List A.Obj} {g : Hom1 A y z} {f : Hom1 A x y}
    {p : Hom1 A x z} (h : A.comp₁ (eval A g) (eval A f) = eval A p) :
    (F.mapHom2 (isoB_comp_eq w h).hom).1 = (F.mapHom2 (eval_comp A g f).hom).1 := by
  unfold isoB_comp_eq isoB_of_isoA
  rw [mapHom2_isoA_trans, mapHom2_isoA_eq, Bool.false_xor]

private theorem comp_eqToHom₁L {x y z : A.hom2Cat.Obj} (h : y = z) (f : A.hom2Cat.Hom x y) :
    A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ h) f = reidxA A rfl h f := by
  cases h; exact A.hom2Cat.id_comp₁ f

private theorem comp_eqToHom₁R {x y z : A.hom2Cat.Obj} (g : A.hom2Cat.Hom y z) (h : x = y) :
    A.hom2Cat.comp₁ g (A.hom2Cat.eqToHom₁ h) = reidxA A h.symm rfl g := by
  cases h; exact A.hom2Cat.comp₁_id g

/-- Unit transformation `Id_A ⇒ E ∘ J` via `eqToHom₁ (foldObj_singleton x).symm`. -/
def unitTo : PseudonaturalTrans (Pseudofunctor.id A.homBicat) (Pseudofunctor.comp (E w) (J w)) where
  app x := A.hom2Cat.eqToHom₁ (foldObj_singleton x).symm
  natHom u := A.hom2Cat.eqToHom₂ (eqToHom₁_nat_A u)
  natInv u := A.hom2Cat.eqToHom₂ (eqToHom₁_nat_A u).symm
  nat_inv_hom u := by apply w.faithful; simp only [Pseudofunctor.comp, Pseudofunctor.id, E, J, mapHom2_A_hom2Cat_vcomp, mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂, mapHom2_A_hom2Cat_id₂]; rfl
  nat_hom_inv u := by apply w.faithful; simp only [Pseudofunctor.comp, Pseudofunctor.id, E, J, mapHom2_A_hom2Cat_vcomp, mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂, mapHom2_A_hom2Cat_id₂]; rfl
  nat_naturality α := by
    apply w.faithful
    simp only [Pseudofunctor.comp, Pseudofunctor.id, E, J,
      mapHom2_A_hom2Cat_vcomp, mapHom2_A_hom2Cat_hcomp, mapHom2_A_hom2Cat_id₂, mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂,
      mapHom2_jHom2_raw w, mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w,
      Bool.false_xor, Bool.xor_false]
  nat_id x := by
    apply w.faithful
    simp only [Pseudofunctor.comp, Pseudofunctor.id, E, J,
      mapHom2_A_hom2Cat_vcomp, mapHom2_A_hom2Cat_hcomp, mapHom2_A_hom2Cat_id₂,
      mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂,
      mapHom2_isoB_of_eval_eq_raw w, mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w,
      Bool.false_xor, Bool.xor_false]
    erw [mapHom2_A_hom2Cat_vcomp, mapHom2_isoB_of_eval_eq_raw w, mapHom2_A_hom2Cat_id₂,
         mapHom2_A_eqToHom₂, mapHom2_A_eqToHom₂]
    try simp only [Bool.false_xor, Bool.xor_false]
  nat_comp g f := by
    apply w.faithful
    simp only [Pseudofunctor.comp, Pseudofunctor.id, E, J,
      mapHom2_A_hom2Cat_vcomp, mapHom2_A_hom2Cat_hcomp, mapHom2_A_hom2Cat_id₂,
      mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂,
      mapHom2_isoB_comp_eq_raw w, mapHom2_isoA_inv,
      mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w,
      comp_eqToHom₁L, comp_eqToHom₁R, eval_jHom, reidxA_trans, mapCompHom_reidxA F,
      Bool.false_xor, Bool.xor_false, Bool.xor_self]
    erw [mapHom2_A_hom2Cat_vcomp, mapHom2_isoB_comp_eq_raw w, mapHom2_isoA_inv,
         mapHom2_A_eqToHom₂, mapHom2_A_eqToHom₂, mapHom2_A_eqToHom₂]
    try erw [mapHom2_A_eqToHom₂]
    try erw [mapHom2_A_eqToHom₂]
    try erw [eqToHom₁_nat_A f]
    try erw [eqToHom₁_nat_A g]
    try erw [eqToHom₁_nat_inv_A f]
    try erw [eqToHom₁_nat_inv_A g]
    simp only [Bool.false_xor, Bool.xor_false, Bool.xor_self]
    try exact (Bool.xor_self _).symm
    try exact Bool.xor_self _

/-- Inverse unit transformation `E ∘ J ⇒ Id_A` via `eqToHom₁ (foldObj_singleton x)`. -/
def unitInv : PseudonaturalTrans (Pseudofunctor.comp (E w) (J w)) (Pseudofunctor.id A.homBicat) where
  app x := A.hom2Cat.eqToHom₁ (foldObj_singleton x)
  natHom u := A.hom2Cat.eqToHom₂ (eqToHom₁_nat_inv_A u)
  natInv u := A.hom2Cat.eqToHom₂ (eqToHom₁_nat_inv_A u).symm
  nat_inv_hom u := by apply w.faithful; simp only [Pseudofunctor.comp, Pseudofunctor.id, E, J, mapHom2_A_hom2Cat_vcomp, mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂, mapHom2_A_hom2Cat_id₂]; rfl
  nat_hom_inv u := by apply w.faithful; simp only [Pseudofunctor.comp, Pseudofunctor.id, E, J, mapHom2_A_hom2Cat_vcomp, mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂, mapHom2_A_hom2Cat_id₂]; rfl
  nat_naturality α := by
    apply w.faithful
    simp only [Pseudofunctor.comp, Pseudofunctor.id, E, J,
      mapHom2_A_hom2Cat_vcomp, mapHom2_A_hom2Cat_hcomp, mapHom2_A_hom2Cat_id₂, mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂,
      mapHom2_jHom2_raw w, mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w,
      Bool.false_xor, Bool.xor_false]
  nat_id x := by
    apply w.faithful
    simp only [Pseudofunctor.comp, Pseudofunctor.id, E, J,
      mapHom2_A_hom2Cat_vcomp, mapHom2_A_hom2Cat_hcomp, mapHom2_A_hom2Cat_id₂,
      mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂,
      mapHom2_isoB_of_eval_eq_raw w, mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w,
      Bool.false_xor, Bool.xor_false]
    erw [mapHom2_A_hom2Cat_vcomp, mapHom2_isoB_of_eval_eq_raw w, mapHom2_A_hom2Cat_id₂,
         mapHom2_A_eqToHom₂, mapHom2_A_eqToHom₂]
    try simp only [Bool.false_xor, Bool.xor_false]
  nat_comp g f := by
    apply w.faithful
    simp only [Pseudofunctor.comp, Pseudofunctor.id, E, J,
      mapHom2_A_hom2Cat_vcomp, mapHom2_A_hom2Cat_hcomp, mapHom2_A_hom2Cat_id₂,
      mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂,
      mapHom2_isoB_comp_eq_raw w, mapHom2_isoA_inv,
      mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w,
      comp_eqToHom₁L, comp_eqToHom₁R, eval_jHom, reidxA_trans, mapCompHom_reidxA F,
      Bool.false_xor, Bool.xor_false, Bool.xor_self]
    erw [mapHom2_A_hom2Cat_vcomp, mapHom2_isoB_comp_eq_raw w, mapHom2_isoA_inv,
         mapHom2_A_eqToHom₂, mapHom2_A_eqToHom₂, mapHom2_A_eqToHom₂]
    try erw [mapHom2_A_eqToHom₂]
    try erw [mapHom2_A_eqToHom₂]
    try erw [eqToHom₁_nat_A f]
    try erw [eqToHom₁_nat_A g]
    try erw [eqToHom₁_nat_inv_A f]
    try erw [eqToHom₁_nat_inv_A g]
    simp only [Bool.false_xor, Bool.xor_false, Bool.xor_self]
    try exact (Bool.xor_self _).symm
    try exact Bool.xor_self _

private def unitEquiv_unit :
    InvertibleModification (PseudonaturalTrans.id (Pseudofunctor.id A.homBicat))
      (PseudonaturalTrans.vcomp (unitInv w) (unitTo w)) where
  hom :=
    { app := fun x => A.hom2Cat.eqToHom₂ (by
        change A.hom2Cat.id₁ x = A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ (foldObj_singleton x)) (A.hom2Cat.eqToHom₁ (foldObj_singleton x).symm)
        rw [eqToHom₁_comp_A]; rfl)
      naturality := fun u => by
        apply w.faithful
        simp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Pseudofunctor.comp, Pseudofunctor.id, E, J, unitTo, unitInv,
          mapHom2_AB_vcomp, mapHom2_AB_hcomp, mapHom2_AB_id₂,
          mapHom2_AB_assoc_hom, mapHom2_AB_assoc_inv,
          mapHom2_AB_leftUnitor_hom, mapHom2_AB_leftUnitor_inv,
          mapHom2_AB_rightUnitor_hom, mapHom2_AB_rightUnitor_inv,
          mapHom2_A_hom2Cat_vcomp, mapHom2_A_hom2Cat_hcomp, mapHom2_A_hom2Cat_id₂, mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂,
          mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w, eqToHom₁_comp_A, leftUnit w, rightUnit w,
          Bool.false_xor, Bool.xor_false]
        try erw [mapHom2_A_eqToHom₂]
        try erw [mapHom2_A_eqToHom₂]
        try erw [mapHom2_A_eqToHom₂]
        try erw [eqToHom₁_comp_A]
        try erw [eqToHom₁_comp_A]
        simp only [mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w, leftUnit w, rightUnit w,
          Bool.false_xor, Bool.xor_false] }
  inv :=
    { app := fun x => A.hom2Cat.eqToHom₂ (by
        change A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ (foldObj_singleton x)) (A.hom2Cat.eqToHom₁ (foldObj_singleton x).symm) = A.hom2Cat.id₁ x
        rw [eqToHom₁_comp_A]; rfl)
      naturality := fun u => by
        apply w.faithful
        simp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Pseudofunctor.comp, Pseudofunctor.id, E, J, unitTo, unitInv,
          mapHom2_AB_vcomp, mapHom2_AB_hcomp, mapHom2_AB_id₂,
          mapHom2_AB_assoc_hom, mapHom2_AB_assoc_inv,
          mapHom2_AB_leftUnitor_hom, mapHom2_AB_leftUnitor_inv,
          mapHom2_AB_rightUnitor_hom, mapHom2_AB_rightUnitor_inv,
          mapHom2_A_hom2Cat_vcomp, mapHom2_A_hom2Cat_hcomp, mapHom2_A_hom2Cat_id₂, mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂,
          mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w, eqToHom₁_comp_A, leftUnit w, rightUnit w,
          Bool.false_xor, Bool.xor_false]
        try erw [mapHom2_A_eqToHom₂]
        try erw [mapHom2_A_eqToHom₂]
        try erw [mapHom2_A_eqToHom₂]
        try erw [eqToHom₁_comp_A]
        try erw [eqToHom₁_comp_A]
        simp only [mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w, leftUnit w, rightUnit w,
          Bool.false_xor, Bool.xor_false] }
  inv_hom := by
    intro x; apply w.faithful
    simp only [mapHom2_A_hom2Cat_vcomp, mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂, mapHom2_A_hom2Cat_id₂]; rfl
  hom_inv := by
    intro x; apply w.faithful
    simp only [mapHom2_A_hom2Cat_vcomp, mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂, mapHom2_A_hom2Cat_id₂]; rfl

private def unitEquiv_counit :
    InvertibleModification (PseudonaturalTrans.vcomp (unitTo w) (unitInv w))
      (PseudonaturalTrans.id (Pseudofunctor.comp (E w) (J w))) where
  hom :=
    { app := fun x => A.hom2Cat.eqToHom₂ (by
        change A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ (foldObj_singleton x).symm) (A.hom2Cat.eqToHom₁ (foldObj_singleton x)) = A.hom2Cat.id₁ (foldObj A [x])
        rw [eqToHom₁_comp_A]; rfl)
      naturality := fun u => by
        apply w.faithful
        simp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Pseudofunctor.comp, Pseudofunctor.id, E, J, unitTo, unitInv,
          mapHom2_AB_vcomp, mapHom2_AB_hcomp, mapHom2_AB_id₂,
          mapHom2_AB_assoc_hom, mapHom2_AB_assoc_inv,
          mapHom2_AB_leftUnitor_hom, mapHom2_AB_leftUnitor_inv,
          mapHom2_AB_rightUnitor_hom, mapHom2_AB_rightUnitor_inv,
          mapHom2_A_hom2Cat_vcomp, mapHom2_A_hom2Cat_hcomp, mapHom2_A_hom2Cat_id₂, mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂,
          mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w, eqToHom₁_comp_A, leftUnit w, rightUnit w,
          Bool.false_xor, Bool.xor_false]
        try erw [mapHom2_A_eqToHom₂]
        try erw [mapHom2_A_eqToHom₂]
        try erw [mapHom2_A_eqToHom₂]
        try erw [eqToHom₁_comp_A]
        try erw [eqToHom₁_comp_A]
        simp only [mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w, leftUnit w, rightUnit w,
          Bool.false_xor, Bool.xor_false] }
  inv :=
    { app := fun x => A.hom2Cat.eqToHom₂ (by
        change A.hom2Cat.id₁ (foldObj A [x]) = A.hom2Cat.comp₁ (A.hom2Cat.eqToHom₁ (foldObj_singleton x).symm) (A.hom2Cat.eqToHom₁ (foldObj_singleton x))
        rw [eqToHom₁_comp_A]; rfl)
      naturality := fun u => by
        apply w.faithful
        simp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Pseudofunctor.comp, Pseudofunctor.id, E, J, unitTo, unitInv,
          mapHom2_AB_vcomp, mapHom2_AB_hcomp, mapHom2_AB_id₂,
          mapHom2_AB_assoc_hom, mapHom2_AB_assoc_inv,
          mapHom2_AB_leftUnitor_hom, mapHom2_AB_leftUnitor_inv,
          mapHom2_AB_rightUnitor_hom, mapHom2_AB_rightUnitor_inv,
          mapHom2_A_hom2Cat_vcomp, mapHom2_A_hom2Cat_hcomp, mapHom2_A_hom2Cat_id₂, mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂,
          mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w, eqToHom₁_comp_A, leftUnit w, rightUnit w,
          Bool.false_xor, Bool.xor_false]
        try erw [mapHom2_A_eqToHom₂]
        try erw [mapHom2_A_eqToHom₂]
        try erw [mapHom2_A_eqToHom₂]
        try erw [eqToHom₁_comp_A]
        try erw [eqToHom₁_comp_A]
        simp only [mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w, leftUnit w, rightUnit w,
          Bool.false_xor, Bool.xor_false] }
  inv_hom := by
    intro x; apply w.faithful
    simp only [mapHom2_A_hom2Cat_vcomp, mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂, mapHom2_A_hom2Cat_id₂]; rfl
  hom_inv := by
    intro x; apply w.faithful
    simp only [mapHom2_A_hom2Cat_vcomp, mapHom2_A_eqToHom₂, mapHom2_A_core_eqToHom₂, mapHom2_A_hom2Cat_id₂]; rfl

/-- Adjoint equivalence `Id_A ≃ E ∘ J` in `A.homBicat`. -/
def unitEquiv : PseudonaturalAdjointEquiv (Pseudofunctor.id A.homBicat) (Pseudofunctor.comp (E w) (J w)) where
  toFun := unitTo w
  invFun := unitInv w
  unit := unitEquiv_unit w
  counit := unitEquiv_counit w
  triangle_left x := by
    apply w.faithful
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, E, J, unitTo, unitInv, unitEquiv_unit, unitEquiv_counit]
    erw [mapHom2_triangle_A, mapHom2_A_hom2Cat_hcomp, mapHom2_A_hom2Cat_hcomp]
    simp only [mapHom2_A_hom2Cat_id₂, mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w,
      eqToHom₁_comp_A, leftUnit w, rightUnit w, Bool.false_xor, Bool.xor_false]
    erw [mapHom2_A_eqToHom₂, mapHom2_A_eqToHom₂, mapHom2_A_eqToHom₂, mapHom2_A_eqToHom₂, mapHom2_A_eqToHom₂]; rfl
  triangle_right x := by
    apply w.faithful
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, E, J, unitTo, unitInv, unitEquiv_unit, unitEquiv_counit]
    erw [mapHom2_triangle_A, mapHom2_A_hom2Cat_hcomp, mapHom2_A_hom2Cat_hcomp]
    simp only [mapHom2_A_hom2Cat_id₂, mapCompHom_eqToHom₁L w, mapCompHom_eqToHom₁R w,
      eqToHom₁_comp_A, leftUnit w, rightUnit w, Bool.false_xor, Bool.xor_false]
    erw [mapHom2_A_eqToHom₂, mapHom2_A_eqToHom₂, mapHom2_A_eqToHom₂, mapHom2_A_eqToHom₂, mapHom2_A_eqToHom₂]; rfl

/-- Counit 1-cells `[foldObj A x] → x` and `x → [foldObj A x]` in `Hom1 A`. -/
def counitApp (x : List A.Obj) : Hom1 A [foldObj A x] x :=
  eqArrow (foldObj_singleton (foldObj A x))

def counitInvApp (x : List A.Obj) : Hom1 A x [foldObj A x] :=
  eqArrow (foldObj_singleton (foldObj A x)).symm

private theorem eval_counit_nat {x y : List A.Obj} (p : Hom1 A x y) :
    A.comp₁ (eval A (counitApp y)) (eval A (jHom (eval A p))) =
    A.comp₁ (eval A p) (eval A (counitApp x)) := by
  rw [counitApp, counitApp, eval_eqArrow, eval_eqArrow, eval_jHom, comp_reidxIdL, comp_reidxIdR, reidxA_trans]

private theorem eval_counitInv_nat {x y : List A.Obj} (p : Hom1 A x y) :
    A.comp₁ (eval A (counitInvApp y)) (eval A p) =
    A.comp₁ (eval A (jHom (eval A p))) (eval A (counitInvApp x)) := by
  rw [counitInvApp, counitInvApp, eval_eqArrow, eval_eqArrow, eval_jHom, comp_reidxIdL, comp_reidxIdR, reidxA_trans]

private theorem fnorm_counitTo_nat {x y : List A.Obj} (p : Hom1 A x y) :
    fnorm F (isoB_comp_comp w (eval_counit_nat p)).hom = FreeAlt.phase F p := by
  rw [fnorm_isoB_comp_comp w]
  simp only [counitApp, pos_eqArrow, pos_jHom, phase_eqArrow w, phase_jHom w,
    Label.cz, Label.zc, mapCompHom_eval_eqArrowL w, mapCompHom_eval_eqArrowR w,
    Bool.false_xor, Bool.xor_false]

private theorem fnorm_counitInv_nat {x y : List A.Obj} (p : Hom1 A x y) :
    fnorm F (isoB_comp_comp w (eval_counitInv_nat p)).hom = FreeAlt.phase F p := by
  rw [fnorm_isoB_comp_comp w]
  simp only [counitInvApp, pos_eqArrow, pos_jHom, phase_eqArrow w, phase_jHom w,
    Label.cz, Label.zc, mapCompHom_eval_eqArrowL w, mapCompHom_eval_eqArrowR w,
    Bool.false_xor, Bool.xor_false]

/-- Counit transformation `J ∘ E ⇒ Id_B`. -/
def counitTo : PseudonaturalTrans (Pseudofunctor.comp (J w) (E w)) (Pseudofunctor.id (BModel w).homBicat) where
  app := counitApp
  natHom p := (isoB_comp_comp w (eval_counit_nat p)).hom
  natInv p := (isoB_comp_comp w (eval_counit_nat p)).inv
  nat_inv_hom p := (isoB_comp_comp w (eval_counit_nat p)).inv_hom
  nat_hom_inv p := (isoB_comp_comp w (eval_counit_nat p)).hom_inv
  nat_naturality := fun {a b f g} α => by
    apply fnorm_inj w
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, E, J]
    revert a b f g α; unfold_B_head; intro a b f g α
    simp_B_fnorm w
    erw [fnorm_counitTo_nat w f, fnorm_counitTo_nat w g, fnorm_jHom2 w]
    simp only [counitApp, pos_jHom, pos_eqArrow, Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
    unfold fnorm
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    generalize (F.mapHom2 α).1 = a
    generalize FreeAlt.phase F f = p1
    generalize FreeAlt.phase F g = p2
    have h : ((a ⊕ₛ p1 ⊕ₛ p2) ⊕ₛ p1) = (p1 ⊕ₛ p1 ⊕ₛ (p2 ⊕ₛ a)) := by ac_rfl
    rw [h, hcancel]
  nat_id := fun x => by
    apply fnorm_inj w
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, E, J]
    revert x; unfold_B_head; intro x
    simp_B_fnorm w
    erw [fnorm_counitTo_nat w, fnorm_jHom2 w, fnorm_isoB_of_eval_eq w]
    simp only [counitApp, pos_jHom, pos_eqArrow, pos_id1, phase_jHom w, phase_eqArrow w, phase_id1,
      Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
    erw [fnorm_s2_eqToHom₂ w, mapHom2_G_id₂]; rfl
  nat_comp := fun {a b c} g f => by
    apply fnorm_inj w
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, E, J]
    revert a b c g f; unfold_B_head; intro a b c g f
    simp_B_fnorm w
    erw [fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w,
         fnorm_counitTo_nat w (comp1 A g f), fnorm_counitTo_nat w g, fnorm_counitTo_nat w f,
         fnorm_jHom2 w, fnorm_isoB_comp_eq w]
    simp only [counitApp, pos_jHom, pos_eqArrow, pos_comp1 F w, phase_jHom w, phase_eqArrow w,
      Label.cz, Label.zc, Label.lz, Label.rz, mapCompHom_jHom,
      mapHom2_isoA_inv, eval_comp_norm F w g f, Bool.false_xor, Bool.xor_false]
    generalize FreeAlt.phase F (comp1 A g f) = p0
    generalize FreeAlt.phase F g = pg
    generalize FreeAlt.phase F f = pf
    generalize Label.c (pos F g) (pos F f) = cgf
    generalize (F.mapCompHom (eval A g) (eval A f)).1 = mgf
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    have hL : (p0 ⊕ₛ (p0 ⊕ₛ pg ⊕ₛ pf ⊕ₛ cgf ⊕ₛ mgf) ⊕ₛ mgf) =
              (p0 ⊕ₛ p0 ⊕ₛ mgf ⊕ₛ mgf ⊕ₛ (pg ⊕ₛ pf ⊕ₛ cgf)) := by ac_rfl
    have hR : ((pf ⊕ₛ cgf) ⊕ₛ pg) = (pg ⊕ₛ pf ⊕ₛ cgf) := by ac_rfl
    rw [hL, hR]; repeat rw [hcancel]

/-- Inverse counit transformation `Id_B ⇒ J ∘ E`. -/
def counitInv : PseudonaturalTrans (Pseudofunctor.id (BModel w).homBicat) (Pseudofunctor.comp (J w) (E w)) where
  app := counitInvApp
  natHom p := (isoB_comp_comp w (eval_counitInv_nat p)).hom
  natInv p := (isoB_comp_comp w (eval_counitInv_nat p)).inv
  nat_inv_hom p := (isoB_comp_comp w (eval_counitInv_nat p)).inv_hom
  nat_hom_inv p := (isoB_comp_comp w (eval_counitInv_nat p)).hom_inv
  nat_naturality := fun {a b f g} α => by
    apply fnorm_inj w
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, E, J]
    revert a b f g α; unfold_B_head; intro a b f g α
    simp_B_fnorm w
    erw [fnorm_counitInv_nat w f, fnorm_counitInv_nat w g, fnorm_jHom2 w]
    simp only [counitInvApp, pos_jHom, pos_eqArrow, Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
    unfold fnorm
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    generalize (F.mapHom2 α).1 = a
    generalize FreeAlt.phase F f = p1
    generalize FreeAlt.phase F g = p2
    have h : (p2 ⊕ₛ (a ⊕ₛ p1 ⊕ₛ p2)) = (p2 ⊕ₛ p2 ⊕ₛ (a ⊕ₛ p1)) := by ac_rfl
    rw [h, hcancel]
  nat_id := fun x => by
    apply fnorm_inj w
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, E, J]
    revert x; unfold_B_head; intro x
    simp_B_fnorm w
    erw [fnorm_counitInv_nat w, fnorm_jHom2 w, fnorm_isoB_of_eval_eq w]
    simp only [counitInvApp, pos_jHom, pos_eqArrow, pos_id1, phase_jHom w, phase_eqArrow w, phase_id1,
      Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
    erw [fnorm_s2_eqToHom₂ w, mapHom2_G_id₂]; rfl
  nat_comp := fun {a b c} g f => by
    apply fnorm_inj w
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, E, J]
    revert a b c g f; unfold_B_head; intro a b c g f
    simp_B_fnorm w
    erw [fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w,
         fnorm_counitInv_nat w (comp1 A g f), fnorm_counitInv_nat w g, fnorm_counitInv_nat w f,
         fnorm_jHom2 w, fnorm_isoB_comp_eq w]
    simp only [counitInvApp, pos_jHom, pos_eqArrow, pos_comp1 F w, phase_jHom w, phase_eqArrow w,
      Label.cz, Label.zc, Label.lz, Label.rz, mapCompHom_jHom,
      mapHom2_isoA_inv, eval_comp_norm F w g f, Bool.false_xor, Bool.xor_false]
    generalize FreeAlt.phase F (comp1 A g f) = p0
    generalize FreeAlt.phase F g = pg
    generalize FreeAlt.phase F f = pf
    generalize Label.c (pos F g) (pos F f) = cgf
    generalize (F.mapCompHom (eval A g) (eval A f)).1 = mgf
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    have hR : (((p0 ⊕ₛ pg ⊕ₛ pf ⊕ₛ cgf ⊕ₛ mgf) ⊕ₛ mgf) ⊕ₛ pf ⊕ₛ pg ⊕ₛ cgf) =
              (pg ⊕ₛ pg ⊕ₛ pf ⊕ₛ pf ⊕ₛ cgf ⊕ₛ cgf ⊕ₛ mgf ⊕ₛ mgf ⊕ₛ p0) := by ac_rfl
    rw [hR]; repeat rw [hcancel]

private theorem eval_counit_unit_eq (x : List A.Obj) :
    A.comp₁ (eval A (counitInvApp x)) (eval A (counitApp x)) = eval A (id1 A [foldObj A x]) := by
  dsimp only [counitInvApp, counitApp]; rw [eval_eqArrow, eval_eqArrow, comp_reidxIdR, reidxA_trans]; exact reidxA_id A _

private theorem eval_counit_counit_eq (x : List A.Obj) :
    A.comp₁ (eval A (counitApp x)) (eval A (counitInvApp x)) = eval A (id1 A x) := by
  dsimp only [counitApp, counitInvApp]; rw [eval_eqArrow, eval_eqArrow, comp_reidxIdR, reidxA_trans]; exact reidxA_id A _

private theorem fnorm_counit_unit_hom (x : List A.Obj) :
    fnorm F (isoB_comp_eq w (eval_counit_unit_eq x)).hom = false := by
  rw [fnorm_isoB_comp_eq w]
  simp only [counitInvApp, counitApp, phase_eqArrow w, phase_id1, pos_eqArrow, Label.cz,
    Bool.false_xor, Bool.xor_false]
  rw [eval_eqArrow, mapCompHom_eqArrowL w]

private theorem fnorm_counit_unit_inv (x : List A.Obj) :
    fnorm F (isoB_comp_eq w (eval_counit_unit_eq x)).inv = false := by
  have hi := congrArg (fnorm F) (isoB_comp_eq w (eval_counit_unit_eq x)).inv_hom
  erw [fnorm_B_vcomp w, fnorm_B_id₂ w, fnorm_counit_unit_hom w, Bool.xor_false] at hi
  exact hi

private theorem fnorm_counit_counit_hom (x : List A.Obj) :
    fnorm F (isoB_comp_eq w (eval_counit_counit_eq x)).hom = false := by
  rw [fnorm_isoB_comp_eq w]
  simp only [counitApp, counitInvApp, phase_eqArrow w, phase_id1, pos_eqArrow, Label.cz,
    Bool.false_xor, Bool.xor_false]
  rw [eval_eqArrow, mapCompHom_eqArrowL w]

private theorem fnorm_counit_counit_inv (x : List A.Obj) :
    fnorm F (isoB_comp_eq w (eval_counit_counit_eq x)).inv = false := by
  have hi := congrArg (fnorm F) (isoB_comp_eq w (eval_counit_counit_eq x)).inv_hom
  erw [fnorm_B_vcomp w, fnorm_B_id₂ w, fnorm_counit_counit_hom w, Bool.xor_false] at hi
  exact hi

private def counitEquiv_unit :
    InvertibleModification (PseudonaturalTrans.id (Pseudofunctor.comp (J w) (E w)))
      (PseudonaturalTrans.vcomp (counitInv w) (counitTo w)) where
  hom :=
    { app := fun x => (isoB_comp_eq w (eval_counit_unit_eq x)).inv
      naturality := fun {a b} p => by
        apply fnorm_inj w
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Pseudofunctor.comp, Pseudofunctor.id,
          E, J, counitTo, counitInv]
        revert a b p; unfold_B_head; intro a b p
        simp_B_fnorm w
        erw [fnorm_counit_unit_inv w, fnorm_counit_unit_inv w, fnorm_counitTo_nat w p, fnorm_counitInv_nat w p]
        repeat erw [fnorm_s2_eqToHom₂ w]
        simp only [counitApp, counitInvApp, pos_jHom, pos_eqArrow, pos_id1, pos_comp1 F w,
          Label.cz, Label.zc, Label.lz, Label.rz, Bool.false_xor, Bool.xor_false, Bool.xor_self] }
  inv :=
    { app := fun x => (isoB_comp_eq w (eval_counit_unit_eq x)).hom
      naturality := fun {a b} p => by
        apply fnorm_inj w
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Pseudofunctor.comp, Pseudofunctor.id,
          E, J, counitTo, counitInv]
        revert a b p; unfold_B_head; intro a b p
        simp_B_fnorm w
        erw [fnorm_counit_unit_hom w, fnorm_counit_unit_hom w, fnorm_counitTo_nat w p, fnorm_counitInv_nat w p]
        repeat erw [fnorm_s2_eqToHom₂ w]
        simp only [counitApp, counitInvApp, pos_jHom, pos_eqArrow, pos_id1, pos_comp1 F w,
          Label.cz, Label.zc, Label.lz, Label.rz, Bool.false_xor, Bool.xor_false, Bool.xor_self] }
  inv_hom := fun x => (isoB_comp_eq w (eval_counit_unit_eq x)).hom_inv
  hom_inv := fun x => (isoB_comp_eq w (eval_counit_unit_eq x)).inv_hom

private def counitEquiv_counit :
    InvertibleModification (PseudonaturalTrans.vcomp (counitTo w) (counitInv w))
      (PseudonaturalTrans.id (Pseudofunctor.id (BModel w).homBicat)) where
  hom :=
    { app := fun x => (isoB_comp_eq w (eval_counit_counit_eq x)).hom
      naturality := fun {a b} p => by
        apply fnorm_inj w
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Pseudofunctor.comp, Pseudofunctor.id,
          E, J, counitTo, counitInv]
        revert a b p; unfold_B_head; intro a b p
        simp_B_fnorm w
        erw [fnorm_counit_counit_hom w, fnorm_counit_counit_hom w, fnorm_counitTo_nat w p, fnorm_counitInv_nat w p]
        repeat erw [fnorm_s2_eqToHom₂ w]
        simp only [counitApp, counitInvApp, pos_jHom, pos_eqArrow, pos_id1, pos_comp1 F w,
          Label.cz, Label.zc, Label.lz, Label.rz, Bool.false_xor, Bool.xor_false, Bool.xor_self] }
  inv :=
    { app := fun x => (isoB_comp_eq w (eval_counit_counit_eq x)).inv
      naturality := fun {a b} p => by
        apply fnorm_inj w
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Pseudofunctor.comp, Pseudofunctor.id,
          E, J, counitTo, counitInv]
        revert a b p; unfold_B_head; intro a b p
        simp_B_fnorm w
        erw [fnorm_counit_counit_inv w, fnorm_counit_counit_inv w, fnorm_counitTo_nat w p, fnorm_counitInv_nat w p]
        repeat erw [fnorm_s2_eqToHom₂ w]
        simp only [counitApp, counitInvApp, pos_jHom, pos_eqArrow, pos_id1, pos_comp1 F w,
          Label.cz, Label.zc, Label.lz, Label.rz, Bool.false_xor, Bool.xor_false, Bool.xor_self] }
  inv_hom := fun x => (isoB_comp_eq w (eval_counit_counit_eq x)).inv_hom
  hom_inv := fun x => (isoB_comp_eq w (eval_counit_counit_eq x)).hom_inv

/-- Adjoint equivalence `J ∘ E ≃ Id_B` in `B.homBicat`. -/
def counitEquiv : PseudonaturalAdjointEquiv (Pseudofunctor.comp (J w) (E w)) (Pseudofunctor.id (BModel w).homBicat) where
  toFun := counitTo w
  invFun := counitInv w
  unit := counitEquiv_unit w
  counit := counitEquiv_counit w
  triangle_left := fun x => by
    apply fnorm_inj w
    dsimp only [counitTo, counitInv, counitEquiv_unit, counitEquiv_counit, PseudonaturalTrans.vcomp, PseudonaturalTrans.id]
    revert x; unfold_B_head; intro x
    erw [fnorm_B_vcomp5 w, fnorm_freeHcomp w, fnorm_freeHcomp w, fnorm_G_id₂, fnorm_G_id₂,
         fnorm_counit_counit_hom w, fnorm_counit_unit_inv w]
    simp only [fnorm_s2_eqToHom₂ w, fnorm_core_eqToHom₂ w,
      counitApp, counitInvApp, pos_eqArrow, pos_id1, pos_comp1 F w,
      Label.cz, Label.zc, Label.lz, Bool.false_xor, Bool.xor_false]
    erw [pos_eqArrow, Label.cz]; rfl
  triangle_right := fun x => by
    apply fnorm_inj w
    dsimp only [counitTo, counitInv, counitEquiv_unit, counitEquiv_counit, PseudonaturalTrans.vcomp, PseudonaturalTrans.id]
    revert x; unfold_B_head; intro x
    erw [fnorm_B_vcomp5 w, fnorm_freeHcomp w, fnorm_freeHcomp w, fnorm_G_id₂, fnorm_G_id₂,
         fnorm_counit_counit_hom w, fnorm_counit_unit_inv w]
    simp only [fnorm_s2_eqToHom₂ w, fnorm_core_eqToHom₂ w,
      counitApp, counitInvApp, pos_eqArrow, pos_id1, pos_comp1 F w,
      Label.cz, Label.zc, Label.lz, Bool.false_xor, Bool.xor_false]
    erw [pos_eqArrow, Label.cz]; rfl

/-- **Two-sided choice-free biequivalence `A.homBicat ≃ (freeAltCrans4Tas w).homBicat`!** -/
def freeAltHomBiequiv : Biequivalence A.homBicat (BModel w).homBicat where
  toFun := J w
  invFun := E w
  unit := unitEquiv w
  counit := counitEquiv w

/-! ## 4. Monoidal & Braided Structure (`StandardBraidedMonoidalBiequiv`) -/

private theorem foldObj_pair (x y : A.Obj) :
    foldObj A ([x] ++ [y]) = foldObj A [A.tensor x y] := by
  change A.G.comp₁ x (A.G.comp₁ y (A.G.id₁ A.o)) = A.G.comp₁ (A.G.comp₁ x y) (A.G.id₁ A.o)
  rw [A.G.comp₁_id y, A.G.comp₁_id (A.G.comp₁ x y)]

private theorem foldObj_unit :
    foldObj A ([] : List A.Obj) = foldObj A [A.unit] :=
  (foldObj_singleton A.unit).symm

/-- Tensorator 1-cells `[x] ++ [y] → [x ⊗ y]` and inverse. -/
def tenApp (x y : A.Obj) : Hom1 A ([x] ++ [y]) [A.tensor x y] :=
  eqArrow (foldObj_pair x y)

def tenInvApp (x y : A.Obj) : Hom1 A [A.tensor x y] ([x] ++ [y]) :=
  eqArrow (foldObj_pair x y).symm

/-- Unit 1-cells `[] → [A.unit]` and inverse. -/
def unitObjApp : Hom1 A ([] : List A.Obj) [A.unit] :=
  eqArrow foldObj_unit

def unitObjInvApp : Hom1 A [A.unit] ([] : List A.Obj) :=
  eqArrow foldObj_unit.symm

private theorem eval_l_eq (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') :
    A.comp₁ (eval A (tenApp x y')) (eval A (whiskerL1 A [x] (jHom v))) =
    A.comp₁ (eval A (jHom (A.whiskerL x v))) (eval A (tenApp x y)) := by
  rw [tenApp, tenApp, eval_eqArrow, eval_eqArrow, eval_whiskerL, eval_jHom, eval_jHom,
      comp_reidxIdL, comp_reidxIdR, reidxA_whiskerL, reidxA_trans, reidxA_trans]
  have hsub : ∀ {a₁ a₂ : A.Obj} (ha : a₁ = a₂),
      A.whiskerL a₂ v = reidxA A (congrArg (fun z => A.tensor z y) ha) (congrArg (fun z => A.tensor z y') ha) (A.whiskerL a₁ v) := by
    intro _ _ ha; cases ha; rfl
  rw [hsub (foldObj_singleton x).symm, reidxA_trans, reidxA_trans]

private theorem eval_r_eq {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj) :
    A.comp₁ (eval A (tenApp x' y)) (eval A (whiskerR1 A (jHom u) [y])) =
    A.comp₁ (eval A (jHom (A.whiskerR u y))) (eval A (tenApp x y)) := by
  rw [tenApp, tenApp, eval_eqArrow, eval_eqArrow, eval_whiskerR, eval_jHom, eval_jHom,
      comp_reidxIdL, comp_reidxIdR, reidxA_whiskerR, reidxA_trans, reidxA_trans]
  have hsub : ∀ {a₁ a₂ : A.Obj} (ha : a₁ = a₂),
      A.whiskerR u a₂ = reidxA A (congrArg (A.tensor x) ha) (congrArg (A.tensor x') ha) (A.whiskerR u a₁) := by
    intro _ _ ha; cases ha; rfl
  rw [hsub (foldObj_singleton y).symm, reidxA_trans, reidxA_trans]

private theorem fnorm_l_hom (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') :
    fnorm F (isoB_comp_comp w (eval_l_eq x v)).hom = false := by
  rw [fnorm_isoB_comp_comp w]
  simp only [tenApp, pos_eqArrow, pos_jHom, pos_whiskerL1 F w, phase_eqArrow w, phase_jHom w, phase_whiskerL1 F w,
    Label.shnil, Label.cz, Label.zc, mapCompHom_eval_eqArrowL w, mapCompHom_eval_eqArrowR w,
    Bool.false_xor, Bool.xor_false]

private theorem fnorm_r_hom {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj) :
    fnorm F (isoB_comp_comp w (eval_r_eq u y)).hom = false := by
  rw [fnorm_isoB_comp_comp w]
  simp only [tenApp, pos_eqArrow, pos_jHom, pos_whiskerR1 F w, phase_eqArrow w, phase_jHom w, phase_whiskerR1 F w,
    Label.cz, Label.zc, mapCompHom_eval_eqArrowL w, mapCompHom_eval_eqArrowR w,
    Bool.false_xor, Bool.xor_false]

/-- Braiding comparison 2-cell `b x y : (t y x ∘ R [x] [y]) ≅ (J (A.R x y) ∘ t x y)`. -/
def braidIso (x y : A.Obj) :
    (Bicategory.ofStrict2Cat (freeAltStrict2Cat w)).Iso2
      (comp1 A (tenApp y x) (freeR A [x] [y]))
      (comp1 A (jHom (A.R x y)) (tenApp x y)) := by
  refine isoB_of_isoA w ?_
  have e1 := eval_comp A (tenApp y x) (freeR A [x] [y])
  have e2 := isoA_whiskerL₁ A (eval A (tenApp y x)) (evalR_iso [x] [y])
  have hmid : A.comp₁ (eval A (tenApp y x))
      (reidxA A (foldObj_append A [x] [y]).symm (foldObj_append A [y] [x]).symm
        (A.R (foldObj A [x]) (foldObj A [y]))) =
      A.comp₁ (eval A (jHom (A.R x y))) (eval A (tenApp x y)) := by
    rw [tenApp, tenApp, eval_eqArrow, eval_eqArrow, eval_jHom, comp_reidxIdL, comp_reidxIdR, reidxA_trans]
    have hsub : ∀ {a₁ a₂ b₁ b₂ : A.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂),
        A.R a₂ b₂ = reidxA A ((congrArg (A.tensor a₁) hb).trans (congrArg (fun z => A.tensor z b₂) ha))
                             ((congrArg (A.tensor b₁) ha).trans (congrArg (fun z => A.tensor z a₂) hb))
                             (A.R a₁ b₁) := by
      intro _ _ _ _ ha hb; cases ha; cases hb; rfl
    rw [hsub (foldObj_singleton x).symm (foldObj_singleton y).symm, reidxA_trans, reidxA_trans]
  have e3 := isoA_eq A hmid
  have e4 := isoA_symm A (eval_comp A (jHom (A.R x y)) (tenApp x y))
  exact isoA_trans A e1 (isoA_trans A e2 (isoA_trans A e3 e4))

theorem fnorm_braidIso (x y : A.Obj) :
    fnorm F (braidIso w x y).hom =
      ((F.mapHom2 (evalR_iso (A := A) [x] [y]).hom).1 ⊕ₛ braidPhase F (Braid.R [x] [y])) := by
  unfold braidIso isoB_of_isoA fnorm
  dsimp only
  erw [mapHom2_isoA_trans, mapHom2_isoA_trans, mapHom2_isoA_trans,
       mapHom2_isoA_eq, mapHom2_isoA_whiskerL₁]
  rw [mapHom2_isoA_symm F (eval_comp A (jHom (A.R x y)) (tenApp x y)),
      eval_comp_norm F w (tenApp y x) (freeR A [x] [y]),
      eval_comp_norm F w (jHom (A.R x y)) (tenApp x y)]
  have hph : FreeAlt.phase F (Hom1.pure (Braid.R [x] [y])) = braidPhase F (Braid.R [x] [y]) := rfl
  simp only [tenApp, freeR, pos_eqArrow, pos_jHom, phase_eqArrow w, phase_jHom w, hph,
    Label.cz, Label.zc, mapCompHom_eval_eqArrowL w, mapCompHom_eval_eqArrowR w,
    Bool.false_xor, Bool.xor_false]
  generalize FreeAlt.phase F (comp1 A (eqArrow (foldObj_pair y x)) (Hom1.pure (Braid.R [x] [y]))) = p1
  generalize FreeAlt.phase F (comp1 A (jHom (A.R x y)) (eqArrow (foldObj_pair x y))) = p2
  generalize braidPhase F (Braid.R [x] [y]) = bp
  generalize (F.mapHom2 (evalR_iso [x] [y]).hom).1 = er
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  have hL : (((p2 ⊕ₛ er) ⊕ₛ p1 ⊕ₛ bp) ⊕ₛ p1 ⊕ₛ p2) = (p1 ⊕ₛ p1 ⊕ₛ p2 ⊕ₛ p2 ⊕ₛ (er ⊕ₛ bp)) := by ac_rfl
  rw [hL, hcancel, hcancel]

private def freeAlt_a (x y z : A.Obj) :
    (Bicategory.ofStrict2Cat (freeAltStrict2Cat w)).Iso2
      (comp1 A (tenApp (A.tensor x y) z) (whiskerR1 A (tenApp x y) [z]))
      (comp1 A ((freeAltStrict2CatCore w).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ x y z).symm))
        (comp1 A (tenApp x (A.tensor y z))
          (comp1 A (whiskerL1 A [x] (tenApp y z))
            ((freeAltStrict2CatCore w).eqToHom₁ (List.append_assoc [x] [y] [z]))))) :=
  isoB_of_isoA w (by
    have h1 := eval_comp A (tenApp (A.tensor x y) z) (whiskerR1 A (tenApp x y) [z])
    have h2 := eval_comp A ((freeAltStrict2CatCore w).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ x y z).symm))
      (comp1 A (tenApp x (A.tensor y z))
        (comp1 A (whiskerL1 A [x] (tenApp y z))
          ((freeAltStrict2CatCore w).eqToHom₁ (List.append_assoc [x] [y] [z]))))
    have h3 := eval_comp A (tenApp x (A.tensor y z))
      (comp1 A (whiskerL1 A [x] (tenApp y z))
        ((freeAltStrict2CatCore w).eqToHom₁ (List.append_assoc [x] [y] [z])))
    have h4 := eval_comp A (whiskerL1 A [x] (tenApp y z))
      ((freeAltStrict2CatCore w).eqToHom₁ (List.append_assoc [x] [y] [z]))
    have hmid : A.comp₁ (eval A (tenApp (A.tensor x y) z)) (eval A (whiskerR1 A (tenApp x y) [z])) =
        A.comp₁ (eval A ((freeAltStrict2CatCore w).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ x y z).symm)))
          (A.comp₁ (eval A (tenApp x (A.tensor y z)))
            (A.comp₁ (eval A (whiskerL1 A [x] (tenApp y z)))
              (eval A ((freeAltStrict2CatCore w).eqToHom₁ (List.append_assoc [x] [y] [z]))))) := by
      have heq1 : ∀ {a b : List A.Obj} (e : a = b),
          eval A ((freeAltStrict2CatCore w).eqToHom₁ e) = reidxA A rfl (congrArg (foldObj A) e) (A.id₁ (foldObj A a)) := by
        intro _ _ e; cases e; rfl
      rw [heq1, heq1, eval_whiskerR, eval_whiskerL, tenApp, tenApp, tenApp, tenApp,
          eval_eqArrow, eval_eqArrow, eval_eqArrow, eval_eqArrow,
          reidxA_whiskerR, reidxA_whiskerL,
          show A.whiskerR (A.id₁ _) _ = A.id₁ _ from A.G.whiskerR₂_id _ _,
          show A.whiskerL _ (A.id₁ _) = A.id₁ _ from A.G.whiskerL₂_id _ _,
          reidxA_trans, reidxA_trans, comp_reidxIdL, comp_reidxIdL, comp_reidxIdL, comp_reidxIdR,
          reidxA_trans, reidxA_trans, reidxA_trans, reidxA_trans]
      have hsub : ∀ {s t p q : A.Obj} (hp : p = s) (hp' : p = t) (hq : q = s) (hq' : q = t),
          reidxA A hp hp' (A.id₁ p) = reidxA A hq hq' (A.id₁ q) := by
        intro _ _ _ _ hp hp' hq hq'; cases hp; cases hq; rfl
      exact hsub _ _ _ _
    exact isoA_trans A h1 (isoA_trans A (isoA_eq A hmid)
      (isoA_trans A (isoA_whiskerL₁ A _ (isoA_whiskerL₁ A _ (isoA_symm A h4)))
        (isoA_trans A (isoA_whiskerL₁ A _ (isoA_symm A h3)) (isoA_symm A h2)))))

private def freeAlt_lu (x : A.Obj) :
    (Bicategory.ofStrict2Cat (freeAltStrict2Cat w)).Iso2
      (comp1 A (tenApp A.unit x) (whiskerR1 A unitObjApp [x]))
      (comp1 A ((freeAltStrict2Cat w).eqToHom₁ (congrArg (fun o => [o]) (A.G.id_comp₁ x).symm))
        ((freeAltStrict2Cat w).eqToHom₁ (List.nil_append [x]))) :=
  isoB_comp_comp w (by
    have heq1 : ∀ {a b : List A.Obj} (e : a = b),
        eval A ((freeAltStrict2Cat w).eqToHom₁ e) = reidxA A rfl (congrArg (foldObj A) e) (A.id₁ (foldObj A a)) := by
      intro _ _ e; cases e; rfl
    rw [heq1, heq1, eval_whiskerR, tenApp, unitObjApp, eval_eqArrow, eval_eqArrow,
        reidxA_whiskerR, show A.whiskerR (A.id₁ _) _ = A.id₁ _ from A.G.whiskerR₂_id _ _,
        reidxA_trans, comp_reidxIdL, comp_reidxIdL, reidxA_trans, reidxA_trans]
    have hsub : ∀ {s t p q : A.Obj} (hp : p = s) (hp' : p = t) (hq : q = s) (hq' : q = t),
        reidxA A hp hp' (A.id₁ p) = reidxA A hq hq' (A.id₁ q) := by
      intro _ _ _ _ hp hp' hq hq'; cases hp; cases hq; rfl
    exact hsub _ _ _ _)

private def freeAlt_ru (x : A.Obj) :
    (Bicategory.ofStrict2Cat (freeAltStrict2Cat w)).Iso2
      (comp1 A (tenApp x A.unit) (whiskerL1 A [x] unitObjApp))
      (comp1 A ((freeAltStrict2Cat w).eqToHom₁ (congrArg (fun o => [o]) (A.G.comp₁_id x).symm))
        ((freeAltStrict2Cat w).eqToHom₁ (List.append_nil [x]))) :=
  isoB_comp_comp w (by
    have heq1 : ∀ {a b : List A.Obj} (e : a = b),
        eval A ((freeAltStrict2Cat w).eqToHom₁ e) = reidxA A rfl (congrArg (foldObj A) e) (A.id₁ (foldObj A a)) := by
      intro _ _ e; cases e; rfl
    rw [heq1, heq1, eval_whiskerL, tenApp, unitObjApp, eval_eqArrow, eval_eqArrow,
        reidxA_whiskerL, show A.whiskerL _ (A.id₁ _) = A.id₁ _ from A.G.whiskerL₂_id _ _,
        reidxA_trans, comp_reidxIdL, comp_reidxIdL, reidxA_trans, reidxA_trans]
    have hsub : ∀ {s t p q : A.Obj} (hp : p = s) (hp' : p = t) (hq : q = s) (hq' : q = t),
        reidxA A hp hp' (A.id₁ p) = reidxA A hq hq' (A.id₁ q) := by
      intro _ _ _ _ hp hp' hq hq'; cases hp; cases hq; rfl
    exact hsub _ _ _ _)

private abbrev freeAlt_l (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') :
    (BModel w).homBicat.Iso2
      ((BModel w).comp₁ (tenApp x y') ((BModel w).whiskerL ((freeAltHomBiequiv w).toFun.mapObj x) ((freeAltHomBiequiv w).toFun.mapHom v)))
      ((BModel w).comp₁ ((freeAltHomBiequiv w).toFun.mapHom (A.whiskerL x v)) (tenApp x y)) :=
  isoB_comp_comp w (eval_l_eq x v)

private abbrev freeAlt_r {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj) :
    (BModel w).homBicat.Iso2
      ((BModel w).comp₁ (tenApp x' y) ((BModel w).whiskerR ((freeAltHomBiequiv w).toFun.mapHom u) ((freeAltHomBiequiv w).toFun.mapObj y)))
      ((BModel w).comp₁ ((freeAltHomBiequiv w).toFun.mapHom (A.whiskerR u y)) (tenApp x y)) :=
  isoB_comp_comp w (eval_r_eq u y)

private abbrev freeAlt_b (x y : A.Obj) :
    (BModel w).homBicat.Iso2
      ((BModel w).comp₁ (tenApp y x) ((BModel w).R ((freeAltHomBiequiv w).toFun.mapObj x) ((freeAltHomBiequiv w).toFun.mapObj y)))
      ((BModel w).comp₁ ((freeAltHomBiequiv w).toFun.mapHom (A.R x y)) (tenApp x y)) :=
  braidIso w x y

private theorem freeAlt_swap {x x' y y' : A.Obj} (u : A.Hom x x') (v : A.Hom y y') :
    let B := BModel w
    B.vcomp (B.whiskerR₁ ((freeAltHomBiequiv w).toFun.mapHom2 (A.inter u v)) (tenApp x y))
      (B.vcomp (B.whiskerR₁ ((freeAltHomBiequiv w).toFun.mapCompHom (A.whiskerR u y') (A.whiskerL x v)) (tenApp x y))
        (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
          (B.vcomp (B.whiskerL₁ ((freeAltHomBiequiv w).toFun.mapHom (A.whiskerR u y')) (freeAlt_l w x v).hom)
            (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
              (B.vcomp (B.whiskerR₁ (freeAlt_r w u y').hom (B.whiskerL ((freeAltHomBiequiv w).toFun.mapObj x) ((freeAltHomBiequiv w).toFun.mapHom v)))
                (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))) =
    B.vcomp (B.whiskerR₁ ((freeAltHomBiequiv w).toFun.mapCompHom (A.whiskerL x' v) (A.whiskerR u y)) (tenApp x y))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ ((freeAltHomBiequiv w).toFun.mapHom (A.whiskerL x' v)) (freeAlt_r w u y).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (freeAlt_l w x' v).hom (B.whiskerR ((freeAltHomBiequiv w).toFun.mapHom u) ((freeAltHomBiequiv w).toFun.mapObj y)))
              (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
                (B.whiskerL₁ (tenApp x' y') (B.inter ((freeAltHomBiequiv w).toFun.mapHom u) ((freeAltHomBiequiv w).toFun.mapHom v)))))))) := by
  intro B
  apply fnorm_inj w
  dsimp only [B, freeAltHomBiequiv, J, freeAlt_l, freeAlt_r]
  simp_B_fnorm w
  simp only [tenApp, fnorm_core_whiskerL w, fnorm_core_whiskerR w, fnorm_s2_whiskerL w, fnorm_s2_whiskerR w]
  erw [fnorm_l_hom w x v, fnorm_l_hom w x' v, fnorm_r_hom w u y', fnorm_r_hom w u y,
       fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w,
       fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w]
  simp only [fnorm_jHom2 w, fnorm_isoB_comp_eq w, fnorm_freeInter w,
    pos_jHom, pos_eqArrow, pos_comp1 F w, pos_whiskerL1 F w, pos_whiskerR1 F w,
    phase_jHom w, phase_eqArrow w, phase_whiskerL1 F w, phase_whiskerR1 F w,
    Label.shnil, Label.cz, Label.zc, Label.lz,
    mapCompHom_jHom, mapCompHom_reidxA F, mapCompHom_eval_eqArrowL w, mapCompHom_eval_eqArrowR w,
    eval_jHom, mapHom_reidxA F, Bool.false_xor, Bool.xor_false]
  have hsw := w.swap u v
  have h' := congrArg (fun b => b ⊕ₛ (F.mapCompHom (A.whiskerL x' v) (A.whiskerR u y)).1) hsw
  rw [Bool.xor_comm (F.mapHom u && F.mapHom v)] at h'
  simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h'

private theorem freeAlt_b_move₁ {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj) :
    let B := BModel w
    B.vcomp (B.whiskerR₁ ((freeAltHomBiequiv w).toFun.mapHom2 (A.move₁ u y).hom) (tenApp x y))
      (B.vcomp (B.whiskerR₁ ((freeAltHomBiequiv w).toFun.mapCompHom (A.R x' y) (A.whiskerR u y)) (tenApp x y))
        (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
          (B.vcomp (B.whiskerL₁ ((freeAltHomBiequiv w).toFun.mapHom (A.R x' y)) (freeAlt_r w u y).hom)
            (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
              (B.vcomp (B.whiskerR₁ (freeAlt_b w x' y).hom (B.whiskerR ((freeAltHomBiequiv w).toFun.mapHom u) ((freeAltHomBiequiv w).toFun.mapObj y)))
                (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))) =
    B.vcomp (B.whiskerR₁ ((freeAltHomBiequiv w).toFun.mapCompHom (A.whiskerL y u) (A.R x y)) (tenApp x y))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ ((freeAltHomBiequiv w).toFun.mapHom (A.whiskerL y u)) (freeAlt_b w x y).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (freeAlt_l w y u).hom (B.R ((freeAltHomBiequiv w).toFun.mapObj x) ((freeAltHomBiequiv w).toFun.mapObj y)))
              (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
                (B.whiskerL₁ (tenApp y x') (B.move₁ ((freeAltHomBiequiv w).toFun.mapHom u) ((freeAltHomBiequiv w).toFun.mapObj y)).hom)))))) := by
  intro B
  apply fnorm_inj w
  dsimp only [B, freeAltHomBiequiv, J, freeAlt_l, freeAlt_r, freeAlt_b]
  simp_B_fnorm w
  simp only [tenApp, fnorm_core_whiskerL w, fnorm_core_whiskerR w, fnorm_s2_whiskerL w, fnorm_s2_whiskerR w]
  erw [fnorm_l_hom w y u, fnorm_r_hom w u y, fnorm_braidIso w x y, fnorm_braidIso w x' y,
       fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w,
       fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w]
  have hpr : ∀ a b : List A.Obj, pos F (freeR A a b) = braidPos F (Braid.R a b) := fun _ _ => rfl
  simp only [fnorm_jHom2 w, fnorm_isoB_comp_eq w, fnorm_freeMove₁ w,
    pos_jHom, pos_eqArrow, pos_comp1 F w, pos_whiskerL1 F w, pos_whiskerR1 F w, hpr,
    phase_jHom w, phase_eqArrow w, phase_whiskerL1 F w, phase_whiskerR1 F w,
    Label.shnil, Label.cz, Label.zc, Label.lz, Label.rz,
    mapCompHom_jHom, eval_jHom, mapCompHom_reidxA F, mapCompHom_eval_eqArrowL w, mapCompHom_eval_eqArrowR w,
    Bool.false_xor, Bool.xor_false]
  have hmove : (F.mapHom2 (A.move₁ (reidxA A (foldObj_singleton _).symm (foldObj_singleton _).symm u) (foldObj A [y])).hom).1 ⊕ₛ
      (F.mapCompHom (A.R (foldObj A [_]) (foldObj A [y])) (A.whiskerR (reidxA A (foldObj_singleton _).symm (foldObj_singleton _).symm u) (foldObj A [y]))).1 ⊕ₛ
      (F.mapCompHom (A.whiskerL (foldObj A [y]) (reidxA A (foldObj_singleton _).symm (foldObj_singleton _).symm u)) (A.R (foldObj A [_]) (foldObj A [y]))).1 =
      ((F.mapHom2 (A.move₁ u y).hom).1 ⊕ₛ
       (F.mapCompHom (A.R _ y) (A.whiskerR u y)).1 ⊕ₛ
       (F.mapCompHom (A.whiskerL y u) (A.R _ y)).1) := by
    have hsub : ∀ {x₁ x₂ x₁' x₂' y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hx' : x₁' = x₂') (hy : y₁ = y₂) (f : A.Hom x₁ x₁'),
        ((F.mapHom2 (A.move₁ (reidxA A hx hx' f) y₂).hom).1 ⊕ₛ
         (F.mapCompHom (A.R x₂' y₂) (A.whiskerR (reidxA A hx hx' f) y₂)).1 ⊕ₛ
         (F.mapCompHom (A.whiskerL y₂ (reidxA A hx hx' f)) (A.R x₂ y₂)).1) =
        ((F.mapHom2 (A.move₁ f y₁).hom).1 ⊕ₛ
         (F.mapCompHom (A.R x₁' y₁) (A.whiskerR f y₁)).1 ⊕ₛ
         (F.mapCompHom (A.whiskerL y₁ f) (A.R x₁ y₁)).1) := by
      intro _ _ _ _ _ _ hx hx' hy f; cases hx; cases hx'; cases hy; rfl
    exact hsub (foldObj_singleton _).symm (foldObj_singleton _).symm (foldObj_singleton y).symm u
  unfold rDelta aMove1Sign
  rw [hmove]
  generalize (F.mapHom2 (A.move₁ u y).hom).1 = m
  generalize (F.mapCompHom (A.R _ y) (A.whiskerR u y)).1 = c1
  generalize (F.mapCompHom (A.whiskerL y u) (A.R _ y)).1 = c2
  generalize (F.mapHom2 (evalR_iso [_] [y]).hom).1 = er1
  generalize braidPhase F (Braid.R [_] [y]) = bp1
  generalize (F.mapHom2 (evalR_iso [_] [y]).hom).1 = er2
  generalize braidPhase F (Braid.R [_] [y]) = bp2
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  refine Eq.trans ?_ (by ac_rfl : (c2 ⊕ₛ c2 ⊕ₛ er2 ⊕ₛ er2 ⊕ₛ bp2 ⊕ₛ bp2 ⊕ₛ (m ⊕ₛ c1 ⊕ₛ er1 ⊕ₛ bp1)) = _)
  repeat rw [hcancel]

private theorem freeAlt_b_move₂ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') :
    let B := BModel w
    B.vcomp (B.whiskerR₁ ((freeAltHomBiequiv w).toFun.mapHom2 (A.move₂ x v).hom) (tenApp x y))
      (B.vcomp (B.whiskerR₁ ((freeAltHomBiequiv w).toFun.mapCompHom (A.R x y') (A.whiskerL x v)) (tenApp x y))
        (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
          (B.vcomp (B.whiskerL₁ ((freeAltHomBiequiv w).toFun.mapHom (A.R x y')) (freeAlt_l w x v).hom)
            (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
              (B.vcomp (B.whiskerR₁ (freeAlt_b w x y').hom (B.whiskerL ((freeAltHomBiequiv w).toFun.mapObj x) ((freeAltHomBiequiv w).toFun.mapHom v)))
                (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))) =
    B.vcomp (B.whiskerR₁ ((freeAltHomBiequiv w).toFun.mapCompHom (A.whiskerR v x) (A.R x y)) (tenApp x y))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ ((freeAltHomBiequiv w).toFun.mapHom (A.whiskerR v x)) (freeAlt_b w x y).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (freeAlt_r w v x).hom (B.R ((freeAltHomBiequiv w).toFun.mapObj x) ((freeAltHomBiequiv w).toFun.mapObj y)))
              (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
                (B.whiskerL₁ (tenApp y' x) (B.move₂ ((freeAltHomBiequiv w).toFun.mapObj x) ((freeAltHomBiequiv w).toFun.mapHom v)).hom)))))) := by
  intro B
  apply fnorm_inj w
  dsimp only [B, freeAltHomBiequiv, J, freeAlt_l, freeAlt_r, freeAlt_b]
  simp_B_fnorm w
  simp only [tenApp, fnorm_core_whiskerL w, fnorm_core_whiskerR w, fnorm_s2_whiskerL w, fnorm_s2_whiskerR w]
  erw [fnorm_l_hom w x v, fnorm_r_hom w v x, fnorm_braidIso w x y, fnorm_braidIso w x y',
       fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w,
       fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w]
  have hpr : ∀ a b : List A.Obj, pos F (freeR A a b) = braidPos F (Braid.R a b) := fun _ _ => rfl
  simp only [fnorm_jHom2 w, fnorm_isoB_comp_eq w, fnorm_freeMove₂ w,
    pos_jHom, pos_eqArrow, pos_comp1 F w, pos_whiskerL1 F w, pos_whiskerR1 F w, hpr,
    phase_jHom w, phase_eqArrow w, phase_whiskerL1 F w, phase_whiskerR1 F w,
    Label.shnil, Label.cz, Label.zc, Label.lz, Label.rz,
    mapCompHom_jHom, eval_jHom, mapCompHom_reidxA F, mapCompHom_eval_eqArrowL w, mapCompHom_eval_eqArrowR w,
    Bool.false_xor, Bool.xor_false]
  have hmove : (F.mapHom2 (A.move₂ (foldObj A [x]) (reidxA A (foldObj_singleton _).symm (foldObj_singleton _).symm v)).hom).1 ⊕ₛ
      (F.mapCompHom (A.R (foldObj A [x]) (foldObj A [_])) (A.whiskerL (foldObj A [x]) (reidxA A (foldObj_singleton _).symm (foldObj_singleton _).symm v))).1 ⊕ₛ
      (F.mapCompHom (A.whiskerR (reidxA A (foldObj_singleton _).symm (foldObj_singleton _).symm v) (foldObj A [x])) (A.R (foldObj A [x]) (foldObj A [_]))).1 =
      ((F.mapHom2 (A.move₂ x v).hom).1 ⊕ₛ
       (F.mapCompHom (A.R x _) (A.whiskerL x v)).1 ⊕ₛ
       (F.mapCompHom (A.whiskerR v x) (A.R x _)).1) := by
    have hsub : ∀ {x₁ x₂ y₁ y₂ y₁' y₂' : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (hy' : y₁' = y₂') (f : A.Hom y₁ y₁'),
        ((F.mapHom2 (A.move₂ x₂ (reidxA A hy hy' f)).hom).1 ⊕ₛ
         (F.mapCompHom (A.R x₂ y₂') (A.whiskerL x₂ (reidxA A hy hy' f))).1 ⊕ₛ
         (F.mapCompHom (A.whiskerR (reidxA A hy hy' f) x₂) (A.R x₂ y₂)).1) =
        ((F.mapHom2 (A.move₂ x₁ f).hom).1 ⊕ₛ
         (F.mapCompHom (A.R x₁ y₁') (A.whiskerL x₁ f)).1 ⊕ₛ
         (F.mapCompHom (A.whiskerR f x₁) (A.R x₁ y₁)).1) := by
      intro _ _ _ _ _ _ hx hy hy' f; cases hx; cases hy; cases hy'; rfl
    exact hsub (foldObj_singleton x).symm (foldObj_singleton _).symm (foldObj_singleton _).symm v
  unfold rDelta aMove2Sign
  rw [hmove]
  generalize (F.mapHom2 (A.move₂ x v).hom).1 = m
  generalize (F.mapCompHom (A.R x _) (A.whiskerL x v)).1 = c1
  generalize (F.mapCompHom (A.whiskerR v x) (A.R x _)).1 = c2
  generalize (F.mapHom2 (evalR_iso [x] [_]).hom).1 = er1
  generalize braidPhase F (Braid.R [x] [_]) = bp1
  generalize (F.mapHom2 (evalR_iso [x] [_]).hom).1 = er2
  generalize braidPhase F (Braid.R [x] [_]) = bp2
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have hcancel : ∀ a b : Bool, xor a (xor a b) = b := fun a b => by rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  refine Eq.trans ?_ (by ac_rfl : (c2 ⊕ₛ c2 ⊕ₛ er2 ⊕ₛ er2 ⊕ₛ bp2 ⊕ₛ bp2 ⊕ₛ (m ⊕ₛ c1 ⊕ₛ er1 ⊕ₛ bp1)) = _)
  repeat rw [hcancel]

private theorem freeAlt_compL (x : A.Obj) {y y' y'' : A.Obj} (g : A.Hom y' y'') (f : A.Hom y y') :
    let B := BModel w
    B.vcomp (B.whiskerR₁ ((freeAltHomBiequiv w).toFun.mapHom2 (A.hom2Cat.eqToHom₂ (A.G.whiskerL₂_comp x g f))) (tenApp x y))
      (B.vcomp (freeAlt_l w x (A.comp₁ g f)).hom
        (B.vcomp (B.whiskerL₁ (tenApp x y'') (B.whiskerL2 ((freeAltHomBiequiv w).toFun.mapObj x) ((freeAltHomBiequiv w).toFun.mapCompHom g f)))
          (B.whiskerL₁ (tenApp x y'') (B.eqToHom₂ (B.G.whiskerL₂_comp _ _ _).symm)))) =
    B.vcomp (B.whiskerR₁ ((freeAltHomBiequiv w).toFun.mapCompHom (A.whiskerL x g) (A.whiskerL x f)) (tenApp x y))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ ((freeAltHomBiequiv w).toFun.mapHom (A.whiskerL x g)) (freeAlt_l w x f).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (freeAlt_l w x g).hom (B.whiskerL ((freeAltHomBiequiv w).toFun.mapObj x) ((freeAltHomBiequiv w).toFun.mapHom f)))
              (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm))))) := by
  intro B
  apply fnorm_inj w
  dsimp only [B, freeAltHomBiequiv, J, freeAlt_l]
  simp_B_fnorm w
  simp only [tenApp, fnorm_core_whiskerL w, fnorm_core_whiskerR w, fnorm_s2_whiskerL w, fnorm_s2_whiskerR w]
  erw [fnorm_l_hom w x (A.comp₁ g f), fnorm_l_hom w x g, fnorm_l_hom w x f,
       fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w]
  simp only [fnorm_jHom2 w, fnorm_freeWhiskerL2 w, fnorm_isoB_comp_eq w,
    pos_jHom, pos_eqArrow, pos_comp1 F w, pos_whiskerL1 F w,
    phase_jHom w, phase_eqArrow w, phase_whiskerL1 F w,
    Label.shnil, Label.cz, Label.zc, Label.lz, mapCompHom_jHom,
    mapCompHom_reidxA F, eqSign F, Bool.false_xor, Bool.xor_false]
  exact (w.cl x g f).symm

private theorem freeAlt_compR {x x' x'' : A.Obj} (g : A.Hom x' x'') (f : A.Hom x x') (y : A.Obj) :
    let B := BModel w
    B.vcomp (B.whiskerR₁ ((freeAltHomBiequiv w).toFun.mapHom2 (A.hom2Cat.eqToHom₂ (A.G.whiskerR₂_comp g f y))) (tenApp x y))
      (B.vcomp (freeAlt_r w (A.comp₁ g f) y).hom
        (B.vcomp (B.whiskerL₁ (tenApp x'' y) (B.whiskerR2 ((freeAltHomBiequiv w).toFun.mapCompHom g f) ((freeAltHomBiequiv w).toFun.mapObj y)))
          (B.whiskerL₁ (tenApp x'' y) (B.eqToHom₂ (B.G.whiskerR₂_comp _ _ _).symm)))) =
    B.vcomp (B.whiskerR₁ ((freeAltHomBiequiv w).toFun.mapCompHom (A.whiskerR g y) (A.whiskerR f y)) (tenApp x y))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ ((freeAltHomBiequiv w).toFun.mapHom (A.whiskerR g y)) (freeAlt_r w f y).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (freeAlt_r w g y).hom (B.whiskerR ((freeAltHomBiequiv w).toFun.mapHom f) ((freeAltHomBiequiv w).toFun.mapObj y)))
              (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm))))) := by
  intro B
  apply fnorm_inj w
  dsimp only [B, freeAltHomBiequiv, J, freeAlt_r]
  simp_B_fnorm w
  simp only [tenApp, fnorm_core_whiskerL w, fnorm_core_whiskerR w, fnorm_s2_whiskerL w, fnorm_s2_whiskerR w]
  erw [fnorm_r_hom w (A.comp₁ g f) y, fnorm_r_hom w g y, fnorm_r_hom w f y,
       fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w]
  simp only [fnorm_jHom2 w, fnorm_freeWhiskerR2 w, fnorm_isoB_comp_eq w,
    pos_jHom, pos_eqArrow, pos_comp1 F w, pos_whiskerR1 F w,
    phase_jHom w, phase_eqArrow w, phase_whiskerR1 F w,
    Label.cz, Label.zc, Label.lz, mapCompHom_jHom,
    mapCompHom_reidxA F, eqSign F, Bool.false_xor, Bool.xor_false]
  exact (w.cr g f y).symm

/-- **Main Theorem (Basamak A Complete — Choice-Free Crans 4-tas Strictification):**
For **every** braided Gray-monoid `A` with faithful Koszul readout `w : Laws A F`,
`A` is braided-monoidally biequivalent to the quotient-free sharp Crans 4-tas
`freeAltCrans4Tas w` with **ZERO `Split`**, **ZERO `Decidable`**, and **ZERO `Classical.choice`**! -/
def freeAlt_braided_biequiv :
    StandardBraidedMonoidalBiequiv A (freeAltCrans4Tas w).toBraidedGrayMonoid where
  homEquiv := freeAltHomBiequiv w
  t := tenApp
  tInv := tenInvApp
  tUnit x y :=
    { hom := (isoB_comp_eq w (by
        change A.comp₁ (eval A (tenInvApp x y)) (eval A (tenApp x y)) = eval A (id1 A ([x] ++ [y]))
        dsimp only [tenInvApp, tenApp]; rw [eval_eqArrow, eval_eqArrow, comp_reidxIdR, reidxA_trans]; exact reidxA_id A _)).inv
      inv := (isoB_comp_eq w (by
        change A.comp₁ (eval A (tenInvApp x y)) (eval A (tenApp x y)) = eval A (id1 A ([x] ++ [y]))
        dsimp only [tenInvApp, tenApp]; rw [eval_eqArrow, eval_eqArrow, comp_reidxIdR, reidxA_trans]; exact reidxA_id A _)).hom
      inv_hom := (isoB_comp_eq w _).hom_inv
      hom_inv := (isoB_comp_eq w _).inv_hom }
  tCounit x y := isoB_comp_eq w (by
    change A.comp₁ (eval A (tenApp x y)) (eval A (tenInvApp x y)) = eval A (id1 A [A.tensor x y])
    dsimp only [tenApp, tenInvApp]; rw [eval_eqArrow, eval_eqArrow, comp_reidxIdR, reidxA_trans]; exact reidxA_id A _)
  l := freeAlt_l w
  r := freeAlt_r w
  e := unitObjApp
  eInv := unitObjInvApp
  eUnit :=
    { hom := (isoB_comp_eq w (by
        change A.comp₁ (eval A unitObjInvApp) (eval A unitObjApp) = eval A (id1 A ([] : List A.Obj))
        dsimp only [unitObjInvApp, unitObjApp]; rw [eval_eqArrow, eval_eqArrow, comp_reidxIdR, reidxA_trans]; exact reidxA_id A _)).inv
      inv := (isoB_comp_eq w (by
        change A.comp₁ (eval A unitObjInvApp) (eval A unitObjApp) = eval A (id1 A ([] : List A.Obj))
        dsimp only [unitObjInvApp, unitObjApp]; rw [eval_eqArrow, eval_eqArrow, comp_reidxIdR, reidxA_trans]; exact reidxA_id A _)).hom
      inv_hom := (isoB_comp_eq w _).hom_inv
      hom_inv := (isoB_comp_eq w _).inv_hom }
  eCounit := isoB_comp_eq w (by
    change A.comp₁ (eval A unitObjApp) (eval A unitObjInvApp) = eval A (id1 A [A.unit])
    dsimp only [unitObjApp, unitObjInvApp]; rw [eval_eqArrow, eval_eqArrow, comp_reidxIdR, reidxA_trans]; exact reidxA_id A _)
  a := freeAlt_a w
  lu := freeAlt_lu w
  ru := freeAlt_ru w
  b := freeAlt_b w
  swap := fun {_ _ _ _} u v => freeAlt_swap w u v
  cellsL := fun x {_ _ _ _} α => by
    apply fnorm_inj w
    dsimp only [freeAltHomBiequiv, J]
    simp_B_fnorm w
    simp only [tenApp, fnorm_core_whiskerL w, fnorm_core_whiskerR w, fnorm_s2_whiskerL w, fnorm_s2_whiskerR w]
    erw [fnorm_l_hom w x _, fnorm_l_hom w x _]
    simp only [fnorm_jHom2 w, fnorm_freeWhiskerL2 w,
      pos_jHom, pos_eqArrow, pos_whiskerL1 F w,
      phase_jHom w, phase_eqArrow w, phase_whiskerL1 F w,
      Label.shnil, Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
    exact w.wl x α
  cellsR := fun {_ _ _ _} β y => by
    apply fnorm_inj w
    dsimp only [freeAltHomBiequiv, J]
    simp_B_fnorm w
    simp only [tenApp, fnorm_core_whiskerL w, fnorm_core_whiskerR w, fnorm_s2_whiskerL w, fnorm_s2_whiskerR w]
    erw [fnorm_r_hom w _ y, fnorm_r_hom w _ y]
    simp only [fnorm_jHom2 w, fnorm_freeWhiskerR2 w,
      pos_jHom, pos_eqArrow, pos_whiskerR1 F w,
      phase_jHom w, phase_eqArrow w, phase_whiskerR1 F w,
      Label.cz, Label.zc, Bool.false_xor, Bool.xor_false]
    exact w.wr β y
  idL x y := by
    apply fnorm_inj w
    dsimp only [freeAltHomBiequiv, J]
    simp_B_fnorm w
    simp only [tenApp, fnorm_core_whiskerL w, fnorm_core_whiskerR w, fnorm_s2_whiskerL w, fnorm_s2_whiskerR w]
    erw [fnorm_l_hom w x (A.id₁ y), fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w]
    simp only [fnorm_jHom2 w, fnorm_freeWhiskerL2 w,
      pos_jHom, pos_eqArrow, pos_id1, pos_whiskerL1 F w,
      phase_jHom w, phase_eqArrow w, phase_id1, phase_whiskerL1 F w,
      Label.shnil, Label.cz, Label.zc, eqSign F, Bool.false_xor, Bool.xor_false]
    erw [fnorm_isoB_of_eval_eq w, fnorm_isoB_of_eval_eq w]
    simp only [phase_jHom w, phase_id1]
  idR x y := by
    apply fnorm_inj w
    dsimp only [freeAltHomBiequiv, J]
    simp_B_fnorm w
    simp only [tenApp, fnorm_core_whiskerL w, fnorm_core_whiskerR w, fnorm_s2_whiskerL w, fnorm_s2_whiskerR w]
    erw [fnorm_r_hom w (A.id₁ x) y, fnorm_s2_eqToHom₂ w, fnorm_s2_eqToHom₂ w]
    simp only [fnorm_jHom2 w, fnorm_freeWhiskerR2 w,
      pos_jHom, pos_eqArrow, pos_id1, pos_whiskerR1 F w,
      phase_jHom w, phase_eqArrow w, phase_id1, phase_whiskerR1 F w,
      Label.cz, Label.zc, eqSign F, Bool.false_xor, Bool.xor_false]
    erw [fnorm_isoB_of_eval_eq w, fnorm_isoB_of_eval_eq w]
    simp only [phase_jHom w, phase_id1]
  compL := fun x {_ _ _} g f => freeAlt_compL w x g f
  compR := fun {_ _ _} g f x => freeAlt_compR w g f x
  b_move₁ := fun {_ _} u y => freeAlt_b_move₁ w u y
  b_move₂ := fun x {_ _} v => freeAlt_b_move₂ w x v

end Core

/-! ## 5. Headline Resolution of the `LEM` / `LPO` Choice Obstruction (`OddChoice.odd_gate`) -/

/-- **Bypassing the `LEM` / `LPO` Obstruction:**
For **every** proposition `P : Prop` (without assuming `P ∨ ¬ P` or `LPO`!), the exact
odd-self-braided model `OddChoice.odd (TestMonoid.gate P)` — for which the rigid-quotient
model `W(A_P)` required `P ∨ ¬ P` (`OddChoice.odd_gate`) — admits a full constructive
`StandardBraidedMonoidalBiequiv` into the sharp Crans 4-tas `freeAltCrans4Tas`! -/
def odd_gate_resolved (P : Prop) :
    StandardBraidedMonoidalBiequiv
      (OddChoice.odd (TestMonoid.gate P))
      (freeAltCrans4Tas (OddChoice.ok (TestMonoid.gate P))).toBraidedGrayMonoid :=
  freeAlt_braided_biequiv (OddChoice.ok (TestMonoid.gate P))

/-- **Complete Constructive Sharpness Resolution for Any Coherent Braided Gray-Monoid:**
Every coherent braided Gray-monoid `A` with faithful Koszul readout `w : Laws A F`
admits a sharp `StandardCrans4Tas` presentation `C` and a full two-sided
`StandardBraidedMonoidalBiequiv A C.toBraidedGrayMonoid` — with zero `Split`,
zero `Decidable`, and zero `Classical.choice`. -/
def coherent_sharp_resolution {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F) :
    Σ C : StandardCrans4Tas, StandardBraidedMonoidalBiequiv A C.toBraidedGrayMonoid :=
  ⟨freeAltCrans4Tas w, freeAlt_braided_biequiv w⟩

end TriDHTT.CransPowers.Coherent.FreeAltBiequiv
