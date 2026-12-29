import WeakBraidMod
import WeakNormCoherence
import WeakNonStrict
import WeakPassage

/-!
# Full Weak-to-Sharp Crans 4-Tas Passage

Combines:
1. `gpsCoherence` (TriDHTT) semistrictifying any weak `GPSTricategory` loop bicategory
   `T.hom a a` to a `GrayMonoid` `strictPoint T a`,
2. `WeakNormCoherence.fullNormalizedBraiding` transporting all 10 higher coherence laws
   (`hex₁_nat₁..₃`, `hex₂_nat₁..₃`, B1 `hex₁_assoc`, B2 `hex₂_assoc`, B3 `hex_mixed`,
   B4 `yang_baxter`) and algebraically deriving all 6 hexagon unit laws (`hex₁_unitL/M/R`,
   `hex₂_unitL/M/R`) across unit normalization to produce a `FullBraided`,
3. `WeakFullSharp.full_sharp_resolution` constructing a constructive two-sided
   `FullTwoSided` higher-coherent braided monoidal biequivalence to a `FullCrans4Tas`,
4. `WeakBraidMod.gpsBraidMod` certifying that the GPS-leg braiding comparison is an
   `InvertibleModification`.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.FullWeak
open Bridge Frames FreeAlt.Mixed FreeAlt.Mixed.Full
set_option autoImplicit false

/-- A weak braided monoidal bicategory (given as a one-object `GPSTricategory` loop
bicategory `T.hom a a` with pseudonatural adjoint braiding `braid` and invertible
hexagon families `hex`) whose transported hexagon splits satisfy all 10 higher
coherence laws (`hex₁_nat₁..₃`, `hex₂_nat₁..₃`, B1–B4).
The 6 hexagon unit laws are derived automatically by `WeakNormCoherence`. -/
structure WeakFullInput (T : GPSTricategory) (a : T.Obj) extends WeakInput T a where
  coherent : NormCoh.CoherentSplits (gpsCrossing T a braid) (gpsSplits toWeakInput)

section Main
variable {T : GPSTricategory} {a : T.Obj}

/-- The semistrictified, unit-normalized `FullBraided` Gray-monoid attached to `u`. -/
def prepareFull (u : WeakFullInput T a) : FullBraided :=
  NormCoh.fullNormalizedBraiding u.coherent (gpsTest T a)

theorem prepareFull_toBraided (u : WeakFullInput T a) :
    (prepareFull u).toBraided = prepare u.toWeakInput := rfl

/-- Constructive two-sided full-coherence sharp Crans 4-tas resolution of `prepareFull u`. -/
def fullWeakResolution (u : WeakFullInput T a) :
    Σ C : FullCrans4Tas, FullTwoSided (prepareFull u) C :=
  full_sharp_resolution (prepareFull u)

/-- The type of the GPS-leg braiding comparison `InvertibleModification` after unit
normalization (identical to the return type of `BraidMod.normalizedBraidMod`). -/
def NormalizedBraidModType {B : Bicategory} (T : Bin B) {M : GrayMonoid}
    (E : Biequivalence B M.homBicat) (χ : Compare T (tensor M) E.toFun)
    (r : Crossing T) (d : UnitTest M)
    (u : UnitCells (conjugate (S := M.hom2Cat) T (tensor M) E χ r)) : Type :=
  InvertibleModification
    ((swapped (BraidMod.forwardTensorMod T (tensor M) E χ).toFun).vcomp
      ((normal d (conjugate (S := M.hom2Cat) T (tensor M) E χ r) u).toFun.whiskerR
        (E.toFun.prod E.toFun)))
    ((post E.toFun r.toFun).vcomp
      (BraidMod.forwardTensorMod T (tensor M) E χ).toFun)

/-- Full weak-to-sharp passage data from a coherent weak braided monoidal bicategory
`T.hom a a` to a sharp `FullCrans4Tas` `C`:
- `strictification`: full two-sided higher-coherent braided monoidal biequivalence
  `prepareFull u ≃ C` (pentagon, all 3 unit triangles, `b_hex₁`, `b_hex₂` in both directions),
- `gpsBraidModification`: the GPS-leg braiding comparison is an `InvertibleModification`,
- `passage`: the composite weak-to-sharp passage (`F`, `G`, local equivalence,
  `atUnit`, braiding `components`, and `natural`),
- `standard_eq`: `C.toStandard` agrees with the underlying `StandardCrans4Tas`. -/
structure FullPassage (u : WeakFullInput T a) (C : FullCrans4Tas) where
  strictification : FullTwoSided (prepareFull u) C
  gpsBraidModification :
    NormalizedBraidModType (loops T a) (M := strictPoint T a)
      (underlying u.toWeakInput) (tensorComparison u.toWeakInput)
      u.braid (gpsTest T a) (derivedUnits (gpsSplits u.toWeakInput))
  passage : Passage u.toWeakInput (weakResolution u.toWeakInput).1
  standard_eq : C.toStandard = (weakResolution u.toWeakInput).1

/-- Main weak-to-full-sharp theorem: every `WeakFullInput T a` admits a constructive
sharp `FullCrans4Tas` with full higher-coherent two-sided strictification, GPS braiding
`InvertibleModification`, and composite weak-to-sharp passage. -/
def fullWeakPassage (u : WeakFullInput T a) :
    Σ C : FullCrans4Tas, FullPassage u C :=
  ⟨(fullWeakResolution u).1,
   { strictification := (fullWeakResolution u).2
     gpsBraidModification := BraidMod.gpsBraidMod u.toWeakInput
     passage := (sharpPassage u.toWeakInput).2
     standard_eq := rfl }⟩

#print axioms prepareFull
#print axioms fullWeakResolution
#print axioms fullWeakPassage
end Main

/-! ## Concrete Genuinely Weak Non-Strict Witness (`NandThin`)

Uses the exact same non-associative Boolean NAND tensor on objects, non-strict
unit composition, and braiding with no strict left inverse as `Nand`, with
trivial 2-cells (`Unit`) so that `retractHom2` on the GPS biequivalence counit
proves all 10 higher coherence laws of `CoherentSplits` constructively. -/
namespace WeakWitness

def op (x y : Bool) := !(x && y)

abbrev B : Bicategory where
  Obj := Bool
  Hom _ _ := Bool
  Hom2 _ _ := Unit
  id₁ _ := false
  comp₁ := op
  id₂ _ := ()
  vcomp _ _ := ()
  id_vcomp _ := rfl
  vcomp_id _ := rfl
  vcomp_assoc _ _ _ := rfl
  hcomp _ _ := ()
  hcomp_id _ _ := rfl
  interchange _ _ _ _ := rfl
  assocHom _ _ _ := ()
  assocInv _ _ _ := ()
  assoc_inv_hom _ _ _ := rfl
  assoc_hom_inv _ _ _ := rfl
  assoc_natural _ _ _ := rfl
  leftUnitorHom _ := ()
  leftUnitorInv _ := ()
  leftUnitor_inv_hom _ := rfl
  leftUnitor_hom_inv _ := rfl
  leftUnitor_natural _ := rfl
  rightUnitorHom _ := ()
  rightUnitorInv _ := ()
  rightUnitor_inv_hom _ := rfl
  rightUnitor_hom_inv _ := rfl
  rightUnitor_natural _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

abbrev tensorB : Bin B where
  mapObj p := op p.1 p.2
  mapHom _ := false
  mapHom2 _ := ()
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapCompHom _ _ := ()
  mapCompInv _ _ := ()
  mapComp_inv_hom _ _ := rfl
  mapComp_hom_inv _ _ := rfl
  mapComp_natural _ _ := rfl
  mapIdHom _ := ()
  mapIdInv _ := ()
  mapId_inv_hom _ := rfl
  mapId_hom_inv _ := rfl
  map_assoc _ _ _ := rfl
  map_leftUnitor _ := rfl
  map_rightUnitor _ := rfl

abbrev unitB : Pseudofunctor Bicategory.terminal B where
  mapObj _ := false
  mapHom _ := false
  mapHom2 _ := ()
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapCompHom _ _ := ()
  mapCompInv _ _ := ()
  mapComp_inv_hom _ _ := rfl
  mapComp_hom_inv _ _ := rfl
  mapComp_natural _ _ := rfl
  mapIdHom _ := ()
  mapIdInv _ := ()
  mapId_inv_hom _ := rfl
  mapId_hom_inv _ := rfl
  map_assoc _ _ _ := rfl
  map_leftUnitor _ := rfl
  map_rightUnitor _ := rfl

def adj (x y : Bool) : BicatAdjEquiv B (x := x) (y := y) false where
  inv := false
  unitHom := ()
  unitInv := ()
  unit_inv_hom := rfl
  unit_hom_inv := rfl
  counitHom := ()
  counitInv := ()
  counit_inv_hom := rfl
  counit_hom_inv := rfl
  triL := rfl
  triR := rfl

local macro "cmpB" : term =>
  `(psNatAdjointEquivOfPointwise
      { app := fun _ => false
        natHom := fun _ => ()
        natInv := fun _ => ()
        nat_inv_hom := fun _ => rfl
        nat_hom_inv := fun _ => rfl
        nat_naturality := fun _ => rfl
        nat_id := fun _ => rfl
        nat_comp := fun _ _ => rfl }
      (fun _ => adj _ _))

abbrev dataB : GPSTricategoryData where
  Obj := Unit
  hom _ _ := B
  comp _ _ _ := tensorB
  unit _ := unitB
  assoc _ _ _ _ := cmpB
  leftUnitor _ _ := cmpB
  rightUnitor _ _ := cmpB

abbrev preB : GPSTricategoryPre where
  toGPSTricategoryData := dataB
  pentHom _ _ _ _ := ()
  pentInv _ _ _ _ := ()
  pent_inv_hom _ _ _ _ := rfl
  pent_hom_inv _ _ _ _ := rfl
  pent_nat _ _ _ _ := rfl
  muHom _ _ := ()
  muInv _ _ := ()
  mu_inv_hom _ _ := rfl
  mu_hom_inv _ _ := rfl
  mu_nat _ _ := rfl
  lamHom _ _ := ()
  lamInv _ _ := ()
  lam_inv_hom _ _ := rfl
  lam_hom_inv _ _ := rfl
  lam_nat _ _ := rfl
  rhoHom _ _ := ()
  rhoInv _ _ := ()
  rho_inv_hom _ _ := rfl
  rho_hom_inv _ _ := rfl
  rho_nat _ _ := rfl

def weak : GPSTricategory where
  toGPSTricategoryPre := preB
  ta1_K5 _ _ _ _ _ := rfl
  ta2_leftNorm _ _ _ := rfl
  ta3_midNorm _ _ _ := rfl
  ta4_rightNorm _ _ _ := rfl
  ta5_midRightNorm _ _ _ := rfl

def crossing : Crossing tensorB := cmpB

def baseInput : WeakInput weak () where
  braid := crossing
  hex := {
    first _ _ _ := ⟨(), (), rfl, rfl⟩
    second _ _ _ := ⟨(), (), rfl, rfl⟩ }

/-- Any two parallel 2-cells in `strictPoint weak ()` are equal, because
`underlying baseInput` is a biequivalence to `B` whose 2-cells are `Unit`. -/
theorem hom2_eq {x y : (strictPoint weak ()).Obj} {f g : (strictPoint weak ()).Hom x y}
    (p q : (strictPoint weak ()).Hom2 f g) : p = q := by
  let E := underlying baseInput
  have h1 := retractHom2_map E.counit.symm p
  have h2 := retractHom2_map E.counit.symm q
  have hmap : E.invFun.mapHom2 p = E.invFun.mapHom2 q := rfl
  exact h1.symm.trans ((congrArg (fun t => retractHom2 E.counit.symm (E.toFun.mapHom2 t)) hmap).trans h2)

theorem rawSet_eq {P Q : Raw.SetC (strictPoint weak ())}
    {x y : (strictPoint weak ()).Obj} {f g : (strictPoint weak ()).Hom x y}
    {p q : (strictPoint weak ()).Hom2 f g}
    (hP : P = Raw.pack p) (hQ : Q = Raw.pack q) : P = Q := by
  rw [hP, hQ, hom2_eq p q]

theorem raw_cell_eq {x y : (strictPoint weak ()).Obj} {f g : (strictPoint weak ()).Hom x y}
    (p q : (strictPoint weak ()).Hom2 f g) :
    Raw.pack p = Raw.pack q :=
  congrArg Raw.pack (hom2_eq p q)

/-! ## General Thin Coherence Lemma (`coherentSplits_of_thin`)

For any `GrayMonoid M` whose parallel 2-cells are unique (`∀ p q : M.Hom2 f g, p = q`),
all 10 higher coherence laws of `NormCoh.CoherentSplits` hold automatically for every
crossing `r` and split-cell family `b`. -/
section ThinCoherence
variable {M : GrayMonoid}

private inductive ArrBox (M : GrayMonoid) : Type
  | of {x y : M.Obj} (f : M.Hom x y)

private abbrev ArrSet (M : GrayMonoid) := ArrBox M → Prop

private def aPack {x y : M.Obj} (f : M.Hom x y) : ArrSet M := fun z => z = .of f

private def aComp (P Q : ArrSet M) : ArrSet M := fun z =>
  ∃ (x y w : M.Obj) (g : M.Hom y w) (f : M.Hom x y),
    P (.of g) ∧ Q (.of f) ∧ z = .of (M.comp₁ g f)

private def aL (a : M.Obj) (P : ArrSet M) : ArrSet M := fun z =>
  ∃ (x y : M.Obj) (f : M.Hom x y), P (.of f) ∧ z = .of (M.whiskerL a f)

private def aR (c : M.Obj) (P : ArrSet M) : ArrSet M := fun z =>
  ∃ (x y : M.Obj) (f : M.Hom x y), P (.of f) ∧ z = .of (M.whiskerR f c)

private theorem aComp_pack {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) :
    aPack (M.comp₁ g f) = aComp (aPack g) (aPack f) := by
  funext b; apply propext; constructor
  · intro h; exact ⟨x, y, z, g, f, rfl, rfl, h⟩
  · rintro ⟨_, _, _, g', f', hg, hf, h⟩
    unfold aPack at hg hf; cases hg; cases hf; exact h

private theorem aL_pack (a : M.Obj) {x y : M.Obj} (f : M.Hom x y) :
    aPack (M.whiskerL a f) = aL a (aPack f) := by
  funext b; apply propext; constructor
  · intro h; exact ⟨x, y, f, rfl, h⟩
  · rintro ⟨_, _, f', hf, h⟩; unfold aPack at hf; cases hf; exact h

private theorem aR_pack (c : M.Obj) {x y : M.Obj} (f : M.Hom x y) :
    aPack (M.whiskerR f c) = aR c (aPack f) := by
  funext b; apply propext; constructor
  · intro h; exact ⟨x, y, f, rfl, h⟩
  · rintro ⟨_, _, f', hf, h⟩; unfold aPack at hf; cases hf; exact h

private theorem aDropL {x y z : M.Obj} (e : y = z) (f : M.Hom x y) :
    aPack (M.comp₁ (M.eqToHom₁ e) f) = aPack f := by
  cases e; exact congrArg aPack (M.hom2Cat.id_comp₁ f)

private theorem aDropR {x y z : M.Obj} (g : M.Hom y z) (e : x = y) :
    aPack (M.comp₁ g (M.eqToHom₁ e)) = aPack g := by
  cases e; exact congrArg aPack (M.hom2Cat.comp₁_id g)

private theorem aDropL_comp {x y z : M.Obj} (e : y = z) (f : M.Hom x y) :
    aComp (aPack (M.eqToHom₁ e)) (aPack f) = aPack f := by
  rw [← aComp_pack, aDropL]

private theorem aDropR_comp {x y z : M.Obj} (g : M.Hom y z) (e : x = y) :
    aComp (aPack g) (aPack (M.eqToHom₁ e)) = aPack g := by
  rw [← aComp_pack, aDropR]

private theorem aComp_assoc (P Q R : ArrSet M) :
    aComp (aComp P Q) R = aComp P (aComp Q R) := by
  funext b; apply propext; constructor
  · rintro ⟨_, _, _, pq, r, ⟨_, _, _, p, q, hp, hq, he⟩, hr, rfl⟩
    cases he
    exact ⟨_, _, _, p, M.comp₁ q r, hp, ⟨_, _, _, q, r, hq, hr, rfl⟩,
      congrArg ArrBox.of (M.hom2Cat.assoc₁ p q r)⟩
  · rintro ⟨_, _, _, p, qr, hp, ⟨_, _, _, q, r, hq, hr, he⟩, rfl⟩
    cases he
    exact ⟨_, _, _, M.comp₁ p q, r, ⟨_, _, _, p, q, hp, hq, rfl⟩, hr,
      congrArg ArrBox.of (M.hom2Cat.assoc₁ p q r).symm⟩

private theorem aL_comp_raw (a : M.Obj) {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) :
    aL a (aPack (M.comp₁ g f)) = aComp (aL a (aPack g)) (aL a (aPack f)) := by
  rw [← aL_pack, ← aL_pack, ← aL_pack, ← aComp_pack]
  exact congrArg aPack (M.G.whiskerL₂_comp a g f)

private theorem aR_comp_raw (c : M.Obj) {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) :
    aR c (aPack (M.comp₁ g f)) = aComp (aR c (aPack g)) (aR c (aPack f)) := by
  rw [← aR_pack, ← aR_pack, ← aR_pack, ← aComp_pack]
  exact congrArg aPack (M.G.whiskerR₂_comp g f c)

private theorem aL_aL (a b : M.Obj) (P : ArrSet M) :
    aL a (aL b P) = aL (M.tensor a b) P := by
  funext z; apply propext; constructor
  · rintro ⟨_, _, _, ⟨_, _, f, hf, he⟩, rfl⟩
    cases he
    have h := congrArg aPack (M.G.comp_whiskerL₂ a b f)
    rw [aDropL, aDropR] at h
    have hmem : aPack (M.whiskerL (M.tensor a b) f) (.of (M.whiskerL a (M.whiskerL b f))) := h ▸ rfl
    exact ⟨_, _, f, hf, hmem⟩
  · rintro ⟨_, _, f, hf, rfl⟩
    have h := congrArg aPack (M.G.comp_whiskerL₂ a b f)
    rw [aDropL, aDropR] at h
    have hmem : aPack (M.whiskerL a (M.whiskerL b f)) (.of (M.whiskerL (M.tensor a b) f)) := h.symm ▸ rfl
    exact ⟨_, _, M.whiskerL b f, ⟨_, _, f, hf, rfl⟩, hmem⟩

private theorem aR_aR (a b : M.Obj) (P : ArrSet M) :
    aR b (aR a P) = aR (M.tensor a b) P := by
  funext z; apply propext; constructor
  · rintro ⟨_, _, _, ⟨_, _, f, hf, he⟩, rfl⟩
    cases he
    have h := congrArg aPack (M.G.whiskerR_comp₂ f a b)
    rw [aDropL, aDropR] at h
    have hmem : aPack (M.whiskerR f (M.tensor a b)) (.of (M.whiskerR (M.whiskerR f a) b)) := h.symm ▸ rfl
    exact ⟨_, _, f, hf, hmem⟩
  · rintro ⟨_, _, f, hf, rfl⟩
    have h := congrArg aPack (M.G.whiskerR_comp₂ f a b)
    rw [aDropL, aDropR] at h
    have hmem : aPack (M.whiskerR (M.whiskerR f a) b) (.of (M.whiskerR f (M.tensor a b))) := h ▸ rfl
    exact ⟨_, _, M.whiskerR f a, ⟨_, _, f, hf, rfl⟩, hmem⟩

private theorem aR_aL (a b : M.Obj) (P : ArrSet M) :
    aR b (aL a P) = aL a (aR b P) := by
  funext z; apply propext; constructor
  · rintro ⟨_, _, _, ⟨_, _, f, hf, he⟩, rfl⟩
    cases he
    have h := congrArg aPack (M.G.whisker_mid₂ a f b)
    rw [aDropL, aDropR] at h
    have hmem : aPack (M.whiskerL a (M.whiskerR f b)) (.of (M.whiskerR (M.whiskerL a f) b)) := h.symm ▸ rfl
    exact ⟨_, _, M.whiskerR f b, ⟨_, _, f, hf, rfl⟩, hmem⟩
  · rintro ⟨_, _, _, ⟨_, _, f, hf, he⟩, rfl⟩
    cases he
    have h := congrArg aPack (M.G.whisker_mid₂ a f b)
    rw [aDropL, aDropR] at h
    have hmem : aPack (M.whiskerR (M.whiskerL a f) b) (.of (M.whiskerL a (M.whiskerR f b))) := h ▸ rfl
    exact ⟨_, _, M.whiskerL a f, ⟨_, _, f, hf, rfl⟩, hmem⟩

private theorem aSplitFirst (R : ∀ x y : M.Obj, M.Hom (M.tensor x y) (M.tensor y x))
    (x y z : M.Obj) :
    aPack (M.splitFirst R x y z) =
      aComp (aR y (aPack (R x z))) (aL x (aPack (R y z))) := by
  unfold GrayMonoid.splitFirst
  rw [aDropL, aComp_pack, aDropL, aDropR, aR_pack, aL_pack]

private theorem aSplitSecond (R : ∀ x y : M.Obj, M.Hom (M.tensor x y) (M.tensor y x))
    (x y z : M.Obj) :
    aPack (M.splitSecond R x y z) =
      aComp (aL y (aPack (R x z))) (aR z (aPack (R x y))) := by
  unfold GrayMonoid.splitSecond
  rw [aDropL, aComp_pack, aDropL, aDropR, aL_pack, aR_pack]

private theorem aL_eqToHom₁ (a : M.Obj) {x y : M.Obj} (e : x = y) :
    aL a (aPack (M.eqToHom₁ e)) = aPack (M.eqToHom₁ (congrArg (M.tensor a) e)) := by
  cases e; rw [← aL_pack]; exact congrArg aPack (M.G.whiskerL₂_id a x)

private theorem aR_eqToHom₁ (c : M.Obj) {x y : M.Obj} (e : x = y) :
    aR c (aPack (M.eqToHom₁ e)) = aPack (M.eqToHom₁ (congrArg (fun t => M.tensor t c) e)) := by
  cases e; rw [← aR_pack]; exact congrArg aPack (M.G.whiskerR₂_id x c)

private theorem aL_splitFirst (a : M.Obj)
    (R : ∀ x y : M.Obj, M.Hom (M.tensor x y) (M.tensor y x)) (x y z : M.Obj) :
    aL a (aPack (M.splitFirst R x y z)) =
      aComp (aL a (aR y (aPack (R x z)))) (aL (M.tensor a x) (aPack (R y z))) := by
  unfold GrayMonoid.splitFirst
  rw [aDropL, aL_comp_raw, aDropL, aDropR, aR_pack, aL_pack, aL_aL]

private theorem aR_splitFirst (c : M.Obj)
    (R : ∀ x y : M.Obj, M.Hom (M.tensor x y) (M.tensor y x)) (x y z : M.Obj) :
    aR c (aPack (M.splitFirst R x y z)) =
      aComp (aR (M.tensor y c) (aPack (R x z))) (aL x (aR c (aPack (R y z)))) := by
  unfold GrayMonoid.splitFirst
  rw [aDropL, aR_comp_raw, aDropL, aDropR, aR_pack, aL_pack, aR_aR, aR_aL]

private theorem aL_splitSecond (a : M.Obj)
    (R : ∀ x y : M.Obj, M.Hom (M.tensor x y) (M.tensor y x)) (x y z : M.Obj) :
    aL a (aPack (M.splitSecond R x y z)) =
      aComp (aL (M.tensor a y) (aPack (R x z))) (aL a (aR z (aPack (R x y)))) := by
  unfold GrayMonoid.splitSecond
  rw [aDropL, aL_comp_raw, aDropL, aDropR, aL_pack, aR_pack, aL_aL]

private theorem aR_splitSecond (c : M.Obj)
    (R : ∀ x y : M.Obj, M.Hom (M.tensor x y) (M.tensor y x)) (x y z : M.Obj) :
    aR c (aPack (M.splitSecond R x y z)) =
      aComp (aL y (aR c (aPack (R x z)))) (aR (M.tensor z c) (aPack (R x y))) := by
  unfold GrayMonoid.splitSecond
  rw [aDropL, aR_comp_raw, aDropL, aDropR, aL_pack, aR_pack, aR_aR, aR_aL]

private theorem aInterSrc {a b c d : M.Obj} (β : M.Hom a b) (α : M.Hom c d) :
    aPack (M.G.interSrc β α) = aComp (aR d (aPack β)) (aL a (aPack α)) := by
  unfold GrayCore.interSrc
  rw [aComp_pack, aR_pack, aL_pack]

private theorem aInterTgt {a b c d : M.Obj} (β : M.Hom a b) (α : M.Hom c d) :
    aPack (M.G.interTgt β α) = aComp (aL b (aPack α)) (aR c (aPack β)) := by
  unfold GrayCore.interTgt
  rw [aComp_pack, aL_pack, aR_pack]

/-- Witness that `P : Raw.SetC M` is `Raw.pack t` with source `src` and target `tgt` as `ArrSet M`. -/
private def HasCell (P : Raw.SetC M) (src tgt : ArrSet M) : Prop :=
  ∃ (x y : M.Obj) (f g : M.Hom x y) (t : M.Hom2 f g),
    src = aPack f ∧ tgt = aPack g ∧ P = Raw.pack t

private theorem hc_pack {x y : M.Obj} {f g : M.Hom x y} (t : M.Hom2 f g) :
    HasCell (Raw.pack t) (aPack f) (aPack g) :=
  ⟨x, y, f, g, t, rfl, rfl, rfl⟩

private theorem hc_I {x y : M.Obj} (f : M.Hom x y) :
    HasCell (Raw.I f) (aPack f) (aPack f) :=
  ⟨x, y, f, f, M.id₂ f, rfl, rfl, rfl⟩

private theorem hc_L (a : M.Obj) {P : Raw.SetC M} {s t : ArrSet M}
    (h : HasCell P s t) : HasCell (Raw.L a P) (aL a s) (aL a t) := by
  rcases h with ⟨x, y, f, g, u, rfl, rfl, rfl⟩
  exact ⟨_, _, M.whiskerL a f, M.whiskerL a g, M.whiskerL2 a u,
    (aL_pack a f).symm, (aL_pack a g).symm, (Raw.pl a u).symm⟩

private theorem hc_Rop (c : M.Obj) {P : Raw.SetC M} {s t : ArrSet M}
    (h : HasCell P s t) : HasCell (NormCoh.Rop c P) (aR c s) (aR c t) := by
  rcases h with ⟨x, y, f, g, u, rfl, rfl, rfl⟩
  exact ⟨_, _, M.whiskerR f c, M.whiskerR g c, M.whiskerR2 u c,
    (aR_pack c f).symm, (aR_pack c g).symm, (NormCoh.pr u c).symm⟩

private theorem aPack_inj {x₁ y₁ x₂ y₂ : M.Obj} {f₁ : M.Hom x₁ y₁} {f₂ : M.Hom x₂ y₂}
    (h : aPack f₁ = aPack f₂) : ArrBox.of f₁ = ArrBox.of f₂ := by
  have hmem : aPack f₂ (.of f₁) := h ▸ rfl
  exact hmem

private theorem hc_V {P Q : Raw.SetC M} {s m₁ m₂ t : ArrSet M}
    (hp : HasCell P m₁ t) (hq : HasCell Q s m₂) (hm : m₁ = m₂) :
    HasCell (Raw.V P Q) s t := by
  subst hm
  rcases hp with ⟨x₁, y₁, g₁, h₁, p, hm₁, ht₁, rfl⟩
  rcases hq with ⟨x₂, y₂, f₂, g₂, q, hs₂, hm₂, rfl⟩
  have hgg := aPack_inj (hm₁.symm.trans hm₂)
  cases hgg
  exact ⟨x₁, y₁, f₂, h₁, M.vcomp p q, hs₂, ht₁, (Raw.pv p q).symm⟩

private theorem hc_H {P Q : Raw.SetC M} {s₁ t₁ s₂ t₂ : ArrSet M}
    (hp : HasCell P s₁ t₁) (hq : HasCell Q s₂ t₂)
    (hdom : ∀ {x₁ y₁ x₂ y₂ : M.Obj} {f₁ : M.Hom x₁ y₁} {f₂ : M.Hom x₂ y₂},
      s₁ = aPack f₁ → s₂ = aPack f₂ → y₂ = x₁) :
    HasCell (Raw.H P Q) (aComp s₁ s₂) (aComp t₁ t₂) := by
  rcases hp with ⟨x₁, y₁, i, j, p, hs₁, ht₁, rfl⟩
  rcases hq with ⟨x₂, y₂, f, g, q, hs₂, ht₂, rfl⟩
  have hy : y₂ = x₁ := hdom hs₁ hs₂
  subst hy
  exact ⟨x₂, y₁, M.comp₁ i f, M.comp₁ j g, M.hcomp p q,
    by rw [hs₁, hs₂, aComp_pack], by rw [ht₁, ht₂, aComp_pack], (Raw.ph p q).symm⟩

private theorem hc_H' {P Q : Raw.SetC M} {y₁ z₁ x₂ y₂ : M.Obj}
    {i j : M.Hom y₁ z₁} {f g : M.Hom x₂ y₂}
    (hp : HasCell P (aPack i) (aPack j)) (hq : HasCell Q (aPack f) (aPack g))
    (hy : y₂ = y₁) :
    HasCell (Raw.H P Q) (aComp (aPack i) (aPack f)) (aComp (aPack j) (aPack g)) := by
  subst hy
  rcases hp with ⟨_, _, _, _, p, hi, hj, rfl⟩
  rcases hq with ⟨_, _, _, _, q, hf, hg, rfl⟩
  cases aPack_inj hi; cases aPack_inj hj; cases aPack_inj hf; cases aPack_inj hg
  exact ⟨_, _, M.comp₁ i f, M.comp₁ j g, M.hcomp p q,
    (aComp_pack i f).symm, (aComp_pack j g).symm, (Raw.ph p q).symm⟩

private theorem hc_H_gen {P Q : Raw.SetC M} {s₁ t₁ s₂ t₂ : ArrSet M}
    (hp : HasCell P s₁ t₁) (hq : HasCell Q s₂ t₂)
    (he : ∃ (x y z : M.Obj) (i : M.Hom y z) (f : M.Hom x y), s₁ = aPack i ∧ s₂ = aPack f) :
    HasCell (Raw.H P Q) (aComp s₁ s₂) (aComp t₁ t₂) := by
  rcases he with ⟨x, y, z, i, f, hs₁, hs₂⟩
  rcases hp with ⟨x₁, y₁, i', j', p, hi, hj, rfl⟩
  rcases hq with ⟨x₂, y₂, f', g', q, hf, hg, rfl⟩
  cases aPack_inj (hs₁.symm.trans hi)
  cases aPack_inj (hs₂.symm.trans hf)
  exact ⟨x, z, M.comp₁ i f, M.comp₁ j' g', M.hcomp p q,
    by rw [hi, hf, aComp_pack], by rw [hj, hg, aComp_pack], (Raw.ph p q).symm⟩

private theorem hc_eq (hthin : ∀ {x y : M.Obj} {f g : M.Hom x y} (p q : M.Hom2 f g), p = q)
    {P Q : Raw.SetC M} {s₁ t₁ s₂ t₂ : ArrSet M}
    (hP : HasCell P s₁ t₁) (hQ : HasCell Q s₂ t₂) (hs : s₁ = s₂) (ht : t₁ = t₂) :
    P = Q := by
  subst hs; subst ht
  rcases hP with ⟨x₁, y₁, f₁, g₁, p, hf₁, hg₁, rfl⟩
  rcases hQ with ⟨x₂, y₂, f₂, g₂, q, hf₂, hg₂, rfl⟩
  cases aPack_inj (hf₁.symm.trans hf₂)
  cases aPack_inj (hg₁.symm.trans hg₂)
  exact congrArg Raw.pack (hthin p q)

private theorem hc_H_re {P Q : Raw.SetC M} {s₁ t₁ s₂ t₂ : ArrSet M}
    {y₁ z₁ x₂ y₂ : M.Obj} (i : M.Hom y₁ z₁) (f : M.Hom x₂ y₂) (hy : y₂ = y₁)
    (hp : HasCell P s₁ t₁) (hq : HasCell Q s₂ t₂)
    (hi : s₁ = aPack i) (hf : s₂ = aPack f) :
    HasCell (Raw.H P Q) (aComp s₁ s₂) (aComp t₁ t₂) := by
  subst hy
  exact hc_H_gen hp hq ⟨x₂, y₂, z₁, i, f, hi, hf⟩

private theorem aPack_R_eq (r : Crossing (tensor M)) {u v : M.Obj} (e : u = v) (d : M.Obj) :
    aPack (Raw.R r u d) = aPack (Raw.R r v d) := by
  cases e; rfl

private theorem aPack_R_eq₂ (r : Crossing (tensor M)) (a : M.Obj) {u v : M.Obj} (e : u = v) :
    aPack (Raw.R r a u) = aPack (Raw.R r a v) := by
  cases e; rfl

private theorem hc_H_comp {P Q : Raw.SetC M} {y₁ z₁ x₂ y₂ y₂' z₂ : M.Obj}
    {i j : M.Hom y₁ z₁} {g : M.Hom y₂' z₂} {f : M.Hom x₂ y₂} {t₂ : ArrSet M}
    (hp : HasCell P (aPack i) (aPack j))
    (hq : HasCell Q (aComp (aPack g) (aPack f)) t₂)
    (hy : y₂ = y₂') (hz : z₂ = y₁) :
    HasCell (Raw.H P Q) (aComp (aPack i) (aComp (aPack g) (aPack f))) (aComp (aPack j) t₂) := by
  subst hy; subst hz
  exact hc_H_gen hp hq ⟨x₂, z₂, z₁, i, M.comp₁ g f, rfl, (aComp_pack g f).symm⟩

local macro "arr_simp" : tactic =>
  `(tactic| (
    try simp only [aL_splitFirst, aR_splitFirst, aL_splitSecond, aR_splitSecond]
    try simp only [aSplitFirst, aSplitSecond, aInterSrc, aInterTgt, aL_comp_raw, aR_comp_raw]
    try simp only [aComp_pack, aL_pack, aR_pack, aL_aL, aR_aR, aR_aL, aComp_assoc]
    try rfl))

/-- Any locally-thin `GrayMonoid` automatically satisfies all 10 higher coherence laws
of `NormCoh.CoherentSplits`. -/
theorem coherentSplits_of_thin (r : Crossing (tensor M)) (b : SplitCells r)
    (hthin : ∀ {x y : M.Obj} {f g : M.Hom x y} (p q : M.Hom2 f g), p = q) :
    NormCoh.CoherentSplits r b where
  hex₁_nat₁ {x x'} u y z := by
    have hL := hc_V (hc_H' (hc_I (M.whiskerL z (M.whiskerR u y))) (hc_pack (b.first x y z).hom) rfl)
      (hc_pack (Raw.m₁ r (M.whiskerR u y) z).hom) (by arr_simp)
    have hR1 := hc_H_re (M.whiskerR (M.comp₁ (Raw.R r x' z) (M.whiskerR u z)) y)
      (M.whiskerL x (Raw.R r y z)) (M.G.assoc₁ x z y).symm
      (hc_Rop y (hc_pack (Raw.m₁ r u z).hom)) (hc_I (M.whiskerL x (Raw.R r y z)))
      (aR_pack y _).symm rfl
    have hR2 := hc_H' (hc_I (M.whiskerR (Raw.R r x' z) y)) (hc_pack (M.G.interInv u (Raw.R r y z))) (M.G.assoc₁ x' z y).symm
    have hR3 := hc_H' (hc_pack (b.first x' y z).hom) (hc_I (M.whiskerR (M.whiskerR u y) z)) rfl
    have hR := hc_V hR1 (hc_V hR2 hR3 (by arr_simp)) (by arr_simp)
    exact hc_eq hthin hL hR (by arr_simp) (by arr_simp)
  hex₁_nat₂ x {y y'} v z := by
    have hL := hc_V (hc_H' (hc_I (M.whiskerL z (M.whiskerL x v))) (hc_pack (b.first x y z).hom) rfl)
      (hc_pack (Raw.m₁ r (M.whiskerL x v) z).hom) (by arr_simp)
    have hR1 := hc_H' (hc_pack (M.inter (Raw.R r x z) v)) (hc_I (M.whiskerL x (Raw.R r y z))) (M.G.assoc₁ x z y).symm
    have hR2 := hc_H_re (M.whiskerR (Raw.R r x z) y')
      (M.whiskerL x (M.comp₁ (Raw.R r y' z) (M.whiskerR v z))) (M.G.assoc₁ x z y').symm
      (hc_I (M.whiskerR (Raw.R r x z) y')) (hc_L x (hc_pack (Raw.m₁ r v z).hom))
      rfl (aL_pack x _).symm
    have hR3 := hc_H' (hc_pack (b.first x y' z).hom) (hc_I (M.whiskerR (M.whiskerL x v) z)) rfl
    have hR := hc_V hR1 (hc_V hR2 hR3 (by arr_simp)) (by arr_simp)
    exact hc_eq hthin hL hR (by arr_simp) (by arr_simp)
  hex₁_nat₃ x y {z z'} w := by
    have hL := hc_V (hc_H' (hc_I (M.whiskerR w (M.tensor x y))) (hc_pack (b.first x y z).hom) rfl)
      (hc_pack (Raw.m₂ r (M.tensor x y) w).hom) (by arr_simp)
    have hR1 := hc_H_re (M.whiskerR (M.comp₁ (Raw.R r x z') (M.whiskerL x w)) y)
      (M.whiskerL x (Raw.R r y z)) (M.G.assoc₁ x z y).symm
      (hc_Rop y (hc_pack (Raw.m₂ r x w).hom)) (hc_I (M.whiskerL x (Raw.R r y z)))
      (aR_pack y _).symm rfl
    have hR2 := hc_H_re (M.whiskerR (Raw.R r x z') y)
      (M.whiskerL x (M.comp₁ (Raw.R r y z') (M.whiskerL y w))) (M.G.assoc₁ x z' y).symm
      (hc_I (M.whiskerR (Raw.R r x z') y)) (hc_L x (hc_pack (Raw.m₂ r y w).hom))
      rfl (aL_pack x _).symm
    have hR3 := hc_H' (hc_pack (b.first x y z').hom) (hc_I (M.whiskerL (M.tensor x y) w)) rfl
    have hR := hc_V hR1 (hc_V hR2 hR3 (by arr_simp)) (by arr_simp)
    exact hc_eq hthin hL hR (by arr_simp) (by arr_simp)
  hex₂_nat₁ {x x'} u y z := by
    have hL := hc_V (hc_H' (hc_I (M.whiskerL (M.tensor y z) u)) (hc_pack (b.second x y z).hom) rfl)
      (hc_pack (Raw.m₁ r u (M.tensor y z)).hom) (by arr_simp)
    have hR1 := hc_H_re (M.whiskerL y (M.comp₁ (Raw.R r x' z) (M.whiskerR u z)))
      (M.whiskerR (Raw.R r x y) z) (M.G.assoc₁ y x z)
      (hc_L y (hc_pack (Raw.m₁ r u z).hom)) (hc_I (M.whiskerR (Raw.R r x y) z))
      (aL_pack y _).symm rfl
    have hR2 := hc_H_re (M.whiskerL y (Raw.R r x' z))
      (M.whiskerR (M.comp₁ (Raw.R r x' y) (M.whiskerR u y)) z) (M.G.assoc₁ y x' z)
      (hc_I (M.whiskerL y (Raw.R r x' z))) (hc_Rop z (hc_pack (Raw.m₁ r u y).hom))
      rfl (aR_pack z _).symm
    have hR3 := hc_H' (hc_pack (b.second x' y z).hom) (hc_I (M.whiskerR u (M.tensor y z))) rfl
    have hR := hc_V hR1 (hc_V hR2 hR3 (by arr_simp)) (by arr_simp)
    exact hc_eq hthin hL hR (by arr_simp) (by arr_simp)
  hex₂_nat₂ x {y y'} v z := by
    have hL := hc_V (hc_H' (hc_I (M.whiskerR (M.whiskerR v z) x)) (hc_pack (b.second x y z).hom) rfl)
      (hc_pack (Raw.m₂ r x (M.whiskerR v z)).hom) (by arr_simp)
    have hR1 := hc_H' (hc_pack (M.G.interInv v (Raw.R r x z))) (hc_I (M.whiskerR (Raw.R r x y) z)) (M.G.assoc₁ y x z)
    have hR2 := hc_H_re (M.whiskerL y' (Raw.R r x z))
      (M.whiskerR (M.comp₁ (Raw.R r x y') (M.whiskerL x v)) z) (M.G.assoc₁ y' x z)
      (hc_I (M.whiskerL y' (Raw.R r x z))) (hc_Rop z (hc_pack (Raw.m₂ r x v).hom))
      rfl (aR_pack z _).symm
    have hR3 := hc_H' (hc_pack (b.second x y' z).hom) (hc_I (M.whiskerL x (M.whiskerR v z))) rfl
    have hR := hc_V hR1 (hc_V hR2 hR3 (by arr_simp)) (by arr_simp)
    exact hc_eq hthin hL hR (by arr_simp) (by arr_simp)
  hex₂_nat₃ x y {z z'} w := by
    have hL := hc_V (hc_H' (hc_I (M.whiskerR (M.whiskerL y w) x)) (hc_pack (b.second x y z).hom) rfl)
      (hc_pack (Raw.m₂ r x (M.whiskerL y w)).hom) (by arr_simp)
    have hR1 := hc_H_re (M.whiskerL y (M.comp₁ (Raw.R r x z') (M.whiskerL x w)))
      (M.whiskerR (Raw.R r x y) z) (M.G.assoc₁ y x z)
      (hc_L y (hc_pack (Raw.m₂ r x w).hom)) (hc_I (M.whiskerR (Raw.R r x y) z))
      (aL_pack y _).symm rfl
    have hR2 := hc_H' (hc_I (M.whiskerL y (Raw.R r x z'))) (hc_pack (M.inter (Raw.R r x y) w)) (M.G.assoc₁ y x z')
    have hR3 := hc_H' (hc_pack (b.second x y z').hom) (hc_I (M.whiskerL x (M.whiskerL y w))) rfl
    have hR := hc_V hR1 (hc_V hR2 hR3 (by arr_simp)) (by arr_simp)
    exact hc_eq hthin hL hR (by arr_simp) (by arr_simp)
  hex₁_assoc a b₁ c d := by
    have hL := hc_V
      (hc_H_re (M.whiskerR (Raw.R r (M.tensor a b₁) d) c)
        (M.whiskerL (M.tensor a b₁) (Raw.R r c d)) (M.G.assoc₁ (M.tensor a b₁) d c).symm
        (hc_Rop c (hc_pack (b.first a b₁ d).hom)) (hc_I (M.whiskerL (M.tensor a b₁) (Raw.R r c d)))
        (aR_pack c _).symm rfl)
      (hc_pack (b.first (M.tensor a b₁) c d).hom) (by arr_simp)
    have hR := hc_V
      (hc_H_re (M.whiskerR (Raw.R r a d) (M.tensor b₁ c))
        (M.whiskerL a (Raw.R r (M.tensor b₁ c) d)) (M.G.assoc₁ a d (M.tensor b₁ c)).symm
        (hc_I (M.whiskerR (Raw.R r a d) (M.tensor b₁ c))) (hc_L a (hc_pack (b.first b₁ c d).hom))
        rfl (aL_pack a _).symm)
      (hc_pack (b.first a (M.tensor b₁ c) d).hom) (by arr_simp)
    exact hc_eq hthin hL hR (aPack_R_eq r (M.G.assoc₁ a b₁ c) d) (by arr_simp)
  hex₂_assoc a b₁ c d := by
    have hL := hc_V
      (hc_H_re (M.whiskerL (M.tensor b₁ c) (Raw.R r a d))
        (M.whiskerR (Raw.R r a (M.tensor b₁ c)) d) (M.G.assoc₁ (M.tensor b₁ c) a d)
        (hc_I (M.whiskerL (M.tensor b₁ c) (Raw.R r a d))) (hc_Rop d (hc_pack (b.second a b₁ c).hom))
        rfl (aR_pack d _).symm)
      (hc_pack (b.second a (M.tensor b₁ c) d).hom) (by arr_simp)
    have hR := hc_V
      (hc_H_re (M.whiskerL b₁ (Raw.R r a (M.tensor c d)))
        (M.whiskerR (Raw.R r a b₁) (M.tensor c d)) (M.G.assoc₁ b₁ a (M.tensor c d))
        (hc_L b₁ (hc_pack (b.second a c d).hom)) (hc_I (M.whiskerR (Raw.R r a b₁) (M.tensor c d)))
        (aL_pack b₁ _).symm rfl)
      (hc_pack (b.second a b₁ (M.tensor c d)).hom) (by arr_simp)
    exact hc_eq hthin hL hR (aPack_R_eq₂ r a (M.G.assoc₁ b₁ c d)) (by arr_simp)
  hex_mixed a b₁ c d := by
    have hL1a := hc_H' (hc_pack (M.inter (Raw.R r a c) (Raw.R r b₁ d)))
      (hc_I (M.whiskerL a (M.whiskerR (Raw.R r b₁ c) d)))
      (by simp only [GrayMonoid.tensor, M.G.assoc₁])
    have hL1 := hc_H_comp (hc_I (M.whiskerR (M.whiskerL c (Raw.R r a d)) b₁)) hL1a
      (by simp only [GrayMonoid.tensor, M.G.assoc₁])
      (by simp only [GrayMonoid.tensor, M.G.assoc₁])
    have hL2 := hc_H_re (M.whiskerR (Raw.R r a (M.tensor c d)) b₁)
      (M.whiskerL a (Raw.R r b₁ (M.tensor c d))) (M.G.assoc₁ a (M.tensor c d) b₁).symm
      (hc_Rop b₁ (hc_pack (b.second a c d).hom)) (hc_L a (hc_pack (b.second b₁ c d).hom))
      (aR_pack b₁ _).symm (aL_pack a _).symm
    have hL := hc_V hL1 (hc_V hL2 (hc_pack (b.first a b₁ (M.tensor c d)).hom) (by arr_simp)) (by arr_simp)
    have hR := hc_V
      (hc_H_re (M.whiskerL c (Raw.R r (M.tensor a b₁) d))
        (M.whiskerR (Raw.R r (M.tensor a b₁) c) d) (M.G.assoc₁ c (M.tensor a b₁) d)
        (hc_L c (hc_pack (b.first a b₁ d).hom)) (hc_Rop d (hc_pack (b.first a b₁ c).hom))
        (aL_pack c _).symm (aR_pack d _).symm)
      (hc_pack (b.second (M.tensor a b₁) c d).hom) (by arr_simp)
    exact hc_eq hthin hL hR rfl (by arr_simp)
  yang_baxter a b₁ c := by
    have hL1 := hc_H' (hc_I (M.whiskerL c (Raw.R r a b₁))) (hc_pack (b.first a b₁ c).hom) rfl
    have hL2 := hc_pack (Raw.m₁ r (Raw.R r a b₁) c).hom
    have hL3 := hc_H' (hc_pack (b.first b₁ a c).inv) (hc_I (M.whiskerR (Raw.R r a b₁) c)) rfl
    have hL := hc_V hL1 (hc_V hL2 hL3 (by arr_simp)) (by arr_simp)
    have hR1 := hc_H' (hc_pack (b.second a c b₁).hom) (hc_I (M.whiskerL a (Raw.R r b₁ c))) rfl
    have hR2 := hc_pack (Raw.m₂ r a (Raw.R r b₁ c)).inv
    have hR3 := hc_H' (hc_I (M.whiskerR (Raw.R r b₁ c) a)) (hc_pack (b.second a b₁ c).inv) rfl
    have hR := hc_V hR1 (hc_V hR2 hR3 (by arr_simp)) (by arr_simp)
    exact hc_eq hthin hL hR (by arr_simp) (by arr_simp)

end ThinCoherence

/-- Tensor fails strict associativity, unit fails strictness, and braiding has no
strict left inverse. -/
theorem genuinelyWeak :
    mul tensorB (mul tensorB false true) true ≠ mul tensorB false (mul tensorB true true) ∧
    B.comp₁ (a := false) (b := false) (c := false) (B.id₁ false) false ≠ false ∧
    ∀ g : B.Hom true true, B.comp₁ (a := true) (b := true) (c := true)
      g (cross crossing false false) ≠ B.id₁ true := by
  refine ⟨by decide, by decide, ?_⟩
  intro g
  cases g <;> decide

/-- All 10 higher coherence laws (`CoherentSplits`) hold for `WeakWitness.baseInput`! -/
theorem coherent : NormCoh.CoherentSplits (gpsCrossing weak () crossing) (gpsSplits baseInput) :=
  coherentSplits_of_thin (gpsCrossing weak () crossing) (gpsSplits baseInput) hom2_eq

/-- The concrete genuinely weak, non-associative, non-unital, no-strict-inverse
`WeakFullInput` witness. -/
def fullInput : WeakFullInput weak () where
  toWeakInput := baseInput
  coherent := coherent

/-- End-to-end full weak-to-sharp Crans 4-tas resolution on the genuinely weak
non-strict witness `WeakWitness.fullInput`. -/
def fullResolved := fullWeakPassage fullInput

#print axioms genuinelyWeak
#print axioms fullInput
#print axioms fullResolved

end WeakWitness

end TriDHTT.CransPowers.Adjoint.Transport.FullWeak
