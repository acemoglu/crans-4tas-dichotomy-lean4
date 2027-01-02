import SyllepticFour
import SyllepticPair
import SyllepticBilinear

/-!
# Witnesses, controls and the strict symmetry obstruction

* **Witness 1** is `FourSym.fourSymmetric` in `SyllepticFour`: a symmetry with odd
  self-crossing, sign 2-cells and a syllepsis of sign `-1`, together with the
  falsification controls.
* **Witness 2** is `Pair.pairSylleptic` below: a sharp Crans 4-tas whose syllepsis is
  not a symmetry. No other syllepsis on this braiding, and no sylleptic biequivalence
  in either direction, can make it symmetric.
* **Strict symmetry on 1-cells.** `R y x ∘ R x y = 1` is possible without any collapse
  (`Bilinear.bilinearSylleptic`), but not up to biequivalence for every sylleptic
  object: `Pair.pair_no_strict_model` rules it out for Witness 2, by
  `strict_forces_self_dual`.
-/

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
open Bridge Wire.Packed
set_option autoImplicit false

namespace Pair
open TriDHTT.CransPowers.Pair

abbrev pairBraided : Braided := weaken braidedPair
local notation "W" => pairBraided

/-- `P` is the cell in degree `x` from `p` to `q` with sign `s`. -/
def Reads (P : SetC W) (x : Deg) (p q : Z) (s : Bool) : Prop :=
  ∃ h : ok x p q s = true,
    P = pack (A := W) (x := x) (y := x) (f := ⟨rfl, p⟩) (g := ⟨rfl, q⟩) ⟨s, h⟩

namespace Reads
variable {P Q' : SetC W} {x x' : Deg} {p q k p' q' m m' n n' : Z} {s t : Bool}

theorem of {y : Deg} {f g : One x y} (u : Two x f.val g.val) :
    Reads (pack (A := W) (x := x) (y := y) (f := f) (g := g) u) x f.val g.val u.sign := by
  obtain ⟨e, f⟩ := f; obtain ⟨_, g⟩ := g; cases e; exact ⟨u.good, rfl⟩
theorem ofI {y : Deg} (f : One x y) :
    Reads (I (A := W) (x := x) (y := y) f) x f.val f.val false := of _

theorem v (h : Reads P x q k s) (j : Reads Q' x' p q' t) (e : x = x') (d : q = q') :
    Reads (V P Q') x p k (xor s t) := by
  cases e; cases d
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := j
  exact ⟨_, (pv (A := W) (x := x) (y := x) (f := ⟨rfl, p⟩) (g := ⟨rfl, q⟩) (h := ⟨rfl, k⟩)
    ⟨s, a⟩ ⟨t, b⟩).symm⟩

theorem h (i : Reads P x m m' s) (k : Reads Q' x' n n' t) (e : x = x') :
    Reads (H P Q') x (add m n) (add m' n') (xor (xor s t) (twist x m n n')) := by
  cases e
  obtain ⟨a, rfl⟩ := i; obtain ⟨b, rfl⟩ := k
  exact ⟨_, (ph (A := W) (x := x) (y := x) (z := x) (i := ⟨rfl, m⟩) (j := ⟨rfl, m'⟩)
    (f := ⟨rfl, n⟩) (g := ⟨rfl, n'⟩) ⟨s, a⟩ ⟨t, b⟩).symm⟩

theorem l (a : Deg) (i : Reads P x p q s) :
    Reads (L (A := W) a P) (plus a x) (keep a p) (keep a q) (nil a && s) := by
  obtain ⟨b, rfl⟩ := i
  exact ⟨_, (pl (A := W) (x := x) (y := x) (f := ⟨rfl, p⟩) (g := ⟨rfl, q⟩) a ⟨s, b⟩).symm⟩
theorem r (a : Deg) (i : Reads P x p q s) :
    Reads (Rop (A := W) a P) (plus x a) (keep a p) (keep a q) (nil a && s) := by
  obtain ⟨b, rfl⟩ := i
  exact ⟨_, (pr (A := W) (x := x) (y := x) (f := ⟨rfl, p⟩) (g := ⟨rfl, q⟩) ⟨s, b⟩ a).symm⟩

theorem eq (i : Reads P x p q s) (k : Reads Q' x' p' q' t)
    (e : x = x') (d : p = p') (c : q = q') (b : s = t) : P = Q' := by
  cases e; cases d; cases c; cases b
  obtain ⟨_, rfl⟩ := i; obtain ⟨_, rfl⟩ := k; rfl
theorem re (i : Reads P x p q s) (d : p = p') (c : q = q') (b : s = t) :
    Reads P x p' q' t := by cases d; cases c; cases b; exact i
theorem sign (i : Reads P x p q s) (k : Reads P x' p' q' t) : s = t := by
  obtain ⟨a, rfl⟩ := i; obtain ⟨b, e⟩ := k
  have m := (show pack (A := W) (x := x') (y := x') (f := ⟨rfl, p'⟩) (g := ⟨rfl, q'⟩)
    ⟨t, b⟩ (.of (x := x) (y := x) (f := ⟨rfl, p⟩) (g := ⟨rfl, q⟩) ⟨s, a⟩) from e ▸ rfl)
  let f : Box W → Bool := fun b => match b with
    | .of u => Two.sign u
  exact congrArg f m
end Reads

/-- The value of either split block crossing. -/
abbrev split₁v (x y z : Deg) : Z :=
  add z0 (add (keep y (cross x z)) (add z0 (add (keep x (cross y z)) z0)))
abbrev split₂v (x y z : Deg) : Z :=
  add z0 (add (keep y (cross x z)) (add z0 (add (keep z (cross x y)) z0)))

theorem readHex₁ (x y z : Deg) : Reads (pack (A := W) ((W).hex₁ x y z).hom)
    (plus (plus x y) z) (cross (plus x y) z) (split₁v x y z) false := by
  exact (Reads.of _).re rfl (split₁ x y z) (sE _)
theorem readHex₂ (x y z : Deg) : Reads (pack (A := W) ((W).hex₂ x y z).hom)
    (plus x (plus y z)) (cross x (plus y z)) (split₂v x y z) false := by
  exact (Reads.of _).re rfl (split₂ x y z) (sE _)
theorem readHex₁i (x y z : Deg) : Reads (pack (A := W) ((W).hex₁ x y z).inv)
    (plus (plus x y) z) (split₁v x y z) (cross (plus x y) z) false := by
  exact (Reads.of _).re (split₁ x y z) rfl (sE _)
theorem readHex₂i (x y z : Deg) : Reads (pack (A := W) ((W).hex₂ x y z).inv)
    (plus x (plus y z)) (split₂v x y z) (cross x (plus y z)) false := by
  exact (Reads.of _).re (split₂ x y z) rfl (sE _)

/-- Compute both sides of a packed equation. The remaining goals are finite checks. -/
local macro "compute" : tactic => `(tactic|
  (apply Reads.eq <;> (repeat' first
    | with_reducible apply Reads.v | with_reducible apply Reads.h
    | with_reducible apply Reads.l | with_reducible apply Reads.r
    | with_reducible exact readHex₁ _ _ _ | with_reducible exact readHex₂ _ _ _
    | with_reducible exact readHex₁i _ _ _ | with_reducible exact readHex₂i _ _ _
    | exact Reads.ofI _
    | exact Reads.of _)))

local macro "finite" : tactic => `(tactic| (compute; all_goals first | with_reducible rfl | decide +revert))

theorem pair_hex₁_nat₁ {x x' : (W).Obj} (u : (W).Hom x x')
    (y z : (W).Obj) :
    V (H (I (A := W) ((W).whiskerL z ((W).whiskerR u y))) (pack (A := W) ((W).hex₁ x y z).hom))
      (pack (A := W) ((W).move₁ ((W).whiskerR u y) z).hom) =
    V (H (Rop y (pack (A := W) ((W).move₁ u z).hom)) (I (A := W) ((W).whiskerL x ((W).R y z))))
      (V (H (I (A := W) ((W).whiskerR ((W).R x' z) y))
          (pack (A := W) ((W).G.interInv u ((W).R y z))))
        (H (pack (A := W) ((W).hex₁ x' y z).hom) (I (A := W) ((W).whiskerR ((W).whiskerR u y) z)))) := by
  obtain ⟨e, u⟩ := u; cases e
  change Deg at x y z; finite

theorem pair_hex₁_nat₂ (x : (W).Obj) {y y' : (W).Obj}
    (v : (W).Hom y y') (z : (W).Obj) :
    V (H (I (A := W) ((W).whiskerL z ((W).whiskerL x v))) (pack (A := W) ((W).hex₁ x y z).hom))
      (pack (A := W) ((W).move₁ ((W).whiskerL x v) z).hom) =
    V (H (pack (A := W) ((W).inter ((W).R x z) v)) (I (A := W) ((W).whiskerL x ((W).R y z))))
      (V (H (I (A := W) ((W).whiskerR ((W).R x z) y')) (L x (pack (A := W) ((W).move₁ v z).hom)))
        (H (pack (A := W) ((W).hex₁ x y' z).hom) (I (A := W) ((W).whiskerR ((W).whiskerL x v) z)))) := by
  obtain ⟨e, v⟩ := v; cases e
  change Deg at x y z; finite

theorem pair_hex₁_nat₃ (x y : (W).Obj) {z z' : (W).Obj}
    (w : (W).Hom z z') :
    V (H (I (A := W) ((W).whiskerR w ((W).tensor x y))) (pack (A := W) ((W).hex₁ x y z).hom))
      (pack (A := W) ((W).move₂ ((W).tensor x y) w).hom) =
    V (H (Rop y (pack (A := W) ((W).move₂ x w).hom)) (I (A := W) ((W).whiskerL x ((W).R y z))))
      (V (H (I (A := W) ((W).whiskerR ((W).R x z') y)) (L x (pack (A := W) ((W).move₂ y w).hom)))
        (H (pack (A := W) ((W).hex₁ x y z').hom) (I (A := W) ((W).whiskerL ((W).tensor x y) w)))) := by
  obtain ⟨e, w⟩ := w; cases e
  change Deg at x y z; finite

theorem pair_hex₂_nat₁ {x x' : (W).Obj} (u : (W).Hom x x')
    (y z : (W).Obj) :
    V (H (I (A := W) ((W).whiskerL ((W).tensor y z) u)) (pack (A := W) ((W).hex₂ x y z).hom))
      (pack (A := W) ((W).move₁ u ((W).tensor y z)).hom) =
    V (H (L y (pack (A := W) ((W).move₁ u z).hom)) (I (A := W) ((W).whiskerR ((W).R x y) z)))
      (V (H (I (A := W) ((W).whiskerL y ((W).R x' z))) (Rop z (pack (A := W) ((W).move₁ u y).hom)))
        (H (pack (A := W) ((W).hex₂ x' y z).hom) (I (A := W) ((W).whiskerR u ((W).tensor y z))))) := by
  obtain ⟨e, u⟩ := u; cases e
  change Deg at x y z; finite

theorem pair_hex₂_nat₂ (x : (W).Obj) {y y' : (W).Obj}
    (v : (W).Hom y y') (z : (W).Obj) :
    V (H (I (A := W) ((W).whiskerR ((W).whiskerR v z) x)) (pack (A := W) ((W).hex₂ x y z).hom))
      (pack (A := W) ((W).move₂ x ((W).whiskerR v z)).hom) =
    V (H (pack (A := W) ((W).G.interInv v ((W).R x z))) (I (A := W) ((W).whiskerR ((W).R x y) z)))
      (V (H (I (A := W) ((W).whiskerL y' ((W).R x z))) (Rop z (pack (A := W) ((W).move₂ x v).hom)))
        (H (pack (A := W) ((W).hex₂ x y' z).hom) (I (A := W) ((W).whiskerL x ((W).whiskerR v z))))) := by
  obtain ⟨e, v⟩ := v; cases e
  change Deg at x y z; finite

theorem pair_hex₂_nat₃ (x y : (W).Obj) {z z' : (W).Obj}
    (w : (W).Hom z z') :
    V (H (I (A := W) ((W).whiskerR ((W).whiskerL y w) x)) (pack (A := W) ((W).hex₂ x y z).hom))
      (pack (A := W) ((W).move₂ x ((W).whiskerL y w)).hom) =
    V (H (L y (pack (A := W) ((W).move₂ x w).hom)) (I (A := W) ((W).whiskerR ((W).R x y) z)))
      (V (H (I (A := W) ((W).whiskerL y ((W).R x z'))) (pack (A := W) ((W).inter ((W).R x y) w)))
        (H (pack (A := W) ((W).hex₂ x y z').hom) (I (A := W) ((W).whiskerL x ((W).whiskerL y w))))) := by
  obtain ⟨e, w⟩ := w; cases e
  change Deg at x y z; finite

theorem pair_hex₁_assoc (a b c d : (W).Obj) :
    V (H (Rop c (pack (A := W) ((W).hex₁ a b d).hom))
        (I (A := W) ((W).whiskerL ((W).tensor a b) ((W).R c d))))
      (pack (A := W) ((W).hex₁ ((W).tensor a b) c d).hom) =
    V (H (I (A := W) ((W).whiskerR ((W).R a d) ((W).tensor b c)))
        (L a (pack (A := W) ((W).hex₁ b c d).hom)))
      (pack (A := W) ((W).hex₁ a ((W).tensor b c) d).hom) := by
  change Deg at a b c d; finite

theorem pair_hex₂_assoc (a b c d : (W).Obj) :
    V (H (I (A := W) ((W).whiskerL ((W).tensor b c) ((W).R a d)))
        (Rop d (pack (A := W) ((W).hex₂ a b c).hom)))
      (pack (A := W) ((W).hex₂ a ((W).tensor b c) d).hom) =
    V (H (L b (pack (A := W) ((W).hex₂ a c d).hom))
        (I (A := W) ((W).whiskerR ((W).R a b) ((W).tensor c d))))
      (pack (A := W) ((W).hex₂ a b ((W).tensor c d)).hom) := by
  change Deg at a b c d; finite

theorem pair_hex_mixed (a b c d : (W).Obj) :
    V (H (I (A := W) ((W).whiskerR ((W).whiskerL c ((W).R a d)) b))
        (H (pack (A := W) ((W).inter ((W).R a c) ((W).R b d)))
          (I (A := W) ((W).whiskerL a ((W).whiskerR ((W).R b c) d)))))
      (V (H (Rop b (pack (A := W) ((W).hex₂ a c d).hom)) (L a (pack (A := W) ((W).hex₂ b c d).hom)))
        (pack (A := W) ((W).hex₁ a b ((W).tensor c d)).hom)) =
    V (H (L c (pack (A := W) ((W).hex₁ a b d).hom)) (Rop d (pack (A := W) ((W).hex₁ a b c).hom)))
      (pack (A := W) ((W).hex₂ ((W).tensor a b) c d).hom) := by
  change Deg at a b c d; finite

theorem pair_yang_baxter (a b c : (W).Obj) :
    V (H (I (A := W) ((W).whiskerL c ((W).R a b))) (pack (A := W) ((W).hex₁ a b c).hom))
      (V (pack (A := W) ((W).move₁ ((W).R a b) c).hom)
        (H (pack (A := W) ((W).hex₁ b a c).inv) (I (A := W) ((W).whiskerR ((W).R a b) c)))) =
    V (H (pack (A := W) ((W).hex₂ a c b).hom) (I (A := W) ((W).whiskerL a ((W).R b c))))
      (V (pack (A := W) ((W).move₂ a ((W).R b c)).inv)
        (H (I (A := W) ((W).whiskerR ((W).R b c) a)) (pack (A := W) ((W).hex₂ a b c).inv))) := by
  change Deg at a b c; finite

/-- The braided Gray-monoid `pairBraided` satisfies every axiom of a sharp Crans 4-tas. -/
def pairCrans : FullCrans4Tas where
  toBraided := pairBraided
  hex₁_unitL _ _ := ⟨first_eq _ _ _, rfl⟩
  hex₁_unitM _ _ := ⟨first_eq _ _ _, rfl⟩
  hex₁_unitR _ _ := ⟨first_eq _ _ _, rfl⟩
  hex₂_unitL _ _ := ⟨second_eq _ _ _, rfl⟩
  hex₂_unitM _ _ := ⟨second_eq _ _ _, rfl⟩
  hex₂_unitR _ _ := ⟨second_eq _ _ _, rfl⟩
  hex₁_nat₁ := pair_hex₁_nat₁
  hex₁_nat₂ := pair_hex₁_nat₂
  hex₁_nat₃ := pair_hex₁_nat₃
  hex₂_nat₁ := pair_hex₂_nat₁
  hex₂_nat₂ := pair_hex₂_nat₂
  hex₂_nat₃ := pair_hex₂_nat₃
  hex₁_assoc := pair_hex₁_assoc
  hex₂_assoc := pair_hex₂_assoc
  hex_mixed := pair_hex_mixed
  yang_baxter := pair_yang_baxter
  R_inv := braidedPair.R_inv
  R_rev := braidedPair.R_rev
  first_strict := first_eq
  hex₁_strict _ _ _ := rfl
  second_strict := second_eq
  hex₂_strict _ _ _ := rfl
  mixed_sharp (a b d e : Deg) := plain_of _ (One.ext (by
    change add (keep _ (cross a d)) (keep _ (cross b e)) =
      add (keep _ (cross b e)) (keep _ (cross a d))
    decide +revert)) rfl

theorem double_val : ∀ (x y : Deg) (s : Bool), live (plus x y) = true →
    ok (plus x y) (add (cross y x) (cross x y)) z0 s = true := by decide
theorem double_ok : ∀ x y : Deg,
    ok (plus x y) (add (cross y x) (cross x y)) z0 false = true := by decide

/-- The syllepsis cancels `β²` with trivial sign. -/
def pairν : SylFamily W := fun x y =>
  { hom := (⟨false, double_ok x y⟩ : Two _ _ _)
    inv := (⟨false, ok_symm _ _ _ _ (double_ok x y)⟩ : Two _ _ _)
    inv_hom := Two.ext rfl
    hom_inv := Two.ext rfl }

theorem pair_ν_nat₁ {x x' : (W).Obj} (u : (W).Hom x x') (y : (W).Obj) :
    Syl.nat₁L (A := W) pairν u y = Syl.nat₁R (A := W) pairν u y := by
  obtain ⟨e, u⟩ := u; cases e
  change Deg at x y; finite
theorem pair_ν_nat₂ (x : (W).Obj) {y y' : (W).Obj} (v : (W).Hom y y') :
    Syl.nat₂L (A := W) pairν x v = Syl.nat₂R (A := W) pairν x v := by
  obtain ⟨e, v⟩ := v; cases e
  change Deg at x y; finite
theorem pair_syl_hex₁ (x y z : (W).Obj) :
    Syl.hex₁L (A := W) pairν x y z = Syl.hex₁R (A := W) pairν x y z := by
  change Deg at x y z; finite
theorem pair_syl_hex₂ (x y z : (W).Obj) :
    Syl.hex₂L (A := W) pairν x y z = Syl.hex₂R (A := W) pairν x y z := by
  change Deg at x y z; finite

/-- **Witness 2.** A sharp Crans 4-tas with a syllepsis which is not a symmetry. -/
def pairSylleptic : SyllepticCrans4Tas where
  toFullCrans4Tas := pairCrans
  ν := pairν
  ν_nat₁ := pair_ν_nat₁
  ν_nat₂ := pair_ν_nat₂
  ν_unitL x := plain_of _ (One.ext (by change Deg at x; decide +revert)) rfl
  ν_unitR x := plain_of _ (One.ext (by change Deg at x; decide +revert)) rfl
  syl_hex₁ := pair_syl_hex₁
  syl_hex₂ := pair_syl_hex₂

/-- The generating object. -/
abbrev gen : (W).Obj := ((true, false) : Deg)

/-- *No* 2-cell `β² ⟹ 1` satisfies the symmetry equation, whatever its sign. -/
theorem no_symmetric_cell
    (c : (W).Hom2 ((W).comp₁ ((W).R gen gen) ((W).R gen gen)) ((W).id₁ ((W).tensor gen gen))) :
    H (I (A := W) ((W).R gen gen)) (pack (A := W) c) ≠
      H (pack (A := W) c) (I (A := W) ((W).R gen gen)) := by
  intro h
  have l := (Reads.ofI ((W).R gen gen : One _ _)).h (Reads.of (c : Two _ _ _)) rfl
  have r := (Reads.of (c : Two _ _ _)).h (Reads.ofI ((W).R gen gen : One _ _)) rfl
  rw [h] at l
  have s := l.sign r
  revert s
  generalize Two.sign _ = t
  cases t <;> decide

theorem pair_not_symmetric : ¬ ∀ x y, Syl.SymAt pairSylleptic.ν x y :=
  fun h => no_symmetric_cell _ (h gen gen)

/-- The generator is not special to the chosen signs: every syllepsis on this braiding
fails to be a symmetry. -/
theorem pair_every_syllepsis_not_symmetric (ν : SylFamily W) : ¬ ∀ x y, Syl.SymAt ν x y :=
  fun h => no_symmetric_cell _ (h gen gen)

/-! ### The sharp resolution does not create a symmetry -/

def pairResolution : Σ C : SyllepticCrans4Tas,
    SyllepticTwoSided pairSylleptic.toFullSylleptic C :=
  sylleptic_sharp_resolution pairSylleptic.toFullSylleptic

theorem pair_resolution_not_symmetric : ¬ ∀ x y, Syl.SymAt pairResolution.1.ν x y :=
  fun h => pair_not_symmetric ((sharp_symmetric_iff pairSylleptic.toFullSylleptic).mp h)

/-- `Pair` maps to no symmetric object by a sylleptic biequivalence. -/
theorem pair_no_symmetric_target (C : FullSymmetric)
    (E : SyllepticFullBiequiv pairSylleptic.toFullSylleptic C.toFullSylleptic) : False :=
  pair_not_symmetric (symmetric_of_biequiv E)

/-- `Pair` receives no sylleptic biequivalence from a symmetric object. -/
theorem pair_no_symmetric_source (C : FullSymmetric)
    (E : SyllepticFullBiequiv C.toFullSylleptic pairSylleptic.toFullSylleptic) : False := by
  let x := E.toComparison.inv.mapObj gen
  have e : E.toComparison.F.mapObj x = gen := (E.homEquiv.counit.toFun.app gen : One _ _).eq
  have h := (sylleptic_biequiv_sym_iff E x x).mpr (C.sym_law x x)
  rw [e] at h
  exact no_symmetric_cell _ h

/-! ### Strict symmetry on 1-cells is obstructed -/

/-- There is no comparison from `Pair` to a braided Gray-monoid in which crossing
twice is the identity on the nose. The target need not be sharp or sylleptic. -/
theorem pair_no_strict_target (B : Braided)
    (strict : ∀ x y, B.comp₁ (B.R y x) (B.R x y) = B.id₁ (B.tensor x y))
    (E : Comparison W B) : False := by
  obtain ⟨c, h⟩ := strict_forces_self_dual E gen (strict _ _)
  exact no_symmetric_cell c h

/-- **The strict symmetry obstruction.** No sharp Crans 4-tas with
`R y x ∘ R x y = 1` resolves `Pair`, although `Pair` is itself a sharp sylleptic
Crans 4-tas. -/
theorem pair_no_strict_model (C : SyllepticCrans4Tas)
    (strict : ∀ x y, C.comp₁ (C.R y x) (C.R x y) = C.id₁ (C.tensor x y))
    (T : SyllepticTwoSided pairSylleptic.toFullSylleptic C) : False :=
  pair_no_strict_target C.toBraided strict T.into.toComparison

/-- Strict symmetry on 1-cells by itself neither collapses 2-cells nor makes the
syllepsis a symmetry. -/
theorem strict_without_collapse : ∃ C : SyllepticCrans4Tas,
    (∀ x y, C.comp₁ (C.R y x) (C.R x y) = C.id₁ (C.tensor x y)) ∧
    (∀ x : C.Obj, ∃ u v : C.Hom2 (C.id₁ x) (C.id₁ x), u ≠ v) ∧
    ¬ ∀ x y, Syl.SymAt C.ν x y :=
  ⟨Bilinear.bilinearSylleptic, Bilinear.bilinear_strict, Bilinear.bilinear_not_thin,
    Bilinear.bilinear_not_symmetric⟩

/-- `FullSymmetric` is strictly stronger than `FullSylleptic`, already on sharp
Crans 4-tas. -/
theorem symmetric_strictly_stronger : ∃ C : SyllepticCrans4Tas, ¬ ∃ T : SymmetricCrans4Tas,
    T.toSyllepticCrans4Tas = C :=
  ⟨pairSylleptic, fun ⟨T, h⟩ => pair_not_symmetric (h ▸ T.sym_law)⟩

#print axioms pairCrans
#print axioms pairSylleptic
#print axioms no_symmetric_cell
#print axioms pair_not_symmetric
#print axioms pair_every_syllepsis_not_symmetric
#print axioms pairResolution
#print axioms pair_resolution_not_symmetric
#print axioms pair_no_symmetric_target
#print axioms pair_no_symmetric_source
#print axioms pair_no_strict_target
#print axioms pair_no_strict_model
#print axioms strict_without_collapse
#print axioms symmetric_strictly_stronger

end Pair
end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
