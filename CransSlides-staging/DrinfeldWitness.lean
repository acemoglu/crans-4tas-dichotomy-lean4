import DrinfeldNonVacuity
import WeakFour

/-!
# Concrete half-braidings on the four-colour Gray-monoid

`fourGrayMonoid` has the objects `ℤ/4`, two parallel 1-cells on each object and two
2-cells on each 1-cell. Its interchanger has the sign `-1` on two odd 1-cells.

* `ofBraided`: every braided Gray-monoid gives half-braidings `R x -`.
* `charge k`: for `k = true` a half-braiding on the *unit* object whose crossing with an odd
  object is the odd 1-cell. It is not isomorphic to the unit object of the centre, although
  both have the same underlying object.
* `witness₁`: different objects of the centre, and parallel 2-cells that stay different in the sharp Crans 4-tas.
* `witness₂`: a double braiding that is not the identity, in the centre and in the sharp Crans 4-tas.
* `rejected_move`, `rejected_hex`: the same data with a wrong sign are not half-braidings.
-/
namespace TriDHTT.CransPowers.Adjoint.Drinfeld
open Bridge Transport Transport.Pasting Transport.NormCoh
open Transport.Raw (SetC Box V H L pack I inj pv ph pl)
open FreeAlt.Mixed.Full (FullBraided FullCrans4Tas NaturalTwoSided fourFullBraided fourBraided)
set_option autoImplicit false

/-! ## Half-braidings from a braiding -/
section OfBraided
variable (A : FullBraided)

/-- The braiding with a fixed first object is a half-braiding. -/
def ofBraided (x : A.Obj) : Obj A.toGrayMonoid where
  obj := x
  half :=
    { R := A.R x
      S := A.S x
      cup := A.cup x
      capInv := A.capInv x
      triangleR := A.triangleR x
      triangleS := A.triangleS x
      move := A.move₂ x
      hex := A.hex₂ x
      R_unit := A.R_unitR x
      move_nat2 := A.move₂_nat2 x
      move_id := A.move₂_id x
      move_comp := fun g f => by
        have k := A.move₂_comp x g f
        slide [k]
      hex_unitL := A.hex₂_unitM x
      hex_unitR := A.hex₂_unitR x
      hex_nat₁ := fun v z => (both_hex₂_nat₂ (selfShadow A.toBraided) x v z).image (A.hex₂_nat₂ x v z)
      hex_nat₂ := fun y _ _ w => (both_hex₂_nat₃ (selfShadow A.toBraided) x y w).image (A.hex₂_nat₃ x y w)
      hex_assoc := fun b c d => (both_hex₂_assoc (selfShadow A.toBraided) x b c d).image (A.hex₂_assoc x b c d) }
end OfBraided

/-! ## Signs in the four-colour Gray-monoid -/
section Signs
/-- The four-colour Gray-monoid. -/
abbrev F : GrayMonoid := fourGrayMonoid
variable {P Q : SetC F} {s t : Bool}

/-- The sign of a 2-cell. -/
def sign {x y : F.Obj} {f g : F.Hom x y} (u : F.Hom2 f g) : Bool := u.2.1
/-- Every 2-cell in `P` has the sign `s`. -/
structure Signs (P : SetC F) (s : Bool) : Prop where
  all : ∀ {x y : F.Obj} {f g : F.Hom x y} (u : F.Hom2 f g), P (.of u) → sign u = s

theorem Signs.p {x y : F.Obj} {f g : F.Hom x y} (u : F.Hom2 f g) : Signs (pack u) (sign u) := by
  refine ⟨?_⟩; intro _ _ _ _ v h
  cases (show Box.of (A := F) v = Box.of u from h); rfl
theorem Signs.i {x y : F.Obj} (f : F.Hom x y) : Signs (I f) false := Signs.p (F.id₂ f)
theorem Signs.v (h : Signs P s) (k : Signs Q t) : Signs (V P Q) (xor s t) := by
  refine ⟨?_⟩; rintro _ _ _ _ u ⟨_, _, _, _, _, p, q, hp, hq, e⟩
  cases e; exact congr (congrArg xor (h.all p hp)) (k.all q hq)
theorem Signs.h (h : Signs P s) (k : Signs Q t) : Signs (H P Q) (xor s t) := by
  refine ⟨?_⟩; rintro _ _ _ _ u ⟨_, _, _, _, _, _, _, p, q, hp, hq, e⟩
  cases e; exact congr (congrArg xor (h.all p hp)) (k.all q hq)
theorem Signs.l (a : F.Obj) (h : Signs P s) : Signs (L a P) s := by
  refine ⟨?_⟩; rintro _ _ _ _ u ⟨_, _, _, _, p, hp, e⟩
  cases e; exact h.all p hp
theorem Signs.r (a : F.Obj) (h : Signs P s) : Signs (Rop a P) s := by
  refine ⟨?_⟩; rintro _ _ _ _ u ⟨_, _, _, _, p, hp, e⟩
  cases e; exact h.all p hp

/-- Two cells on one boundary agree when their signs do. -/
theorem agree (m : RawMeaningful P Q) (h : Signs P s) (k : Signs Q t) (e : s = t) : P = Q := by
  obtain ⟨_, _, _, _, u, v, rfl, rfl, w⟩ := m
  exact w.mpr (Reduction.Resolution.fourExt ((h.all u rfl).trans (e.trans (k.all v rfl).symm)))
/-- Equal cells have equal signs. -/
theorem same_sign (m : RawMeaningful P Q) (h : Signs P s) (k : Signs Q t) (e : P = Q) : s = t := by
  obtain ⟨_, _, _, _, u, v, rfl, rfl, w⟩ := m
  exact (h.all u rfl).symm.trans ((congrArg sign (w.mp e)).trans (k.all v rfl))

theorem cast_sign {x y : F.Obj} {f g : F.Hom x y} (e : f = g) : sign (F.eqToHom₂ e) = false := by
  cases e; rfl
theorem cast_bit {x y : F.Obj} (e : x = y) : (F.eqToHom₁ e).2 = false := by cases e; rfl
theorem plain_sign {x y : F.Obj} {f g : F.Hom x y} (e : f = g) (u : F.Hom2 f g) (h : sign u = false) :
    F.hom2Cat.IsEqToHom₂ u := ⟨e, Reduction.Resolution.fourExt (h.trans (cast_sign e).symm)⟩
/-- 1-cells of `F` with the same endpoints agree when their bits do. -/
theorem bit_ext {x y : F.Obj} {f g : F.Hom x y} (h : f.2 = g.2) : f = g := by
  obtain ⟨⟨p⟩, i⟩ := f; obtain ⟨⟨_⟩, j⟩ := g
  cases (show i = j from h); rfl
end Signs

/-! ## The charge on the unit object -/
section Charge

/-- The parity of an object. -/
def odd (y : F.Obj) : Bool := y.1.1

theorem odd_mul (y z : F.Obj) : odd (F.tensor y z) = xor (odd y) (odd z) := rfl
theorem odd_hom {y z : F.Obj} (v : F.Hom y z) : odd z = odd y :=
  (congrArg Prod.fst v.1.down).symm

/-- A 2-cell with a given sign. -/
def signed {x y : F.Obj} {f g : F.Hom x y} (s : Bool) (h : f.2 = g.2) : F.homBicat.Iso2 f g where
  hom := ⟨(), ⟨s, h⟩⟩
  inv := ⟨(), ⟨s, h.symm⟩⟩
  inv_hom := Reduction.Resolution.fourExt (Bool.xor_self s)
  hom_inv := Reduction.Resolution.fourExt (Bool.xor_self s)

variable (k : Bool)

/-- The crossing of the charge with `y`. It is odd when `k` and `y` are. -/
def cR (y : F.Obj) : F.Hom (F.tensor F.unit y) (F.tensor y F.unit) :=
  ⟨⟨congrArg (fun t : F.Obj => t.1) ((F.G.id_comp₁ y).trans (F.G.comp₁_id y).symm)⟩, k && odd y⟩
def cS (y : F.Obj) : F.Hom (F.tensor y F.unit) (F.tensor F.unit y) :=
  ⟨⟨congrArg (fun t : F.Obj => t.1) ((F.G.comp₁_id y).trans (F.G.id_comp₁ y).symm)⟩, k && odd y⟩

/-- Naturality cells with a sign `m y v`. -/
def cMove (m : F.Obj → Bool → Bool) {y y' : F.Obj} (v : F.Hom y y') :
    F.homBicat.Iso2 (F.comp₁ (cR k y') (F.whiskerL F.unit v)) (F.comp₁ (F.whiskerR v F.unit) (cR k y)) :=
  signed (m y v.2) (by
    change xor (k && odd y') v.2 = xor v.2 (k && odd y)
    rw [odd_hom v, Bool.xor_comm])

theorem split_bit (y z : F.Obj) : (split (cR k) y z).2 = (k && odd (F.tensor y z)) := by
  change xor (F.eqToHom₁ _).2 (xor (k && odd z) (xor (F.eqToHom₁ _).2 (xor (k && odd y)
    (F.eqToHom₁ _).2))) = _
  rw [cast_bit, cast_bit, cast_bit, odd_mul]
  cases k <;> cases odd y <;> cases odd z <;> rfl

/-- Hexagon cells with a sign `h y z`. -/
def cHex (h : F.Obj → F.Obj → Bool) (y z : F.Obj) :
    F.homBicat.Iso2 (cR k (F.tensor y z)) (split (cR k) y z) :=
  signed (h y z) (split_bit k y z).symm

/-- The sign of the naturality cell of the charge. -/
def charged (y : F.Obj) (p : Bool) : Bool := k && (odd y && p)

/-- **The charge.** A half-braiding on the unit object with crossing `k && odd y`. -/
def charge : HalfBraiding F F.unit where
  R := cR k
  S := cS k
  cup y := toK (signed false (by
    change false = xor (k && odd y) (k && odd y); rw [Bool.xor_self]))
  capInv y := toK (signed false (by
    change false = xor (k && odd y) (k && odd y); rw [Bool.xor_self]))
  triangleR y := Reduction.Resolution.fourExt (by
    change xor false false = xor (sign (F.eqToHom₂ _)) (xor (xor false false) (sign (F.eqToHom₂ _)))
    rw [cast_sign, cast_sign]; rfl)
  triangleS y := Reduction.Resolution.fourExt (by
    change xor false false = xor (sign (F.eqToHom₂ _)) (xor (xor false false) (sign (F.eqToHom₂ _)))
    rw [cast_sign, cast_sign]; rfl)
  move := cMove k (charged k)
  hex := cHex k (fun _ _ => false)
  R_unit := bit_ext (by
    change (k && false) = (F.eqToHom₁ _).2
    rw [cast_bit]; exact Bool.and_false k)
  move_nat2 {y _ v₁ v₂} β := Reduction.Resolution.fourExt (by
    change xor (xor (sign β) false) (charged k y v₁.2) = xor (charged k y v₂.2) (xor false (sign β))
    rw [show v₁.2 = v₂.2 from β.2.2]
    cases sign β <;> cases charged k y v₂.2 <;> rfl)
  move_id y := plain_sign (bit_ext (by
      change xor (k && odd y) false = xor false (k && odd y); rw [Bool.xor_comm])) _ (by
    change (k && (odd y && false)) = false
    rw [Bool.and_false, Bool.and_false])
  move_comp {y y' _} g f := agree (move_comp_meaningful _ (fun v => cMove k (charged k) v) g f)
    (Signs.p _) (.v (.h (.i _) (.p _)) (.h (.p _) (.i _))) (by
      change (k && (odd y && xor g.2 f.2)) =
        xor (xor false (k && (odd y && f.2))) (xor (k && (odd y' && g.2)) false)
      rw [odd_hom f]
      cases k <;> cases odd y <;> cases f.2 <;> cases g.2 <;> rfl)
  hex_unitL z := plain_sign (bit_ext (split_bit k _ _).symm) _ rfl
  hex_unitR y := plain_sign (bit_ext (split_bit k _ _).symm) _ rfl
  hex_nat₁ {y _} v z := agree (hex_nat₁_meaningful _ (fun v => cMove k (charged k) v) _ v z)
    (.v (.h (.i _) (.p _)) (.p _))
    (.v (.h (.p _) (.i _)) (.v (.h (.i _) (.r _ (.p _))) (.h (.p _) (.i _)))) (by
      change xor (xor false false) (k && (odd (F.tensor y z) && v.2)) =
        xor (xor (v.2 && (k && odd z)) false) (xor (xor false (k && (odd y && v.2))) (xor false false))
      rw [odd_mul]
      cases k <;> cases odd y <;> cases odd z <;> cases v.2 <;> rfl)
  hex_nat₂ y z _ w := agree (hex_nat₂_meaningful _ (fun v => cMove k (charged k) v) _ y w)
    (.v (.h (.i _) (.p _)) (.p _))
    (.v (.h (.l _ (.p _)) (.i _)) (.v (.h (.i _) (.p _)) (.h (.p _) (.i _)))) (by
      change xor (xor false false) (k && (odd (F.tensor y z) && w.2)) =
        xor (xor (k && (odd z && w.2)) false) (xor (xor false ((k && odd y) && w.2)) (xor false false))
      rw [odd_mul]
      cases k <;> cases odd y <;> cases odd z <;> cases w.2 <;> rfl)
  hex_assoc b c d := agree (hex_assoc_meaningful _ _ b c d)
    (.v (.h (.i _) (.r _ (.p _))) (.p _)) (.v (.h (.l _ (.p _)) (.i _)) (.p _)) rfl

/-- The unit object of `F` with the charge, as an object of the centre. -/
def chargeObj : Obj F := ⟨F.unit, charge k⟩
end Charge

/-! ## Witness 1: different objects and different parallel 2-cells -/
section WitnessOne

/-- The underlying bit of a 1-cell of the centre. -/
def bit {X Y : Obj F} (f : Mor X Y) : Bool := f.hom.2

/-- A 2-cell of the centre connects 1-cells with the same bit. -/
theorem bit_two {X Y : Obj F} {f g : Mor X Y} (α : Two f g) : bit f = bit g := α.val.2.2

/-- The object `1` of `ℤ/4` with the half-braiding given by the braiding of the four-colour model. -/
def oneObj : Obj F := ofBraided fourFullBraided (Four.obj Four.one)

/-- Two objects of the centre with the same underlying object and no 1-cell between them. -/
theorem objects_differ : (chargeObj true).obj = (unitObj F).obj ∧ chargeObj true ≠ unitObj F ∧
    (Mor (chargeObj true) (unitObj F) → False) := by
  have h : Mor (chargeObj true) (unitObj F) → False := fun f => by
    have e : xor ((unitObj F).half.R (Four.obj Four.one)).2 f.hom.2 =
        xor f.hom.2 ((chargeObj true).half.R (Four.obj Four.one)).2 :=
      (f.cell (Four.obj Four.one)).hom.2.2
    have z : ((unitObj F).half.R (Four.obj Four.one)).2 = false := rfl
    rw [z,
      show ((chargeObj true).half.R (Four.obj Four.one)).2 = true from rfl] at e
    cases h : f.hom.2 <;> rw [h] at e <;> exact Bool.noConfusion e
  exact ⟨rfl, fun e => h (castMor e), h⟩

/-- The 2-cell of sign `s` on a 1-cell of the centre. The sign is central, so it is compatible
with every modification. -/
def signTwo {X Y : Obj F} (f : Mor X Y) (s : Bool) : Two f f where
  val := ⟨(), ⟨s, rfl⟩⟩
  fits y := Reduction.Resolution.fourExt (by
    change xor (xor s false) (sign (f.cell y).hom) = xor (sign (f.cell y).hom) (xor false s)
    cases s <;> cases sign (f.cell y).hom <;> rfl)

theorem signTwo_ne {X Y : Obj F} (f : Mor X Y) : signTwo f true ≠ signTwo f false := fun h =>
  Bool.noConfusion (show true = false from congrArg (fun α : Two f f => sign α.val) h)

/-- The comparison functor of a two-sided resolution is injective on 2-cells. -/
theorem into_injective {D : FullBraided} {C : FullCrans4Tas} (N : NaturalTwoSided D C)
    {x y : D.Obj} {f g : D.Hom x y} {u v : D.Hom2 f g}
    (h : N.into.F.mapHom2 u = N.into.F.mapHom2 v) : u = v :=
  mapHom2_injective_of_unit N.into.homEquiv.unit
    (congrArg (fun w => N.into.inv.mapHom2 w) h)

/-- **Witness 1.** The centre of the four-colour Gray-monoid has two objects over the same
object of `F` that are not connected by a 1-cell, and for every 1-cell `f` of the centre two
parallel 2-cells whose images in the sharp Crans 4-tas of `drinfeld_sharp_resolution` differ. -/
theorem witness₁ :
    ((chargeObj true).obj = (unitObj F).obj ∧ chargeObj true ≠ unitObj F) ∧
    ∀ {X Y : Obj F} (f : Mor X Y), signTwo f true ≠ signTwo f false ∧
      (drinfeld_sharp_resolution F).2.into.F.mapHom2 (a := X) (b := Y) (signTwo f true) ≠
        (drinfeld_sharp_resolution F).2.into.F.mapHom2 (a := X) (b := Y) (signTwo f false) :=
  ⟨⟨objects_differ.1, objects_differ.2.1⟩, fun f => ⟨signTwo_ne f, fun h =>
    signTwo_ne f (into_injective (drinfeld_sharp_resolution F).2 h)⟩⟩
end WitnessOne

/-! ## Witness 2: a double braiding that is not the identity -/
section WitnessTwo

/-- The bit of the double braiding of `X` and `Y`. -/
def double (X Y : Obj F) : Bool := xor (bit (braid Y X)) (bit (braid X Y))

theorem double_comp (X Y : Obj F) : bit ((braid Y X).comp (braid X Y)) = double X Y := rfl

theorem double_charge : double oneObj (chargeObj true) = true := rfl

/-- The double braiding of `1` with the charge is not isomorphic to the identity. -/
theorem double_ne_one : ((braid (chargeObj true) oneObj).comp (braid oneObj (chargeObj true)) ≠
      Mor.one (tensObj oneObj (chargeObj true))) ∧
    (Two ((braid (chargeObj true) oneObj).comp (braid oneObj (chargeObj true)))
      (Mor.one (tensObj oneObj (chargeObj true))) → False) :=
  have h := fun α : Two ((braid (chargeObj true) oneObj).comp (braid oneObj (chargeObj true)))
      (Mor.one (tensObj oneObj (chargeObj true))) => Bool.noConfusion (show true = false from bit_two α)
  ⟨fun e => h (e ▸ Two.id₂ _), h⟩

/-- The double braiding only depends on objects up to 1-cells. -/
theorem double_move {X X' Y Y' : Obj F} (u : Mor X X') (v : Mor Y Y') : double X Y = double X' Y' := by
  have a : xor (bit (braid X' Y)) (bit u) = xor (bit u) (bit (braid X Y)) := bit_two (braidMove₁ u Y)
  have b : xor (bit (braid X' Y')) (bit v) = xor (bit v) (bit (braid X' Y)) := bit_two (braidMove₂ X' v)
  have c : xor (bit (braid Y' X)) (bit v) = xor (bit v) (bit (braid Y X)) := bit_two (braidMove₁ v X)
  have d : xor (bit (braid Y' X')) (bit u) = xor (bit u) (bit (braid Y' X)) := bit_two (braidMove₂ Y' u)
  unfold double
  generalize bit (braid X' Y) = p at a b
  generalize bit (braid Y' X) = q at c d
  generalize bit (braid X Y) = x at a ⊢
  generalize bit (braid Y X) = y at c ⊢
  generalize bit (braid X' Y') = x' at b ⊢
  generalize bit (braid Y' X') = y' at d ⊢
  generalize bit u = i at a d
  generalize bit v = j at b c
  revert a b c d
  cases p <;> cases q <;> cases x <;> cases y <;> cases x' <;> cases y' <;> cases i <;> cases j <;> decide

/-- In any Crans 4-tas that resolves the centre, a double braiding with odd bit is not the
identity. -/
theorem double_resolved {C : FullCrans4Tas} (N : NaturalTwoSided (drinfeldCenter F) C)
    (X Y : Obj F) (h : double X Y = true) :
    C.comp₁ (C.R (N.into.F.mapObj Y) (N.into.F.mapObj X)) (C.R (N.into.F.mapObj X) (N.into.F.mapObj Y)) ≠
      C.id₁ (C.tensor (N.into.F.mapObj X) (N.into.F.mapObj Y)) := by
  intro e
  -- go back to the centre with the other functor `G`
  let G := N.out.F
  let p := N.into.F.mapObj X
  let q := N.into.F.mapObj Y
  have back : ∀ Z : Obj F, ∃ W : Obj F, W = G.mapObj (N.into.F.mapObj Z) ∧ Nonempty (Mor Z W) := by
    intro Z
    refine ⟨_, rfl, ?_⟩
    have t : Mor Z (N.into.inv.mapObj (N.into.F.mapObj Z)) := N.into.homEquiv.unit.toFun.app Z
    have o : G.mapObj (N.into.F.mapObj Z) = N.into.inv.mapObj (N.into.F.mapObj Z) :=
      congrArg (fun K : Pseudofunctor C.homBicat (drinfeldCenter F).homBicat =>
        K.mapObj (N.into.F.mapObj Z)) N.out_eq
    exact ⟨o ▸ t⟩
  obtain ⟨_, rfl, ⟨u⟩⟩ := back X
  obtain ⟨_, rfl, ⟨v⟩⟩ := back Y
  have h' : double (G.mapObj p) (G.mapObj q) = true := (double_move u v).symm.trans h
  -- the comparison cells relate the bits
  have b₁ : xor (bit (N.out.t q p)) (bit (braid (G.mapObj p) (G.mapObj q))) =
      xor (bit (G.mapHom (C.R p q))) (bit (N.out.t p q)) := bit_two (N.out.b p q).hom
  have b₂ : xor (bit (N.out.t p q)) (bit (braid (G.mapObj q) (G.mapObj p))) =
      xor (bit (G.mapHom (C.R q p))) (bit (N.out.t q p)) := bit_two (N.out.b q p).hom
  have c : xor (bit (G.mapHom (C.R q p))) (bit (G.mapHom (C.R p q))) =
      bit (G.mapHom (C.comp₁ (C.R q p) (C.R p q))) := bit_two (G.mapCompHom (C.R q p) (C.R p q))
  have i : false = bit (G.mapHom (C.id₁ (C.tensor p q))) := bit_two (G.mapIdHom (C.tensor p q))
  rw [show C.comp₁ (C.R q p) (C.R p q) = C.id₁ (C.tensor p q) from e, ← i] at c
  unfold double at h'
  generalize bit (G.mapHom (C.R q p)) = r₁ at b₂ c
  generalize bit (G.mapHom (C.R p q)) = r₂ at b₁ c
  generalize bit (N.out.t q p) = t₁ at b₁ b₂
  generalize bit (N.out.t p q) = t₂ at b₁ b₂
  generalize bit (braid (G.mapObj p) (G.mapObj q)) = s₁ at b₁ h'
  generalize bit (braid (G.mapObj q) (G.mapObj p)) = s₂ at b₂ h'
  clear i e
  revert b₁ b₂ c h'
  cases r₁ <;> cases r₂ <;> cases t₁ <;> cases t₂ <;> cases s₁ <;> cases s₂ <;> decide

/-- **Witness 2.** In the sharp Crans 4-tas of `drinfeld_sharp_resolution F` the double
braiding of the images of `1` and of the charge is not the identity. In the centre it is not
even isomorphic to the identity. -/
theorem witness₂ :
    let C := (drinfeld_sharp_resolution F).1
    let J := (drinfeld_sharp_resolution F).2.into.F
    C.comp₁ (C.R (J.mapObj (chargeObj true)) (J.mapObj oneObj))
        (C.R (J.mapObj oneObj) (J.mapObj (chargeObj true))) ≠
      C.id₁ (C.tensor (J.mapObj oneObj) (J.mapObj (chargeObj true))) ∧
    (Two ((braid (chargeObj true) oneObj).comp (braid oneObj (chargeObj true)))
      (Mor.one (tensObj oneObj (chargeObj true))) → False) :=
  ⟨double_resolved (drinfeld_sharp_resolution F).2 oneObj (chargeObj true) double_charge, double_ne_one.2⟩
end WitnessTwo

/-! ## Controls: wrong signs are rejected -/
section Controls

/-- The data of the charge with arbitrary signs `m` for `move` and `h` for `hex`. -/
def Carries (c : HalfBraiding F F.unit) (m : F.Obj → Bool → Bool) (h : F.Obj → F.Obj → Bool) : Prop :=
  c.R = cR true ∧ (∀ {y y' : F.Obj} (v : F.Hom y y'), sign (c.move v).hom = m y v.2) ∧
    ∀ y z : F.Obj, sign (c.hex y z).hom = h y z

/-- The charge itself is accepted, so the following rejections are caused by the signs. -/
theorem accepted : Carries (charge true) (charged true) (fun _ _ => false) :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- **Control for `move`.** No half-braiding has the crossing of the charge and only positive
naturality cells, whatever the hexagon signs are. -/
theorem rejected_move (c : HalfBraiding F F.unit) (h : F.Obj → F.Obj → Bool) :
    ¬ Carries c (fun _ _ => false) h := by
  rintro ⟨hR, hm, hh⟩
  let y : F.Obj := Four.obj Four.one
  let v : F.Hom y y := Four.line Four.one true
  have k := same_sign (hex_nat₁_meaningful c.R (fun v => c.move v) c.hex v y)
    (.v (.h (.i _) (.p _)) (.p _))
    (.v (.h (.p _) (.i _)) (.v (.h (.i _) (.r _ (.p _))) (.h (.p _) (.i _)))) (c.hex_nat₁ v y)
  rw [hm, hm, hh] at k
  rw [show sign (F.interInv v (c.R y)) = true by rw [hR]; rfl] at k
  cases w : h y y <;> rw [w] at k <;> exact Bool.noConfusion k

/-- A hexagon sign that is wrong at one pair of objects. -/
def badHex (y z : F.Obj) : Bool := (y.1.1 && !y.1.2) && (z.1.1 && !z.1.2)

/-- **Control for `hex`.** With the correct crossing and the correct `move`, the sign
`badHex` violates associativity of the hexagon cells. -/
theorem rejected_hex (c : HalfBraiding F F.unit) : ¬ Carries c (charged true) badHex := by
  rintro ⟨_, _, hh⟩
  let y : F.Obj := Four.obj Four.one
  let z : F.Obj := Four.obj (false, true)
  have k := same_sign (hex_assoc_meaningful c.R c.hex y y z)
    (.v (.h (.i _) (.r _ (.p _))) (.p _)) (.v (.h (.l _ (.p _)) (.i _)) (.p _)) (c.hex_assoc y y z)
  rw [hh, hh, hh, hh] at k
  exact Bool.noConfusion (show true = false from k)

/-- The data rejected by `rejected_hex` satisfy every other law that involves `hex`: both
normalizations and both naturality laws. The laws without `hex` are those of `charge true`.
So the rejection is due to `hex_assoc` alone. -/
theorem badHex_otherwise :
    (∀ z, badHex F.unit z = false) ∧ (∀ y, badHex y F.unit = false) ∧
    (∀ {y y' : F.Obj} (v : F.Hom y y') (z : F.Obj),
      V (H (I (F.whiskerR (F.whiskerR v z) F.unit)) (pack (A := F) (cHex true badHex y z).hom))
        (pack (cMove true (charged true) (F.whiskerR v z)).hom) =
      V (H (pack (F.interInv v (cR true z))) (I (F.whiskerR (cR true y) z)))
        (V (H (I (F.whiskerL y' (cR true z))) (Rop z (pack (cMove true (charged true) v).hom)))
          (H (pack (cHex true badHex y' z).hom) (I (F.whiskerL F.unit (F.whiskerR v z)))))) ∧
    (∀ (y : F.Obj) {z z' : F.Obj} (w : F.Hom z z'),
      V (H (I (F.whiskerR (F.whiskerL y w) F.unit)) (pack (A := F) (cHex true badHex y z).hom))
        (pack (cMove true (charged true) (F.whiskerL y w)).hom) =
      V (H (L y (pack (cMove true (charged true) w).hom)) (I (F.whiskerR (cR true y) z)))
        (V (H (I (F.whiskerL y (cR true z'))) (pack (F.inter (cR true y) w)))
          (H (pack (cHex true badHex y z').hom) (I (F.whiskerL F.unit (F.whiskerL y w)))))) := by
  refine ⟨fun _ => rfl, fun y => Bool.and_false _, fun {y y'} v z => ?_, fun y {z z'} w => ?_⟩
  · refine agree (hex_nat₁_meaningful _ (fun v => cMove true (charged true) v) _ v z)
      (.v (.h (.i _) (.p _)) (.p _))
      (.v (.h (.p _) (.i _)) (.v (.h (.i _) (.r _ (.p _))) (.h (.p _) (.i _)))) ?_
    change xor (xor false (badHex y z)) (odd (F.tensor y z) && v.2) =
      xor (xor (v.2 && odd z) false) (xor (xor false (odd y && v.2)) (xor (badHex y' z) false))
    rw [odd_mul, show badHex y' z = badHex y z from
      congrArg (fun a : Four.Z => (a.1 && !a.2) && (z.1.1 && !z.1.2)) v.1.down.symm]
    cases badHex y z <;> cases odd y <;> cases odd z <;> cases v.2 <;> rfl
  · refine agree (hex_nat₂_meaningful _ (fun v => cMove true (charged true) v) _ y w)
      (.v (.h (.i _) (.p _)) (.p _))
      (.v (.h (.l _ (.p _)) (.i _)) (.v (.h (.i _) (.p _)) (.h (.p _) (.i _)))) ?_
    change xor (xor false (badHex y z)) (odd (F.tensor y z) && w.2) =
      xor (xor (odd z && w.2) false) (xor (xor false (odd y && w.2)) (xor (badHex y z') false))
    rw [odd_mul, show badHex y z' = badHex y z from
      congrArg (fun a : Four.Z => (y.1.1 && !y.1.2) && (a.1 && !a.2)) w.1.down.symm]
    cases badHex y z <;> cases odd y <;> cases odd z <;> cases w.2 <;> rfl
end Controls
end TriDHTT.CransPowers.Adjoint.Drinfeld
