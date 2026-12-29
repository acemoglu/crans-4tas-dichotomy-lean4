import WeakFullSharp
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
open Bridge FreeBraid Wire.Packed Cubical Slide
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

def fourBraided := weaken fourBraidedGrayMonoid

/-! ## The four-colour instance

`form a i s` retains colour, arrow bit, and cell sign. The composition rules
match the entire middle boundary before reducing the sign equation.
-/
namespace Scalar
open Four
local notation "W" => fourBraided
variable {x y z w : (W).Obj}

def hue (x : (W).Obj) : Z := x.1
def bit (u : (W).Hom x y) : Bool := u.2
def signCell (a : Z) (p s : Bool) : (W).Hom2 (line a p) (line a p) := ⟨(),⟨s,rfl⟩⟩
def form (a : Z) (p s : Bool) := pack (A := W) (signCell a p s)

theorem classify {f g : (W).Hom x y} (u : (W).Hom2 f g) :
    pack (A := W) u = form (hue x) (bit f) u.2.1 := by
  rcases x with ⟨a,⟨⟩⟩; rcases y with ⟨b,⟨⟩⟩
  rcases f with ⟨⟨e⟩,i⟩; rcases g with ⟨⟨_⟩,j⟩
  rcases u with ⟨⟨⟩,s,h⟩
  cases e; change i = j at h; cases h; rfl

theorem formV (a : Z) (i s t : Bool) : V (form a i s) (form a i t) = form a i (xor s t) :=
  (pv (A := W) (signCell a i s) (signCell a i t)).symm
theorem formH (a : Z) (i j s t : Bool) :
    Wire.Packed.H (form a i s) (form a j t) = form a (xor i j) (xor s t) := by
  unfold form; erw [← ph]; rfl
theorem formL (x : (W).Obj) (a : Z) (i s : Bool) :
    L (A := W) x (form a i s) = form (add (hue x) a) i s := by
  unfold form; erw [← pl]; rfl
theorem formR (x : (W).Obj) (a : Z) (i s : Bool) :
    Rop (A := W) x (form a i s) = form (add a (hue x)) i s := by
  unfold form; erw [← pr]; rfl

theorem color (x y : (W).Obj) : hue ((W).tensor x y) = add (hue x) (hue y) := rfl
theorem bL (x : (W).Obj) (u : (W).Hom y z) : bit ((W).whiskerL x u) = bit u := rfl
theorem bR (u : (W).Hom x y) (z : (W).Obj) : bit ((W).whiskerR u z) = bit u := rfl
theorem bB (x y : (W).Obj) : bit ((W).R x y) = r (hue x) (hue y) := rfl
theorem id (f : (W).Hom x y) : I (A := W) f = form (hue x) (bit f) false :=
  classify ((W).id₂ f)
theorem hex1 (x y z : (W).Obj) :
    pack (A := W) ((W).hex₁ x y z).hom =
    form (add (add (hue x) (hue y)) (hue z)) (r (add (hue x) (hue y)) (hue z))
      (Four.H (hue x) (hue y) (hue z)) := classify _
theorem hex2 (x y z : (W).Obj) :
    pack (A := W) ((W).hex₂ x y z).hom =
    form (add (hue x) (add (hue y) (hue z))) (r (hue x) (add (hue y) (hue z)))
      (Four.J (hue x) (hue y) (hue z)) := classify _
theorem sameInv {f g : (W).Hom x y} (e : (W).homBicat.Iso2 f g)
    (s : e.inv.2.1 = e.hom.2.1) : pack (A := W) e.inv = pack (A := W) e.hom := by
  rw [classify,classify,s,show bit g = bit f from e.hom.2.2.symm]
theorem hex1i (x y z : (W).Obj) :
    pack (A := W) ((W).hex₁ x y z).inv = pack (A := W) ((W).hex₁ x y z).hom := sameInv _ rfl
theorem hex2i (x y z : (W).Obj) :
    pack (A := W) ((W).hex₂ x y z).inv = pack (A := W) ((W).hex₂ x y z).hom := sameInv _ rfl
theorem move1 (u : (W).Hom x y) (z : (W).Obj) :
    pack (A := W) ((W).move₁ u z).hom =
    form (add (hue x) (hue z)) (xor (r (hue x) (hue z)) (bit u)) (Four.p (hue x) (hue z) (bit u)) := by
  refine (classify _).trans ?_
  change form _ (xor (r (hue y) (hue z)) (bit u)) (Four.p (hue x) (hue z) (bit u)) = _
  rw [← show hue x = hue y from u.1.down]; rfl
theorem move2 (x : (W).Obj) (u : (W).Hom y z) :
    pack (A := W) ((W).move₂ x u).hom =
    form (add (hue x) (hue y)) (xor (r (hue x) (hue y)) (bit u)) (Four.q (hue x) (hue y) (bit u)) := by
  refine (classify _).trans ?_
  change form _ (xor (r (hue x) (hue z)) (bit u)) (Four.q (hue x) (hue y) (bit u)) = _
  rw [← show hue y = hue z from u.1.down]; rfl
theorem move2i (x : (W).Obj) (u : (W).Hom y z) :
    pack (A := W) ((W).move₂ x u).inv = pack (A := W) ((W).move₂ x u).hom := sameInv _ rfl
theorem inter (u : (W).Hom x y) (v : (W).Hom z w) :
    pack (A := W) ((W).inter u v) =
    form (add (hue x) (hue z)) (xor (bit u) (bit v)) (bit u && bit v) := classify _
theorem back (u : (W).Hom x y) (v : (W).Hom z w) :
    pack (A := W) ((W).G.interInv u v) =
    form (add (hue x) (hue z)) (xor (bit v) (bit u)) (bit u && bit v) := classify _

theorem ac (a b c : Z) : add a (add b c) = add b (add a c) := by
  rw [← add_assoc,add_comm a b,add_assoc]
theorem rL (a b c : Z) : r (add a b) c = xor (r a c) (r b c) :=
  (finite_diagrams.boundaries a b c).1
theorem rR (a b c : Z) : r a (add b c) = xor (r a b) (r a c) :=
  (finite_diagrams.boundaries a b c).2

theorem unitCell {f g : (W).Hom x y} (t : (W).Hom2 f g) (s : t.2.1 = false) :
    (W).hom2Cat.IsEqToHom₂ t := by
  apply plainAny (A := W) (d := f)
  rw [classify,id,s]

/-- Evaluate the boundaries and signs of packed composites. -/
local macro "scalar" : tactic =>
  `(tactic| simp only [hex1i, hex2i, move2i, hex1, hex2, move1, move2, inter, back, Scalar.id,
      formV, formH, formL, formR, bL, bR, bB, color, rL, rR,
      add_assoc, add_comm, ac, Bool.xor_false, Bool.false_xor, Bool.xor_assoc,
      Bool.xor_comm, Bool.xor_left_comm])

theorem four_hex₁_nat₁ {x x' : (W).Obj} (u : (W).Hom x x')
    (y z : (W).Obj) :
    V (Wire.Packed.H (I (A := W) ((W).whiskerL z ((W).whiskerR u y))) (pack (A := W) ((W).hex₁ x y z).hom))
      (pack (A := W) ((W).move₁ ((W).whiskerR u y) z).hom) =
    V (Wire.Packed.H (Rop y (pack (A := W) ((W).move₁ u z).hom)) (I (A := W) ((W).whiskerL x ((W).R y z))))
      (V (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).R x' z) y))
          (pack (A := W) ((W).G.interInv u ((W).R y z))))
        (Wire.Packed.H (pack (A := W) ((W).hex₁ x' y z).hom) (I (A := W) ((W).whiskerR ((W).whiskerR u y) z)))) := by
  scalar
  rw [← show hue x = hue x' from u.1.down]
  have h := (Four.finite_diagrams.splitNat (hue x) (hue y) (hue z) (bit u)).1
  rw [h]; scalar

theorem four_hex₁_nat₂ (x : (W).Obj) {y y' : (W).Obj}
    (v : (W).Hom y y') (z : (W).Obj) :
    V (Wire.Packed.H (I (A := W) ((W).whiskerL z ((W).whiskerL x v))) (pack (A := W) ((W).hex₁ x y z).hom))
      (pack (A := W) ((W).move₁ ((W).whiskerL x v) z).hom) =
    V (Wire.Packed.H (pack (A := W) ((W).inter ((W).R x z) v)) (I (A := W) ((W).whiskerL x ((W).R y z))))
      (V (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).R x z) y')) (L x (pack (A := W) ((W).move₁ v z).hom)))
        (Wire.Packed.H (pack (A := W) ((W).hex₁ x y' z).hom) (I (A := W) ((W).whiskerR ((W).whiskerL x v) z)))) := by
  scalar
  rw [← show hue y = hue y' from v.1.down]
  have h := (Four.finite_diagrams.splitNat (hue x) (hue y) (hue z) (bit v)).2.1
  rw [h]; scalar

theorem four_hex₁_nat₃ (x y : (W).Obj) {z z' : (W).Obj}
    (w : (W).Hom z z') :
    V (Wire.Packed.H (I (A := W) ((W).whiskerR w ((W).tensor x y))) (pack (A := W) ((W).hex₁ x y z).hom))
      (pack (A := W) ((W).move₂ ((W).tensor x y) w).hom) =
    V (Wire.Packed.H (Rop y (pack (A := W) ((W).move₂ x w).hom)) (I (A := W) ((W).whiskerL x ((W).R y z))))
      (V (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).R x z') y)) (L x (pack (A := W) ((W).move₂ y w).hom)))
        (Wire.Packed.H (pack (A := W) ((W).hex₁ x y z').hom) (I (A := W) ((W).whiskerL ((W).tensor x y) w)))) := by
  scalar
  rw [← show hue z = hue z' from w.1.down]
  have h := (Four.finite_diagrams.splitNat (hue x) (hue y) (hue z) (bit w)).2.2.1
  rw [h]; scalar

theorem four_hex₂_nat₁ {x x' : (W).Obj} (u : (W).Hom x x')
    (y z : (W).Obj) :
    V (Wire.Packed.H (I (A := W) ((W).whiskerL ((W).tensor y z) u)) (pack (A := W) ((W).hex₂ x y z).hom))
      (pack (A := W) ((W).move₁ u ((W).tensor y z)).hom) =
    V (Wire.Packed.H (L y (pack (A := W) ((W).move₁ u z).hom)) (I (A := W) ((W).whiskerR ((W).R x y) z)))
      (V (Wire.Packed.H (I (A := W) ((W).whiskerL y ((W).R x' z))) (Rop z (pack (A := W) ((W).move₁ u y).hom)))
        (Wire.Packed.H (pack (A := W) ((W).hex₂ x' y z).hom) (I (A := W) ((W).whiskerR u ((W).tensor y z))))) := by
  scalar
  rw [← show hue x = hue x' from u.1.down]
  have h := (Four.finite_diagrams.splitNat (hue x) (hue y) (hue z) (bit u)).2.2.2.2.2
  rw [h]; scalar

theorem four_hex₂_nat₂ (x : (W).Obj) {y y' : (W).Obj}
    (v : (W).Hom y y') (z : (W).Obj) :
    V (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).whiskerR v z) x)) (pack (A := W) ((W).hex₂ x y z).hom))
      (pack (A := W) ((W).move₂ x ((W).whiskerR v z)).hom) =
    V (Wire.Packed.H (pack (A := W) ((W).G.interInv v ((W).R x z))) (I (A := W) ((W).whiskerR ((W).R x y) z)))
      (V (Wire.Packed.H (I (A := W) ((W).whiskerL y' ((W).R x z))) (Rop z (pack (A := W) ((W).move₂ x v).hom)))
        (Wire.Packed.H (pack (A := W) ((W).hex₂ x y' z).hom) (I (A := W) ((W).whiskerL x ((W).whiskerR v z))))) := by
  scalar
  rw [← show hue y = hue y' from v.1.down]
  have h := (Four.finite_diagrams.splitNat (hue x) (hue y) (hue z) (bit v)).2.2.2.1
  rw [h]; scalar

theorem four_hex₂_nat₃ (x y : (W).Obj) {z z' : (W).Obj}
    (w : (W).Hom z z') :
    V (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).whiskerL y w) x)) (pack (A := W) ((W).hex₂ x y z).hom))
      (pack (A := W) ((W).move₂ x ((W).whiskerL y w)).hom) =
    V (Wire.Packed.H (L y (pack (A := W) ((W).move₂ x w).hom)) (I (A := W) ((W).whiskerR ((W).R x y) z)))
      (V (Wire.Packed.H (I (A := W) ((W).whiskerL y ((W).R x z'))) (pack (A := W) ((W).inter ((W).R x y) w)))
        (Wire.Packed.H (pack (A := W) ((W).hex₂ x y z').hom) (I (A := W) ((W).whiskerL x ((W).whiskerL y w))))) := by
  scalar
  rw [← show hue z = hue z' from w.1.down]
  have h := (Four.finite_diagrams.splitNat (hue x) (hue y) (hue z) (bit w)).2.2.2.2.1
  rw [h]; scalar

theorem four_hex₁_assoc (a b c d : (W).Obj) :
    V (Wire.Packed.H (Rop c (pack (A := W) ((W).hex₁ a b d).hom))
        (I (A := W) ((W).whiskerL ((W).tensor a b) ((W).R c d))))
      (pack (A := W) ((W).hex₁ ((W).tensor a b) c d).hom) =
    V (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).R a d) ((W).tensor b c)))
        (L a (pack (A := W) ((W).hex₁ b c d).hom)))
      (pack (A := W) ((W).hex₁ a ((W).tensor b c) d).hom) := by
  scalar
  exact congrArg (form _ _) ((Four.finite_diagrams.first (hue a) (hue b) (hue c) (hue d)).trans (Bool.xor_comm _ _))

theorem four_hex₂_assoc (a b c d : (W).Obj) :
    V (Wire.Packed.H (I (A := W) ((W).whiskerL ((W).tensor b c) ((W).R a d)))
        (Rop d (pack (A := W) ((W).hex₂ a b c).hom)))
      (pack (A := W) ((W).hex₂ a ((W).tensor b c) d).hom) =
    V (Wire.Packed.H (L b (pack (A := W) ((W).hex₂ a c d).hom))
        (I (A := W) ((W).whiskerR ((W).R a b) ((W).tensor c d))))
      (pack (A := W) ((W).hex₂ a b ((W).tensor c d)).hom) := by
  scalar
  exact congrArg (form _ _) (Four.finite_diagrams.second (hue a) (hue b) (hue c) (hue d))

theorem four_hex_mixed (a b c d : (W).Obj) :
    V (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).whiskerL c ((W).R a d)) b))
        (Wire.Packed.H (pack (A := W) ((W).inter ((W).R a c) ((W).R b d)))
          (I (A := W) ((W).whiskerL a ((W).whiskerR ((W).R b c) d)))))
      (V (Wire.Packed.H (Rop b (pack (A := W) ((W).hex₂ a c d).hom)) (L a (pack (A := W) ((W).hex₂ b c d).hom)))
        (pack (A := W) ((W).hex₁ a b ((W).tensor c d)).hom)) =
    V (Wire.Packed.H (L c (pack (A := W) ((W).hex₁ a b d).hom)) (Rop d (pack (A := W) ((W).hex₁ a b c).hom)))
      (pack (A := W) ((W).hex₂ ((W).tensor a b) c d).hom) := by
  scalar
  have h := Four.finite_diagrams.mixed (hue a) (hue b) (hue c) (hue d)
  have e := congrArg (fun s => xor s (Four.r (hue a) (hue c) && Four.r (hue b) (hue d))) h
  simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at e
  apply congrArg (form _ _)
  simp only [Bool.xor_comm, Bool.xor_left_comm, Bool.xor_assoc] at e ⊢
  exact e

theorem four_yang_baxter (a b c : (W).Obj) :
    V (Wire.Packed.H (I (A := W) ((W).whiskerL c ((W).R a b))) (pack (A := W) ((W).hex₁ a b c).hom))
      (V (pack (A := W) ((W).move₁ ((W).R a b) c).hom)
        (Wire.Packed.H (pack (A := W) ((W).hex₁ b a c).inv) (I (A := W) ((W).whiskerR ((W).R a b) c)))) =
    V (Wire.Packed.H (pack (A := W) ((W).hex₂ a c b).hom) (I (A := W) ((W).whiskerL a ((W).R b c))))
      (V (pack (A := W) ((W).move₂ a ((W).R b c)).inv)
        (Wire.Packed.H (I (A := W) ((W).whiskerR ((W).R b c) a)) (pack (A := W) ((W).hex₂ a b c).inv))) := by
  scalar
  have h := Four.finite_diagrams.incubator (hue a) (hue b) (hue c)
  apply congrArg (form _ _)
  simp only [Bool.xor_comm] at h ⊢
  exact h

end Scalar

/-- The original four-colour model, equipped with proofs of all sixteen extra laws. -/
def fourFullBraided : FullBraided where
  toBraided := fourBraided
  hex₁_unitL x y := Scalar.unitCell _
    (Four.finite_diagrams.unit x.1 y.1 false).2.2.2.2.1
  hex₁_unitM x y := Scalar.unitCell _
    (Four.finite_diagrams.unit x.1 y.1 false).2.2.2.2.2.1
  hex₁_unitR x y := Scalar.unitCell _
    (Four.finite_diagrams.unit x.1 y.1 false).2.2.2.2.2.2.1
  hex₂_unitL _ _ := Scalar.unitCell _ rfl
  hex₂_unitM _ _ := Scalar.unitCell _ rfl
  hex₂_unitR _ _ := Scalar.unitCell _ rfl
  hex₁_nat₁ := Scalar.four_hex₁_nat₁
  hex₁_nat₂ := Scalar.four_hex₁_nat₂
  hex₁_nat₃ := Scalar.four_hex₁_nat₃
  hex₂_nat₁ := Scalar.four_hex₂_nat₁
  hex₂_nat₂ := Scalar.four_hex₂_nat₂
  hex₂_nat₃ := Scalar.four_hex₂_nat₃
  hex₁_assoc := Scalar.four_hex₁_assoc
  hex₂_assoc := Scalar.four_hex₂_assoc
  hex_mixed := Scalar.four_hex_mixed
  yang_baxter := Scalar.four_yang_baxter

#print axioms fourFullBraided

def fourFullResolution : Σ C : FullCrans4Tas, FullTwoSided fourFullBraided C :=
  full_sharp_resolution fourFullBraided

/-- A nonidentity hexagon survives a round trip through the sharp presentation. -/
theorem four_full_hexagon_sign :
    let a := Four.obj (true,false)
    let c := Four.obj (false,true)
    let u := (fourFullBraided.hex₁ a a c).hom
    let out := fourFullResolution.2.out.F
    let into := fourFullResolution.2.into.F
    u.2.1 = true ∧ (out.mapHom2 (into.mapHom2 u)).2.1 = true ∧
      ¬ fourBraided.hom2Cat.IsEqToHom₂ u := by
  refine ⟨rfl, ?_, ?_⟩
  · have h := image_j (A := fourBraided)
      (fourBraided.hex₁ (Four.obj (true,false)) (Four.obj (true,false)) (Four.obj (false,true))).hom
    let sign : Box fourBraided → Bool := fun b => match b with
      | .of t => t.2.1
    have bitEq : ∀ {x y z w : fourBraided.Obj}
        {f g : fourBraided.Hom x y} {p q : fourBraided.Hom z w}
        {s : fourBraided.Hom2 f g} {t : fourBraided.Hom2 p q},
        pack (A := fourBraided) s = pack (A := fourBraided) t → s.2.1 = t.2.1 := by
      intro _ _ _ _ _ _ _ _ s t e
      exact congrArg sign (show pack (A := fourBraided) t (.of s) from
        e ▸ (show pack (A := fourBraided) s (.of s) from rfl))
    exact bitEq h
  · rintro ⟨e,h⟩
    have z : ∀ {x y : fourBraided.Obj} {f g : fourBraided.Hom x y}
        (p : f = g), (fourBraided.eqToHom₂ p).2.1 = false := by
      intro _ _ _ _ p; cases p; rfl
    have t : true = false := (congrArg (fun a => a.2.1) h).trans (z e)
    exact Bool.noConfusion t

#print axioms fourFullResolution

#print axioms four_full_hexagon_sign

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
