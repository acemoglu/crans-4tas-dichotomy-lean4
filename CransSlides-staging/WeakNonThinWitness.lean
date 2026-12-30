import WeakRawTransport

/-!
# A genuinely weak witness that is not thin

The tricategory `Nand.weak` has a tensor that is not associative on objects, units that are
not strict, and a braiding without a strict left inverse. Its 2-cells are booleans composed
by XOR, so every 1-cell has two different endomorphisms.

`fullInput t` is a coherent braided input on this tricategory, where every hexagon cell is
the 2-cell `t`. For `t = true` the hexagon cells are not identities. Coherence is not
assumed: the ten raw laws are checked by computation in the weak tricategory, and
`coherentSplits_of_raw` transports them.

`notCoherent` is a control. If the first hexagon cells are `true` and the second ones are
`false`, then B3 fails. So the raw laws are a real condition on this example.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.NonThin
open Bridge Frames FullWeak Tracked Weak
set_option autoImplicit false

/-- Hexagon cells with constant values. -/
def hexagons (s t : Bool) : Hexagons (loopAssoc Nand.weak ()) Nand.crossing where
  first _ _ _ := ⟨s, s, Bool.xor_self s, Bool.xor_self s⟩
  second _ _ _ := ⟨t, t, Bool.xor_self t, Bool.xor_self t⟩

/-- The braided input with hexagon cells `s` and `t`. -/
def inputOf (s t : Bool) : WeakInput Nand.weak () := ⟨Nand.crossing, hexagons s t⟩

/-- `Nand.input` is the case where both cells are `false`. -/
theorem input_eq : inputOf false false = Nand.input := rfl

theorem both {x y : Bool} (z : Bool) (h : x = z) (k : y = z) : x = y := h.trans k.symm

/-! ### The ten raw laws, by computation in the weak tricategory -/
theorem raw_false : RawCoherent (inputOf false false) where
  hex₁_nat₁ _ _ _ := both false rfl rfl
  hex₁_nat₂ _ _ _ _ _ := both false rfl rfl
  hex₁_nat₃ _ _ _ _ _ := both false rfl rfl
  hex₂_nat₁ _ _ _ := both false rfl rfl
  hex₂_nat₂ _ _ _ _ _ := both false rfl rfl
  hex₂_nat₃ _ _ _ _ _ := both false rfl rfl
  hex₁_assoc _ _ _ _ := both false rfl rfl
  hex₂_assoc _ _ _ _ := both false rfl rfl
  hex_mixed _ _ _ _ := both false rfl rfl
  yang_baxter _ _ _ := both false rfl rfl

theorem raw_true : RawCoherent (inputOf true true) where
  hex₁_nat₁ _ _ _ := both true rfl rfl
  hex₁_nat₂ _ _ _ _ _ := both true rfl rfl
  hex₁_nat₃ _ _ _ _ _ := both true rfl rfl
  hex₂_nat₁ _ _ _ := both true rfl rfl
  hex₂_nat₂ _ _ _ _ _ := both true rfl rfl
  hex₂_nat₃ _ _ _ _ _ := both true rfl rfl
  hex₁_assoc _ _ _ _ := both false rfl rfl
  hex₂_assoc _ _ _ _ := both false rfl rfl
  hex_mixed _ _ _ _ := both true rfl rfl
  yang_baxter _ _ _ := both false rfl rfl

theorem raw : ∀ t : Bool, RawCoherent (inputOf t t)
  | false => raw_false
  | true => raw_true

/-- A control: the raw laws can fail on this tricategory. -/
theorem notCoherent : ¬ RawCoherent (inputOf true false) := by
  intro h
  have k := h.hex_mixed false false false false
  have l : (true : Bool) = false := (both _ rfl k.symm).trans rfl
  exact Bool.noConfusion l

/-! ### The witness -/

/-- The weak input with its raw laws. -/
def rawInput (t : Bool) : RawInput Nand.weak () := ⟨inputOf t t, raw t⟩

/-- A coherent weak input on a tricategory that is not thin. -/
def fullInput (t : Bool) : WeakFullInput Nand.weak () := (rawInput t).toFull

/-- The witness, passed end to end through `fullWeakPassage`. -/
def resolved (t : Bool) := fullWeakPassage (fullInput t)

/-- The sharp Crans 4-tas that resolves the witness. -/
abbrev sharp (t : Bool) := (resolved t).1

/-- The comparison from the weak hom bicategory into the sharp Crans 4-tas. -/
abbrev toSharp (t : Bool) : Pseudofunctor (Nand.weak.hom () ()) (sharp t).toStandard.homBicat :=
  (resolved t).2.passage.F

/-- The tensor is not associative on objects and not unital on objects, composition of
1-cells is not strictly unital, and a component of the braiding has no strict left inverse. -/
theorem genuinelyWeak :
    mul (loops Nand.weak ()) (mul (loops Nand.weak ()) false true) true ≠
      mul (loops Nand.weak ()) false (mul (loops Nand.weak ()) true true) ∧
    mul (loops Nand.weak ()) (Nand.weak.id₁ ()) false ≠ false ∧
    Nand.B.comp₁ (a := false) (b := false) (c := false) (Nand.B.id₁ false) false ≠ false ∧
    ∀ g : Nand.B.Hom true true, Nand.B.comp₁ (a := true) (b := true) (c := true)
      g (cross Nand.crossing false false) ≠ Nand.B.id₁ true :=
  ⟨Nand.genuinelyWeak.1, fun h => Bool.noConfusion (show (true : Bool) = false from h),
    Nand.genuinelyWeak.2.1, Nand.genuinelyWeak.2.2⟩

/-- The two endomorphisms of the 1-cell that underlies the braiding of `false` and `false`. -/
def cell (b : Bool) : (Nand.weak.hom () ()).Hom2 (a := true) (b := true)
    (cross Nand.crossing false false) (cross Nand.crossing false false) := b

/-- The source is not thin. -/
theorem nonThin : ∃ (x y : (Nand.weak.hom () ()).Obj) (f : (Nand.weak.hom () ()).Hom x y)
    (p q : (Nand.weak.hom () ()).Hom2 f f), p ≠ q :=
  ⟨true, true, cross Nand.crossing false false, cell true, cell false,
    fun h => Bool.noConfusion (show (true : Bool) = false from h)⟩

/-- The images of the two endomorphisms in the sharp Crans 4-tas. -/
def image (t b : Bool) : (sharp t).Hom2
    ((toSharp t).mapHom (a := true) (b := true) (cross Nand.crossing false false))
    ((toSharp t).mapHom (a := true) (b := true) (cross Nand.crossing false false)) :=
  (toSharp t).mapHom2 (cell b)

/-- The two endomorphisms stay different in the sharp Crans 4-tas. -/
theorem image_ne (t : Bool) : image t true ≠ image t false := by
  intro h
  have v : true = false := forward_injective (inputOf t t) (x := true) (y := true)
    (f := cross Nand.crossing false false) (g := cross Nand.crossing false false)
    (p := cell true) (q := cell false) h
  exact Bool.noConfusion v

/-- For `t = true` the hexagon cells of the source are not identities. -/
theorem hexagon_ne : ∀ x y z : Bool,
    ((fullInput true).hex.first x y z).hom ≠
      ((fullInput false).hex.first x y z).hom :=
  fun _ _ _ h => Bool.noConfusion (show (true : Bool) = false from h)

/-- The witness, passed end to end through the composed passage of `WeakRawTransport`. -/
def composed (t : Bool) := endToEnd (rawInput t)

/-- The composed braided biequivalence keeps the two endomorphisms different. -/
theorem composed_ne (t : Bool) :
    (composed t).2.composite.equivalence.toFun.mapHom2 (cell true) ≠
      (composed t).2.composite.equivalence.toFun.mapHom2 (cell false) := by
  intro h
  have v : true = false := (composed t).2.injective (x := true) (y := true)
    (f := cross Nand.crossing false false) (g := cross Nand.crossing false false)
    (p := cell true) (q := cell false) h
  exact Bool.noConfusion v

/-- **The witness.** One coherent input that is genuinely weak and not thin at the same time,
whose sharp resolution separates the two chosen 2-cells. -/
theorem witness (t : Bool) :
    (mul (loops Nand.weak ()) (mul (loops Nand.weak ()) false true) true ≠
      mul (loops Nand.weak ()) false (mul (loops Nand.weak ()) true true) ∧
    mul (loops Nand.weak ()) (Nand.weak.id₁ ()) false ≠ false ∧
    Nand.B.comp₁ (a := false) (b := false) (c := false) (Nand.B.id₁ false) false ≠ false ∧
    ∀ g : Nand.B.Hom true true, Nand.B.comp₁ (a := true) (b := true) (c := true)
      g (cross (fullInput t).braid false false) ≠ Nand.B.id₁ true) ∧
    (∃ (x y : (Nand.weak.hom () ()).Obj) (f : (Nand.weak.hom () ()).Hom x y)
      (p q : (Nand.weak.hom () ()).Hom2 f f),
      p ≠ q ∧ (fullWeakPassage (fullInput t)).2.passage.F.mapHom2 p ≠
        (fullWeakPassage (fullInput t)).2.passage.F.mapHom2 q) :=
  ⟨genuinelyWeak, true, true, cross Nand.crossing false false, cell true, cell false,
    fun h => Bool.noConfusion (show (true : Bool) = false from h), image_ne t⟩

#print axioms raw
#print axioms notCoherent
#print axioms fullInput
#print axioms resolved
#print axioms genuinelyWeak
#print axioms nonThin
#print axioms image_ne
#print axioms hexagon_ne
#print axioms composed
#print axioms composed_ne
#print axioms witness
end TriDHTT.CransPowers.Adjoint.Transport.NonThin
