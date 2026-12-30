import WeakRawConverse
import WeakBraidedLegs

/-!
# From raw coherence in a weak tricategory to a full sharp Crans 4-tas

Part (a). The higher coherence of a weak braided input can be stated in the weak hom
bicategory `T.hom a a` itself: `RawCoherent u` consists of ten equations of 2-cells, namely
naturality of both hexagon families in all three variables and B1, B2, B3 and B4. The
associators, unitors, compositors and pentagonators of `T` stay explicit in these equations.
`coherentSplits_of_raw` transports them across `gpsCoherence T` to `NormCoh.CoherentSplits`.
No other hypothesis is used. `rawCoherent_iff` shows that nothing is lost: for natural hexagon
families, the raw laws and the transported laws are equivalent.

Part (b). `endToEnd` starts from such an input and gives a full sharp Crans 4-tas `C`, with
one braided biequivalence from `T.hom a a` to `C`. It is the composite of the GPS leg, whose
braiding comparison is `BraidMod.gpsBraidMod`, and the strictification leg `FullTwoSided`.

What is not composed: the comparisons for the associator, the unitors and the hexagons. The
strictification leg satisfies all their laws in both directions, and the hexagons of the
middle object are the transports of the hexagons of `T` by definition.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Weak
open Bridge Frames Tracked NormCoh FullWeak Compose FreeAlt.Mixed FreeAlt.Mixed.Full
set_option autoImplicit false

/-! ## (a) Transport of the raw laws -/

/-- The tensor comparison and the associativity comparison used by `gpsSplits` satisfy the
two coherence laws of a trihomomorphism. -/
theorem lawfulAt {T : GPSTricategory} {G : GrayCategory}
    (E : Triequivalence T G.toGPSTricategory) (a : T.Obj) :
    Lawful (M := imagePoint E a) (F := (E.localBiequiv a a).toFun) (gpsTensor E a)
      (T.assoc a a a a) (loopPent T a) (gpsTensorLaw E a) := by
  have key : ∀ (P : Pseudofunctor (T.hom a a) (imagePoint E a).homBicat)
      (p : P = E.toFun.mapHom),
      Lawful (M := imagePoint E a) (F := P)
        (show Compare (loops T a) (tensor (imagePoint E a)) P from by
          rw [p]; exact E.toFun.χ a a a) (T.assoc a a a a) (loopPent T a)
        (show Omega (M := imagePoint E a) (show Compare (loops T a) (tensor (imagePoint E a)) P from by
          rw [p]; exact E.toFun.χ a a a) (loopAssoc T a) from by
            subst p; exact gpsOmega E a) := by
    intro P p
    subst p
    exact lawful E
  exact key _ (E.localBiequiv_eq a a)

section Loops
variable {T : GPSTricategory} {a : T.Obj}

/-- The ten raw laws for a weak braided input: equations between 2-cells of the weak
bicategory `T.hom a a`, stated with the tensor, the associator and the pentagonator of `T`. -/
abbrev RawCoherent (u : WeakInput T a) : Prop :=
  RawLaws (B := T.hom a a) (T := loops T a) (T.assoc a a a a) (loopPent T a) u.braid u.hex

/-- **Raw weak-source coherence transport.** The raw laws on `T.hom a a` give the ten higher
coherence laws of the transported splits. -/
theorem coherentSplits_of_raw (u : WeakInput T a) (N : RawCoherent u) :
    CoherentSplits (gpsCrossing T a u.braid) (gpsSplits u) :=
  coherentOfRaw (M := strictPoint T a) ((gpsCoherence T).localBiequiv a a)
    (gpsTensor (G := st T) (gpsCoherence T) a) u.braid (gpsTensorLaw (G := st T) (gpsCoherence T) a)
    u.hex (lawfulAt (G := st T) (gpsCoherence T) a) N

/-- For hexagon families that are natural in `T.hom a a`, the raw laws are equivalent to the
hypothesis of `WeakFullTransport`. -/
theorem rawCoherent_iff (u : WeakInput T a)
    (N : RawNatural (B := T.hom a a) (T := loops T a) (T.assoc a a a a) u.braid u.hex) :
    RawCoherent u ↔ CoherentSplits (gpsCrossing T a u.braid) (gpsSplits u) :=
  ⟨coherentSplits_of_raw u, rawOfCoherent (M := strictPoint T a) ((gpsCoherence T).localBiequiv a a)
    (gpsTensor (G := st T) (gpsCoherence T) a) u.braid (gpsTensorLaw (G := st T) (gpsCoherence T) a)
    u.hex (lawfulAt (G := st T) (gpsCoherence T) a) N⟩

/-- A weak braided input that satisfies the ten raw laws. -/
structure RawInput (T : GPSTricategory) (a : T.Obj) extends WeakInput T a where
  laws : RawCoherent toWeakInput

/-- The raw laws are enough for `WeakFullTransport`. -/
def RawInput.toFull (u : RawInput T a) : WeakFullInput T a where
  toWeakInput := u.toWeakInput
  coherent := coherentSplits_of_raw u.toWeakInput u.laws

/-! ## (b) The composed passage -/

/-- The braided Gray monoid of a full sharp Crans 4-tas, seen as a target of a leg. -/
abbrev IntoSharp (u : WeakInput T a) (C : FullCrans4Tas) : Type :=
  BraidedBiequivalence (loops T a) (T.id₁ a) u.braid (tensor C.toFullBraided.toGrayMonoid)
    C.toFullBraided.unit (crossingOf C.toFullBraided.toBraided)

/-- The end-to-end passage from raw weak data `u` to a full sharp Crans 4-tas `C`. -/
structure EndToEnd (u : RawInput T a) (C : FullCrans4Tas) where
  /-- The bundle of `WeakFullTransport`: the two-sided strictification `FullTwoSided`, the
  modification `gpsBraidMod`, and the functors between `T.hom a a` and `C`. -/
  passage : FullPassage u.toFull C
  /-- The strictification with natural associator and unitor comparisons. -/
  natural : NaturalTwoSided (prepareFull u.toFull) C
  natural_eq : natural.toFullTwoSided = passage.strictification
  /-- One braided biequivalence from the weak bicategory `T.hom a a` to `C`. -/
  composite : IntoSharp u.toWeakInput C
  /-- It is the GPS leg with `gpsBraidMod`, followed by the strictification leg. -/
  composite_eq : composite =
    (gpsLeg u.toWeakInput).comp (strictLeg natural.into.toComparison)
  /-- The same composite, but with the tensor cells of `gpsCoherence T` on the GPS leg. -/
  original : IntoSharp u.toWeakInput C
  original_eq : original =
    (originalLeg u.toWeakInput).comp (strictLeg natural.into.toComparison)

/-- **Main theorem.** Every weak braided loop bicategory of a GPS tricategory that satisfies
the raw laws has a `BraidedBiequivalence` to a full sharp Crans 4-tas. -/
def endToEnd (u : RawInput T a) : Σ C : FullCrans4Tas, EndToEnd u C :=
  ⟨(fullWeakPassage u.toFull).1,
   { passage := (fullWeakPassage u.toFull).2
     natural := naturalBothWays (prepareFull u.toFull)
     natural_eq := rfl
     composite := (gpsLeg u.toWeakInput).comp
       (strictLeg (naturalBothWays (prepareFull u.toFull)).into.toComparison)
     composite_eq := rfl
     original := (originalLeg u.toWeakInput).comp
       (strictLeg (naturalBothWays (prepareFull u.toFull)).into.toComparison)
     original_eq := rfl }⟩

/-- The composite of the passage is faithful on 2-cells of the weak source. -/
theorem EndToEnd.injective {u : RawInput T a} {C : FullCrans4Tas} (P : EndToEnd u C)
    {x y : (T.hom a a).Obj} {f g : (T.hom a a).Hom x y} {p q : (T.hom a a).Hom2 f g}
    (h : P.composite.equivalence.toFun.mapHom2 p = P.composite.equivalence.toFun.mapHom2 q) :
    p = q :=
  (readBack_map P.composite.equivalence p).symm.trans
    ((congrArg (readBack P.composite.equivalence) h).trans
      (readBack_map P.composite.equivalence q))
end Loops

#print axioms lawfulAt
#print axioms coherentSplits_of_raw
#print axioms rawCoherent_iff
#print axioms RawInput.toFull
#print axioms endToEnd
#print axioms EndToEnd.injective
end TriDHTT.CransPowers.Adjoint.Transport.Weak
