# crans-4tas-dichotomy-lean4

This repository is an AI assisted Lean 4 formalisation exploring Crans's semistrictification problem for braided monoidal bicategories and doubly degenerate 4-tas, as discussed on MathOverflow question 513751. It is built on top of [TriDHTT](https://github.com/acemoglu/dhtt-tricategories-lean4), uses Lean 4.34.1 without Mathlib, and contains no `sorry` and no `Classical.choice` in any mathematical declaration. Every theorem depends at most on `propext` and `Quot.sound`.

## What is proved

The project establishes a finite versus infinite dichotomy for doubly degenerate Crans 4-tas.

On the negative side, the files in `CransDichotomy/` prove a modulo 4 period obstruction. For a cyclic Koszul model on $\mathbb{Z}/2k$, a coherent completion exists if and only if 4 divides $2k$. More generally, `Period.exponent_mod_four_of` proves that for any self-braiding object $X$ satisfying the mixed coherence readout, $X^{\otimes m} = X^{\otimes n}$ implies $m \equiv n \pmod 4$, without assuming sharpness, finiteness, invertibility, or faithfulness on 2-cells. `SquareLift.lean` strengthens this to a global mod 4 character lift, and `GeneralObstruction.lean` proves that no finite or periodic sharp Crans 4-tas can be braided monoidally biequivalent to the 4-element Koszul model `Four`. We also show in `WordOddChoice.lean` and `WordBoundary.lean` that strictification via naive quotient words is constructively equivalent to LEM and LPO.

On the positive side, the files in `CransSlides-staging/` bypass the choice barrier using a representative-preserving alternating free-braid resolution `FreeAlt`. In `WeakFullSharp.lean` and `WeakFullNaturality.lean`, the main theorem `natural_sharp_resolution` takes any unit-normalised braided Gray-monoid `FullBraided` whose braiding components are only adjoint equivalences, without assuming strict inverses `R_inv` or `R_rev`, and satisfies all 16 higher coherence laws. It constructively builds a sharp `FullCrans4Tas` together with full braided monoidal biequivalences in both directions, satisfying the pentagon, all three unit triangles, both hexagon preservation laws, and all five 1-cell modification naturality laws for `a`, `lu`, and `ru`, with universal non-vacuity proved for every packed equation.

Finally, `WeakBraidMod.lean`, `WeakNormCoherence.lean`, `WeakFullTransport.lean`, and `WeakRawTransport.lean` connect this resolution directly to weak GPS tricategories via `TriDHTT`'s `gpsCoherence`. `WeakRawTransport.coherentSplits_of_raw` and `rawCoherent_iff` transport the raw higher coherence laws on the weak loop bicategory `T.hom a a` into `CoherentSplits` on the GPS-semistrictified Gray-monoid, with full equivalence for natural hexagon families. `WeakNormCoherence.fullNormalizedBraiding` transports all 10 higher laws across unit normalisation and derives the 6 hexagon unit laws algebraically, and `WeakRawTransport.endToEnd` composes the GPS leg using `gpsBraidMod` with the strictification leg into a single biequivalence from the weak source to the sharp `FullCrans4Tas` with tensor, unit, and braiding comparison data.

Concrete witnesses are included in `WeakFour.lean` for nontrivial 2-cells and a non-canonical hexagon, `WeakWitness.lean` for a braiding with no strict 1-cell inverse, and `WeakNonThinWitness.lean` for a genuinely weak, non-associative, non-unital, no-strict-inverse NAND GPS tricategory with XOR `Bool` 2-cells passing end to end through `fullWeakPassage` and `endToEnd` while preserving distinct parallel 2-cells, including non-identity hexagons and a control showing that mismatched hexagons break B3.

## Miranda’s Example 3.1.25

The [Miranda3125 library](Miranda3125/) tests the construction on the algebraic braid model motivated by [Miranda’s thesis, pp. 188–189](https://ndownloader.figshare.com/files/45524580#page=209). Import it with `import Miranda3125`. The source has signed Artin words as arrows. Distinct words related by Reidemeister III have a unique 2-cell between them, and a single crossing has no strict left inverse.

In [MirandaExample.lean](Miranda3125/MirandaExample.lean), `Miranda3125.resolution` produces a sharp `FullCrans4Tas` and a `NaturalTwoSided` braided biequivalence. `nonDiscreteResolution` packages a non-identity 2-cell, failure of sharpness for the source and the sharp resolution together. This tests the local discreteness assumption discussed in the [Left to Solve review of MO 513751](https://github.com/lefttosolve2/open-math-agents/issues/323350).

The theorem `sharpActualPowers` shows that for the self-braiding $R$ of the image of the generator, a 2-cell $R^m \Rightarrow R^k$ exists exactly when $m=k$. In particular the double crossing remains distinct from the identity up to 2-isomorphism.

A second construction in [Truncation.lean](Miranda3125/Truncation.lean) projects locally thin groupoid homs to homotopy classes. For `Braided` inputs the quotient is locally discrete and sharp. This construction proves local surjectivity without choosing representatives.

The theorem `miranda_algebraic_refutation` concerns this explicit algebraic model. The [mathematical note](Miranda3125/README.md) explains the additional topological argument. The identification with the fundamental bigroupoid of configuration spaces and the comparison with the original enriched definition remain outside Lean.

I am personally reviewing the manuscript and plan to share the PDF soon.

## Scope notes

A few boundaries of the current formalisation are worth stating plainly. First, `FullBraided` assumes strict unit normalisation $R_{I,x} = \mathrm{id}_x$ and $R_{x,I} = \mathrm{id}_x$ as in Crans 2000, while weak unit isomorphisms are normalised into it via `WeakNormCoherence`. Second, `FullTwoSided` and `natural_sharp_resolution` give full natural braided monoidal biequivalences in both directions, while the unit and counit linking those two directions are bicategorical rather than monoidal 2-modifications. Third, in `WeakRawTransport.endToEnd`, the composed biequivalence covers the tensor, unit object, and braiding modification across both legs, while the associator, unitor, and hexagon comparison equations are proved on the strictification leg. Fourth, `WeakPastingTactic.lean` is a compile-time tactic helper built on Lean's own tactic API; none of the mathematical declarations or theorems depend on `Classical.choice`. Finally, this repository covers the doubly degenerate 4-tas case of MathOverflow 513751, not general weak 4-categories.

## Building

Use Lean 4.34.1 via `elan`. The default build includes `CransDichotomy`, `CransSlides` and `Miranda3125`. Lake fetches the TriDHTT revision pinned in `lake-manifest.json`.

```bash
lake build
lake env lean Audit.lean
sh Miranda3125/verify.sh
```

The last command recompiles the eight Miranda modules with warnings treated as errors and checks the printed dependencies of 50 declarations against `propext` and `Quot.sound`.
