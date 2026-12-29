# crans-4tas-dichotomy-lean4

This repository is an AI assisted Lean 4 formalisation exploring Crans's semistrictification problem for braided monoidal bicategories and doubly degenerate 4-tas, as discussed on MathOverflow question 513751. It is built on top of [TriDHTT](https://github.com/acemoglu/dhtt-tricategories-lean4), uses Lean 4.34.1 without Mathlib, and contains no `sorry` and no `Classical.choice`. Every theorem depends at most on `propext` and `Quot.sound`.

## What is proved

The project establishes a finite versus infinite dichotomy for doubly degenerate Crans 4-tas.

On the negative side, the files in `CransDichotomy/` prove a modulo 4 period obstruction. For a cyclic Koszul model on $\mathbb{Z}/2k$, a coherent completion exists if and only if 4 divides $2k$. More generally, `Period.exponent_mod_four_of` proves that for any self-braiding object $X$ satisfying the mixed coherence readout, $X^{\otimes m} = X^{\otimes n}$ implies $m \equiv n \pmod 4$, without assuming sharpness, finiteness, invertibility, or faithfulness on 2-cells. `SquareLift.lean` strengthens this to a global mod 4 character lift, and `GeneralObstruction.lean` proves that no finite or periodic sharp Crans 4-tas can be braided monoidally biequivalent to the 4-element Koszul model `Four`. We also show in `WordOddChoice.lean` and `WordBoundary.lean` that strictification via naive quotient words is constructively equivalent to LEM and LPO.

On the positive side, the files in `CransSlides-staging/` bypass the choice barrier using a representative-preserving alternating free-braid resolution `FreeAlt`. In `WeakFullSharp.lean`, the main theorem `full_sharp_resolution` takes any unit-normalised braided Gray-monoid `FullBraided` whose braiding components are only adjoint equivalences, without assuming strict inverses `R_inv` or `R_rev`, and satisfies all 16 higher coherence laws. It constructively builds a sharp `FullCrans4Tas` together with full braided monoidal biequivalences in both directions, satisfying the pentagon, all three unit triangles, and both hexagon preservation laws.

Finally, `WeakBraidMod.lean`, `WeakNormCoherence.lean`, and `WeakFullTransport.lean` connect this resolution to weak GPS tricategories via `TriDHTT`'s `gpsCoherence`. `WeakBraidMod.gpsBraidMod` proves that the GPS-leg braiding comparison is an invertible modification, `WeakNormCoherence.fullNormalizedBraiding` transports all 10 higher coherence laws across unit normalisation and derives the 6 hexagon unit laws algebraically, and `WeakFullTransport.fullWeakPassage` assembles the full passage.

Concrete witnesses are included in `WeakFour.lean` for nontrivial 2-cells and a non-canonical hexagon, `WeakWitness.lean` for a braiding with no strict 1-cell inverse, `WeakNonStrict.lean` for a non-associative GPS tricategory with two distinct parallel 2-cells, and `WeakFullTransport.lean` for a non-associative, non-unital, no-strict-inverse GPS witness passing end to end through `fullWeakPassage`.

## Scope notes

A few boundaries of the current formalisation are worth stating plainly. First, `FullBraided` assumes strict unit normalisation $R_{I,x} = \mathrm{id}_x$ and $R_{x,I} = \mathrm{id}_x$ as in Crans 2000, while weak unit isomorphisms are normalised into it via `WeakNormCoherence`. Second, `FullTwoSided` gives full braided monoidal biequivalences in both directions, while the unit and counit linking those two directions are bicategorical rather than monoidal 2-modifications, and 1-cell modification naturalities for `a`, `lu`, and `ru` are not yet separate fields on `Comparison`. Third, in `WeakFullInput`, the 10 higher coherence laws are stated on the GPS-semistrictified Gray-monoid rather than transported from raw equations on the weak tricategory, and the two legs of `FullPassage` are exposed separately rather than composed into one bundled equivalence. Fourth, `WeakWitness` is locally thin on 2-cells, while nontrivial 2-cells are witnessed separately by `WeakFour` and `WeakNonStrict.Nand`. Finally, this repository covers the doubly degenerate 4-tas case of MathOverflow 513751, not general weak 4-categories.

## Building

Requires Lean 4.34.1 via `elan`. Lake fetches `TriDHTT` automatically from GitHub.

```bash
lake update
lake build
```
