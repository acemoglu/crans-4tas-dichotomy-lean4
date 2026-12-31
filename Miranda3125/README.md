# Miranda, Example 3.1.25

Import the complete library with `import Miranda3125` or import individual
modules such as `Miranda3125.Truncation`. From the repository root, run

```sh
lake build Miranda3125
sh Miranda3125/verify.sh
```

The verification script recompiles all eight modules in a fresh temporary
directory and audits the dependencies of 50 declarations. See the
[project README](../README.md) for the other build targets.

## Kernel-checked results

* `ArtinWords.lean` uses signed words with bounds on strand indices.
  The generating relations are cancellation, interchange of distant crossings
  and positive Reidemeister III, closed under concatenation and equivalence.
  `slideFirst` and `slideSecond` establish naturality for arbitrary signed words.
* `ArtinGray.lean` constructs the full braided Gray-monoid on these words.
  A 2-cell exists precisely for an Artin relation and is then unique.
  Reversal supplies the weak inverse. The proofs of packed diagrams first
  check that their endpoints agree using `CransDiagramCheck`.
* `ArtinClasses.lean` constructs the groups of endomorphism classes and
  distinguishes classes by integer writhe and by permutations. In particular
  σ₀σ₁ and σ₁σ₀ differ, whereas the two Reidemeister III words are distinct
  arrows connected by a cell. The source crossing has no strict left inverse.
* `Reflection.lean` reflects cells using the unit of a biequivalence and
  conjugates powers using the tensorator and braiding modification.
* `MirandaExample.lean` applies `natural_sharp_resolution` to the concrete
  source. `resolution` returns a sharp target and `NaturalTwoSided`.
  [`nonDiscreteResolution`](MirandaExample.lean) exhibits a 2-cell with distinct
  endpoints in this source and the two-sided resolution in one statement.
  The theorem `miranda_algebraic_refutation` contradicts the nonexistence claim for
  this source, including the independent Crans conditions from `CransTargetCheck`.
  `sharpClassification` tests cells between images of any two endomorphisms.
  `sharpActualPowers` concerns powers of the actual crossing of the target.
  They support a cell from power m to power k exactly when m = k.
* `Truncation.lean` separately gives a quotient pseudofunctor for any
  bicategory with locally thin groupoid homs. It is surjective on objects
  and arrows and bijective on parallel 2-cell sets. For the project's
  `Braided` inputs, the quotient is a locally discrete `FullCrans4Tas`.
  `projection_laws` checks strict preservation of tensor, whiskering,
  braidings and inverses. This route proves propositional surjectivity,
  without choosing a representative for every class. The two-sided witness
  comes from the first route. `Ordinary.groupIdentification` identifies
  quotient endomorphisms with the presented braid groups, compatibly with
  multiplication, and identifies all block crossings. `strictYangBaxter`
  and `ordinaryNotSymmetric` hold together.

## The topological question, as a mathematical argument outside Lean

Let X be the disjoint union of the unordered configuration spaces of n
points in the plane, including the empty configuration. Give Π₂X the
braided structure used by [Gurski, Theorem 23](https://arxiv.org/pdf/1102.0981#page=37).
This is precisely the example in [Miranda, pp. 188–189](https://ndownloader.figshare.com/files/45524580#page=209).

1. Each component has vanishing π₂, as used in
   [Gurski, Corollary 24](https://arxiv.org/pdf/1102.0981#page=42).
   For paths p and q with fixed endpoints, there is a 2-cell exactly when
   their relative homotopy classes agree. When one exists it is unique,
   since any two differ by an automorphism of p, which is transported
   along the inverse path to a member of π₂.
2. The projection Π₂X → Π₁X, the latter regarded as locally discrete,
   is the identity on objects and is an equivalence on every hom-category.
   Tensor on arrows descends by functoriality on 2-cells. Project the
   associator, unitors and braiding to path classes. Their pseudonaturality
   cells become equalities, as do the pentagon, triangle and hexagon
   modifications. This gives a braided monoidal category and the projection
   is a braided monoidal biequivalence with identity comparison data.
3. Apply [ordinary braided strictification, §2](https://leo-schelstraete.github.io/files/Strictification%20and%20Gray%20categories.pdf#page=4)
   to Π₁X. Equivalently take lists of objects with arrows between their
   chosen parenthesized evaluations, transport the tensor along canonical
   reassociations, and conjugate the braiding by the same reassociations.
   Ordinary monoidal coherence makes the tensor strictly associative and
   unital. Both ordinary hexagons hold as equalities.
4. Viewed as locally discrete, this strict braided monoidal category has
   strictly invertible crossings and identity hexagon cells. It satisfies
   [Crans, Theorem 5.1](https://www.numdam.org/item/CTGDC_2000__41_1_2_0.pdf#page=43).
   The corresponding doubly degenerate 4-tas is allowed by the enrichment
   in [Miranda, p. 176](https://ndownloader.figshare.com/files/45524580#page=197).
   Composing the two biequivalences contradicts the proposed nonexistence
   for X. Strictness of these constraints does not impose symmetry.

This argument needs no identification of generators of the topological
braid groups. The explicit Artin presentation in Lean is a separate
algebraic realization. The topological spaces, Gurski's theorem, ordinary
braided strictification for arbitrary weak input and the comparison to the
original enriched definition have not been formalized here. No Lean
declaration assumes those identifications. This special argument uses
vanishing π₂ and gives no such conclusion for a general braided monoidal
bicategory with nontrivial 2-automorphisms.
