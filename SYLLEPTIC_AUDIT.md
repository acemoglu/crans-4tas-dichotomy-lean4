# Audit: sylleptic and symmetric strictification

Base commit `b0f0c26`, Lean 4.34.1. Apply with

    unzip sylleptic-crans.zip && git apply git-diff.patch && lake build

No existing `.lean` file is changed. All names below live in
`TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full`.

| Module | Lines | Named theorems | Axioms used by any declaration |
|---|---|---|---|
| SyllepticAxioms | 380 | 64 | propext, Quot.sound |
| SyllepticSharp | 437 | 36 | propext, Quot.sound |
| SyllepticTransfer | 377 | 26 | propext, Quot.sound |
| SyllepticFour | 396 | 33 | propext, Quot.sound |
| SyllepticPair | 502 | 75 | propext |
| SyllepticBilinear | 383 | 37 | propext, Quot.sound |
| SyllepticWitness | 375 | 39 | propext, Quot.sound |

`collectAxioms` was run on all 836 constants of the seven modules, not only on the
printed ones. Forbidden-token hits: 0. Each module compiles with `-DwarningAsError=true`.

## Headline declarations

- Definitions: `FullSylleptic`, `FullSymmetric`, `SyllepticCrans4Tas`, `SymmetricCrans4Tas`,
  `SyllepticFullBiequiv`, `SyllepticTwoSided`, `SymmetricTwoSided`
- Non-vacuity for arbitrary data: `ν_nat₁_meaningful`, `ν_nat₂_meaningful`, `syl_hex₁_meaningful`,
  `syl_hex₂_meaningful`, `sym_law_meaningful`, `b_syl_meaningful`, `syllepsis_inhabited`, `b_syl_inhabited`
- Strictification: `sylleptic_sharp_resolution`, `symmetric_sharp_resolution`,
  `syllepticBothWays_refines`, `sharp_symmetric_iff`, `sharp_double_crossing_ne_id`
- Invariance: `sylleptic_biequiv_sym_iff`, `symmetric_of_biequiv`
- Witness 1: `FourSym.fourSymmetric`, `four_ν_odd`, `four_ν_round_trip`, `four_resolution_faithful`,
  `four_syllepsis_symmetric`
- Controls: `FourSym.flipped_rejected`, `FourSym.b_syl_rejects_flipped_and_second`
- Witness 2: `Pair.pairSylleptic`, `no_symmetric_cell`, `pair_resolution_not_symmetric`,
  `pair_no_symmetric_target`, `pair_no_symmetric_source`
- Strict symmetry: `strict_forces_self_dual`, `Pair.pair_no_strict_target`, `Pair.pair_no_strict_model`,
  `Pair.strict_without_collapse`, `FourSym.four_strict_not_sharp`

## Limits

- No syllepsis on the braiding of `Four` separates sylleptic from symmetric
  (`four_syllepsis_symmetric`), so Witness 2 uses a different Gray-monoid.
- `pair_no_strict_target` excludes comparisons out of `Pair`, hence every two-sided one. A
  one-directional comparison from a strict model into `Pair` is not treated separately.
- Not decided: whether a symmetric input with odd self-crossing, such as `Four`, has a sharp
  resolution with `R y x ∘ R x y = 1`. `strict_forces_self_dual` gives no obstruction there.
- As in the existing files, the unit and counit linking the two directions are bicategorical,
  not monoidal 2-modifications.
