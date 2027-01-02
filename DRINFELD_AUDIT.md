# Audit: Drinfeld centre of a Gray-monoid

Base commit: `b0f0c26`. Toolchain: Lean 4.34.1 (`aarch64-unknown-linux-gnu`, commit `5045d005`).

## Result

| Check | Result |
|---|---|
| Baseline `lake build` before any change | exit 0, 245 jobs |
| Full `lake build` with the new modules | exit 0, 256 jobs |
| Each new module with `-DwarningAsError=true` | exit 0 for all 11 |
| `lake build` in a fresh clone with the patch and the zip applied (old modules from the build cache, the 11 new ones compiled) | exit 0, 256 jobs |
| `leanchecker` (kernel replay) on the 9 mathematical modules | exit 0 |
| Axioms of all 826 constants in the mathematical modules | `propext`, `Quot.sound` only; 336 use no axiom |
| Forbidden tokens in code | 0 |
| Existing `.lean` files changed | 0 (only `lakefile.toml`) |

The warnings in the full build log all come from files that were there before.

## Modules

Load order from top to bottom. All files are in `CransSlides-staging/`.

| Module | Lines | Constants | Content |
|---|---|---|---|
| `DrinfeldTactic` | 1760 | 456 (metaprogram) | `dslide`, `dslide_rw`, `dpaste_nf`, `dpath_eq`, `darr_eq` |
| `DrinfeldHalf` | 367 | 124 | `HalfBraiding`, `Obj`, typed forms of the laws |
| `DrinfeldTensor` | 249 | 101 | tensor product and unit of half-braidings, strict associativity and unit laws |
| `DrinfeldMor` | 181 | 89 | `Mor`, `Two`, identities, composites, whiskers |
| `DrinfeldCenter` | 258 | 106 | `centerGray M : GrayMonoid` |
| `DrinfeldCells` | 288 | 85 | braiding, adjoint inverse, naturality and hexagon cells of the centre |
| `DrinfeldShadow` | 369 | 74 | transfer of packed equations between the centre and `M` |
| `DrinfeldBraided` | 342 | 105 | `drinfeldCenter`, `drinfeld_sharp_resolution`, `forgetCenter` |
| `DrinfeldNonVacuity` | 315 | 50 | non-vacuity of every packed law |
| `DrinfeldWitness` | 427 | 92 | witnesses and controls |
| `DrinfeldAudit` | 64 | (audit) | `#audit_drinfeld`, which fails the build on a forbidden axiom |

The task named three files. Their content is split over more files: definitions and the
Gray-monoid are in `DrinfeldHalf` to `DrinfeldCenter`, the braiding in `DrinfeldCells` to
`DrinfeldBraided`.

## Main statements

**Centre**

- `HalfBraiding M x`: `R`, `S`, `cup`, `capInv`, both triangles, `move`, `hex`, `R_unit`, and the laws `move_nat2`, `move_id`, `move_comp`, `hex_unitL`, `hex_unitR`, `hex_nat₁`, `hex_nat₂`, `hex_assoc`.
- `Mor X Y`: a 1-cell with an invertible modification `cell`, the modification law `nat` and the tensor law `tens`. The unit law is the theorem `Mor.unit_plain`.
- `Two f g`: a 2-cell of `M` with the compatibility condition `Fits`.
- `Ten.half`, `One.half`, `unit_tens`, `tens_unit`, `tens_assoc`.
- `centerCore`, `centerCat` (all axioms of `GrayCategory`, G1–G9), `centerGray`.

**Braiding**

- `braid`, `braidInv`, `braidCup`, `braidCap`, `braidMove₁`, `braidMove₂`, `braid_first`, `braidHex`, `braid_unitL`, `braid_unitR`.
- `centerBraided M : Braided`.
- `drinfeldCenter M : FullBraided`, with the 6 hexagon unit laws, the 6 naturality laws and B1–B4.
- `drinfeld_sharp_resolution (M) : Σ C : FullCrans4Tas, NaturalTwoSided (drinfeldCenter M) C`.
- `forgetCenter M : StrictGrayFunctor (centerGray M).G M.G`, `forgetCenter_faithful`, `forgetCenter_braid`.

**Non-vacuity**, each without assuming any law

- `move_comp_meaningful`, `hex_nat₁_meaningful`, `hex_nat₂_meaningful`, `hex_assoc_meaningful` for arbitrary families `R`, `move`, `hex`.
- `nat_meaningful`, `tens_meaningful` for an arbitrary family `cell`.
- `hex₁_nat₁_meaningful` … `yang_baxter_meaningful`: the 10 packed axioms of `FullBraided`, for an arbitrary `Braided`.

**Witnesses**, on `fourGrayMonoid` (objects `ℤ/4`, two 1-cells on each object, two 2-cells on each 1-cell)

- `ofBraided`: every `FullBraided` gives half-braidings on its objects.
- `charge`: a half-braiding on the unit object that crosses an odd object by the odd 1-cell.
- `objects_differ`: `chargeObj true` and the unit of the centre have the same underlying object, are different, and have no 1-cell from the first to the second.
- `witness₁`: every 1-cell of the centre has two different parallel 2-cells, and their images in the sharp Crans 4-tas are different.
- `witness₂`: the double braiding of `oneObj` and `chargeObj true` is not the identity in the sharp Crans 4-tas. In the centre there is not even a 2-cell from it to the identity.
- `double_resolved`: the same for any two-sided resolution of this centre.

**Controls**

- `rejected_move`: with the crossing of the charge and all `move` signs positive there is no half-braiding, for any hexagon signs.
- `rejected_hex`: with the correct crossing and `move`, the hexagon sign `badHex` is rejected.
- `badHex_otherwise`: `badHex` satisfies all other laws that involve `hex`, so only `hex_assoc` rejects it.
- `accepted`: the correct signs are accepted.

## Forbidden-token scan

Scanned in code, with comments removed: `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
`extern`, `implemented_by`, `partial`, `opaque`, `maxHeartbeats`, `Classical`. All counts are 0.
The words `axiom` and `Classical` occur in comments. `DrinfeldAudit` names `sorryAx` in order to
search for it.

## Limits

1. **The tactic file uses `Classical.choice`.** `DrinfeldTactic` is a metaprogram on Lean's own
   library, like the existing `WeakPastingTactic`. It is an adapted copy of that file; about
   270 lines are new or changed. It had to be copied because the original has no extension
   point for cells that depend on objects, such as `R ((a ⊗ b) ⊗ c)`, and existing files must
   not change. The audit shows that no mathematical constant depends on `Classical.choice`.
2. **The adjoint inverse is part of an object.** A half-braiding contains chosen `S`, `cup` and
   `capInv`. Two half-braidings with the same `R` and different choices are different objects.
3. **Normalization.** `R` at the unit object is strictly the identity, as `FullBraided`
   requires. Centres of half-braidings that are only weakly normalized are not treated.
4. **Strict first hexagon.** In this model `hex₁` of the centre is an identity cell, and
   `hex₂ X Y Z` is the hexagon cell of `X`.
5. **The forgetful functor** is a strict Gray-functor. Its compatibility with a braiding is not a
   question, because `M` has none. No universal property of the centre is proved.
6. **The sharp resolution** has exactly the scope of `natural_sharp_resolution`. The unit and
   counit that link the two directions are bicategorical, not monoidal.
7. `witness₁` shows that the two *2-cells* stay different in the sharp output. For the two
   *objects* only the statement in the centre is proved.
