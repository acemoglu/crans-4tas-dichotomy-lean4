# crans-4tas-dichotomy-lean4

Standalone, AI-assisted **Lean 4** (`v4.34.1`, no Mathlib, no `sorry`, no `Classical.choice`) formalisation investigating **Crans's semistrictification problem for braided monoidal bicategories / doubly-degenerate 4-tas** (Crans 2000; Bourke–Lobbia 2026; [MathOverflow #513751](https://mathoverflow.net/questions/513751/is-every-braided-monoidal-bicategory-equivalent-to-a-doubly-degenerate-4-tas-%C3%A0)), built on top of [**TriDHTT**](https://github.com/acemoglu/dhtt-tricategories-lean4) (`dhtt-tricategories`).

Every theorem depends at most on `[propext, Quot.sound]`.

---

## Main Results

### 1. Finite / Periodic Obstruction & Modulo-4 Period Theorem (`CransDichotomy/`)
- **Modulo-4 classification & period obstruction** (`Coherent.lean`, `Dichotomy.lean`, `Period.lean`, `SquareLift.lean`):
  - For a cyclic target $\mathbb{Z}/2k$ with Koszul interchanger, a coherent completion exists iff $4 \mid 2k$.
  - More generally, for any self-braiding object $X$ satisfying the mixed coherence and bi-additivity laws (without assuming sharpness, finiteness, or invertibility):
    $$X^{\otimes m} = X^{\otimes n} \implies m \equiv n \pmod 4.$$
  - **Global mod-4 character lifting** (`SquareLift.lean`): if $x^2 = y^2$, the mod-2 character $\chi(a) = r(x,a) + r(y,a) \pmod 2$ lifts constructively to an additive mod-4 character $\widetilde{\chi}$.
- **No finite or periodic Crans 4-tas** (`Bridge.lean`, `GeneralObstruction.lean`):
  - Any sharp Crans 4-tas admitting a braided monoidal biequivalence to the 4-element Koszul model `Four` must have infinitely many distinct tensor powers.
- **Constructive choice boundary** (`WordOddChoice.lean`, `WordBoundary.lean`):
  - Strictification via the naive quotient-word construction is constructively equivalent to LEM / LPO (`Decidable (∃ n, f n = true)`), motivating the representative-preserving `FreeAlt` construction below.

### 2. Constructive Higher-Coherent Resolution (`CransSlides-staging/`)
- **Strict-inverse-free, full higher-coherence resolution** (`WeakFullSharp.lean`):
  ```lean
  def full_sharp_resolution (A : FullBraided) :
      Σ C : FullCrans4Tas, FullTwoSided A C
  ```
  Starting from any `FullBraided` Gray-monoid whose braiding components are only **adjoint equivalences** (no strict inverses `R_inv` / `R_rev` assumed) and satisfying all **16 higher coherence axioms** (6 hexagon unit laws, 6 hexagon naturalities, B1–B3 associativity/mixed coherence, B4 Yang–Baxter), constructs a sharp `FullCrans4Tas` `C` with a two-sided higher-coherent braided monoidal biequivalence `FullTwoSided A C` (pentagon, all 3 unit triangles, `b_hex₁`, `b_hex₂` in both directions), with a concrete witness whose source braiding has no strict inverse (`WeakJoin.lean`).
- **Weak GPS-tricategory passage** (`WeakBraidMod.lean`, `WeakNormCoherence.lean`, `WeakFullTransport.lean`):
  ```lean
  def fullWeakPassage (u : WeakFullInput T a) :
      Σ C : FullCrans4Tas, FullPassage u C
  ```
  Composes `TriDHTT`'s `gpsCoherence` with:
  - `WeakBraidMod.gpsBraidMod`: certifies that the GPS-leg braiding comparison (including unit normalization `normalIso`) is an `InvertibleModification`;
  - `WeakNormCoherence.fullNormalizedBraiding`: transports all 10 higher coherence laws across unit normalization and derives all 6 hexagon unit laws algebraically from B1–B3;
  - `WeakFullTransport.WeakWitness`: concrete genuinely weak witness (non-associative Boolean NAND tensor on objects, non-strict unit, braiding with no strict left inverse) passing end-to-end through `fullWeakPassage`.

---

## Honest Scope Notes
1. In `WeakFullInput T a`, the 10 higher coherence laws (`CoherentSplits`) are stated on the GPS-semistrictified Gray-monoid `strictPoint T a`; a dedicated transport bridge from raw modification equations on `T.hom a a` across `gpsCoherence` is not yet packaged separately.
2. `FullPassage` exposes both legs with their respective higher coherence (`gpsBraidMod` `InvertibleModification` on the GPS leg, and full two-sided `FullTwoSided` on the sharp-resolution leg) rather than composing them into a single bundled `FullBraidedMonoidalBiequiv`.
3. This repository addresses the **doubly-degenerate 4-tas / braided monoidal bicategory** case (MathOverflow #513751), not the general weak 4-category / 4-tas conjecture.

---

## Building & Verification

Requires Lean 4 `v4.34.1` (managed automatically via `elan` and `lean-toolchain`). `TriDHTT` is fetched automatically via Lake from `https://github.com/acemoglu/dhtt-tricategories-lean4`.

```bash
lake update
lake build
```

To verify axioms on the main weak-to-sharp passage:
```bash
lake env lean CransSlides-staging/WeakFullTransport.lean
```
