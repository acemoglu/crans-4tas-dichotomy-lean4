import SlideTheorem

/-!
# Full Textbook Coherence Axioms for Braided Gray-Monoids, Crans 4-tas, and Braided Monoidal Biequivalences

This file specifies the higher coherence equations used by `FullSharp`.
It extends `CransDichotomy/Bridge.lean` and retains its strict inverse
assumptions on the braiding. The exact scope is given by the fields below.

1. `FullBraidedGrayMonoid` (extends `BraidedGrayMonoid`):
   - 6 hexagon unit laws (`hex₁_unitL/M/R`, `hex₂_unitL/M/R`)
   - 6 three-variable modification naturality laws (`hex₁_nat₁/₂/₃`, `hex₂_nat₁/₂/₃`)
   - 4 higher coherence axioms:
     - **B1** (`hex₁_assoc`): 3-object associativity of `hex₁`
     - **B2** (`hex₂_assoc`): 3-object associativity of `hex₂`
     - **B3** (`hex_mixed`): mixed `hex₁`/`hex₂`/`inter` compatibility on `R (a ⊗ b) (c ⊗ d)`
     - **B4** (`yang_baxter`): Reidemeister III / Yang–Baxter coherence
2. `FullCrans4Tas` (extends `FullBraidedGrayMonoid` + all 5 Crans sharpness axioms).
3. `FullBraidedMonoidalBiequiv` (extends `StandardBraidedMonoidalBiequiv`):
   - Monoidal associator pentagon (`pentagon`)
   - All 3 monoidal unit triangles (`tri_left`, `tri_mid`, `tri_right`)
   - Both braided hexagon preservation laws (`b_hex₁`, `b_hex₂`)

All equations are expressed using `Wire.Packed` (`pack`, `V`, `H`, `L`, `Rop`, `I`),
where `Wire.Packed.inj` reflects equality of singleton cells. A composite of
incompatible boundaries is empty. The chart proofs in `FullHexagons` track
these boundaries explicitly when transporting diagrams.
-/

namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full
open Bridge Wire.Packed
set_option autoImplicit false

section RightWhisker
variable {A : BraidedGrayMonoid}

/-- Right-whiskering operator on `SetC A`, exact dual of `Wire.Packed.L`. -/
def Rop (a : A.Obj) (P : SetC A) : SetC A := fun z =>
  ∃ (x y : A.Obj) (f g : A.Hom x y) (p : A.Hom2 f g),
    P (.of p) ∧ z = .of (A.whiskerR2 p a)

theorem pr {x y : A.Obj} {f g : A.Hom x y} (u : A.Hom2 f g) (a : A.Obj) :
    pack (A.whiskerR2 u a) = Rop a (pack u) := by
  funext b; apply propext; constructor
  · intro t; exact ⟨_,_,_,_,u,rfl,t⟩
  · rintro ⟨_,_,_,_,_,m,t⟩
    unfold pack at m; cases m; exact t

theorem rv {x y : A.Obj} {f g h : A.Hom x y} (u : A.Hom2 g h) (v : A.Hom2 f g) (a : A.Obj) :
    Rop a (pack (A.vcomp u v)) = V (Rop a (pack u)) (Rop a (pack v)) := by
  rw [← pr, ← pr, ← pr, ← pv]
  exact congrArg (pack (A := A)) (A.G.whiskerR₃_vcomp u v a)

theorem rh {x y z : A.Obj} {i j : A.Hom y z} {f g : A.Hom x y}
    (u : A.Hom2 i j) (v : A.Hom2 f g) (a : A.Obj) :
    Rop a (pack (A.hcomp u v)) = H (Rop a (pack u)) (Rop a (pack v)) := by
  rw [← pr, ← pr, ← pr, ← ph]
  have k := congrArg (pack (A := A)) (A.G.whiskerR₃_hcomp u v a)
  exact (vl _ _).symm.trans (k.trans (vr _ _))

theorem rr {x y : A.Obj} {f g : A.Hom x y} (t : A.Hom2 f g) (a b : A.Obj) :
    Rop b (Rop a (pack t)) = Rop (A.tensor a b) (pack t) := by
  rw [← pr, ← pr, ← pr]
  have k := congrArg (pack (A := A)) (A.G.whiskerR_comp₃ t a b)
  exact (hl _ _).symm.trans ((vl _ _).symm.trans
    (k.trans ((vr _ _).trans (hr _ _))))

theorem R_I {x y : A.Obj} (f : A.Hom x y) (a : A.Obj) :
    Rop a (I f) = I (A.whiskerR f a) := by
  rw [I, ← pr]; exact congrArg (pack (A := A)) (A.G.whiskerR₃_id f a)

theorem lr_comm {x y : A.Obj} {f g : A.Hom x y} (a : A.Obj) (t : A.Hom2 f g) (b : A.Obj) :
    Rop b (L a (pack t)) = L a (Rop b (pack t)) := by
  rw [← pl, ← pr, ← pr, ← pl]
  have k := congrArg (pack (A := A)) (A.G.whisker_mid₃ a t b)
  exact (hl _ _).symm.trans ((vl _ _).symm.trans
    (k.trans ((vr _ _).trans (hr _ _))))

end RightWhisker

/-- **Full Textbook Braided Gray-Monoid** (Day–Street 1997; Crans 2000; Gurski 2011, Def. 2.1):
extends `BraidedGrayMonoid` with all 6 hexagon unit laws, all 6 modification naturality
laws for `hex₁` and `hex₂`, and all 4 higher coherence axioms (B1–B4). -/
structure FullBraidedGrayMonoid extends BraidedGrayMonoid where
  -- 1. Hexagon unit normalization laws (6 axioms)
  hex₁_unitL : ∀ y z : toBraidedGrayMonoid.Obj,
    toBraidedGrayMonoid.hom2Cat.IsEqToHom₂ (hex₁ toBraidedGrayMonoid.unit y z).hom
  hex₁_unitM : ∀ x z : toBraidedGrayMonoid.Obj,
    toBraidedGrayMonoid.hom2Cat.IsEqToHom₂ (hex₁ x toBraidedGrayMonoid.unit z).hom
  hex₁_unitR : ∀ x y : toBraidedGrayMonoid.Obj,
    toBraidedGrayMonoid.hom2Cat.IsEqToHom₂ (hex₁ x y toBraidedGrayMonoid.unit).hom
  hex₂_unitL : ∀ y z : toBraidedGrayMonoid.Obj,
    toBraidedGrayMonoid.hom2Cat.IsEqToHom₂ (hex₂ toBraidedGrayMonoid.unit y z).hom
  hex₂_unitM : ∀ x z : toBraidedGrayMonoid.Obj,
    toBraidedGrayMonoid.hom2Cat.IsEqToHom₂ (hex₂ x toBraidedGrayMonoid.unit z).hom
  hex₂_unitR : ∀ x y : toBraidedGrayMonoid.Obj,
    toBraidedGrayMonoid.hom2Cat.IsEqToHom₂ (hex₂ x y toBraidedGrayMonoid.unit).hom

  -- 2. Hexagon 3-variable modification naturality laws (6 axioms)
  hex₁_nat₁ : ∀ {x x' : toBraidedGrayMonoid.Obj} (u : toBraidedGrayMonoid.Hom x x')
    (y z : toBraidedGrayMonoid.Obj),
    V (H (I (toBraidedGrayMonoid.whiskerL z (toBraidedGrayMonoid.whiskerR u y))) (pack (hex₁ x y z).hom))
      (pack (move₁ (toBraidedGrayMonoid.whiskerR u y) z).hom) =
    V (H (Rop y (pack (move₁ u z).hom)) (I (toBraidedGrayMonoid.whiskerL x (R y z))))
      (V (H (I (toBraidedGrayMonoid.whiskerR (R x' z) y))
          (pack (toBraidedGrayMonoid.G.interInv u (R y z))))
        (H (pack (hex₁ x' y z).hom) (I (toBraidedGrayMonoid.whiskerR (toBraidedGrayMonoid.whiskerR u y) z))))

  hex₁_nat₂ : ∀ (x : toBraidedGrayMonoid.Obj) {y y' : toBraidedGrayMonoid.Obj}
    (v : toBraidedGrayMonoid.Hom y y') (z : toBraidedGrayMonoid.Obj),
    V (H (I (toBraidedGrayMonoid.whiskerL z (toBraidedGrayMonoid.whiskerL x v))) (pack (hex₁ x y z).hom))
      (pack (move₁ (toBraidedGrayMonoid.whiskerL x v) z).hom) =
    V (H (pack (toBraidedGrayMonoid.inter (R x z) v)) (I (toBraidedGrayMonoid.whiskerL x (R y z))))
      (V (H (I (toBraidedGrayMonoid.whiskerR (R x z) y')) (L x (pack (move₁ v z).hom)))
        (H (pack (hex₁ x y' z).hom) (I (toBraidedGrayMonoid.whiskerR (toBraidedGrayMonoid.whiskerL x v) z))))

  hex₁_nat₃ : ∀ (x y : toBraidedGrayMonoid.Obj) {z z' : toBraidedGrayMonoid.Obj}
    (w : toBraidedGrayMonoid.Hom z z'),
    V (H (I (toBraidedGrayMonoid.whiskerR w (toBraidedGrayMonoid.tensor x y))) (pack (hex₁ x y z).hom))
      (pack (move₂ (toBraidedGrayMonoid.tensor x y) w).hom) =
    V (H (Rop y (pack (move₂ x w).hom)) (I (toBraidedGrayMonoid.whiskerL x (R y z))))
      (V (H (I (toBraidedGrayMonoid.whiskerR (R x z') y)) (L x (pack (move₂ y w).hom)))
        (H (pack (hex₁ x y z').hom) (I (toBraidedGrayMonoid.whiskerL (toBraidedGrayMonoid.tensor x y) w))))

  hex₂_nat₁ : ∀ {x x' : toBraidedGrayMonoid.Obj} (u : toBraidedGrayMonoid.Hom x x')
    (y z : toBraidedGrayMonoid.Obj),
    V (H (I (toBraidedGrayMonoid.whiskerL (toBraidedGrayMonoid.tensor y z) u)) (pack (hex₂ x y z).hom))
      (pack (move₁ u (toBraidedGrayMonoid.tensor y z)).hom) =
    V (H (L y (pack (move₁ u z).hom)) (I (toBraidedGrayMonoid.whiskerR (R x y) z)))
      (V (H (I (toBraidedGrayMonoid.whiskerL y (R x' z))) (Rop z (pack (move₁ u y).hom)))
        (H (pack (hex₂ x' y z).hom) (I (toBraidedGrayMonoid.whiskerR u (toBraidedGrayMonoid.tensor y z)))))

  hex₂_nat₂ : ∀ (x : toBraidedGrayMonoid.Obj) {y y' : toBraidedGrayMonoid.Obj}
    (v : toBraidedGrayMonoid.Hom y y') (z : toBraidedGrayMonoid.Obj),
    V (H (I (toBraidedGrayMonoid.whiskerR (toBraidedGrayMonoid.whiskerR v z) x)) (pack (hex₂ x y z).hom))
      (pack (move₂ x (toBraidedGrayMonoid.whiskerR v z)).hom) =
    V (H (pack (toBraidedGrayMonoid.G.interInv v (R x z))) (I (toBraidedGrayMonoid.whiskerR (R x y) z)))
      (V (H (I (toBraidedGrayMonoid.whiskerL y' (R x z))) (Rop z (pack (move₂ x v).hom)))
        (H (pack (hex₂ x y' z).hom) (I (toBraidedGrayMonoid.whiskerL x (toBraidedGrayMonoid.whiskerR v z)))))

  hex₂_nat₃ : ∀ (x y : toBraidedGrayMonoid.Obj) {z z' : toBraidedGrayMonoid.Obj}
    (w : toBraidedGrayMonoid.Hom z z'),
    V (H (I (toBraidedGrayMonoid.whiskerR (toBraidedGrayMonoid.whiskerL y w) x)) (pack (hex₂ x y z).hom))
      (pack (move₂ x (toBraidedGrayMonoid.whiskerL y w)).hom) =
    V (H (L y (pack (move₂ x w).hom)) (I (toBraidedGrayMonoid.whiskerR (R x y) z)))
      (V (H (I (toBraidedGrayMonoid.whiskerL y (R x z'))) (pack (toBraidedGrayMonoid.inter (R x y) w)))
        (H (pack (hex₂ x y z').hom) (I (toBraidedGrayMonoid.whiskerL x (toBraidedGrayMonoid.whiskerL y w)))))

  -- 3. Four higher braided Gray-monoid axioms (B1, B2, B3, B4)
  /-- **B1 (`hex₁_assoc`):** 3-object associativity of `hex₁` on `R ((a ⊗ b) ⊗ c) d`. -/
  hex₁_assoc : ∀ a b c d : toBraidedGrayMonoid.Obj,
    V (H (Rop c (pack (hex₁ a b d).hom))
        (I (toBraidedGrayMonoid.whiskerL (toBraidedGrayMonoid.tensor a b) (R c d))))
      (pack (hex₁ (toBraidedGrayMonoid.tensor a b) c d).hom) =
    V (H (I (toBraidedGrayMonoid.whiskerR (R a d) (toBraidedGrayMonoid.tensor b c)))
        (L a (pack (hex₁ b c d).hom)))
      (pack (hex₁ a (toBraidedGrayMonoid.tensor b c) d).hom)

  /-- **B2 (`hex₂_assoc`):** 3-object associativity of `hex₂` on `R a ((b ⊗ c) ⊗ d)`. -/
  hex₂_assoc : ∀ a b c d : toBraidedGrayMonoid.Obj,
    V (H (I (toBraidedGrayMonoid.whiskerL (toBraidedGrayMonoid.tensor b c) (R a d)))
        (Rop d (pack (hex₂ a b c).hom)))
      (pack (hex₂ a (toBraidedGrayMonoid.tensor b c) d).hom) =
    V (H (L b (pack (hex₂ a c d).hom))
        (I (toBraidedGrayMonoid.whiskerR (R a b) (toBraidedGrayMonoid.tensor c d))))
      (pack (hex₂ a b (toBraidedGrayMonoid.tensor c d)).hom)

  /-- **B3 (`hex_mixed`):** Mixed `hex₁`/`hex₂`/`inter` coherence on `R (a ⊗ b) (c ⊗ d)`. -/
  hex_mixed : ∀ a b c d : toBraidedGrayMonoid.Obj,
    V (H (I (toBraidedGrayMonoid.whiskerR (toBraidedGrayMonoid.whiskerL c (R a d)) b))
        (H (pack (toBraidedGrayMonoid.inter (R a c) (R b d)))
          (I (toBraidedGrayMonoid.whiskerL a (toBraidedGrayMonoid.whiskerR (R b c) d)))))
      (V (H (Rop b (pack (hex₂ a c d).hom)) (L a (pack (hex₂ b c d).hom)))
        (pack (hex₁ a b (toBraidedGrayMonoid.tensor c d)).hom)) =
    V (H (L c (pack (hex₁ a b d).hom)) (Rop d (pack (hex₁ a b c).hom)))
      (pack (hex₂ (toBraidedGrayMonoid.tensor a b) c d).hom)

  /-- **B4 (`yang_baxter`):** Reidemeister III / Yang–Baxter coherence. -/
  yang_baxter : ∀ a b c : toBraidedGrayMonoid.Obj,
    V (H (I (toBraidedGrayMonoid.whiskerL c (R a b))) (pack (hex₁ a b c).hom))
      (V (pack (move₁ (R a b) c).hom)
        (H (pack (hex₁ b a c).inv) (I (toBraidedGrayMonoid.whiskerR (R a b) c)))) =
    V (H (pack (hex₂ a c b).hom) (I (toBraidedGrayMonoid.whiskerL a (R b c))))
      (V (pack (move₂ a (R b c)).inv)
        (H (I (toBraidedGrayMonoid.whiskerR (R b c) a)) (pack (hex₂ a b c).inv)))

/-- **Full Textbook Crans 4-tas** (Crans 2000; Bourke–Lobbia 2026):
a `FullBraidedGrayMonoid` satisfying all 5 Crans sharpness axioms. -/
structure FullCrans4Tas extends FullBraidedGrayMonoid where
  first_strict : ∀ x y z : toFullBraidedGrayMonoid.Obj,
    R (toFullBraidedGrayMonoid.tensor x y) z = toFullBraidedGrayMonoid.splitFirst R x y z
  hex₁_strict : ∀ x y z : toFullBraidedGrayMonoid.Obj,
    (hex₁ x y z).hom = toFullBraidedGrayMonoid.eqToHom₂ (first_strict x y z)
  second_strict : ∀ x y z : toFullBraidedGrayMonoid.Obj,
    R x (toFullBraidedGrayMonoid.tensor y z) = toFullBraidedGrayMonoid.splitSecond R x y z
  hex₂_strict : ∀ x y z : toFullBraidedGrayMonoid.Obj,
    (hex₂ x y z).hom = toFullBraidedGrayMonoid.eqToHom₂ (second_strict x y z)
  mixed_sharp : ∀ a b d e : toFullBraidedGrayMonoid.Obj,
    toFullBraidedGrayMonoid.hom2Cat.IsEqToHom₂ (toFullBraidedGrayMonoid.inter (R a d) (R b e))

def FullCrans4Tas.toStandard (C : FullCrans4Tas) : StandardCrans4Tas where
  toBraidedGrayMonoid := C.toBraidedGrayMonoid
  first_strict := C.first_strict
  hex₁_strict := C.hex₁_strict
  second_strict := C.second_strict
  hex₂_strict := C.hex₂_strict
  mixed_sharp := C.mixed_sharp

/-- Comparison on a transported identity. The singleton inclusion is non-normal. -/
def mapCast {A B : BraidedGrayMonoid} (F : Pseudofunctor A.homBicat B.homBicat)
    {x y : A.Obj} (e : x = y) :
    B.Hom2 (B.eqToHom₁ (congrArg F.mapObj e)) (F.mapHom (A.eqToHom₁ e)) := by
  cases e
  exact F.mapIdHom _

/-- Packed pseudofunctor compositor assembling `F(splitFirst A.R x y z)` from
`F(R x z ⊗ y)` and `F(x ⊗ R y z)` (modulo `eqToHom₁` casts). -/
abbrev mapSplitFirst {A B : BraidedGrayMonoid} (F : Pseudofunctor A.homBicat B.homBicat)
    (x y z : A.Obj) : SetC B :=
  V (pack (F.mapCompHom (A.eqToHom₁ (A.G.assoc₁ z x y))
      (A.comp₁ (A.whiskerR (A.R x z) y)
        (A.comp₁ (A.eqToHom₁ (A.G.assoc₁ x z y).symm)
          (A.comp₁ (A.whiskerL x (A.R y z)) (A.eqToHom₁ (A.G.assoc₁ x y z)))))))
    (V (H (I (F.mapHom (A.eqToHom₁ (A.G.assoc₁ z x y))))
        (pack (F.mapCompHom (A.whiskerR (A.R x z) y)
          (A.comp₁ (A.eqToHom₁ (A.G.assoc₁ x z y).symm)
            (A.comp₁ (A.whiskerL x (A.R y z)) (A.eqToHom₁ (A.G.assoc₁ x y z)))))))
      (V (H (I (F.mapHom (A.eqToHom₁ (A.G.assoc₁ z x y))))
          (H (I (F.mapHom (A.whiskerR (A.R x z) y)))
            (pack (F.mapCompHom (A.eqToHom₁ (A.G.assoc₁ x z y).symm)
              (A.comp₁ (A.whiskerL x (A.R y z)) (A.eqToHom₁ (A.G.assoc₁ x y z)))))))
        (H (pack (mapCast F (A.G.assoc₁ z x y)))
          (H (I (F.mapHom (A.whiskerR (A.R x z) y)))
            (H (pack (mapCast F (A.G.assoc₁ x z y).symm))
              (V (pack (F.mapCompHom (A.whiskerL x (A.R y z)) (A.eqToHom₁ (A.G.assoc₁ x y z))))
                (H (I (F.mapHom (A.whiskerL x (A.R y z)))) (pack (mapCast F (A.G.assoc₁ x y z))))))))))

/-- Packed pseudofunctor compositor assembling `F(splitSecond A.R x y z)` from
`F(y ⊗ R x z)` and `F(R x y ⊗ z)` (modulo `eqToHom₁` casts). -/
abbrev mapSplitSecond {A B : BraidedGrayMonoid} (F : Pseudofunctor A.homBicat B.homBicat)
    (x y z : A.Obj) : SetC B :=
  V (pack (F.mapCompHom (A.eqToHom₁ (A.G.assoc₁ y z x).symm)
      (A.comp₁ (A.whiskerL y (A.R x z))
        (A.comp₁ (A.eqToHom₁ (A.G.assoc₁ y x z))
          (A.comp₁ (A.whiskerR (A.R x y) z) (A.eqToHom₁ (A.G.assoc₁ x y z).symm))))))
    (V (H (I (F.mapHom (A.eqToHom₁ (A.G.assoc₁ y z x).symm)))
        (pack (F.mapCompHom (A.whiskerL y (A.R x z))
          (A.comp₁ (A.eqToHom₁ (A.G.assoc₁ y x z))
            (A.comp₁ (A.whiskerR (A.R x y) z) (A.eqToHom₁ (A.G.assoc₁ x y z).symm))))))
      (V (H (I (F.mapHom (A.eqToHom₁ (A.G.assoc₁ y z x).symm)))
          (H (I (F.mapHom (A.whiskerL y (A.R x z))))
            (pack (F.mapCompHom (A.eqToHom₁ (A.G.assoc₁ y x z))
              (A.comp₁ (A.whiskerR (A.R x y) z) (A.eqToHom₁ (A.G.assoc₁ x y z).symm))))))
        (H (pack (mapCast F (A.G.assoc₁ y z x).symm))
          (H (I (F.mapHom (A.whiskerL y (A.R x z))))
            (H (pack (mapCast F (A.G.assoc₁ y x z)))
              (V (pack (F.mapCompHom (A.whiskerR (A.R x y) z) (A.eqToHom₁ (A.G.assoc₁ x y z).symm)))
                (H (I (F.mapHom (A.whiskerR (A.R x y) z))) (pack (mapCast F (A.G.assoc₁ x y z).symm)))))))))

/-- **Full Textbook Braided Monoidal Biequivalence** (Gurski 2011; Stay; Miranda):
extends `StandardBraidedMonoidalBiequiv` with the monoidal associator pentagon,
all three monoidal unit triangles, and both braided hexagon preservation laws. -/
structure FullBraidedMonoidalBiequiv (A B : FullBraidedGrayMonoid)
    extends StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid B.toBraidedGrayMonoid where
  /-- Monoidal associator pentagon for `a`. -/
  pentagon : ∀ w x y z : A.Obj,
    V (H (pack (a w x (A.tensor y z)).hom)
        (I (B.whiskerL (B.tensor (homEquiv.toFun.mapObj w) (homEquiv.toFun.mapObj x)) (t y z))))
      (V (H (I (t (A.tensor w x) (A.tensor y z))) (pack (B.G.interInv (t w x) (t y z))))
        (H (pack (a (A.tensor w x) y z).hom)
          (I (B.whiskerR (B.whiskerR (t w x) (homEquiv.toFun.mapObj y)) (homEquiv.toFun.mapObj z))))) =
    V (H (I (t w (A.tensor x (A.tensor y z)))) (L (homEquiv.toFun.mapObj w) (pack (a x y z).hom)))
      (V (H (pack (a w (A.tensor x y) z).hom)
          (I (B.whiskerR (B.whiskerL (homEquiv.toFun.mapObj w) (t x y)) (homEquiv.toFun.mapObj z))))
        (H (I (t (A.tensor (A.tensor w x) y) z)) (Rop (homEquiv.toFun.mapObj z) (pack (a w x y).hom))))

  /-- Middle monoidal unit triangle (`x ⊗ 1 ⊗ y`). -/
  tri_mid : ∀ x y : A.Obj,
    H (I (t (A.tensor x A.unit) y)) (Rop (homEquiv.toFun.mapObj y) (pack (ru x).hom)) =
    V (H (I (t x (A.tensor A.unit y))) (L (homEquiv.toFun.mapObj x) (pack (lu y).hom)))
      (H (pack (a x A.unit y).hom)
        (I (B.whiskerR (B.whiskerL (homEquiv.toFun.mapObj x) e) (homEquiv.toFun.mapObj y))))

  /-- Left monoidal unit triangle (`1 ⊗ x ⊗ y`). -/
  tri_left : ∀ x y : A.Obj,
    H (I (t (A.tensor A.unit x) y)) (Rop (homEquiv.toFun.mapObj y) (pack (lu x).hom)) =
    V (H (pack (lu (A.tensor x y)).hom) (I (B.whiskerL B.unit (t x y))))
      (V (H (I (t A.unit (A.tensor x y))) (pack (B.G.interInv e (t x y))))
        (H (pack (a A.unit x y).hom)
          (I (B.whiskerR (B.whiskerR e (homEquiv.toFun.mapObj x)) (homEquiv.toFun.mapObj y)))))

  /-- Right monoidal unit triangle (`x ⊗ y ⊗ 1`). -/
  tri_right : ∀ x y : A.Obj,
    V (H (pack (ru (A.tensor x y)).hom) (I (B.whiskerR (t x y) B.unit)))
      (H (I (t (A.tensor x y) A.unit)) (pack (B.inter (t x y) e))) =
    V (H (I (t x (A.tensor y A.unit))) (L (homEquiv.toFun.mapObj x) (pack (ru y).hom)))
      (H (pack (a x y A.unit).hom)
        (I (B.whiskerL (B.tensor (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y)) e)))

  /-- Braided hexagon 1 preservation (`b` compatible with `hex₁`). -/
  b_hex₁ : ∀ x y z : A.Obj,
    V (H (pack (homEquiv.toFun.mapHom2 (A.hex₁ x y z).hom))
        (H (I (t (A.tensor x y) z)) (I (B.whiskerR (t x y) (homEquiv.toFun.mapObj z)))))
      (V (H (pack (b (A.tensor x y) z).hom) (I (B.whiskerR (t x y) (homEquiv.toFun.mapObj z))))
        (H (I (t z (A.tensor x y))) (pack (B.move₁ (t x y) (homEquiv.toFun.mapObj z)).inv))) =
    V (H (mapSplitFirst homEquiv.toFun x y z) (pack (a x y z).inv))
      (V (H (I (homEquiv.toFun.mapHom (A.whiskerR (A.R x z) y)))
          (H (pack (l x (A.R y z)).hom) (I (B.whiskerL (homEquiv.toFun.mapObj x) (t y z)))))
        (V (H (I (homEquiv.toFun.mapHom (A.whiskerR (A.R x z) y)))
            (H (I (t x (A.tensor z y))) (L (homEquiv.toFun.mapObj x) (pack (b y z).hom))))
          (V (H (I (homEquiv.toFun.mapHom (A.whiskerR (A.R x z) y)))
              (H (pack (a x z y).hom) (I (B.whiskerL (homEquiv.toFun.mapObj x) (B.R (homEquiv.toFun.mapObj y) (homEquiv.toFun.mapObj z))))))
            (V (H (pack (r (A.R x z) y).hom)
                (H (I (B.whiskerR (t x z) (homEquiv.toFun.mapObj y)))
                  (I (B.whiskerL (homEquiv.toFun.mapObj x) (B.R (homEquiv.toFun.mapObj y) (homEquiv.toFun.mapObj z))))))
              (V (H (I (t (A.tensor z x) y))
                  (H (Rop (homEquiv.toFun.mapObj y) (pack (b x z).hom))
                    (I (B.whiskerL (homEquiv.toFun.mapObj x) (B.R (homEquiv.toFun.mapObj y) (homEquiv.toFun.mapObj z))))))
                (V (H (pack (a z x y).inv)
                    (I (B.splitFirst B.R (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y) (homEquiv.toFun.mapObj z))))
                  (H (H (I (t z (A.tensor x y))) (I (B.whiskerL (homEquiv.toFun.mapObj z) (t x y))))
                    (pack (B.hex₁ (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y) (homEquiv.toFun.mapObj z)).hom))))))))

  /-- Braided hexagon 2 preservation (`b` compatible with `hex₂`). -/
  b_hex₂ : ∀ x y z : A.Obj,
    V (H (pack (homEquiv.toFun.mapHom2 (A.hex₂ x y z).hom))
        (H (I (t x (A.tensor y z))) (I (B.whiskerL (homEquiv.toFun.mapObj x) (t y z)))))
      (V (H (pack (b x (A.tensor y z)).hom) (I (B.whiskerL (homEquiv.toFun.mapObj x) (t y z))))
        (H (I (t (A.tensor y z) x)) (pack (B.move₂ (homEquiv.toFun.mapObj x) (t y z)).inv))) =
    V (H (mapSplitSecond homEquiv.toFun x y z) (pack (a x y z).hom))
      (V (H (I (homEquiv.toFun.mapHom (A.whiskerL y (A.R x z))))
          (H (pack (r (A.R x y) z).hom) (I (B.whiskerR (t x y) (homEquiv.toFun.mapObj z)))))
        (V (H (I (homEquiv.toFun.mapHom (A.whiskerL y (A.R x z))))
            (H (I (t (A.tensor y x) z)) (Rop (homEquiv.toFun.mapObj z) (pack (b x y).hom))))
          (V (H (I (homEquiv.toFun.mapHom (A.whiskerL y (A.R x z))))
              (H (pack (a y x z).inv) (I (B.whiskerR (B.R (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y)) (homEquiv.toFun.mapObj z)))))
            (V (H (pack (l y (A.R x z)).hom)
                (H (I (B.whiskerL (homEquiv.toFun.mapObj y) (t x z)))
                  (I (B.whiskerR (B.R (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y)) (homEquiv.toFun.mapObj z)))))
              (V (H (I (t y (A.tensor z x)))
                  (H (L (homEquiv.toFun.mapObj y) (pack (b x z).hom))
                    (I (B.whiskerR (B.R (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y)) (homEquiv.toFun.mapObj z)))))
                (V (H (pack (a y z x).hom)
                    (I (B.splitSecond B.R (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y) (homEquiv.toFun.mapObj z))))
                  (H (H (I (t (A.tensor y z) x)) (I (B.whiskerR (t y z) (homEquiv.toFun.mapObj x))))
                    (pack (B.hex₂ (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y) (homEquiv.toFun.mapObj z)).hom))))))))

/-- Both orientations of a full textbook braided monoidal biequivalence on the same sharp Crans 4-tas. -/
structure FullTwoSided (D : FullBraidedGrayMonoid) (C : FullCrans4Tas) where
  out : FullBraidedMonoidalBiequiv C.toFullBraidedGrayMonoid D
  into : FullBraidedMonoidalBiequiv D C.toFullBraidedGrayMonoid
  out_eq : out.F = into.inv
  into_eq : into.F = out.inv

#print axioms FullBraidedGrayMonoid
#print axioms FullCrans4Tas
#print axioms FullBraidedMonoidalBiequiv
#print axioms FullTwoSided

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full
