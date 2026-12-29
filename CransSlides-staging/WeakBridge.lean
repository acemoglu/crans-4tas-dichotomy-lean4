import WeakBraiding

/-! Conversions for the strict target, and the comparison with a weak source.
The weak comparison has the same cells as Bridge. The six higher
preservation laws are added in WeakFullAxioms. -/
namespace TriDHTT.CransPowers.Adjoint
open Bridge
set_option autoImplicit false

def transportIso (M : GrayMonoid) {x y : M.Obj} {f g : M.Hom x y}
    (e : f = g) : M.hom2Cat.Iso2 f g where
  hom := M.eqToHom₂ e
  inv := M.eqToHom₂ e.symm
  inv_hom := by cases e; exact M.hom2Cat.id_vcomp _
  hom_inv := by cases e; exact M.hom2Cat.id_vcomp _

theorem transportTriangle (M : GrayMonoid) {x y : M.Obj} (f : M.Hom x y) (g : M.Hom y x)
    (a : M.id₁ x = M.comp₁ g f) (b : M.id₁ y = M.comp₁ f g) :
    Zigzag M f g (transportIso M a) (transportIso M b) := by
  refine (M.hom2Cat.hcomp_eqToHom₂ b (Eq.refl f)).trans ?_
  symm
  refine (congrArg (M.vcomp _) (congrArg (fun z => M.vcomp z _)
    (M.hom2Cat.hcomp_eqToHom₂ (Eq.refl f) a))).trans ?_
  exact (congrArg (M.vcomp _) (M.hom2Cat.eqToHom₂_trans _ _)).trans
    (M.hom2Cat.eqToHom₂_trans _ _)

abbrev weaken (A : BraidedGrayMonoid) : Braided where
  toGrayMonoid := A.toGrayMonoid
  R := A.R
  S := A.S
  cup x y := transportIso _ (A.R_inv x y).symm
  capInv x y := transportIso _ (A.R_rev x y).symm
  triangleR _ _ := transportTriangle _ _ _ _ _
  triangleS _ _ := transportTriangle _ _ _ _ _
  move₁ := A.move₁
  move₂ := A.move₂
  hex₁ := A.hex₁
  hex₂ := A.hex₂
  R_unitL := A.R_unitL
  R_unitR := A.R_unitR
  move₁_nat2 := A.move₁_nat2
  move₂_nat2 := A.move₂_nat2
  move₁_id := A.move₁_id
  move₂_id := A.move₂_id
  move₁_comp := A.move₁_comp
  move₂_comp := A.move₂_comp
  move_interchange := A.move_interchange

section MonoidalBiequiv
variable {A B : Braided}
structure Comparison (A B : Braided) where
  /-- Two-sided local biequivalence on hom-bicategories `A.homBicat ≃ B.homBicat`. -/
  homEquiv : Biequivalence A.homBicat B.homBicat

  -- Tensorator 1-cells and internal equivalence data in `B`
  t : ∀ x y : A.Obj,
    B.Hom (B.tensor (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y))
      (homEquiv.toFun.mapObj (A.tensor x y))
  tInv : ∀ x y : A.Obj,
    B.Hom (homEquiv.toFun.mapObj (A.tensor x y))
      (B.tensor (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y))
  tUnit : ∀ x y : A.Obj,
    B.homBicat.Iso2 (B.id₁ _) (B.comp₁ (tInv x y) (t x y))
  tCounit : ∀ x y : A.Obj,
    B.homBicat.Iso2 (B.comp₁ (t x y) (tInv x y)) (B.id₁ _)

  -- Invertible cubical naturality 2-cells in `B`
  l : ∀ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y'),
    B.homBicat.Iso2
      (B.comp₁ (t x y') (B.whiskerL (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapHom v)))
      (B.comp₁ (homEquiv.toFun.mapHom (A.whiskerL x v)) (t x y))
  r : ∀ {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj),
    B.homBicat.Iso2
      (B.comp₁ (t x' y) (B.whiskerR (homEquiv.toFun.mapHom u) (homEquiv.toFun.mapObj y)))
      (B.comp₁ (homEquiv.toFun.mapHom (A.whiskerR u y)) (t x y))

  -- Cubical interchange law in `B.homBicat`
  swap : ∀ {x x' y y' : A.Obj} (u : A.Hom x x') (v : A.Hom y y'),
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.inter u v)) (t x y))
      (B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.whiskerR u y') (A.whiskerL x v)) (t x y))
        (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
          (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.whiskerR u y')) (l x v).hom)
            (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
              (B.vcomp (B.whiskerR₁ (r u y').hom (B.whiskerL (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapHom v)))
                (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))) =
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.whiskerL x' v) (A.whiskerR u y)) (t x y))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.whiskerL x' v)) (r u y).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (l x' v).hom (B.whiskerR (homEquiv.toFun.mapHom u) (homEquiv.toFun.mapObj y)))
              (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
                (B.whiskerL₁ (t x' y') (B.inter (homEquiv.toFun.mapHom u) (homEquiv.toFun.mapHom v))))))))

  -- 2-cell naturality of `l` and `r`
  cellsL : ∀ (x : A.Obj) {y y' : A.Obj} {v₁ v₂ : A.Hom y y'} (α : A.Hom2 v₁ v₂),
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.whiskerL2 x α)) (t x y)) (l x v₁).hom =
      B.vcomp (l x v₂).hom (B.whiskerL₁ (t x y') (B.whiskerL2 (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapHom2 α)))
  cellsR : ∀ {x x' : A.Obj} {u₁ u₂ : A.Hom x x'} (β : A.Hom2 u₁ u₂) (y : A.Obj),
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.whiskerR2 β y)) (t x y)) (r u₁ y).hom =
      B.vcomp (r u₂ y).hom (B.whiskerL₁ (t x' y) (B.whiskerR2 (homEquiv.toFun.mapHom2 β) (homEquiv.toFun.mapObj y)))

  -- Identity preservation of `l` and `r`
  idL : ∀ x y : A.Obj,
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.eqToHom₂ (A.G.whiskerL₂_id x y))) (t x y))
      (B.vcomp (l x (A.id₁ y)).hom
        (B.whiskerL₁ (t x y)
          (B.vcomp (B.whiskerL2 (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapIdHom y))
            (B.eqToHom₂ (B.G.whiskerL₂_id (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y)).symm)))) =
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapIdHom (A.tensor x y)) (t x y))
      (B.eqToHom₂ ((B.hom2Cat.comp₁_id _).trans (B.hom2Cat.id_comp₁ _).symm))
  idR : ∀ x y : A.Obj,
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.eqToHom₂ (A.G.whiskerR₂_id x y))) (t x y))
      (B.vcomp (r (A.id₁ x) y).hom
        (B.whiskerL₁ (t x y)
          (B.vcomp (B.whiskerR2 (homEquiv.toFun.mapIdHom x) (homEquiv.toFun.mapObj y))
            (B.eqToHom₂ (B.G.whiskerR₂_id (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y)).symm)))) =
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapIdHom (A.tensor x y)) (t x y))
      (B.eqToHom₂ ((B.hom2Cat.comp₁_id _).trans (B.hom2Cat.id_comp₁ _).symm))

  -- Composition preservation of `l` and `r`
  compL : ∀ (x : A.Obj) {a b d : A.Obj} (g : A.Hom b d) (f : A.Hom a b),
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.eqToHom₂ (A.G.whiskerL₂_comp x g f))) (t x a))
      (B.vcomp (l x (A.comp₁ g f)).hom
        (B.vcomp (B.whiskerL₁ (t x d) (B.whiskerL2 (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapCompHom g f)))
          (B.whiskerL₁ (t x d) (B.eqToHom₂ (B.G.whiskerL₂_comp (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapHom g) (homEquiv.toFun.mapHom f)).symm)))) =
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.whiskerL x g) (A.whiskerL x f)) (t x a))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.whiskerL x g)) (l x f).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (l x g).hom (B.whiskerL (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapHom f)))
              (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))
  compR : ∀ {a b d : A.Obj} (g : A.Hom b d) (f : A.Hom a b) (x : A.Obj),
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.eqToHom₂ (A.G.whiskerR₂_comp g f x))) (t a x))
      (B.vcomp (r (A.comp₁ g f) x).hom
        (B.vcomp (B.whiskerL₁ (t d x) (B.whiskerR2 (homEquiv.toFun.mapCompHom g f) (homEquiv.toFun.mapObj x)))
          (B.whiskerL₁ (t d x) (B.eqToHom₂ (B.G.whiskerR₂_comp (homEquiv.toFun.mapHom g) (homEquiv.toFun.mapHom f) (homEquiv.toFun.mapObj x)).symm)))) =
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.whiskerR g x) (A.whiskerR f x)) (t a x))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.whiskerR g x)) (r f x).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (r g x).hom (B.whiskerR (homEquiv.toFun.mapHom f) (homEquiv.toFun.mapObj x)))
              (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))

  -- Unit equivalence in `B`
  e : B.Hom B.unit (homEquiv.toFun.mapObj A.unit)
  eInv : B.Hom (homEquiv.toFun.mapObj A.unit) B.unit
  eUnit : B.homBicat.Iso2 (B.id₁ B.unit) (B.comp₁ eInv e)
  eCounit : B.homBicat.Iso2 (B.comp₁ e eInv) (B.id₁ (homEquiv.toFun.mapObj A.unit))

  -- Associator and unitor invertible modifications in `B`
  a : ∀ x y z : A.Obj,
    B.homBicat.Iso2
      (B.comp₁ (t (A.tensor x y) z) (B.whiskerR (t x y) (homEquiv.toFun.mapObj z)))
      (B.comp₁ (B.eqToHom₁ (congrArg homEquiv.toFun.mapObj (A.G.assoc₁ x y z).symm))
        (B.comp₁ (t x (A.tensor y z))
          (B.comp₁ (B.whiskerL (homEquiv.toFun.mapObj x) (t y z))
            (B.eqToHom₁ (B.G.assoc₁ (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y) (homEquiv.toFun.mapObj z))))))
  lu : ∀ x : A.Obj,
    B.homBicat.Iso2
      (B.comp₁ (t A.unit x) (B.whiskerR e (homEquiv.toFun.mapObj x)))
      (B.comp₁ (B.eqToHom₁ (congrArg homEquiv.toFun.mapObj (A.G.id_comp₁ x).symm))
        (B.eqToHom₁ (B.G.id_comp₁ (homEquiv.toFun.mapObj x))))
  ru : ∀ x : A.Obj,
    B.homBicat.Iso2
      (B.comp₁ (t x A.unit) (B.whiskerL (homEquiv.toFun.mapObj x) e))
      (B.comp₁ (B.eqToHom₁ (congrArg homEquiv.toFun.mapObj (A.G.comp₁_id x).symm))
        (B.eqToHom₁ (B.G.comp₁_id (homEquiv.toFun.mapObj x))))

  -- Invertible braiding comparison modification in `B`
  b : ∀ x y : A.Obj,
    B.homBicat.Iso2
      (B.comp₁ (t y x) (B.R (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y)))
      (B.comp₁ (homEquiv.toFun.mapHom (A.R x y)) (t x y))

  -- Braided naturality of `b` with respect to `move₁` and `move₂`
  b_move₁ : ∀ {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj),
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.move₁ u y).hom) (t x y))
      (B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.R x' y) (A.whiskerR u y)) (t x y))
        (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
          (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.R x' y)) (r u y).hom)
            (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
              (B.vcomp (B.whiskerR₁ (b x' y).hom (B.whiskerR (homEquiv.toFun.mapHom u) (homEquiv.toFun.mapObj y)))
                (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))) =
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.whiskerL y u) (A.R x y)) (t x y))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.whiskerL y u)) (b x y).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (l y u).hom (B.R (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y)))
              (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
                (B.whiskerL₁ (t y x') (B.move₁ (homEquiv.toFun.mapHom u) (homEquiv.toFun.mapObj y)).hom))))))
  b_move₂ : ∀ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y'),
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapHom2 (A.move₂ x v).hom) (t x y))
      (B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.R x y') (A.whiskerL x v)) (t x y))
        (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
          (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.R x y')) (l x v).hom)
            (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
              (B.vcomp (B.whiskerR₁ (b x y').hom (B.whiskerL (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapHom v)))
                (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))) =
    B.vcomp (B.whiskerR₁ (homEquiv.toFun.mapCompHom (A.whiskerR v x) (A.R x y)) (t x y))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ (homEquiv.toFun.mapHom (A.whiskerR v x)) (b x y).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (r v x).hom (B.R (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapObj y)))
              (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
                (B.whiskerL₁ (t y' x) (B.move₂ (homEquiv.toFun.mapObj x) (homEquiv.toFun.mapHom v)).hom))))))

namespace Comparison
variable (E : Comparison A B)

abbrev F : Pseudofunctor A.homBicat B.homBicat := E.homEquiv.toFun
abbrev inv : Pseudofunctor B.homBicat A.homBicat := E.homEquiv.invFun
end Comparison
end MonoidalBiequiv

end TriDHTT.CransPowers.Adjoint
