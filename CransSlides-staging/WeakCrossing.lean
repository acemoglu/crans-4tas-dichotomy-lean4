import WeakLegs
import WeakImages

/-!
# The braiding of a braided Gray monoid as one crossing

A braided Gray monoid has its braiding as separate cells `move₁` and `move₂`, one for each
variable. They are the two halves of one pseudonatural adjoint equivalence `crossingOf A`.
If the braided Gray monoid is assembled from a crossing `r`, then `crossingOf` has the same
naturality cells as `r`.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Compose
open Bridge Frames Pasting Replace Tracked
open Raw (SetC V H L pack I inj pv ph pl)
set_option autoImplicit false

section Crossing
variable (A : Braided) {x x' x'' y y' y'' : A.Obj}

/-- The interchange cell of a Gray monoid. -/
def interIso (M : GrayMonoid) {x x' y y' : M.Obj} (u : M.Hom x x') (v : M.Hom y y') :
    M.homBicat.Iso2 (M.G.interSrc u v) (M.G.interTgt u v) :=
  ⟨M.inter u v, M.interInv u v, M.G.inter_inv_comp u v, M.G.inter_comp_inv u v⟩

/-- Slide two arrows through the braiding: first the second one, then the first one. -/
def crossCell (u : A.Hom x x') (v : A.Hom y y') : A.homBicat.Iso2
    (A.comp₁ (A.R x' y') (A.G.interSrc u v)) (A.comp₁ (A.G.interSrc v u) (A.R x y)) :=
  chain (postI (A.R x' y') (interIso A.toGrayMonoid u v))
    (chain (flip (A.homBicat.assoc _ _ _)) (chain (preI (A.move₂ x' v) (A.whiskerR u y))
      (chain (A.homBicat.assoc _ _ _) (chain (postI (A.whiskerR v x') (A.move₁ u y))
        (flip (A.homBicat.assoc _ _ _))))))

theorem crossCell_natural {u₁ u₂ : A.Hom x x'} {v₁ v₂ : A.Hom y y'} (α : A.Hom2 u₁ u₂)
    (β : A.Hom2 v₁ v₂) :
    A.vcomp (A.hcomp (A.hcomp (A.whiskerR2 β x') (A.whiskerL2 y α)) (A.id₂ (A.R x y)))
        (crossCell A u₁ v₁).hom =
      A.vcomp (crossCell A u₂ v₂).hom
        (A.hcomp (A.id₂ (A.R x' y')) (A.hcomp (A.whiskerR2 α y') (A.whiskerL2 x β))) := by
  slide [inter_nat α β, A.move₁_nat2 α y, A.move₂_nat2 x' β] using crossCell, interIso

theorem crossCell_id (x y : A.Obj) :
    pack (A := A.toGrayMonoid) (crossCell A (A.id₁ x) (A.id₁ y)).hom =
      I (A := A.toGrayMonoid) (A.R x y) := by
  obtain ⟨e₁, h₁⟩ := A.move₁_id x y
  obtain ⟨e₂, h₂⟩ := A.move₂_id x y
  simp only [crossCell, chain, flip, postI, preI, horizontal, ident, h₁, h₂]
  slide using interIso

/-- `move₁` of a composite, as layers. -/
theorem split₁ (g : A.Hom x' x'') (f : A.Hom x x') (y : A.Obj) :
    pack (A := A.toGrayMonoid) (A.move₁ (A.comp₁ g f) y).hom =
      V (W (Ctx.arr (M := A.toGrayMonoid) (A.whiskerL y g))
          (pack (A := A.toGrayMonoid) (A.move₁ f y).hom) Ctx.one)
        (W Ctx.one (pack (A := A.toGrayMonoid) (A.move₁ g y).hom)
          (Ctx.arr (M := A.toGrayMonoid) (A.whiskerR f y))) := by
  slide [A.move₁_comp g f y]

/-- `move₂` of a composite, as layers. -/
theorem split₂ (x : A.Obj) (g : A.Hom y' y'') (f : A.Hom y y') :
    pack (A := A.toGrayMonoid) (A.move₂ x (A.comp₁ g f)).hom =
      V (W (Ctx.arr (M := A.toGrayMonoid) (A.whiskerR g x))
          (pack (A := A.toGrayMonoid) (A.move₂ x f).hom) Ctx.one)
        (W Ctx.one (pack (A := A.toGrayMonoid) (A.move₂ x g).hom)
          (Ctx.arr (M := A.toGrayMonoid) (A.whiskerL x f))) := by
  slide [A.move₂_comp x g f]

/-- The interchange law of the two moves, as layers. -/
theorem crossed (u : A.Hom x x') (v : A.Hom y y') :
    V (W (Ctx.arr (M := A.toGrayMonoid) (A.whiskerR v x'))
          (pack (A := A.toGrayMonoid) (A.move₁ u y).hom) Ctx.one)
        (V (W Ctx.one (pack (A := A.toGrayMonoid) (A.move₂ x' v).hom)
            (Ctx.arr (M := A.toGrayMonoid) (A.whiskerR u y)))
          (W (Ctx.arr (M := A.toGrayMonoid) (A.R x' y'))
            (pack (A := A.toGrayMonoid) (A.inter u v)) Ctx.one)) =
      V (W Ctx.one (pack (A := A.toGrayMonoid) (A.interInv v u))
          (Ctx.arr (M := A.toGrayMonoid) (A.R x y)))
        (V (W (Ctx.arr (M := A.toGrayMonoid) (A.whiskerL y' u))
            (pack (A := A.toGrayMonoid) (A.move₂ x v).hom) Ctx.one)
          (W Ctx.one (pack (A := A.toGrayMonoid) (A.move₁ u y').hom)
            (Ctx.arr (M := A.toGrayMonoid) (A.whiskerL x v)))) := by
  slide_rw [A.move_interchange u v]

theorem crossCell_comp (g : A.Hom x' x'') (f : A.Hom x x') (g' : A.Hom y' y'') (f' : A.Hom y y') :
    V (pack (A := A.toGrayMonoid) (crossCell A (A.comp₁ g f) (A.comp₁ g' f')).hom)
        (W (Ctx.arr (M := A.toGrayMonoid) (A.R x'' y''))
          (pack (A := A.toGrayMonoid) (A.G.compMapCompHom g f g' f')) Ctx.one) =
      V (W Ctx.one (pack (A := A.toGrayMonoid) (A.G.compMapCompHom g' f' g f))
          (Ctx.arr (M := A.toGrayMonoid) (A.R x y)))
        (V (W (Ctx.arr (M := A.toGrayMonoid) (A.G.interSrc g' g))
            (pack (A := A.toGrayMonoid) (crossCell A f f').hom) Ctx.one)
          (W Ctx.one (pack (A := A.toGrayMonoid) (crossCell A g g').hom)
            (Ctx.arr (M := A.toGrayMonoid) (A.G.interSrc f f')))) := by
  slide_rw [split₁ A g f y, split₂ A x'' g' f', crossed A g f'] using crossCell, interIso

/-- The braiding of a braided Gray monoid as a pseudonatural transformation. -/
def crossTrans : PseudonaturalTrans (tensor A.toGrayMonoid) (swap (tensor A.toGrayMonoid)) where
  app a := A.R a.1 a.2
  natHom f := (crossCell A f.1 f.2).hom
  natInv f := (crossCell A f.1 f.2).inv
  nat_inv_hom f := (crossCell A f.1 f.2).inv_hom
  nat_hom_inv f := (crossCell A f.1 f.2).hom_inv
  nat_naturality u := crossCell_natural A u.1 u.2
  nat_id a := by
    change A.vcomp (A.hcomp (A.eqToHom₂ (A.G.compMap_id_eq (a := A.o) (b := A.o) (c := A.o) a.2 a.1))
        (A.id₂ (A.R a.1 a.2))) (A.vcomp (A.eqToHom₂ (A.hom2Cat.id_comp₁ (A.R a.1 a.2)).symm)
          (A.eqToHom₂ (A.hom2Cat.comp₁_id (A.R a.1 a.2)))) =
      A.vcomp (crossCell A (A.id₁ a.1) (A.id₁ a.2)).hom
        (A.hcomp (A.id₂ (A.R a.1 a.2)) (A.eqToHom₂ (A.G.compMap_id_eq (a := A.o) (b := A.o) (c := A.o) a.1 a.2)))
    slide [crossCell_id A a.1 a.2]
  nat_comp {a b c} g f := by
    change A.vcomp (crossCell A (A.comp₁ g.1 f.1) (A.comp₁ g.2 f.2)).hom
        (A.hcomp (A.id₂ (A.R c.1 c.2)) (A.G.compMapCompHom g.1 f.1 g.2 f.2)) =
      A.vcomp (A.hcomp (A.G.compMapCompHom g.2 f.2 g.1 f.1) (A.id₂ (A.R a.1 a.2)))
        (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
          (A.vcomp (A.hcomp (A.id₂ (A.G.interSrc g.2 g.1)) (crossCell A f.1 f.2).hom)
            (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _))
              (A.vcomp (A.hcomp (crossCell A g.1 g.2).hom (A.id₂ (A.G.interSrc f.1 f.2)))
                (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)))))
    slide [crossCell_comp A g.1 f.1 g.2 f.2]

/-- An invertible 2-cell of a strict 2-category, seen in the bicategory. -/
def seen {K : Strict2Cat} {a b : K.Obj} {f g : K.Hom a b} (i : K.Iso2 f g) :
    (Bicategory.ofStrict2Cat K).Iso2 f g := ⟨i.hom, i.inv, i.inv_hom, i.hom_inv⟩

/-- **The braiding as one pseudonatural adjoint equivalence.** -/
def crossingOf : Crossing (tensor A.toGrayMonoid) :=
  psNatAdjointEquivOfPointwise (crossTrans A) (fun a => adjointify
    ⟨A.S a.1 a.2, seen (A.cup a.1 a.2), flip (seen (A.capInv a.1 a.2))⟩)

theorem crossingOf_app (x y : A.Obj) : (crossingOf A).toFun.app (x, y) = A.R x y := rfl
end Crossing

section Assemble
variable {A : GrayMonoid} (r : Crossing (tensor A)) (b : Blocks r) {x x' y y' : A.Obj}

/-- The naturality cell of a braiding is its two halves with the interchange cell. -/
theorem natHom_split (u : A.Hom x x') (v : A.Hom y y') :
    pack (A := A) (Raw.N r u v) =
      V (H (I (A.whiskerR v x')) (pack (Raw.m₁ r u y).hom))
        (V (H (pack (Raw.m₂ r x' v).hom) (I (A.whiskerR u y)))
          (H (I (Raw.R r x' y')) (pack (A.inter u v)))) := by
  have k := Raw.paste r (A.id₁ x') u v (A.id₁ y)
  erw [Raw.lclean _ (Raw.muL _ _ _ _ (Raw.unitL y (A.id₁ x')))] at k
  erw [Raw.repl r (Raw.idL _) (Raw.idR _), Raw.muCross, Raw.body_image, Raw.rightS, Raw.rightS,
    Raw.va] at k
  rw [Raw.see₁, Raw.see₂]
  exact k

/-- Three cells around a braiding, as layers. -/
theorem around {p₀ p₁ e₁ p₂ q₀ q₁ q₂ : A.Obj} {d : A.Hom p₀ p₁} {c : A.Hom p₁ p₂}
    {e : A.Hom p₀ e₁} {k : A.Hom e₁ p₂} {m : A.Hom q₀ q₁} {n : A.Hom q₁ q₂} {R₀ : A.Hom p₀ q₀}
    {R₁ : A.Hom e₁ q₁} {R₂ : A.Hom p₂ q₂}
    (i : A.homBicat.Iso2 (A.comp₁ c d) (A.comp₁ k e))
    (m₂ : A.homBicat.Iso2 (A.comp₁ R₂ k) (A.comp₁ n R₁))
    (m₁ : A.homBicat.Iso2 (A.comp₁ R₁ e) (A.comp₁ m R₀)) :
    pack (A := A) (chain (postI R₂ i) (chain (flip (A.homBicat.assoc R₂ k e))
        (chain (preI m₂ e) (chain (A.homBicat.assoc n R₁ e) (chain (postI n m₁)
          (flip (A.homBicat.assoc n m R₀))))))).hom =
      V (H (I n) (pack m₁.hom)) (V (H (pack m₂.hom) (I e)) (H (I R₂) (pack i.hom))) := by
  slide

/-- The crossing cells of an assembled braiding are the given naturality cells. -/
theorem crossCell_assemble (u : A.Hom x x') (v : A.Hom y y') :
    (crossCell (assemble r b) u v).hom = r.toFun.natHom (a := (x, y)) (b := (x', y')) (u, v) := by
  refine inj (A := A) ?_
  exact (around (interIso A u v) (Raw.m₂ r x' v) (Raw.m₁ r u y)).trans (natHom_split r u v).symm

/-- A braiding comparison into a crossing is one into the assembled braided Gray monoid. -/
def intoAssembled {B : Bicategory} {T : Bin B} {F : Pseudofunctor B A.homBicat} {s : Crossing T}
    {χ : Compare T (tensor A) F} (β : Braiding s r χ) :
    Braiding s (crossingOf (assemble r b)) χ :=
  ofIso (fun a => ⟨β.hom.app a, β.inv.app a, β.inv_hom a, β.hom_inv a⟩) (fun {a c} f =>
    (congrArg (fun w : A.Hom2 (A.comp₁ (r.toFun.app (F.mapObj c.1, F.mapObj c.2))
          (A.G.interSrc (F.mapHom f.1) (F.mapHom f.2)))
        (A.comp₁ (A.G.interSrc (F.mapHom f.2) (F.mapHom f.1))
          (r.toFun.app (F.mapObj a.1, F.mapObj a.2))) =>
      A.homBicat.vcomp (A.homBicat.hcomp (A.homBicat.id₂ _) (β.hom.app a))
        (A.homBicat.vcomp (A.homBicat.assocHom _ _ _)
          (A.homBicat.vcomp (A.homBicat.hcomp ((swapped χ.toFun).natHom f) (A.homBicat.id₂ _))
            (A.homBicat.vcomp (A.homBicat.assocInv _ _ _)
              (A.homBicat.vcomp (A.homBicat.hcomp (A.homBicat.id₂ _) w)
                (A.homBicat.assocHom _ _ _))))))
      (crossCell_assemble r b (F.mapHom f.1) (F.mapHom f.2))).trans (β.hom.naturality f))
end Assemble

#print axioms crossingOf
#print axioms crossCell_assemble
#print axioms intoAssembled
end TriDHTT.CransPowers.Adjoint.Transport.Compose
