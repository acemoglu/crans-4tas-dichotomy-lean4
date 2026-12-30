import WeakTracked
import WeakResolution

/-!
# The two coherence laws of a trihomomorphism, at one object

`Lawful χ A π o` lists the naturality law of `ω` and the associativity coherence law
of a trihomomorphism, restricted to one object and written as pastings in the Gray
monoid of the target. `lawful` proves both for every triequivalence into a Gray
category from the fields `ω_nat` and `trihom_assoc_coh`.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Tracked
open Bridge Pasting Frames Replace
open Raw (SetC Box V H L pack I inj pv ph pl)
set_option autoImplicit false

section Data
variable {B : Bicategory}

/-- The type of an associator equivalence for a tensor, as in a GPS tricategory. -/
abbrev Assoc3 (T : Bin B) :=
  PseudonaturalAdjointEquiv (T.comp (T.prod (Pseudofunctor.id B)))
    (T.comp (((Pseudofunctor.id B).prod T).comp (Pseudofunctor.prodAssoc B B B)))

variable {T : Bin B}

/-- The components of an associator equivalence. -/
abbrev Assoc3.fam (A : Assoc3 T) : Associator T where
  to x y z := A.toFun.app ((x, y), z)
  adj x y z := point A ((x, y), z)

/-- Naturality of the associator. -/
abbrev aNat (A : Assoc3 T) {h₁ h₂ g₁ g₂ f₁ f₂ : B.Obj} (u : B.Hom h₁ h₂) (v : B.Hom g₁ g₂)
    (w : B.Hom f₁ f₂) :
    B.Hom2 (B.comp₁ (A.fam.to h₂ g₂ f₂) (act T (act T u v) w))
      (B.comp₁ (act T u (act T v w)) (A.fam.to h₁ g₁ f₁)) :=
  A.toFun.natHom (a := ((h₁, g₁), f₁)) (b := ((h₂, g₂), f₂)) ((u, v), w)

abbrev pentS (A : Assoc3 T) (k h g f : B.Obj) :=
  B.comp₁ (act T (B.id₁ k) (A.fam.to h g f))
    (B.comp₁ (A.fam.to k (mul T h g) f) (act T (A.fam.to k h g) (B.id₁ f)))
abbrev pentT (A : Assoc3 T) (k h g f : B.Obj) :=
  B.comp₁ (A.fam.to k h (mul T g f)) (A.fam.to (mul T k h) g f)

/-- A pentagonator for an associator equivalence. -/
abbrev Pentagon (A : Assoc3 T) := ∀ k h g f : B.Obj, B.Iso2 (pentS A k h g f) (pentT A k h g f)
end Data

section Laws
variable {B : Bicategory} {T : Bin B} {M : GrayMonoid} {F : Pseudofunctor B M.homBicat}

/-- The compositor of a pseudofunctor into `M`, as a cell of `M`. -/
abbrev fc (F : Pseudofunctor B M.homBicat) {a b c : B.Obj} (g : B.Hom b c) (f : B.Hom a b) :
    M.Hom2 (M.comp₁ (F.mapHom g) (F.mapHom f)) (F.mapHom (B.comp₁ g f)) := F.mapCompHom g f
abbrev fcInv (F : Pseudofunctor B M.homBicat) {a b c : B.Obj} (g : B.Hom b c) (f : B.Hom a b) :
    M.Hom2 (F.mapHom (B.comp₁ g f)) (M.comp₁ (F.mapHom g) (F.mapHom f)) := F.mapCompInv g f
abbrev f₂ (F : Pseudofunctor B M.homBicat) {a b : B.Obj} {f g : B.Hom a b} (k : B.Hom2 f g) :
    M.Hom2 (F.mapHom f) (F.mapHom g) := F.mapHom2 k

variable (χ : Compare T (tensor M) F)
/-- Naturality of the tensor comparison. -/
abbrev jn {a b c d : B.Obj} (p : B.Hom a b) (q : B.Hom c d) :
    M.Hom2 (M.comp₁ (joiner χ b d) (act (tensor M) (F.mapHom p) (F.mapHom q)))
      (M.comp₁ (F.mapHom (act T p q)) (joiner χ a c)) :=
  χ.toFun.natHom (a := (a, c)) (b := (b, d)) (p, q)
abbrev jnInv {a b c d : B.Obj} (p : B.Hom a b) (q : B.Hom c d) :
    M.Hom2 (M.comp₁ (F.mapHom (act T p q)) (joiner χ a c))
      (M.comp₁ (joiner χ b d) (act (tensor M) (F.mapHom p) (F.mapHom q))) :=
  χ.toFun.natInv (a := (a, c)) (b := (b, d)) (p, q)
abbrev jj (a b : B.Obj) : M.Hom (M.tensor (F.mapObj a) (F.mapObj b)) (F.mapObj (mul T a b)) :=
  joiner χ a b
abbrev om {A : Assoc3 T} (o : Omega χ A.fam) (h g f : B.Obj) :
    M.Hom2 (M.comp₁ (F.mapHom (A.fam.to h g f)) (stageL χ h g f))
      (M.comp₁ (jj χ h (mul T g f)) (M.comp₁ (act (tensor M) (M.id₁ (F.mapObj h)) (jj χ g f))
        (assocM M (F.mapObj h) (F.mapObj g) (F.mapObj f)))) := (o h g f).hom

scoped notation "⟦" f "⟧" => Ctx.arr f

/-- The pasting that slides three 1-cells past the source of `ω`. -/
def natS (A : Assoc3 T) {h₁ h₂ g₁ g₂ f₁ f₂ : B.Obj} (u : B.Hom h₁ h₂) (v : B.Hom g₁ g₂)
    (w : B.Hom f₁ f₂) : SetC M :=
  V (W Ctx.one (pack (fcInv F (act T u (act T v w)) (A.fam.to h₁ g₁ f₁)))
      (⟦jj χ (mul T h₁ g₁) f₁⟧ ⋄ ⟦M.whiskerR (jj χ h₁ g₁) (F.mapObj f₁)⟧))
    (V (W Ctx.one (pack (Tracked.f₂ F (aNat A u v w)))
        (⟦jj χ (mul T h₁ g₁) f₁⟧ ⋄ ⟦M.whiskerR (jj χ h₁ g₁) (F.mapObj f₁)⟧))
      (V (W Ctx.one (pack (fc F (A.fam.to h₂ g₂ f₂) (act T (act T u v) w)))
          (⟦jj χ (mul T h₁ g₁) f₁⟧ ⋄ ⟦M.whiskerR (jj χ h₁ g₁) (F.mapObj f₁)⟧))
        (V (W ⟦(F.mapHom (A.fam.to h₂ g₂ f₂) : M.Hom _ _)⟧ (pack (jn χ (act T u v) w))
            ⟦M.whiskerR (jj χ h₁ g₁) (F.mapObj f₁)⟧)
          (V (W (⟦(F.mapHom (A.fam.to h₂ g₂ f₂) : M.Hom _ _)⟧ ⋄ ⟦jj χ (mul T h₂ g₂) f₂⟧ ⋄
                ⟦M.whiskerR (F.mapHom (act T u v)) (F.mapObj f₂)⟧)
              (pack (M.inter (jj χ h₁ g₁) (F.mapHom w))) Ctx.one)
            (W (⟦(F.mapHom (A.fam.to h₂ g₂ f₂) : M.Hom _ _)⟧ ⋄ ⟦jj χ (mul T h₂ g₂) f₂⟧)
              (pack (M.whiskerR2 (jn χ u v) (F.mapObj f₂)))
              ⟦M.whiskerL (F.mapObj h₁) (M.whiskerL (F.mapObj g₁) (F.mapHom w))⟧)))))

/-- The pasting that slides three 1-cells past the target of `ω`. -/
def natT {h₁ h₂ g₁ g₂ f₁ f₂ : B.Obj} (u : B.Hom h₁ h₂) (v : B.Hom g₁ g₂)
    (w : B.Hom f₁ f₂) : SetC M :=
  V (W Ctx.one (pack (jn χ u (act T v w))) ⟦M.whiskerL (F.mapObj h₁) (jj χ g₁ f₁)⟧)
    (V (W (⟦jj χ h₂ (mul T g₂ f₂)⟧ ⋄ ⟦M.whiskerR (F.mapHom u) (F.mapObj (mul T g₂ f₂))⟧)
        (pack (M.whiskerL2 (F.mapObj h₁) (jn χ v w))) Ctx.one)
      (W ⟦jj χ h₂ (mul T g₂ f₂)⟧ (pack (M.interInv (F.mapHom u) (jj χ g₂ f₂)))
        (⟦M.whiskerL (F.mapObj h₁) (M.whiskerR (F.mapHom v) (F.mapObj f₂))⟧ ⋄
          ⟦M.whiskerL (F.mapObj h₁) (M.whiskerL (F.mapObj g₁) (F.mapHom w))⟧)))

/-- The first side of the associativity coherence law. -/
def pentL (A : Assoc3 T) (π : Pentagon A) (o : Omega χ A.fam) (k h g f : B.Obj) : SetC M :=
  V (W Ctx.one (pack (om χ o k h (mul T g f)))
      ⟦M.whiskerL (F.mapObj k) (M.whiskerL (F.mapObj h) (jj χ g f))⟧)
    (V (W (⟦(F.mapHom (A.fam.to k h (mul T g f)) : M.Hom _ _)⟧ ⋄ ⟦jj χ (mul T k h) (mul T g f)⟧)
        (pack (M.interInv (jj χ k h) (jj χ g f))) Ctx.one)
      (V (W ⟦(F.mapHom (A.fam.to k h (mul T g f)) : M.Hom _ _)⟧ (pack (om χ o (mul T k h) g f))
          ⟦M.whiskerR (M.whiskerR (jj χ k h) (F.mapObj g)) (F.mapObj f)⟧)
        (V (W Ctx.one (pack (fcInv F (A.fam.to k h (mul T g f)) (A.fam.to (mul T k h) g f)))
            (⟦jj χ (mul T (mul T k h) g) f⟧ ⋄ ⟦M.whiskerR (jj χ (mul T k h) g) (F.mapObj f)⟧ ⋄
              ⟦M.whiskerR (M.whiskerR (jj χ k h) (F.mapObj g)) (F.mapObj f)⟧))
          (W Ctx.one (pack (Tracked.f₂ F (π k h g f).hom))
            (⟦jj χ (mul T (mul T k h) g) f⟧ ⋄ ⟦M.whiskerR (jj χ (mul T k h) g) (F.mapObj f)⟧ ⋄
              ⟦M.whiskerR (M.whiskerR (jj χ k h) (F.mapObj g)) (F.mapObj f)⟧)))))

/-- The second side of the associativity coherence law. -/
def pentR (A : Assoc3 T) (o : Omega χ A.fam) (k h g f : B.Obj) : SetC M :=
  V (W ⟦jj χ k (mul T h (mul T g f))⟧ (pack (M.whiskerL2 (F.mapObj k) (om χ o h g f))) Ctx.one)
    (V (W ⟦jj χ k (mul T h (mul T g f))⟧
        (pack (M.whiskerR2 (F.mapIdInv k : M.Hom2 _ _) (F.mapObj (mul T h (mul T g f)))))
        (⟦M.whiskerL (F.mapObj k) (F.mapHom (A.fam.to h g f))⟧ ⋄
          ⟦M.whiskerL (F.mapObj k) (jj χ (mul T h g) f)⟧ ⋄
          ⟦M.whiskerL (F.mapObj k) (M.whiskerR (jj χ h g) (F.mapObj f))⟧))
      (V (W Ctx.one (pack (jnInv χ (B.id₁ k) (A.fam.to h g f)))
          (⟦M.whiskerL (F.mapObj k) (jj χ (mul T h g) f)⟧ ⋄
            ⟦M.whiskerL (F.mapObj k) (M.whiskerR (jj χ h g) (F.mapObj f))⟧))
        (V (W ⟦(F.mapHom (act T (B.id₁ k) (A.fam.to h g f)) : M.Hom _ _)⟧
            (pack (om χ o k (mul T h g) f))
            ⟦M.whiskerL (F.mapObj k) (M.whiskerR (jj χ h g) (F.mapObj f))⟧)
          (V (W (⟦(F.mapHom (act T (B.id₁ k) (A.fam.to h g f)) : M.Hom _ _)⟧ ⋄
                ⟦(F.mapHom (A.fam.to k (mul T h g) f) : M.Hom _ _)⟧ ⋄
                ⟦jj χ (mul T k (mul T h g)) f⟧)
              (pack (M.whiskerR2 (om χ o k h g) (F.mapObj f))) Ctx.one)
            (V (W (⟦(F.mapHom (act T (B.id₁ k) (A.fam.to h g f)) : M.Hom _ _)⟧ ⋄
                  ⟦(F.mapHom (A.fam.to k (mul T h g) f) : M.Hom _ _)⟧ ⋄
                  ⟦jj χ (mul T k (mul T h g)) f⟧ ⋄
                  ⟦M.whiskerR (F.mapHom (A.fam.to k h g)) (F.mapObj f)⟧)
                (pack (M.whiskerL2 (F.mapObj (mul T (mul T k h) g)) (F.mapIdInv f : M.Hom2 _ _)))
                (⟦M.whiskerR (jj χ (mul T k h) g) (F.mapObj f)⟧ ⋄
                  ⟦M.whiskerR (M.whiskerR (jj χ k h) (F.mapObj g)) (F.mapObj f)⟧))
              (V (W (⟦(F.mapHom (act T (B.id₁ k) (A.fam.to h g f)) : M.Hom _ _)⟧ ⋄
                    ⟦(F.mapHom (A.fam.to k (mul T h g) f) : M.Hom _ _)⟧)
                  (pack (jnInv χ (A.fam.to k h g) (B.id₁ f)))
                  (⟦M.whiskerR (jj χ (mul T k h) g) (F.mapObj f)⟧ ⋄
                    ⟦M.whiskerR (M.whiskerR (jj χ k h) (F.mapObj g)) (F.mapObj f)⟧))
                (V (W ⟦(F.mapHom (act T (B.id₁ k) (A.fam.to h g f)) : M.Hom _ _)⟧
                    (pack (fcInv F (A.fam.to k (mul T h g) f) (act T (A.fam.to k h g) (B.id₁ f))))
                    (⟦jj χ (mul T (mul T k h) g) f⟧ ⋄
                      ⟦M.whiskerR (jj χ (mul T k h) g) (F.mapObj f)⟧ ⋄
                      ⟦M.whiskerR (M.whiskerR (jj χ k h) (F.mapObj g)) (F.mapObj f)⟧))
                  (W Ctx.one
                    (pack (fcInv F (act T (B.id₁ k) (A.fam.to h g f))
                      (B.comp₁ (A.fam.to k (mul T h g) f) (act T (A.fam.to k h g) (B.id₁ f)))))
                    (⟦jj χ (mul T (mul T k h) g) f⟧ ⋄
                      ⟦M.whiskerR (jj χ (mul T k h) g) (F.mapObj f)⟧ ⋄
                      ⟦M.whiskerR (M.whiskerR (jj χ k h) (F.mapObj g)) (F.mapObj f)⟧)))))))))

/-- The naturality and coherence laws of `ω`, at one object. -/
structure Lawful (A : Assoc3 T) (π : Pentagon A) (o : Omega χ A.fam) : Prop where
  nat : ∀ {h₁ h₂ g₁ g₂ f₁ f₂ : B.Obj} (u : B.Hom h₁ h₂) (v : B.Hom g₁ g₂) (w : B.Hom f₁ f₂),
    V (W ⟦(F.mapHom (act T u (act T v w)) : M.Hom _ _)⟧ (pack (om χ o h₁ g₁ f₁)) Ctx.one)
        (natS χ A u v w) =
      V (natT χ u v w) (W Ctx.one (pack (om χ o h₂ g₂ f₂))
        ⟦act (tensor M) (act (tensor M) (F.mapHom u) (F.mapHom v)) (F.mapHom w)⟧)
  pent : ∀ k h g f : B.Obj, pentL χ A π o k h g f = pentR χ A o k h g f
end Laws

section Gps
variable {G : GrayCategory}
/-! ### The operations of the tricategory of a Gray category -/
theorem gps_comp₁ {a b c : G.Obj} (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    G.toGPSTricategoryData.comp₁ g f = G.comp₁ g f := rfl
theorem gps_comp₂ {a b c : G.Obj} {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') :
    G.toGPSTricategoryData.comp₂ β α = (G.hom a c).comp₁ (G.whiskerR₂ β f') (G.whiskerL₂ g α) := rfl
theorem gps_id₂ {a b : G.Obj} (f : G.Hom₁ a b) :
    G.toGPSTricategoryData.id₂ f = (G.hom a b).id₁ f := rfl
theorem gps_vcomp₂ {a b : G.Obj} {f g h : G.Hom₁ a b} (β : G.Hom₂ g h) (α : G.Hom₂ f g) :
    G.toGPSTricategoryData.vcomp₂ β α = (G.hom a b).comp₁ β α := rfl
theorem gps_assoc₂ {a b c d : G.Obj} (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    G.toGPSTricategoryData.assoc₂ h g f = (G.hom a d).eqToHom₁ (G.assoc₁ h g f) := rfl
theorem gps_id₃ {a b : G.Obj} {f g : G.Hom₁ a b} (α : G.Hom₂ f g) :
    G.toGPSTricategoryData.id₃ α = (G.hom a b).id₂ α := rfl
theorem gps_vcomp₃ {a b : G.Obj} {f g : G.Hom₁ a b} {α β γ : G.Hom₂ f g} (Ψ : G.Hom₃ β γ)
    (Φ : G.Hom₃ α β) : G.toGPSTricategoryData.vcomp₃ Ψ Φ = (G.hom a b).vcomp Ψ Φ := rfl
theorem gps_hcomp₃ {a b : G.Obj} {f g h : G.Hom₁ a b} {β₁ β₂ : G.Hom₂ g h} {α₁ α₂ : G.Hom₂ f g}
    (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂) :
    G.toGPSTricategoryData.hcomp₃ Ψ Φ = (G.hom a b).hcomp Ψ Φ := rfl
theorem gps_comp₃ {a b c : G.Obj} {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    {β₁ β₂ : G.Hom₂ g g'} {α₁ α₂ : G.Hom₂ f f'} (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂) :
    G.toGPSTricategoryData.comp₃ Ψ Φ =
      (G.hom a c).hcomp (G.whiskerR₃ Ψ f') (G.whiskerL₃ g Φ) := rfl

variable {T : GPSTricategory} {a : T.Obj} (E : Triequivalence T G.toGPSTricategory)

/-- The pentagonator of a tricategory at one object. -/
def loopPent (T : GPSTricategory) (a : T.Obj) : Pentagon (T := loops T a) (T.assoc a a a a) :=
  fun k h g f => ⟨T.pentHom k h g f, T.pentInv k h g f, T.pent_inv_hom k h g f,
    T.pent_hom_inv k h g f⟩

theorem natural {h₁ h₂ g₁ g₂ f₁ f₂ : (T.hom a a).Obj} (u : (T.hom a a).Hom h₁ h₂)
    (v : (T.hom a a).Hom g₁ g₂) (w : (T.hom a a).Hom f₁ f₂) :
    @Eq ((imagePoint E a).Hom2 _ _)
      ((G.hom (E.toFun.mapObj a) (E.toFun.mapObj a)).vcomp
        ((G.hom (E.toFun.mapObj a) (E.toFun.mapObj a)).hcomp
          ((G.hom (E.toFun.mapObj a) (E.toFun.mapObj a)).id₂
            (E.toFun.F₂ (T.comp₂ u (T.comp₂ v w)))) (E.toFun.ωHom h₁ g₁ f₁))
        (E.toFun.ωSrcNat u v w))
      ((G.hom (E.toFun.mapObj a) (E.toFun.mapObj a)).vcomp (E.toFun.ωTgtNat u v w)
        ((G.hom (E.toFun.mapObj a) (E.toFun.mapObj a)).hcomp (E.toFun.ωHom h₂ g₂ f₂)
          ((G.hom (E.toFun.mapObj a) (E.toFun.mapObj a)).id₂
            (G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (E.toFun.F₂ u) (E.toFun.F₂ v))
              (E.toFun.F₂ w))))) := E.toFun.ω_nat u v w

theorem coherent (k h g f : (T.hom a a).Obj) :
    @Eq ((imagePoint E a).Hom2 _ _) (E.toFun.assocCohLHS k h g f) (E.toFun.assocCohRHS k h g f) :=
  E.toFun.trihom_assoc_coh k h g f

section Boundaries
variable {h₁ h₂ g₁ g₂ f₁ f₂ : (T.hom a a).Obj} (u : (T.hom a a).Hom h₁ h₂)
    (v : (T.hom a a).Hom g₁ g₂) (w : (T.hom a a).Hom f₁ f₂) (k h g f : (T.hom a a).Obj)

theorem see_natS : pack (A := imagePoint E a) (E.toFun.ωSrcNat u v w) =
    natS (M := imagePoint E a) (F := E.toFun.mapHom) (E.toFun.χ a a a) (T.assoc a a a a) u v w := by
  dsimp only [TrihomomorphismData.ωSrcNat, TrihomomorphismData.assocSFNat,
    GPSTricategoryData.comp2NatR, gps_comp₁, gps_comp₂, gps_id₂, gps_vcomp₂, gps_assoc₂, gps_id₃,
    gps_vcomp₃, gps_hcomp₃, gps_comp₃]
  slide using natS

theorem see_natT : pack (A := imagePoint E a) (E.toFun.ωTgtNat u v w) =
    natT (M := imagePoint E a) (F := E.toFun.mapHom) (E.toFun.χ a a a) u v w := by
  dsimp only [TrihomomorphismData.ωTgtNat,
    GPSTricategoryData.comp2NatL, gps_comp₁, gps_comp₂, gps_id₂, gps_vcomp₂, gps_assoc₂, gps_id₃,
    gps_vcomp₃, gps_hcomp₃, gps_comp₃]
  slide using natT

theorem see_pentL : pack (A := imagePoint E a) (E.toFun.assocCohLHS k h g f) =
    pentL (M := imagePoint E a) (F := E.toFun.mapHom) (E.toFun.χ a a a) (T.assoc a a a a)
      (loopPent T a) (gpsOmega E a) k h g f := by
  dsimp only [TrihomomorphismPre.assocCohLHS,
    GPSTricategoryData.comp2NatL, gps_comp₁, gps_comp₂, gps_id₂, gps_vcomp₂, gps_assoc₂, gps_id₃,
    gps_vcomp₃, gps_hcomp₃, gps_comp₃]
  slide using pentL, gpsOmega, loopPent

theorem see_pentR : pack (A := imagePoint E a) (E.toFun.assocCohRHS k h g f) =
    pentR (M := imagePoint E a) (F := E.toFun.mapHom) (E.toFun.χ a a a) (T.assoc a a a a)
      (gpsOmega E a) k h g f := by
  dsimp only [TrihomomorphismPre.assocCohRHS, GPSTricategoryPre.comp2R_split,
    GPSTricategoryPre.comp2R_merge, GPSTricategoryPre.comp2L_split, GPSTricategoryPre.comp2L_merge,
    gps_comp₁, gps_comp₂, gps_id₂, gps_vcomp₂, gps_assoc₂, gps_id₃, gps_vcomp₃, gps_hcomp₃,
    gps_comp₃]
  slide using pentR, gpsOmega
end Boundaries

theorem W_left {M : GrayMonoid} {x y : M.Obj} (f : M.Hom x y) (X : SetC M) :
    W ⟦f⟧ X Ctx.one = H (I f) X := by
  rw [← Ctx.one_comp ⟦f⟧, ← W_HL, W_one]
theorem W_right {M : GrayMonoid} {x y : M.Obj} (f : M.Hom x y) (X : SetC M) :
    W Ctx.one X ⟦f⟧ = H X (I f) := by
  rw [← Ctx.comp_one ⟦f⟧, ← W_HR, W_one]

/-- Every triequivalence into a Gray category satisfies both laws at every object. -/
theorem lawful : Lawful (M := imagePoint E a) (F := E.toFun.mapHom) (E.toFun.χ a a a)
    (T.assoc a a a a) (loopPent T a) (gpsOmega E a) where
  nat u v w := by
    have n := congrArg (pack (A := imagePoint E a)) (natural E u v w)
    rw [W_left, W_right, ← see_natS E u v w, ← see_natT E u v w]
    exact ((pv _ _).trans (congrArg (fun X => V X _) (ph _ _))).symm.trans
      (n.trans ((pv _ _).trans (congrArg (V _) (ph _ _))))
  pent k h g f := by
    rw [← see_pentL E k h g f, ← see_pentR E k h g f, coherent E k h g f]
#print axioms lawful
end Gps
end TriDHTT.CransPowers.Adjoint.Transport.Tracked
