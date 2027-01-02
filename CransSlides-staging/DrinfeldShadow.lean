import DrinfeldCells
import WeakFullNaturality

/-!
# Packed equations of a braided Gray-monoid and their shadows

The higher axioms of `FullBraided` are equations in `Wire.Packed.SetC A`. Let `A` be any
`Braided` whose 2-cells are mapped to 2-cells of a Gray-monoid `M`, compatibly with the
operations. This is a `Shadow`. For each axiom we prove that both sides are
single 2-cells of `A` on one common boundary, and that their images in `M` are the
corresponding packed composites of `M`. No axiom is assumed for this. Two consequences are used:

* the axiom is equivalent to an equation between two actual 2-cells (`Meaningful`), so that no
  side is empty;
* if the 2-cells of `A` are determined by their images, then it suffices to prove the
  equation in `M`.
-/
namespace TriDHTT.CransPowers.Adjoint.Drinfeld
open Bridge Transport
open FreeAlt.Mixed.Full (Rop pr)
open FreeAlt.Mixed.Full.Boundary (Arrs arr comp arr_inj arr_comp comp_assoc cast_comp comp_comp_cast
  arr_LL arr_RR arr_RL arr_Lcomp arr_Rcomp Meaningful Singleton)
open Wire.Packed (SetC V H L pack I pv ph pl inj)
set_option autoImplicit false

/-- A map from the cells of `A` to those of `M` that respects the operations. -/
structure Shadow (A : Braided) (M : GrayMonoid) where
  ob : A.Obj → M.Obj
  ar : ∀ {x y : A.Obj}, A.Hom x y → M.Hom (ob x) (ob y)
  val : ∀ {x y : A.Obj} {f g : A.Hom x y}, A.Hom2 f g → M.Hom2 (ar f) (ar g)
  val_id : ∀ {x y : A.Obj} (f : A.Hom x y), Raw.pack (val (A.id₂ f)) = Raw.I (ar f)
  val_v : ∀ {x y : A.Obj} {f g h : A.Hom x y} (u : A.Hom2 g h) (v : A.Hom2 f g),
    Raw.pack (val (A.vcomp u v)) = Raw.V (Raw.pack (val u)) (Raw.pack (val v))
  val_h : ∀ {x y z : A.Obj} {f g : A.Hom y z} {h k : A.Hom x y} (u : A.Hom2 f g) (v : A.Hom2 h k),
    Raw.pack (val (A.hcomp u v)) = Raw.H (Raw.pack (val u)) (Raw.pack (val v))
  val_l : ∀ (a : A.Obj) {x y : A.Obj} {f g : A.Hom x y} (u : A.Hom2 f g),
    Raw.pack (val (A.whiskerL2 a u)) = Raw.L (ob a) (Raw.pack (val u))
  val_r : ∀ {x y : A.Obj} {f g : A.Hom x y} (u : A.Hom2 f g) (a : A.Obj),
    Raw.pack (val (A.whiskerR2 u a)) = NormCoh.Rop (ob a) (Raw.pack (val u))
  faithful : ∀ {x y : A.Obj} {f g : A.Hom x y} {u v : A.Hom2 f g},
    Raw.pack (val u) = Raw.pack (val v) → u = v

section
variable {A : Braided} {M : GrayMonoid} (σ : Shadow A M)

/-- `P` is one 2-cell from `s` to `t` between the objects `x` and `y`, and `p` is its image. -/
def Sh (P : SetC A) (p : Raw.SetC M) (x y : A.Obj) (s t : Arrs A.toGrayMonoid) : Prop :=
  ∃ (f g : A.Hom x y) (u : A.Hom2 f g), arr f = s ∧ arr g = t ∧ P = pack u ∧ p = Raw.pack (σ.val u)

namespace Sh
variable {σ} {P Q : SetC A} {p q : Raw.SetC M} {x y z x' y' : A.Obj}
  {s t r s' t' : Arrs A.toGrayMonoid}

theorem ofPack {f g : A.Hom x y} (u : A.Hom2 f g) :
    Sh σ (pack u) (Raw.pack (σ.val u)) x y (arr f) (arr g) := ⟨f, g, u, rfl, rfl, rfl, rfl⟩
theorem ofI (f : A.Hom x y) : Sh σ (I f) (Raw.I (σ.ar f)) x y (arr f) (arr f) :=
  ⟨f, f, A.id₂ f, rfl, rfl, rfl, (σ.val_id f).symm⟩
theorem bound (h : Sh σ P p x y s t) (hs : s = s') (ht : t = t') : Sh σ P p x y s' t' := by
  cases hs; cases ht; exact h
theorem vert (h : Sh σ P p x y t r) (k : Sh σ Q q x' y' s t') (hx : x = x') (hy : y = y')
    (e : t' = t) : Sh σ (V P Q) (Raw.V p q) x y s r := by
  cases hx; cases hy; cases e
  obtain ⟨g, k', u, hg, rfl, rfl, rfl⟩ := h
  obtain ⟨f, g', v, rfl, hg', rfl, rfl⟩ := k
  cases arr_inj (hg.trans hg'.symm)
  exact ⟨f, k', A.vcomp u v, rfl, rfl, (pv u v).symm, (σ.val_v u v).symm⟩
theorem horiz (h : Sh σ P p y z s t) (k : Sh σ Q q x y' s' t') (e : y' = y) :
    Sh σ (H P Q) (Raw.H p q) x z (comp s s') (comp t t') := by
  cases e
  obtain ⟨i, j, u, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨f, g, v, rfl, rfl, rfl, rfl⟩ := k
  exact ⟨_, _, A.hcomp u v, arr_comp i f, arr_comp j g, (ph u v).symm, (σ.val_h u v).symm⟩
theorem left (a : A.Obj) {f g : A.Hom x y} (u : A.Hom2 f g) :
    Sh σ (L a (pack u)) (Raw.L (σ.ob a) (Raw.pack (σ.val u))) (A.tensor a x) (A.tensor a y)
      (arr (A.whiskerL a f)) (arr (A.whiskerL a g)) :=
  ⟨_, _, A.whiskerL2 a u, rfl, rfl, (pl a u).symm, (σ.val_l a u).symm⟩
theorem right (a : A.Obj) {f g : A.Hom x y} (u : A.Hom2 f g) :
    Sh σ (Rop a (pack u)) (NormCoh.Rop (σ.ob a) (Raw.pack (σ.val u))) (A.tensor x a) (A.tensor y a)
      (arr (A.whiskerR f a)) (arr (A.whiskerR g a)) :=
  ⟨_, _, A.whiskerR2 u a, rfl, rfl, (pr u a).symm, (σ.val_r u a).symm⟩

theorem meaningful (h : Sh σ P p x y s t) (k : Sh σ Q q x' y' s' t') (hx : x = x') (hy : y = y')
    (hs : s = s') (ht : t = t') : Meaningful P Q := by
  cases hx; cases hy; cases hs; cases ht
  obtain ⟨f, g, u, hf, hg, rfl, rfl⟩ := h
  obtain ⟨f', g', v, hf', hg', rfl, rfl⟩ := k
  cases arr_inj (hf.trans hf'.symm)
  cases arr_inj (hg.trans hg'.symm)
  exact ⟨x, y, f, g, u, v, rfl, rfl, inj, congrArg pack⟩
theorem descend (h : Sh σ P p x y s t) (k : Sh σ Q q x' y' s' t') (hx : x = x') (hy : y = y')
    (hs : s = s') (ht : t = t') (e : p = q) : P = Q := by
  cases hx; cases hy; cases hs; cases ht
  obtain ⟨f, g, u, hf, hg, rfl, rfl⟩ := h
  obtain ⟨f', g', v, hf', hg', rfl, rfl⟩ := k
  cases arr_inj (hf.trans hf'.symm)
  cases arr_inj (hg.trans hg'.symm)
  rw [σ.faithful e]
end Sh

/-- Both sides of a packed equation are cells on one boundary with known images. -/
def Both (P Q : SetC A) (p q : Raw.SetC M) : Prop :=
  ∃ (x y x' y' : A.Obj) (s t s' t' : Arrs A.toGrayMonoid),
    Sh σ P p x y s t ∧ Sh σ Q q x' y' s' t' ∧ x = x' ∧ y = y' ∧ s = s' ∧ t = t'

variable {σ} in
theorem Both.of {P Q : SetC A} {p q : Raw.SetC M} {x y x' y' : A.Obj}
    {s t s' t' : Arrs A.toGrayMonoid} (h : Sh σ P p x y s t) (k : Sh σ Q q x' y' s' t')
    (hx : x = x') (hy : y = y') (hs : s = s') (ht : t = t') : Both σ P Q p q :=
  ⟨x, y, x', y', s, t, s', t', h, k, hx, hy, hs, ht⟩
variable {σ} in
theorem Both.meaningful {P Q : SetC A} {p q : Raw.SetC M} (h : Both σ P Q p q) : Meaningful P Q := by
  obtain ⟨_, _, _, _, _, _, _, _, h, k, a, b, c, d⟩ := h; exact h.meaningful k a b c d
variable {σ} in
theorem Both.descend {P Q : SetC A} {p q : Raw.SetC M} (h : Both σ P Q p q) (e : p = q) : P = Q := by
  obtain ⟨_, _, _, _, _, _, _, _, h, k, a, b, c, d⟩ := h; exact h.descend k a b c d e

variable {σ} in
/-- The converse of `descend` for the images. -/
theorem Both.image {P Q : SetC A} {p q : Raw.SetC M} (h : Both σ P Q p q) (e : P = Q) : p = q := by
  obtain ⟨x, y, _, _, _, _, _, _, ⟨f, g, u, hf, hg, hP, rfl⟩, ⟨f', g', v, hf', hg', hQ, rfl⟩,
    hx, hy, hs, ht⟩ := h
  cases hx; cases hy; cases hs; cases ht
  cases arr_inj (hf.trans hf'.symm)
  cases arr_inj (hg.trans hg'.symm)
  rw [inj (A := A) (hP.symm.trans (e.trans hQ))]

theorem ob_assoc (a b c : A.Obj) : A.tensor (A.tensor a b) c = A.tensor a (A.tensor b c) :=
  A.G.assoc₁ a b c

/-! ### The boundaries of the structure cells -/
theorem sh_move₁ {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj) :
    Sh σ (pack (A.move₁ u y).hom) (Raw.pack (σ.val (A.move₁ u y).hom)) (A.tensor x y) (A.tensor y x')
      (comp (arr (A.R x' y)) (arr (A.whiskerR u y))) (comp (arr (A.whiskerL y u)) (arr (A.R x y))) :=
  (Sh.ofPack _).bound (arr_comp _ _) (arr_comp _ _)
theorem sh_move₂ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') :
    Sh σ (pack (A.move₂ x v).hom) (Raw.pack (σ.val (A.move₂ x v).hom)) (A.tensor x y) (A.tensor y' x)
      (comp (arr (A.R x y')) (arr (A.whiskerL x v))) (comp (arr (A.whiskerR v x)) (arr (A.R x y))) :=
  (Sh.ofPack _).bound (arr_comp _ _) (arr_comp _ _)
theorem sh_move₂i (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') :
    Sh σ (pack (A.move₂ x v).inv) (Raw.pack (σ.val (A.move₂ x v).inv)) (A.tensor x y) (A.tensor y' x)
      (comp (arr (A.whiskerR v x)) (arr (A.R x y))) (comp (arr (A.R x y')) (arr (A.whiskerL x v))) :=
  (Sh.ofPack _).bound (arr_comp _ _) (arr_comp _ _)
theorem arr_join {w x y z : A.Obj} (e : x = y) (g : A.Hom y z) (f : A.Hom w x) :
    arr (A.comp₁ g (A.comp₁ (A.eqToHom₁ e) f)) = comp (arr g) (arr f) := by
  rw [arr_comp, cast_comp]
theorem wL (c : A.Obj) {x y x' y' : A.Obj} {f : A.Hom x y} {g : A.Hom x' y'} (h : arr f = arr g) :
    arr (A.whiskerL c f) = arr (A.whiskerL c g) := by cases arr_inj h; rfl
theorem wR (c : A.Obj) {x y x' y' : A.Obj} {f : A.Hom x y} {g : A.Hom x' y'} (h : arr f = arr g) :
    arr (A.whiskerR f c) = arr (A.whiskerR g c) := by cases arr_inj h; rfl
theorem arr_splitL (c : A.Obj) {w x y z : A.Obj} (e : x = y) (g : A.Hom y z) (f : A.Hom w x) :
    arr (A.whiskerL c (A.comp₁ g (A.comp₁ (A.eqToHom₁ e) f))) =
      comp (arr (A.whiskerL c g)) (arr (A.whiskerL c f)) := by
  cases e
  rw [arr_Lcomp]; exact congrArg _ (wL c (cast_comp rfl f))
theorem arr_splitR (c : A.Obj) {w x y z : A.Obj} (e : x = y) (g : A.Hom y z) (f : A.Hom w x) :
    arr (A.whiskerR (A.comp₁ g (A.comp₁ (A.eqToHom₁ e) f)) c) =
      comp (arr (A.whiskerR g c)) (arr (A.whiskerR f c)) := by
  cases e
  rw [arr_Rcomp]; exact congrArg _ (wR c (cast_comp rfl f))
theorem arr_first (x y z : A.Obj) : arr (A.splitFirst A.R x y z) =
    comp (arr (A.whiskerR (A.R x z) y)) (arr (A.whiskerL x (A.R y z))) := by
  rw [cast_comp, arr_comp, cast_comp]
  exact congrArg _ (FreeAlt.Mixed.Full.Boundary.comp_cast _ _)
theorem arr_second (x y z : A.Obj) : arr (A.splitSecond A.R x y z) =
    comp (arr (A.whiskerL y (A.R x z))) (arr (A.whiskerR (A.R x y) z)) := by
  rw [cast_comp, arr_comp, cast_comp]
  exact congrArg _ (FreeAlt.Mixed.Full.Boundary.comp_cast _ _)
theorem sh_hex₁ (x y z : A.Obj) :
    Sh σ (pack (A.hex₁ x y z).hom) (Raw.pack (σ.val (A.hex₁ x y z).hom))
      (A.tensor (A.tensor x y) z) (A.tensor z (A.tensor x y)) (arr (A.R (A.tensor x y) z))
      (comp (arr (A.whiskerR (A.R x z) y)) (arr (A.whiskerL x (A.R y z)))) :=
  (Sh.ofPack _).bound rfl (arr_first x y z)
theorem sh_hex₁i (x y z : A.Obj) :
    Sh σ (pack (A.hex₁ x y z).inv) (Raw.pack (σ.val (A.hex₁ x y z).inv))
      (A.tensor (A.tensor x y) z) (A.tensor z (A.tensor x y))
      (comp (arr (A.whiskerR (A.R x z) y)) (arr (A.whiskerL x (A.R y z))))
      (arr (A.R (A.tensor x y) z)) :=
  (Sh.ofPack _).bound (arr_first x y z) rfl
theorem sh_hex₂ (x y z : A.Obj) :
    Sh σ (pack (A.hex₂ x y z).hom) (Raw.pack (σ.val (A.hex₂ x y z).hom))
      (A.tensor x (A.tensor y z)) (A.tensor (A.tensor y z) x) (arr (A.R x (A.tensor y z)))
      (comp (arr (A.whiskerL y (A.R x z))) (arr (A.whiskerR (A.R x y) z))) :=
  (Sh.ofPack _).bound rfl (arr_second x y z)
theorem sh_hex₂i (x y z : A.Obj) :
    Sh σ (pack (A.hex₂ x y z).inv) (Raw.pack (σ.val (A.hex₂ x y z).inv))
      (A.tensor x (A.tensor y z)) (A.tensor (A.tensor y z) x)
      (comp (arr (A.whiskerL y (A.R x z))) (arr (A.whiskerR (A.R x y) z)))
      (arr (A.R x (A.tensor y z))) :=
  (Sh.ofPack _).bound (arr_second x y z) rfl
theorem sh_inter {a b c d : A.Obj} (f : A.Hom a b) (g : A.Hom c d) :
    Sh σ (pack (A.inter f g)) (Raw.pack (σ.val (A.inter f g))) (A.tensor a c) (A.tensor b d)
      (comp (arr (A.whiskerR f d)) (arr (A.whiskerL a g)))
      (comp (arr (A.whiskerL b g)) (arr (A.whiskerR f c))) :=
  (Sh.ofPack _).bound (arr_comp _ _) (arr_comp _ _)
theorem sh_interInv {a b c d : A.Obj} (f : A.Hom a b) (g : A.Hom c d) :
    Sh σ (pack (A.G.interInv f g)) (Raw.pack (σ.val (f := A.comp₁ (A.whiskerL b g) (A.whiskerR f c))
        (g := A.comp₁ (A.whiskerR f d) (A.whiskerL a g)) (A.G.interInv f g)))
      (A.tensor a c) (A.tensor b d)
      (comp (arr (A.whiskerL b g)) (arr (A.whiskerR f c)))
      (comp (arr (A.whiskerR f d)) (arr (A.whiskerL a g))) :=
  (Sh.ofPack (A.interInv f g)).bound (arr_comp _ _) (arr_comp _ _)

theorem arr_firstL (c x y z : A.Obj) : arr (A.whiskerL c (A.splitFirst A.R x y z)) =
    comp (arr (A.whiskerL c (A.whiskerR (A.R x z) y))) (arr (A.whiskerL c (A.whiskerL x (A.R y z)))) :=
  (wL c ((arr_first x y z).trans (arr_join (A.G.assoc₁ x z y).symm _ _).symm)).trans
    (arr_splitL c (A.G.assoc₁ x z y).symm _ _)
theorem arr_firstR (c x y z : A.Obj) : arr (A.whiskerR (A.splitFirst A.R x y z) c) =
    comp (arr (A.whiskerR (A.whiskerR (A.R x z) y) c)) (arr (A.whiskerR (A.whiskerL x (A.R y z)) c)) :=
  (wR c ((arr_first x y z).trans (arr_join (A.G.assoc₁ x z y).symm _ _).symm)).trans
    (arr_splitR c (A.G.assoc₁ x z y).symm _ _)
theorem arr_secondL (c x y z : A.Obj) : arr (A.whiskerL c (A.splitSecond A.R x y z)) =
    comp (arr (A.whiskerL c (A.whiskerL y (A.R x z)))) (arr (A.whiskerL c (A.whiskerR (A.R x y) z))) :=
  (wL c ((arr_second x y z).trans (arr_join (A.G.assoc₁ y x z) _ _).symm)).trans
    (arr_splitL c (A.G.assoc₁ y x z) _ _)
theorem arr_secondR (c x y z : A.Obj) : arr (A.whiskerR (A.splitSecond A.R x y z) c) =
    comp (arr (A.whiskerR (A.whiskerL y (A.R x z)) c)) (arr (A.whiskerR (A.whiskerR (A.R x y) z) c)) :=
  (wR c ((arr_second x y z).trans (arr_join (A.G.assoc₁ y x z) _ _).symm)).trans
    (arr_splitR c (A.G.assoc₁ y x z) _ _)
theorem arr_R_assocL (a b c d : A.Obj) :
    arr (A.R (A.tensor (A.tensor a b) c) d) = arr (A.R (A.tensor a (A.tensor b c)) d) :=
  congrArg (fun t => arr (A.R t d)) (ob_assoc a b c)
theorem arr_R_assocR (a b c d : A.Obj) :
    arr (A.R a (A.tensor (A.tensor b c) d)) = arr (A.R a (A.tensor b (A.tensor c d))) :=
  congrArg (fun t => arr (A.R a t)) (ob_assoc b c d)

/-- Find the cells on both sides of a packed equation and compare their boundaries. -/
local macro "shadow" : tactic => `(tactic|
  (apply Both.of
   all_goals
     repeat' first
       | exact Sh.ofI _
       | exact sh_move₁ _ _ _
       | exact sh_move₂ _ _ _
       | exact sh_move₂i _ _ _
       | exact sh_hex₁ _ _ _ _
       | exact sh_hex₁i _ _ _ _
       | exact sh_hex₂ _ _ _ _
       | exact sh_hex₂i _ _ _ _
       | exact sh_inter _ _ _
       | exact sh_interInv _ _ _
       | exact Sh.left _ _
       | exact Sh.right _ _
       | apply Sh.vert
       | apply Sh.horiz
   all_goals try simp only [arr_firstL, arr_firstR, arr_secondL, arr_secondR]
   all_goals first
     | rfl
     | simp only [ob_assoc]
     | simp only [arr_comp, arr_Lcomp, arr_Rcomp, arr_first, arr_second, arr_LL, arr_RR, arr_RL,
         comp_assoc, arr_R_assocL, arr_R_assocR, ob_assoc]))

/-! ## Non-vacuity of the packed axioms, for every `Braided` -/
theorem both_hex₁_nat₁ {x x' : A.Obj} (u : A.Hom x x') (y z : A.Obj) :
    Both σ
      (V (H (I (A.whiskerL z (A.whiskerR u y))) (pack (A.hex₁ x y z).hom))
      (pack (A.move₁ (A.whiskerR u y) z).hom))
      (V (H (Rop y (pack (A.move₁ u z).hom)) (I (A.whiskerL x (A.R y z))))
      (V (H (I (A.whiskerR (A.R x' z) y))
          (pack (A.G.interInv u (A.R y z))))
        (H (pack (A.hex₁ x' y z).hom) (I (A.whiskerR (A.whiskerR u y) z)))))
      (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerL z (A.whiskerR u y)))) (Raw.pack (σ.val (A.hex₁ x y z).hom))) (Raw.pack (σ.val (A.move₁ (A.whiskerR u y) z).hom)))
      (Raw.V (Raw.H (NormCoh.Rop (σ.ob y) (Raw.pack (σ.val (A.move₁ u z).hom))) (Raw.I (σ.ar (A.whiskerL x (A.R y z))))) (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerR (A.R x' z) y))) (Raw.pack (σ.val (A.G.interInv u (A.R y z))))) (Raw.H (Raw.pack (σ.val (A.hex₁ x' y z).hom)) (Raw.I (σ.ar (A.whiskerR (A.whiskerR u y) z)))))) := by
  shadow

theorem both_hex₁_nat₂ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') (z : A.Obj) :
    Both σ
      (V (H (I (A.whiskerL z (A.whiskerL x v))) (pack (A.hex₁ x y z).hom))
      (pack (A.move₁ (A.whiskerL x v) z).hom))
      (V (H (pack (A.inter (A.R x z) v)) (I (A.whiskerL x (A.R y z))))
      (V (H (I (A.whiskerR (A.R x z) y')) (L x (pack (A.move₁ v z).hom)))
        (H (pack (A.hex₁ x y' z).hom) (I (A.whiskerR (A.whiskerL x v) z)))))
      (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerL z (A.whiskerL x v)))) (Raw.pack (σ.val (A.hex₁ x y z).hom))) (Raw.pack (σ.val (A.move₁ (A.whiskerL x v) z).hom)))
      (Raw.V (Raw.H (Raw.pack (σ.val (A.inter (A.R x z) v))) (Raw.I (σ.ar (A.whiskerL x (A.R y z))))) (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerR (A.R x z) y'))) (Raw.L (σ.ob x) (Raw.pack (σ.val (A.move₁ v z).hom)))) (Raw.H (Raw.pack (σ.val (A.hex₁ x y' z).hom)) (Raw.I (σ.ar (A.whiskerR (A.whiskerL x v) z)))))) := by
  shadow

theorem both_hex₁_nat₃ (x y : A.Obj) {z z' : A.Obj} (w : A.Hom z z') :
    Both σ
      (V (H (I (A.whiskerR w (A.tensor x y))) (pack (A.hex₁ x y z).hom))
      (pack (A.move₂ (A.tensor x y) w).hom))
      (V (H (Rop y (pack (A.move₂ x w).hom)) (I (A.whiskerL x (A.R y z))))
      (V (H (I (A.whiskerR (A.R x z') y)) (L x (pack (A.move₂ y w).hom)))
        (H (pack (A.hex₁ x y z').hom) (I (A.whiskerL (A.tensor x y) w)))))
      (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerR w (A.tensor x y)))) (Raw.pack (σ.val (A.hex₁ x y z).hom))) (Raw.pack (σ.val (A.move₂ (A.tensor x y) w).hom)))
      (Raw.V (Raw.H (NormCoh.Rop (σ.ob y) (Raw.pack (σ.val (A.move₂ x w).hom))) (Raw.I (σ.ar (A.whiskerL x (A.R y z))))) (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerR (A.R x z') y))) (Raw.L (σ.ob x) (Raw.pack (σ.val (A.move₂ y w).hom)))) (Raw.H (Raw.pack (σ.val (A.hex₁ x y z').hom)) (Raw.I (σ.ar (A.whiskerL (A.tensor x y) w)))))) := by
  shadow

theorem both_hex₂_nat₁ {x x' : A.Obj} (u : A.Hom x x') (y z : A.Obj) :
    Both σ
      (V (H (I (A.whiskerL (A.tensor y z) u)) (pack (A.hex₂ x y z).hom))
      (pack (A.move₁ u (A.tensor y z)).hom))
      (V (H (L y (pack (A.move₁ u z).hom)) (I (A.whiskerR (A.R x y) z)))
      (V (H (I (A.whiskerL y (A.R x' z))) (Rop z (pack (A.move₁ u y).hom)))
        (H (pack (A.hex₂ x' y z).hom) (I (A.whiskerR u (A.tensor y z))))))
      (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerL (A.tensor y z) u))) (Raw.pack (σ.val (A.hex₂ x y z).hom))) (Raw.pack (σ.val (A.move₁ u (A.tensor y z)).hom)))
      (Raw.V (Raw.H (Raw.L (σ.ob y) (Raw.pack (σ.val (A.move₁ u z).hom))) (Raw.I (σ.ar (A.whiskerR (A.R x y) z)))) (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerL y (A.R x' z)))) (NormCoh.Rop (σ.ob z) (Raw.pack (σ.val (A.move₁ u y).hom)))) (Raw.H (Raw.pack (σ.val (A.hex₂ x' y z).hom)) (Raw.I (σ.ar (A.whiskerR u (A.tensor y z))))))) := by
  shadow

theorem both_hex₂_nat₂ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') (z : A.Obj) :
    Both σ
      (V (H (I (A.whiskerR (A.whiskerR v z) x)) (pack (A.hex₂ x y z).hom))
      (pack (A.move₂ x (A.whiskerR v z)).hom))
      (V (H (pack (A.G.interInv v (A.R x z))) (I (A.whiskerR (A.R x y) z)))
      (V (H (I (A.whiskerL y' (A.R x z))) (Rop z (pack (A.move₂ x v).hom)))
        (H (pack (A.hex₂ x y' z).hom) (I (A.whiskerL x (A.whiskerR v z))))))
      (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerR (A.whiskerR v z) x))) (Raw.pack (σ.val (A.hex₂ x y z).hom))) (Raw.pack (σ.val (A.move₂ x (A.whiskerR v z)).hom)))
      (Raw.V (Raw.H (Raw.pack (σ.val (A.G.interInv v (A.R x z)))) (Raw.I (σ.ar (A.whiskerR (A.R x y) z)))) (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerL y' (A.R x z)))) (NormCoh.Rop (σ.ob z) (Raw.pack (σ.val (A.move₂ x v).hom)))) (Raw.H (Raw.pack (σ.val (A.hex₂ x y' z).hom)) (Raw.I (σ.ar (A.whiskerL x (A.whiskerR v z))))))) := by
  shadow

theorem both_hex₂_nat₃ (x y : A.Obj) {z z' : A.Obj} (w : A.Hom z z') :
    Both σ
      (V (H (I (A.whiskerR (A.whiskerL y w) x)) (pack (A.hex₂ x y z).hom))
      (pack (A.move₂ x (A.whiskerL y w)).hom))
      (V (H (L y (pack (A.move₂ x w).hom)) (I (A.whiskerR (A.R x y) z)))
      (V (H (I (A.whiskerL y (A.R x z'))) (pack (A.inter (A.R x y) w)))
        (H (pack (A.hex₂ x y z').hom) (I (A.whiskerL x (A.whiskerL y w))))))
      (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerR (A.whiskerL y w) x))) (Raw.pack (σ.val (A.hex₂ x y z).hom))) (Raw.pack (σ.val (A.move₂ x (A.whiskerL y w)).hom)))
      (Raw.V (Raw.H (Raw.L (σ.ob y) (Raw.pack (σ.val (A.move₂ x w).hom))) (Raw.I (σ.ar (A.whiskerR (A.R x y) z)))) (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerL y (A.R x z')))) (Raw.pack (σ.val (A.inter (A.R x y) w)))) (Raw.H (Raw.pack (σ.val (A.hex₂ x y z').hom)) (Raw.I (σ.ar (A.whiskerL x (A.whiskerL y w))))))) := by
  shadow

theorem both_hex₁_assoc (a b c d : A.Obj) :
    Both σ
      (V (H (Rop c (pack (A.hex₁ a b d).hom))
        (I (A.whiskerL (A.tensor a b) (A.R c d))))
      (pack (A.hex₁ (A.tensor a b) c d).hom))
      (V (H (I (A.whiskerR (A.R a d) (A.tensor b c)))
        (L a (pack (A.hex₁ b c d).hom)))
      (pack (A.hex₁ a (A.tensor b c) d).hom))
      (Raw.V (Raw.H (NormCoh.Rop (σ.ob c) (Raw.pack (σ.val (A.hex₁ a b d).hom))) (Raw.I (σ.ar (A.whiskerL (A.tensor a b) (A.R c d))))) (Raw.pack (σ.val (A.hex₁ (A.tensor a b) c d).hom)))
      (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerR (A.R a d) (A.tensor b c)))) (Raw.L (σ.ob a) (Raw.pack (σ.val (A.hex₁ b c d).hom)))) (Raw.pack (σ.val (A.hex₁ a (A.tensor b c) d).hom))) := by
  shadow

theorem both_hex₂_assoc (a b c d : A.Obj) :
    Both σ
      (V (H (I (A.whiskerL (A.tensor b c) (A.R a d)))
        (Rop d (pack (A.hex₂ a b c).hom)))
      (pack (A.hex₂ a (A.tensor b c) d).hom))
      (V (H (L b (pack (A.hex₂ a c d).hom))
        (I (A.whiskerR (A.R a b) (A.tensor c d))))
      (pack (A.hex₂ a b (A.tensor c d)).hom))
      (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerL (A.tensor b c) (A.R a d)))) (NormCoh.Rop (σ.ob d) (Raw.pack (σ.val (A.hex₂ a b c).hom)))) (Raw.pack (σ.val (A.hex₂ a (A.tensor b c) d).hom)))
      (Raw.V (Raw.H (Raw.L (σ.ob b) (Raw.pack (σ.val (A.hex₂ a c d).hom))) (Raw.I (σ.ar (A.whiskerR (A.R a b) (A.tensor c d))))) (Raw.pack (σ.val (A.hex₂ a b (A.tensor c d)).hom))) := by
  shadow

theorem both_hex_mixed (a b c d : A.Obj) :
    Both σ
      (V (H (I (A.whiskerR (A.whiskerL c (A.R a d)) b))
        (H (pack (A.inter (A.R a c) (A.R b d)))
          (I (A.whiskerL a (A.whiskerR (A.R b c) d)))))
      (V (H (Rop b (pack (A.hex₂ a c d).hom)) (L a (pack (A.hex₂ b c d).hom)))
        (pack (A.hex₁ a b (A.tensor c d)).hom)))
      (V (H (L c (pack (A.hex₁ a b d).hom)) (Rop d (pack (A.hex₁ a b c).hom)))
      (pack (A.hex₂ (A.tensor a b) c d).hom))
      (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerR (A.whiskerL c (A.R a d)) b))) (Raw.H (Raw.pack (σ.val (A.inter (A.R a c) (A.R b d)))) (Raw.I (σ.ar (A.whiskerL a (A.whiskerR (A.R b c) d)))))) (Raw.V (Raw.H (NormCoh.Rop (σ.ob b) (Raw.pack (σ.val (A.hex₂ a c d).hom))) (Raw.L (σ.ob a) (Raw.pack (σ.val (A.hex₂ b c d).hom)))) (Raw.pack (σ.val (A.hex₁ a b (A.tensor c d)).hom))))
      (Raw.V (Raw.H (Raw.L (σ.ob c) (Raw.pack (σ.val (A.hex₁ a b d).hom))) (NormCoh.Rop (σ.ob d) (Raw.pack (σ.val (A.hex₁ a b c).hom)))) (Raw.pack (σ.val (A.hex₂ (A.tensor a b) c d).hom))) := by
  shadow

theorem both_yang_baxter (a b c : A.Obj) :
    Both σ
      (V (H (I (A.whiskerL c (A.R a b))) (pack (A.hex₁ a b c).hom))
      (V (pack (A.move₁ (A.R a b) c).hom)
        (H (pack (A.hex₁ b a c).inv) (I (A.whiskerR (A.R a b) c)))))
      (V (H (pack (A.hex₂ a c b).hom) (I (A.whiskerL a (A.R b c))))
      (V (pack (A.move₂ a (A.R b c)).inv)
        (H (I (A.whiskerR (A.R b c) a)) (pack (A.hex₂ a b c).inv))))
      (Raw.V (Raw.H (Raw.I (σ.ar (A.whiskerL c (A.R a b)))) (Raw.pack (σ.val (A.hex₁ a b c).hom))) (Raw.V (Raw.pack (σ.val (A.move₁ (A.R a b) c).hom)) (Raw.H (Raw.pack (σ.val (A.hex₁ b a c).inv)) (Raw.I (σ.ar (A.whiskerR (A.R a b) c))))))
      (Raw.V (Raw.H (Raw.pack (σ.val (A.hex₂ a c b).hom)) (Raw.I (σ.ar (A.whiskerL a (A.R b c))))) (Raw.V (Raw.pack (σ.val (A.move₂ a (A.R b c)).inv)) (Raw.H (Raw.I (σ.ar (A.whiskerR (A.R b c) a))) (Raw.pack (σ.val (A.hex₂ a b c).inv))))) := by
  shadow
end
end TriDHTT.CransPowers.Adjoint.Drinfeld
