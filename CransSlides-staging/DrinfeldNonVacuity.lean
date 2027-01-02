import DrinfeldBraided

/-!
# Non-vacuity of the packed equations

A packed composite with incompatible boundaries is the empty set, so an equation between
packed composites could hold because both sides are empty. This file excludes that.

* `move_comp_meaningful`, `hex_nat₁_meaningful`, `hex_nat₂_meaningful`, `hex_assoc_meaningful`:
  the four packed laws of `HalfBraiding`, for arbitrary families `R`, `move` and `hex` of the
  stated types. No law is assumed.
* `nat_meaningful`, `tens_meaningful`: the two packed laws of `Mor`, for an arbitrary 1-cell
  and an arbitrary family `cell`.
* the ten packed axioms of `FullBraided`, for an arbitrary `Braided`, in particular for
  `centerBraided M`.

In each case both sides are inhabited singletons on one common boundary, and the packed
equation is equivalent to an equation of two typed 2-cells.
-/
namespace TriDHTT.CransPowers.Adjoint.Drinfeld
open Bridge Transport
open FreeAlt.Mixed.Full.Boundary (Arrs arr comp arr_inj arr_comp comp_assoc cast_comp comp_cast
  arr_LL arr_RR arr_RL arr_Lcomp arr_Rcomp)
set_option autoImplicit false

section RawCells
open Raw (SetC V H L pack I pv ph pl inj)
open NormCoh (Rop pr)
variable {M : GrayMonoid}

/-- Both sides are single 2-cells on one common boundary, and the packed equation says that
these 2-cells agree. -/
def RawMeaningful (P Q : SetC M) : Prop :=
  ∃ (x y : M.Obj) (f g : M.Hom x y) (u v : M.Hom2 f g), P = pack u ∧ Q = pack v ∧ (P = Q ↔ u = v)

/-- An inhabited singleton. -/
def RawSingleton (P : SetC M) : Prop := ∃ b, P b ∧ ∀ c, P c → c = b

theorem RawMeaningful.left {P Q : SetC M} (h : RawMeaningful P Q) : RawSingleton P := by
  obtain ⟨_, _, _, _, u, _, rfl, _, _⟩ := h; exact ⟨.of u, rfl, fun _ e => e⟩
theorem RawMeaningful.right {P Q : SetC M} (h : RawMeaningful P Q) : RawSingleton Q := by
  obtain ⟨_, _, _, _, _, v, _, rfl, _⟩ := h; exact ⟨.of v, rfl, fun _ e => e⟩

/-- `P` is one 2-cell from `s` to `t` between the objects `x` and `y`. -/
def RC (P : SetC M) (x y : M.Obj) (s t : Arrs M) : Prop :=
  ∃ (f g : M.Hom x y) (u : M.Hom2 f g), arr f = s ∧ arr g = t ∧ P = pack u
namespace RC
variable {P Q : SetC M} {x y z x' y' : M.Obj} {s t r s' t' : Arrs M}
theorem ofPack {f g : M.Hom x y} (u : M.Hom2 f g) : RC (pack u) x y (arr f) (arr g) :=
  ⟨f, g, u, rfl, rfl, rfl⟩
theorem ofI (f : M.Hom x y) : RC (I f) x y (arr f) (arr f) := ofPack _
theorem vert (h : RC P x y t r) (k : RC Q x' y' s t') (hx : x = x') (hy : y = y') (e : t' = t) :
    RC (V P Q) x y s r := by
  cases hx; cases hy; cases e
  obtain ⟨g, k', u, hg, rfl, rfl⟩ := h
  obtain ⟨f, g', v, rfl, hg', rfl⟩ := k
  cases arr_inj (hg.trans hg'.symm)
  exact ⟨f, k', M.vcomp u v, rfl, rfl, (pv u v).symm⟩
theorem horiz (h : RC P y z s t) (k : RC Q x y' s' t') (e : y' = y) :
    RC (H P Q) x z (comp s s') (comp t t') := by
  cases e
  obtain ⟨i, j, u, rfl, rfl, rfl⟩ := h
  obtain ⟨f, g, v, rfl, rfl, rfl⟩ := k
  exact ⟨_, _, M.hcomp u v, arr_comp i f, arr_comp j g, (ph u v).symm⟩
theorem left (a : M.Obj) {f g : M.Hom x y} (u : M.Hom2 f g) :
    RC (L a (pack u)) (M.tensor a x) (M.tensor a y) (arr (M.whiskerL a f)) (arr (M.whiskerL a g)) :=
  ⟨_, _, M.whiskerL2 a u, rfl, rfl, (pl a u).symm⟩
theorem right (a : M.Obj) {f g : M.Hom x y} (u : M.Hom2 f g) :
    RC (Rop a (pack u)) (M.tensor x a) (M.tensor y a) (arr (M.whiskerR f a)) (arr (M.whiskerR g a)) :=
  ⟨_, _, M.whiskerR2 u a, rfl, rfl, (pr u a).symm⟩
theorem meaningful (h : RC P x y s t) (k : RC Q x' y' s' t') (hx : x = x') (hy : y = y')
    (hs : s = s') (ht : t = t') : RawMeaningful P Q := by
  cases hx; cases hy; cases hs; cases ht
  obtain ⟨f, g, u, hf, hg, rfl⟩ := h
  obtain ⟨f', g', v, hf', hg', rfl⟩ := k
  cases arr_inj (hf.trans hf'.symm)
  cases arr_inj (hg.trans hg'.symm)
  exact ⟨x, y, f, g, u, v, rfl, rfl, inj, congrArg pack⟩
end RC

theorem castL (a : M.Obj) {x y : M.Obj} (e : x = y) :
    arr (M.whiskerL a (M.eqToHom₁ e)) = arr (M.id₁ (M.tensor a x)) := by
  cases e; exact congrArg arr (M.G.whiskerL₂_id a x)
theorem castR {x y : M.Obj} (e : x = y) (a : M.Obj) :
    arr (M.whiskerR (M.eqToHom₁ e) a) = arr (M.id₁ (M.tensor x a)) := by
  cases e; exact congrArg arr (M.G.whiskerR₂_id x a)
theorem ob_asc (a b c : M.Obj) : M.tensor (M.tensor a b) c = M.tensor a (M.tensor b c) :=
  M.G.assoc₁ a b c
theorem joinL (c : M.Obj) {w x y z : M.Obj} (e : x = y) (g : M.Hom y z) (f : M.Hom w x) :
    arr (M.whiskerL c (M.comp₁ g (M.comp₁ (M.eqToHom₁ e) f))) =
      comp (arr (M.whiskerL c g)) (arr (M.whiskerL c f)) := by
  cases e
  rw [arr_Lcomp]
  exact congrArg _ (congrArg (fun t => arr (M.whiskerL c t)) (M.hom2Cat.id_comp₁ f))
theorem joinR (c : M.Obj) {w x y z : M.Obj} (e : x = y) (g : M.Hom y z) (f : M.Hom w x) :
    arr (M.whiskerR (M.comp₁ g (M.comp₁ (M.eqToHom₁ e) f)) c) =
      comp (arr (M.whiskerR g c)) (arr (M.whiskerR f c)) := by
  cases e
  rw [arr_Rcomp]
  exact congrArg _ (congrArg (fun t => arr (M.whiskerR t c)) (M.hom2Cat.id_comp₁ f))
theorem sameL (c : M.Obj) {x y x' y' : M.Obj} {f : M.Hom x y} {g : M.Hom x' y'} (h : arr f = arr g) :
    arr (M.whiskerL c f) = arr (M.whiskerL c g) := by cases arr_inj h; rfl
theorem sameR (c : M.Obj) {x y x' y' : M.Obj} {f : M.Hom x y} {g : M.Hom x' y'} (h : arr f = arr g) :
    arr (M.whiskerR f c) = arr (M.whiskerR g c) := by cases arr_inj h; rfl

section Family
variable {x : M.Obj} (R : ∀ y : M.Obj, M.Hom (M.tensor x y) (M.tensor y x))
theorem arr_split (y z : M.Obj) :
    arr (split R y z) = comp (arr (M.whiskerL y (R z))) (arr (M.whiskerR (R y) z)) := by
  rw [cast_comp, arr_comp, cast_comp]; exact congrArg _ (comp_cast _ _)
theorem arr_mid (y z : M.Obj) : arr (split R y z) = arr (M.comp₁ (M.whiskerL y (R z))
    (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y x z)) (M.whiskerR (R y) z))) := by
  rw [arr_split, arr_comp, cast_comp]
theorem arr_spL (c y z : M.Obj) : arr (M.whiskerL c (split R y z)) =
    comp (arr (M.whiskerL c (M.whiskerL y (R z)))) (arr (M.whiskerL c (M.whiskerR (R y) z))) :=
  (sameL c (arr_mid R y z)).trans (joinL c _ _ _)
theorem arr_spR (c y z : M.Obj) : arr (M.whiskerR (split R y z) c) =
    comp (arr (M.whiskerR (M.whiskerL y (R z)) c)) (arr (M.whiskerR (M.whiskerR (R y) z) c)) :=
  (sameR c (arr_mid R y z)).trans (joinR c _ _ _)
theorem arr_asc (b c d : M.Obj) :
    arr (R (M.tensor (M.tensor b c) d)) = arr (R (M.tensor b (M.tensor c d))) :=
  congrArg (fun t => arr (R t)) (ob_asc b c d)
end Family

/-- Find the cells on both sides of a packed equation and compare their boundaries. -/
local macro "cells" : tactic => `(tactic|
  (apply RC.meaningful
   all_goals
     repeat' first
       | exact RC.ofI _
       | exact RC.left _ _
       | exact RC.right _ _
       | exact RC.ofPack _
       | apply RC.vert
       | apply RC.horiz
   all_goals try simp only [arr_spL, arr_spR, arr_split]
   all_goals first
     | rfl
     | simp only [ob_asc]
     | simp only [arr_comp, arr_Lcomp, arr_Rcomp, arr_split, arr_LL, arr_RR, arr_RL, comp_assoc,
         arr_asc, ob_asc]))

/-! ## The packed laws of half-braidings -/
section Half
variable {x : M.Obj} (R : ∀ y : M.Obj, M.Hom (M.tensor x y) (M.tensor y x))
  (move : ∀ {y y' : M.Obj} (v : M.Hom y y'),
    M.homBicat.Iso2 (M.comp₁ (R y') (M.whiskerL x v)) (M.comp₁ (M.whiskerR v x) (R y)))
  (hex : ∀ y z : M.Obj, M.homBicat.Iso2 (R (M.tensor y z)) (split R y z))

theorem move_comp_meaningful {y y' y'' : M.Obj} (g : M.Hom y' y'') (f : M.Hom y y') :
    RawMeaningful (pack (A := M) (move (M.comp₁ g f)).hom)
      (V (H (I (M.whiskerR g x)) (pack (move f).hom)) (H (pack (move g).hom) (I (M.whiskerL x f)))) := by
  cells
theorem hex_nat₁_meaningful {y y' : M.Obj} (v : M.Hom y y') (z : M.Obj) :
    RawMeaningful
      (V (H (I (M.whiskerR (M.whiskerR v z) x)) (pack (A := M) (hex y z).hom))
        (pack (move (M.whiskerR v z)).hom))
      (V (H (pack (M.interInv v (R z))) (I (M.whiskerR (R y) z)))
        (V (H (I (M.whiskerL y' (R z))) (Rop z (pack (move v).hom)))
          (H (pack (hex y' z).hom) (I (M.whiskerL x (M.whiskerR v z)))))) := by
  cells
theorem hex_nat₂_meaningful (y : M.Obj) {z z' : M.Obj} (w : M.Hom z z') :
    RawMeaningful
      (V (H (I (M.whiskerR (M.whiskerL y w) x)) (pack (A := M) (hex y z).hom))
        (pack (move (M.whiskerL y w)).hom))
      (V (H (L y (pack (move w).hom)) (I (M.whiskerR (R y) z)))
        (V (H (I (M.whiskerL y (R z'))) (pack (M.inter (R y) w)))
          (H (pack (hex y z').hom) (I (M.whiskerL x (M.whiskerL y w)))))) := by
  cells
theorem hex_assoc_meaningful (b c d : M.Obj) :
    RawMeaningful
      (V (H (I (M.whiskerL (M.tensor b c) (R d))) (Rop d (pack (A := M) (hex b c).hom)))
        (pack (hex (M.tensor b c) d).hom))
      (V (H (L b (pack (A := M) (hex c d).hom)) (I (M.whiskerR (R b) (M.tensor c d))))
        (pack (hex b (M.tensor c d)).hom)) := by
  cells
end Half

/-! ## The packed laws of 1-cells -/
section One
variable {X Y : Obj M} (f : M.Hom X.obj Y.obj)
  (cell : ∀ y : M.Obj, M.homBicat.Iso2 (M.comp₁ (Y.half.R y) (M.whiskerR f y))
    (M.comp₁ (M.whiskerL y f) (X.half.R y)))

theorem nat_meaningful {y y' : M.Obj} (v : M.Hom y y') :
    RawMeaningful
      (V (H (pack (M.inter v f)) (I (X.half.R y)))
        (V (H (I (M.whiskerR v Y.obj)) (pack (A := M) (cell y).hom))
          (V (H (pack (Y.half.move v).hom) (I (M.whiskerR f y)))
            (H (I (Y.half.R y')) (pack (M.inter f v))))))
      (V (H (I (M.whiskerL y' f)) (pack (X.half.move v).hom))
        (H (pack (cell y').hom) (I (M.whiskerL X.obj v)))) := by
  cells
theorem tens_meaningful (y z : M.Obj) :
    RawMeaningful
      (V (H (I (M.whiskerL (M.tensor y z) f)) (pack (A := M) (X.half.hex y z).hom))
        (pack (cell (M.tensor y z)).hom))
      (V (H (L y (pack (cell z).hom)) (I (M.whiskerR (X.half.R y) z)))
        (V (H (I (M.whiskerL y (Y.half.R z))) (Rop z (pack (cell y).hom)))
          (H (pack (Y.half.hex y z).hom) (I (M.whiskerR f (M.tensor y z)))))) := by
  cells
end One
end RawCells

/-! ## The packed axioms of a full braiding -/
section Axioms
open FreeAlt.Mixed.Full (Rop)
open FreeAlt.Mixed.Full.Boundary (Meaningful Singleton)
open Wire.Packed (SetC V H L pack I)

/-- Every `Braided` is its own shadow. -/
def selfShadow (A : Braided) : Shadow A A.toGrayMonoid where
  ob a := a
  ar f := f
  val u := u
  val_id _ := rfl
  val_v u v := Raw.pv u v
  val_h u v := Raw.ph u v
  val_l a _ _ _ _ u := Raw.pl a u
  val_r u a := NormCoh.pr u a
  faithful h := Raw.inj h

theorem hex₁_nat₁_meaningful (A : Braided) {x x' : A.Obj} (u : A.Hom x x') (y z : A.Obj) : Meaningful
      (V (H (I (A.whiskerL z (A.whiskerR u y))) (pack (A.hex₁ x y z).hom))
      (pack (A.move₁ (A.whiskerR u y) z).hom))
      (V (H (Rop y (pack (A.move₁ u z).hom)) (I (A.whiskerL x (A.R y z))))
      (V (H (I (A.whiskerR (A.R x' z) y))
          (pack (A.G.interInv u (A.R y z))))
        (H (pack (A.hex₁ x' y z).hom) (I (A.whiskerR (A.whiskerR u y) z))))) :=
  (both_hex₁_nat₁ (selfShadow A) u y z).meaningful

theorem hex₁_nat₂_meaningful (A : Braided) (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') (z : A.Obj) : Meaningful
      (V (H (I (A.whiskerL z (A.whiskerL x v))) (pack (A.hex₁ x y z).hom))
      (pack (A.move₁ (A.whiskerL x v) z).hom))
      (V (H (pack (A.inter (A.R x z) v)) (I (A.whiskerL x (A.R y z))))
      (V (H (I (A.whiskerR (A.R x z) y')) (L x (pack (A.move₁ v z).hom)))
        (H (pack (A.hex₁ x y' z).hom) (I (A.whiskerR (A.whiskerL x v) z))))) :=
  (both_hex₁_nat₂ (selfShadow A) x v z).meaningful

theorem hex₁_nat₃_meaningful (A : Braided) (x y : A.Obj) {z z' : A.Obj} (w : A.Hom z z') : Meaningful
      (V (H (I (A.whiskerR w (A.tensor x y))) (pack (A.hex₁ x y z).hom))
      (pack (A.move₂ (A.tensor x y) w).hom))
      (V (H (Rop y (pack (A.move₂ x w).hom)) (I (A.whiskerL x (A.R y z))))
      (V (H (I (A.whiskerR (A.R x z') y)) (L x (pack (A.move₂ y w).hom)))
        (H (pack (A.hex₁ x y z').hom) (I (A.whiskerL (A.tensor x y) w))))) :=
  (both_hex₁_nat₃ (selfShadow A) x y w).meaningful

theorem hex₂_nat₁_meaningful (A : Braided) {x x' : A.Obj} (u : A.Hom x x') (y z : A.Obj) : Meaningful
      (V (H (I (A.whiskerL (A.tensor y z) u)) (pack (A.hex₂ x y z).hom))
      (pack (A.move₁ u (A.tensor y z)).hom))
      (V (H (L y (pack (A.move₁ u z).hom)) (I (A.whiskerR (A.R x y) z)))
      (V (H (I (A.whiskerL y (A.R x' z))) (Rop z (pack (A.move₁ u y).hom)))
        (H (pack (A.hex₂ x' y z).hom) (I (A.whiskerR u (A.tensor y z)))))) :=
  (both_hex₂_nat₁ (selfShadow A) u y z).meaningful

theorem hex₂_nat₂_meaningful (A : Braided) (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') (z : A.Obj) : Meaningful
      (V (H (I (A.whiskerR (A.whiskerR v z) x)) (pack (A.hex₂ x y z).hom))
      (pack (A.move₂ x (A.whiskerR v z)).hom))
      (V (H (pack (A.G.interInv v (A.R x z))) (I (A.whiskerR (A.R x y) z)))
      (V (H (I (A.whiskerL y' (A.R x z))) (Rop z (pack (A.move₂ x v).hom)))
        (H (pack (A.hex₂ x y' z).hom) (I (A.whiskerL x (A.whiskerR v z)))))) :=
  (both_hex₂_nat₂ (selfShadow A) x v z).meaningful

theorem hex₂_nat₃_meaningful (A : Braided) (x y : A.Obj) {z z' : A.Obj} (w : A.Hom z z') : Meaningful
      (V (H (I (A.whiskerR (A.whiskerL y w) x)) (pack (A.hex₂ x y z).hom))
      (pack (A.move₂ x (A.whiskerL y w)).hom))
      (V (H (L y (pack (A.move₂ x w).hom)) (I (A.whiskerR (A.R x y) z)))
      (V (H (I (A.whiskerL y (A.R x z'))) (pack (A.inter (A.R x y) w)))
        (H (pack (A.hex₂ x y z').hom) (I (A.whiskerL x (A.whiskerL y w)))))) :=
  (both_hex₂_nat₃ (selfShadow A) x y w).meaningful

theorem hex₁_assoc_meaningful (A : Braided) (a b c d : A.Obj) : Meaningful
      (V (H (Rop c (pack (A.hex₁ a b d).hom))
        (I (A.whiskerL (A.tensor a b) (A.R c d))))
      (pack (A.hex₁ (A.tensor a b) c d).hom))
      (V (H (I (A.whiskerR (A.R a d) (A.tensor b c)))
        (L a (pack (A.hex₁ b c d).hom)))
      (pack (A.hex₁ a (A.tensor b c) d).hom)) :=
  (both_hex₁_assoc (selfShadow A) a b c d).meaningful

theorem hex₂_assoc_meaningful (A : Braided) (a b c d : A.Obj) : Meaningful
      (V (H (I (A.whiskerL (A.tensor b c) (A.R a d)))
        (Rop d (pack (A.hex₂ a b c).hom)))
      (pack (A.hex₂ a (A.tensor b c) d).hom))
      (V (H (L b (pack (A.hex₂ a c d).hom))
        (I (A.whiskerR (A.R a b) (A.tensor c d))))
      (pack (A.hex₂ a b (A.tensor c d)).hom)) :=
  (both_hex₂_assoc (selfShadow A) a b c d).meaningful

theorem hex_mixed_meaningful (A : Braided) (a b c d : A.Obj) : Meaningful
      (V (H (I (A.whiskerR (A.whiskerL c (A.R a d)) b))
        (H (pack (A.inter (A.R a c) (A.R b d)))
          (I (A.whiskerL a (A.whiskerR (A.R b c) d)))))
      (V (H (Rop b (pack (A.hex₂ a c d).hom)) (L a (pack (A.hex₂ b c d).hom)))
        (pack (A.hex₁ a b (A.tensor c d)).hom)))
      (V (H (L c (pack (A.hex₁ a b d).hom)) (Rop d (pack (A.hex₁ a b c).hom)))
      (pack (A.hex₂ (A.tensor a b) c d).hom)) :=
  (both_hex_mixed (selfShadow A) a b c d).meaningful

theorem yang_baxter_meaningful (A : Braided) (a b c : A.Obj) : Meaningful
      (V (H (I (A.whiskerL c (A.R a b))) (pack (A.hex₁ a b c).hom))
      (V (pack (A.move₁ (A.R a b) c).hom)
        (H (pack (A.hex₁ b a c).inv) (I (A.whiskerR (A.R a b) c)))))
      (V (H (pack (A.hex₂ a c b).hom) (I (A.whiskerL a (A.R b c))))
      (V (pack (A.move₂ a (A.R b c)).inv)
        (H (I (A.whiskerR (A.R b c) a)) (pack (A.hex₂ a b c).inv)))) :=
  (both_yang_baxter (selfShadow A) a b c).meaningful

/-- For the centre of any Gray-monoid, for instance, both sides of B4 are singletons. -/
theorem center_yang_baxter_inhabited (M : GrayMonoid) (X Y Z : Obj M) :
    ∃ P Q : SetC (centerBraided M), Singleton P ∧ Singleton Q ∧ P = Q :=
  ⟨_, _, (yang_baxter_meaningful (centerBraided M) X Y Z).left,
    (yang_baxter_meaningful (centerBraided M) X Y Z).right, (drinfeldCenter M).yang_baxter X Y Z⟩
end Axioms
end TriDHTT.CransPowers.Adjoint.Drinfeld
