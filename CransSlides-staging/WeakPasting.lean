import WeakNormCoherence

/-!
# A pasting calculus for 2-cells of a Gray monoid

`Raw.SetC M` represents a 2-cell by the singleton set of its boxed form, so that
casts along equalities of 1-cells disappear. This file adds *contexts*: a 2-cell
`X` whiskered by 1-cells on both sides is written `W l X r`. Contexts compose
strictly associatively, and a pasting is a vertical chain of whiskered cells. The two rules used later are `exch`, which slides two independent
cells past one another, and `W_congr`, which replaces a cell inside a context.
All rules hold without side conditions, since an ill-typed composite is empty on
both sides.
-/

namespace TriDHTT.CransPowers.Adjoint.Transport.Pasting
open Bridge Raw NormCoh
set_option autoImplicit false

variable {M : GrayMonoid}

/-- A 1-cell with its endpoints packed away. -/
inductive Arr (M : GrayMonoid) : Type
  | of {x y : M.Obj} (f : M.Hom x y)

/-- A context: a set of 1-cells in which each endpoint determines the member. -/
structure Ctx (M : GrayMonoid) where
  mem : Arr M → Prop
  src : ∀ {x y y' : M.Obj} {f : M.Hom x y} {g : M.Hom x y'},
    mem (.of f) → mem (.of g) → Arr.of f = Arr.of g
  tgt : ∀ {x x' y : M.Obj} {f : M.Hom x y} {g : M.Hom x' y},
    mem (.of f) → mem (.of g) → Arr.of f = Arr.of g

namespace Ctx

theorem ext {p q : Ctx M} (h : ∀ a, p.mem a ↔ q.mem a) : p = q := by
  obtain ⟨m, s, t⟩ := p
  obtain ⟨m', s', t'⟩ := q
  have e : m = m' := funext fun a => propext (h a)
  cases e; rfl

/-- The context given by one 1-cell. -/
def arr {x y : M.Obj} (f : M.Hom x y) : Ctx M where
  mem a := a = .of f
  src h k := h.trans k.symm
  tgt h k := h.trans k.symm

/-- The empty context: all identity 1-cells. -/
def one : Ctx M where
  mem a := ∃ x : M.Obj, a = .of (M.id₁ x)
  src h k := by
    obtain ⟨_, h⟩ := h; obtain ⟨_, k⟩ := k
    cases h; cases k; rfl
  tgt h k := by
    obtain ⟨_, h⟩ := h; obtain ⟨_, k⟩ := k
    cases h; cases k; rfl

/-- Composition of contexts. -/
def comp (p q : Ctx M) : Ctx M where
  mem a := ∃ (x y w : M.Obj) (g : M.Hom y w) (f : M.Hom x y),
    p.mem (.of g) ∧ q.mem (.of f) ∧ a = .of (M.comp₁ g f)
  src h k := by
    obtain ⟨_, _, _, g, f, hg, hf, h⟩ := h
    obtain ⟨_, _, _, g', f', hg', hf', k⟩ := k
    cases h; cases k
    cases q.src hf hf'
    cases p.src hg hg'
    rfl
  tgt h k := by
    obtain ⟨_, _, _, g, f, hg, hf, h⟩ := h
    obtain ⟨_, _, _, g', f', hg', hf', k⟩ := k
    cases h; cases k
    cases p.tgt hg hg'
    cases q.tgt hf hf'
    rfl

theorem assoc (p q r : Ctx M) : comp (comp p q) r = comp p (comp q r) := by
  refine ext fun a => ⟨?_, ?_⟩
  · rintro ⟨_, _, _, _, h, ⟨_, _, _, f, g, hf, hg, e⟩, hh, rfl⟩
    cases e
    exact ⟨_, _, _, f, _, hf, ⟨_, _, _, g, h, hg, hh, rfl⟩,
      congrArg Arr.of (M.hom2Cat.assoc₁ f g h)⟩
  · rintro ⟨_, _, _, f, _, hf, ⟨_, _, _, g, h, hg, hh, e⟩, rfl⟩
    cases e
    exact ⟨_, _, _, _, h, ⟨_, _, _, f, g, hf, hg, rfl⟩, hh,
      congrArg Arr.of (M.hom2Cat.assoc₁ f g h).symm⟩

theorem one_comp (p : Ctx M) : comp one p = p := by
  refine ext fun a => ⟨?_, ?_⟩
  · rintro ⟨_, _, _, _, f, ⟨_, e⟩, hf, rfl⟩
    cases e
    exact (congrArg (fun t => p.mem (.of t)) (M.hom2Cat.id_comp₁ f)).mpr hf
  · intro h; cases a with
    | of f => exact ⟨_, _, _, _, f, ⟨_, rfl⟩, h, congrArg Arr.of (M.hom2Cat.id_comp₁ f).symm⟩

theorem comp_one (p : Ctx M) : comp p one = p := by
  refine ext fun a => ⟨?_, ?_⟩
  · rintro ⟨_, _, _, f, _, hf, ⟨_, e⟩, rfl⟩
    cases e
    exact (congrArg (fun t => p.mem (.of t)) (M.hom2Cat.comp₁_id f)).mpr hf
  · intro h; cases a with
    | of f => exact ⟨_, _, _, f, _, h, ⟨_, rfl⟩, congrArg Arr.of (M.hom2Cat.comp₁_id f).symm⟩

theorem arr_comp {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) :
    arr (M.comp₁ g f) = comp (arr g) (arr f) := by
  refine ext fun a => ⟨?_, ?_⟩
  · intro h; exact ⟨_, _, _, g, f, rfl, rfl, h⟩
  · rintro ⟨_, _, _, _, _, hg, hf, h⟩
    cases hg; cases hf; exact h

theorem arr_box {x y x' y' : M.Obj} {f : M.Hom x y} {g : M.Hom x' y'}
    (h : Arr.of f = Arr.of g) : arr f = arr g := by cases h; rfl

theorem box_arr {x y x' y' : M.Obj} {f : M.Hom x y} {g : M.Hom x' y'}
    (h : arr f = arr g) : Arr.of f = Arr.of g := by
  have k : (arr g).mem (.of f) := h ▸ (show (arr f).mem (.of f) from rfl)
  exact k

theorem arr_id_comp {x y : M.Obj} (f : M.Hom x y) : comp (arr (M.id₁ y)) (arr f) = arr f :=
  (arr_comp _ _).symm.trans (congrArg arr (M.hom2Cat.id_comp₁ f))
theorem arr_comp_id {x y : M.Obj} (f : M.Hom x y) : comp (arr f) (arr (M.id₁ x)) = arr f :=
  (arr_comp _ _).symm.trans (congrArg arr (M.hom2Cat.comp₁_id f))
theorem arr_id_comp' {x y : M.Obj} (f : M.Hom x y) (r : Ctx M) :
    comp (arr (M.id₁ y)) (comp (arr f) r) = comp (arr f) r := by
  rw [← assoc, arr_id_comp]
theorem arr_comp_id' {x y : M.Obj} (f : M.Hom x y) (r : Ctx M) :
    comp (arr f) (comp (arr (M.id₁ x)) r) = comp (arr f) r := by
  rw [← assoc, arr_comp_id]

theorem arr_cast {x y : M.Obj} (e : x = y) : arr (M.eqToHom₁ e) = arr (M.id₁ x) := by
  cases e; rfl
theorem arr_cast_comp {x y z : M.Obj} (e : y = z) (f : M.Hom x y) :
    comp (arr (M.eqToHom₁ e)) (arr f) = arr f := by cases e; exact arr_id_comp f
theorem arr_comp_cast {x y z : M.Obj} (g : M.Hom y z) (e : x = y) :
    comp (arr g) (arr (M.eqToHom₁ e)) = arr g := by cases e; exact arr_comp_id g
theorem arr_cast_comp' {x y z : M.Obj} (e : y = z) (f : M.Hom x y) (r : Ctx M) :
    comp (arr (M.eqToHom₁ e)) (comp (arr f) r) = comp (arr f) r := by
  rw [← assoc, arr_cast_comp]
theorem arr_comp_cast' {x y z : M.Obj} (g : M.Hom y z) (e : x = y) (r : Ctx M) :
    comp (arr g) (comp (arr (M.eqToHom₁ e)) r) = comp (arr g) r := by
  rw [← assoc, arr_comp_cast]
end Ctx
open Ctx (arr one)
@[inherit_doc] scoped infixr:70 " ⋄ " => Ctx.comp

/-! ## Whiskered cells -/

/-- `X` with the context `l` applied after it and `r` applied before it. -/
def W (l : Ctx M) (X : SetC M) (r : Ctx M) : SetC M := fun z =>
  ∃ (w x y v : M.Obj) (p : M.Hom y v) (q : M.Hom w x) (f g : M.Hom x y) (t : M.Hom2 f g),
    l.mem (.of p) ∧ r.mem (.of q) ∧ X (.of t) ∧ H (I p) (H (pack t) (I q)) z

theorem W_one (X : SetC M) : W one X one = X := by
  funext z; apply propext; constructor
  · rintro ⟨_, _, _, _, _, _, _, _, t, ⟨_, hp⟩, ⟨_, hq⟩, hX, hz⟩
    cases hp; cases hq
    rw [pre_id, post_id] at hz
    unfold pack at hz; cases hz; exact hX
  · intro h; cases z with
    | of t =>
      refine ⟨_, _, _, _, M.id₁ _, M.id₁ _, _, _, t, ⟨_, rfl⟩, ⟨_, rfl⟩, h, ?_⟩
      rw [pre_id, post_id]; exact rfl

/-- Contexts accumulate. -/
theorem W_W (l l' : Ctx M) (X : SetC M) (r r' : Ctx M) :
    W l (W l' X r') r = W (l ⋄ l') X (r' ⋄ r) := by
  funext z; apply propext; constructor
  · rintro ⟨_, _, _, _, p, q, _, _, s, hp, hq, ⟨_, _, _, _, p', q', f, g, t, hp', hq', hX, hs⟩, hz⟩
    rw [← ph, ← ph] at hs
    unfold pack at hs; cases hs
    refine ⟨_, _, _, _, _, _, f, g, t,
      ⟨_, _, _, p, p', hp, hp', rfl⟩, ⟨_, _, _, q', q, hq', hq, rfl⟩, hX, ?_⟩
    rw [ph, ph, ph_assoc, ph_assoc] at hz
    rw [← hh, ← hh, ph_assoc]
    exact hz
  · rintro ⟨_, _, _, _, _, _, f, g, t, ⟨_, _, _, p, p', hp, hp', e⟩, ⟨_, _, _, q', q, hq', hq, e'⟩, hX, hz⟩
    cases e; cases e'
    refine ⟨_, _, _, _, p, q, _, _, M.hcomp (M.id₂ p') (M.hcomp t (M.id₂ q')), hp, hq,
      ⟨_, _, _, _, p', q', f, g, t, hp', hq', hX, ?_⟩, ?_⟩
    · rw [← ph, ← ph]; exact rfl
    · rw [← hh, ← hh, ph_assoc] at hz
      rw [ph, ph, ph_assoc, ph_assoc]; exact hz

/-- Replace a cell inside a context. -/
theorem W_congr (l r : Ctx M) {X Y : SetC M} (h : X = Y) : W l X r = W l Y r := by rw [h]

theorem mid4 {x y z : M.Obj} {f₁ f₂ f₃ : M.Hom y z} {g₁ g₂ g₃ : M.Hom x y}
    (a : M.Hom2 f₂ f₃) (b : M.Hom2 f₁ f₂) (c : M.Hom2 g₂ g₃) (d : M.Hom2 g₁ g₂) :
    M.vcomp (M.hcomp a c) (M.hcomp b d) = M.hcomp (M.vcomp a b) (M.vcomp c d) :=
  M.hom2Cat.interchange a b c d
theorem idV {x y : M.Obj} {f g : M.Hom x y} (a : M.Hom2 f g) : M.vcomp (M.id₂ g) a = a :=
  M.hom2Cat.id_vcomp a
theorem Vid {x y : M.Obj} {f g : M.Hom x y} (a : M.Hom2 f g) : M.vcomp a (M.id₂ f) = a :=
  M.hom2Cat.vcomp_id a

/-- Two whiskered cells on the same typed boundary compose inside the context. -/
theorem W_vcomp (l : Ctx M) {x y : M.Obj} {f g h : M.Hom x y} (u : M.Hom2 g h) (v : M.Hom2 f g)
    (r : Ctx M) : W l (pack (M.vcomp u v)) r = V (W l (pack u) r) (W l (pack v) r) := by
  have key : ∀ {w a : M.Obj} (p : M.Hom y a) (q : M.Hom w x),
      H (I p) (H (pack (M.vcomp u v)) (I q)) =
        V (H (I p) (H (pack u) (I q))) (H (I p) (H (pack v) (I q))) := by
    intro w a p q
    rw [← ph, ← ph, ← ph, ← ph, ← ph, ← ph, ← pv]
    refine congrArg (pack (A := M)) ?_
    rw [mid4, mid4, idV, idV]
  funext z; apply propext; constructor
  · rintro ⟨_, _, _, _, p, q, _, _, t, hp, hq, hX, hz⟩
    unfold pack at hX; cases hX
    rw [key] at hz
    obtain ⟨_, _, _, _, _, a, b, ha, hb, rfl⟩ := hz
    exact ⟨_, _, _, _, _, a, b, ⟨_, _, _, _, p, q, _, _, u, hp, hq, rfl, ha⟩,
      ⟨_, _, _, _, p, q, _, _, v, hp, hq, rfl, hb⟩, rfl⟩
  · rintro ⟨_, _, _, _, _, a, b, ⟨_, _, _, _, p, q, _, _, _, hp, hq, hX, ha⟩,
      ⟨_, _, _, _, p', q', _, _, _, hp', hq', hY, hb⟩, rfl⟩
    unfold pack at hX hY; cases hX; cases hY
    cases l.src hp hp'; cases r.tgt hq hq'
    refine ⟨_, _, _, _, p, q, _, _, _, hp, hq, rfl, ?_⟩
    rw [key]
    exact ⟨_, _, _, _, _, a, b, ha, hb, rfl⟩

private theorem mergeL {x y z a w : M.Obj} {f g : M.Hom y z} {h k : M.Hom x y}
    (u : M.Hom2 f g) (v : M.Hom2 h k) (p : M.Hom z a) (q : M.Hom w x) :
    H (I p) (H (H (pack u) (pack v)) (I q)) =
      V (H (I p) (H (pack u) (I (M.comp₁ k q)))) (H (I (M.comp₁ p f)) (H (pack v) (I q))) := by
  have e : M.hcomp u (M.hcomp v (M.id₂ q)) =
      M.vcomp (M.hcomp u (M.id₂ (M.comp₁ k q))) (M.hcomp (M.id₂ f) (M.hcomp v (M.id₂ q))) := by
    rw [mid4, Vid, idV]
  have e' : M.hcomp (M.id₂ p) (M.hcomp u (M.hcomp v (M.id₂ q))) =
      M.vcomp (M.hcomp (M.id₂ p) (M.hcomp u (M.id₂ (M.comp₁ k q))))
        (M.hcomp (M.id₂ p) (M.hcomp (M.id₂ f) (M.hcomp v (M.id₂ q)))) := by
    rw [e]; exact ((mid4 (M.id₂ p) (M.id₂ p) _ _).trans (by rw [idV])).symm
  have k' := congrArg (pack (A := M)) e'
  rw [pv, ph, ph, ph, ph, ph, ph, ph, ph] at k'
  rw [ph_assoc, k', ← hh p f, ph_assoc]

private theorem mergeR {x y z a w : M.Obj} {f g : M.Hom y z} {h k : M.Hom x y}
    (u : M.Hom2 f g) (v : M.Hom2 h k) (p : M.Hom z a) (q : M.Hom w x) :
    H (I p) (H (H (pack u) (pack v)) (I q)) =
      V (H (I (M.comp₁ p g)) (H (pack v) (I q))) (H (I p) (H (pack u) (I (M.comp₁ h q)))) := by
  have e : M.hcomp u (M.hcomp v (M.id₂ q)) =
      M.vcomp (M.hcomp (M.id₂ g) (M.hcomp v (M.id₂ q))) (M.hcomp u (M.id₂ (M.comp₁ h q))) := by
    rw [mid4, Vid, idV]
  have e' : M.hcomp (M.id₂ p) (M.hcomp u (M.hcomp v (M.id₂ q))) =
      M.vcomp (M.hcomp (M.id₂ p) (M.hcomp (M.id₂ g) (M.hcomp v (M.id₂ q))))
        (M.hcomp (M.id₂ p) (M.hcomp u (M.id₂ (M.comp₁ h q)))) := by
    rw [e]; exact ((mid4 (M.id₂ p) (M.id₂ p) _ _).trans (by rw [idV])).symm
  have k' := congrArg (pack (A := M)) e'
  rw [pv, ph, ph, ph, ph, ph, ph, ph, ph] at k'
  rw [ph_assoc, k', ← hh p g, ph_assoc]

/-- A horizontal composite is the left cell after the right one. The two cells
need not be composable: both sides are then empty. -/
theorem W_H (l : Ctx M) {y z x y' : M.Obj} {f g : M.Hom y z} {h k : M.Hom x y'}
    (u : M.Hom2 f g) (v : M.Hom2 h k) (r : Ctx M) :
    W l (H (pack u) (pack v)) r =
      V (W l (pack u) (arr k ⋄ r)) (W (l ⋄ arr f) (pack v) r) := by
  funext z'; apply propext; constructor
  · rintro ⟨_, _, _, _, p, q, _, _, t, hp, hq, ⟨_, _, _, _, _, _, _, _, _, hu, hv, ht⟩, hz⟩
    unfold pack at hu hv; cases hu; cases hv; cases ht
    rw [ph, mergeL] at hz
    obtain ⟨_, _, _, _, _, a, b, ha, hb, rfl⟩ := hz
    exact ⟨_, _, _, _, _, a, b,
      ⟨_, _, _, _, p, _, _, _, _, hp, ⟨_, _, _, _, q, rfl, hq, rfl⟩, rfl, ha⟩,
      ⟨_, _, _, _, _, q, _, _, _, ⟨_, _, _, p, _, hp, rfl, rfl⟩, hq, rfl, hb⟩, rfl⟩
  · rintro ⟨_, _, _, _, _, a, b,
      ⟨_, _, _, _, p, _, _, _, _, hp, ⟨_, _, _, _, q, hk, hq, e⟩, hX, ha⟩,
      ⟨_, _, _, _, _, q', _, _, _, ⟨_, _, _, p', _, hp', hf, e'⟩, hq', hY, hb⟩, rfl⟩
    unfold pack at hX hY; cases hX; cases hY; cases e; cases e'; cases hk; cases hf
    cases l.src hp hp'; cases r.tgt hq hq'
    refine ⟨_, _, _, _, p, q, _, _, _, hp, hq,
      ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩, ?_⟩
    rw [ph, mergeL]
    exact ⟨_, _, _, _, _, a, b, ha, hb, rfl⟩

/-- The other order of the same composite. -/
theorem W_H' (l : Ctx M) {y z x y' : M.Obj} {f g : M.Hom y z} {h k : M.Hom x y'}
    (u : M.Hom2 f g) (v : M.Hom2 h k) (r : Ctx M) :
    W l (H (pack u) (pack v)) r =
      V (W (l ⋄ arr g) (pack v) r) (W l (pack u) (arr h ⋄ r)) := by
  funext z'; apply propext; constructor
  · rintro ⟨_, _, _, _, p, q, _, _, t, hp, hq, ⟨_, _, _, _, _, _, _, _, _, hu, hv, ht⟩, hz⟩
    unfold pack at hu hv; cases hu; cases hv; cases ht
    rw [ph, mergeR] at hz
    obtain ⟨_, _, _, _, _, a, b, ha, hb, rfl⟩ := hz
    exact ⟨_, _, _, _, _, a, b,
      ⟨_, _, _, _, _, q, _, _, _, ⟨_, _, _, p, _, hp, rfl, rfl⟩, hq, rfl, ha⟩,
      ⟨_, _, _, _, p, _, _, _, _, hp, ⟨_, _, _, _, q, rfl, hq, rfl⟩, rfl, hb⟩, rfl⟩
  · rintro ⟨_, _, _, _, _, a, b,
      ⟨_, _, _, _, _, q', _, _, _, ⟨_, _, _, p', _, hp', hf, e'⟩, hq', hY, ha⟩,
      ⟨_, _, _, _, p, _, _, _, _, hp, ⟨_, _, _, _, q, hk, hq, e⟩, hX, hb⟩, rfl⟩
    unfold pack at hX hY; cases hX; cases hY; cases e; cases e'; cases hk; cases hf
    cases l.src hp hp'; cases r.tgt hq hq'
    refine ⟨_, _, _, _, _, _, _, _, _, hp, hq,
      ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩, ?_⟩
    rw [ph, mergeR]
    exact ⟨_, _, _, _, _, a, b, ha, hb, rfl⟩

private theorem gapL (l : Ctx M) {y z x y' : M.Obj} {f g : M.Hom y z} {h k : M.Hom x y'}
    (u : M.Hom2 f g) (v : M.Hom2 h k) (m r : Ctx M) :
    W l (H (pack u) (W m (pack v) one)) r =
      V (W l (pack u) (m ⋄ arr k ⋄ r)) (W (l ⋄ arr f ⋄ m) (pack v) r) := by
  funext z'; apply propext; constructor
  · rintro ⟨_, _, _, _, p, q, _, _, t, hp, hq,
      ⟨_, _, _, _, _, _, _, _, s, hu, ⟨_, _, _, _, n, _, _, _, _, hn, ⟨_, h1⟩, hv, hs⟩, ht⟩, hz⟩
    unfold pack at hu hv; cases hu; cases hv; cases h1
    rw [pre_id, ← ph] at hs
    unfold pack at hs; cases hs; cases ht
    rw [ph, mergeL] at hz
    obtain ⟨_, _, _, _, _, a, b, ha, hb, rfl⟩ := hz
    refine ⟨_, _, _, _, _, a, b,
      ⟨_, _, _, _, p, _, _, _, _, hp, ⟨_, _, _, n, _, hn, ⟨_, _, _, _, q, rfl, hq, rfl⟩, ?_⟩, rfl, ha⟩,
      ⟨_, _, _, _, _, q, _, _, _, ⟨_, _, _, p, _, hp, ⟨_, _, _, _, n, rfl, hn, rfl⟩, rfl⟩, hq, rfl, ?_⟩, rfl⟩
    · exact congrArg Arr.of (M.hom2Cat.assoc₁ _ _ _)
    · rw [ph, ph_assoc, ← hh, ph_assoc] at hb
      rw [← hh, ← hh, ph_assoc, ph_assoc]; exact hb
  · rintro ⟨_, _, _, _, _, a, b,
      ⟨_, _, _, _, p, _, _, _, _, hp, ⟨_, _, _, n, _, hn, ⟨_, _, _, _, q, hk, hq, e2⟩, e⟩, hX, ha⟩,
      ⟨_, _, _, _, _, q', _, _, _, ⟨_, _, _, p', _, hp', ⟨_, _, _, _, n', hf, hn', e3⟩, e'⟩, hq', hY, hb⟩, rfl⟩
    unfold pack at hX hY; cases hX; cases hY; cases e2; cases e3; cases hk; cases hf; cases e; cases e'
    cases l.src hp hp'; cases r.tgt hq hq'; cases m.tgt hn hn'
    refine ⟨_, _, _, _, p, q, _, _, M.hcomp u (M.hcomp (M.id₂ n) v), hp, hq,
      ⟨_, _, _, _, _, _, _, u, M.hcomp (M.id₂ n) v, rfl,
        ⟨_, _, _, _, n, M.id₁ _, _, _, v, hn, ⟨_, rfl⟩, rfl, ?_⟩, rfl⟩, ?_⟩
    · rw [pre_id, ← ph]; exact rfl
    · rw [← hh, ← hh, ph_assoc, ph_assoc] at hb
      rw [ph, mergeL, ← hh (M.comp₁ n k) q, ← hh n k, ph_assoc, hh k q, hh n]
      refine ⟨_, _, _, _, _, a, b, ha, ?_, rfl⟩
      rw [ph, ph_assoc, ← hh, ph_assoc]; exact hb

private theorem gapR (l : Ctx M) {y z x y' : M.Obj} {f g : M.Hom y z} {h k : M.Hom x y'}
    (u : M.Hom2 f g) (v : M.Hom2 h k) (m r : Ctx M) :
    W l (H (pack u) (W m (pack v) one)) r =
      V (W (l ⋄ arr g ⋄ m) (pack v) r) (W l (pack u) (m ⋄ arr h ⋄ r)) := by
  funext z'; apply propext; constructor
  · rintro ⟨_, _, _, _, p, q, _, _, t, hp, hq,
      ⟨_, _, _, _, _, _, _, _, s, hu, ⟨_, _, _, _, n, _, _, _, _, hn, ⟨_, h1⟩, hv, hs⟩, ht⟩, hz⟩
    unfold pack at hu hv; cases hu; cases hv; cases h1
    rw [pre_id, ← ph] at hs
    unfold pack at hs; cases hs; cases ht
    rw [ph, mergeR] at hz
    obtain ⟨_, _, _, _, _, a, b, ha, hb, rfl⟩ := hz
    refine ⟨_, _, _, _, _, a, b,
      ⟨_, _, _, _, _, q, _, _, _, ⟨_, _, _, p, _, hp, ⟨_, _, _, _, n, rfl, hn, rfl⟩, rfl⟩, hq, rfl, ?_⟩,
      ⟨_, _, _, _, p, _, _, _, _, hp, ⟨_, _, _, n, _, hn, ⟨_, _, _, _, q, rfl, hq, rfl⟩, ?_⟩, rfl, hb⟩, rfl⟩
    · rw [ph, ph_assoc, ← hh, ph_assoc] at ha
      rw [← hh, ← hh, ph_assoc, ph_assoc]; exact ha
    · exact congrArg Arr.of (M.hom2Cat.assoc₁ _ _ _)
  · rintro ⟨_, _, _, _, _, a, b,
      ⟨_, _, _, _, _, q', _, _, _, ⟨_, _, _, p', _, hp', ⟨_, _, _, _, n', hf, hn', e3⟩, e'⟩, hq', hY, ha⟩,
      ⟨_, _, _, _, p, _, _, _, _, hp, ⟨_, _, _, n, _, hn, ⟨_, _, _, _, q, hk, hq, e2⟩, e⟩, hX, hb⟩, rfl⟩
    unfold pack at hX hY; cases hX; cases hY; cases e2; cases e3; cases hk; cases hf; cases e; cases e'
    cases l.src hp hp'; cases r.tgt hq hq'; cases m.tgt hn hn'
    refine ⟨_, _, _, _, _, _, _, _, M.hcomp u (M.hcomp (M.id₂ n) v), hp, hq,
      ⟨_, _, _, _, _, _, _, u, M.hcomp (M.id₂ n) v, rfl,
        ⟨_, _, _, _, n, M.id₁ _, _, _, v, hn, ⟨_, rfl⟩, rfl, ?_⟩, rfl⟩, ?_⟩
    · rw [pre_id, ← ph]; exact rfl
    · rw [← hh, ← hh, ph_assoc, ph_assoc] at ha
      rw [ph, mergeR, ← hh (M.comp₁ n h) _, ← hh n h, ph_assoc, hh h _, hh n]
      refine ⟨_, _, _, _, _, a, b, ?_, hb, rfl⟩
      rw [ph, ph_assoc, ← hh, ph_assoc]; exact ha

/-- **Exchange.** The cell `u` on the left and the cell `v` on the right, with the
context `m` between them, may be applied in either order. -/
theorem exch (l : Ctx M) {y z x y' : M.Obj} {f g : M.Hom y z} {h k : M.Hom x y'}
    (u : M.Hom2 f g) (v : M.Hom2 h k) (m r : Ctx M) :
    V (W l (pack u) (m ⋄ arr k ⋄ r)) (W (l ⋄ arr f ⋄ m) (pack v) r) =
      V (W (l ⋄ arr g ⋄ m) (pack v) r) (W l (pack u) (m ⋄ arr h ⋄ r)) :=
  (gapL l u v m r).symm.trans (gapR l u v m r)

/-- Exchange below further cells. -/
theorem exch' (l : Ctx M) {y z x y' : M.Obj} {f g : M.Hom y z} {h k : M.Hom x y'}
    (u : M.Hom2 f g) (v : M.Hom2 h k) (m r : Ctx M) (X : SetC M) :
    V (W l (pack u) (m ⋄ arr k ⋄ r)) (V (W (l ⋄ arr f ⋄ m) (pack v) r) X) =
      V (W (l ⋄ arr g ⋄ m) (pack v) r) (V (W l (pack u) (m ⋄ arr h ⋄ r)) X) := by
  rw [← pv_assoc, exch, pv_assoc]

/-! ## Normal form of a pasting

The lemmas below turn a typed composite into a vertical chain of whiskered atoms.
-/

theorem W_top (X : SetC M) : X = W one X one := (W_one X).symm

theorem W_castL (l r : Ctx M) {x y : M.Obj} {f g h : M.Hom x y} (e : g = h) (u : M.Hom2 f g) :
    W l (pack (M.vcomp (M.eqToHom₂ e) u)) r = W l (pack u) r := W_congr l r (vl e u)
theorem W_castR (l r : Ctx M) {x y : M.Obj} {f g h : M.Hom x y} (u : M.Hom2 g h) (e : f = g) :
    W l (pack (M.vcomp u (M.eqToHom₂ e))) r = W l (pack u) r := W_congr l r (vr u e)
theorem W_idL (l r : Ctx M) {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) :
    W l (pack (M.vcomp (M.id₂ g) u)) r = W l (pack u) r :=
  W_congr l r (congrArg (pack (A := M)) (idV u))
theorem W_idR (l r : Ctx M) {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) :
    W l (pack (M.vcomp u (M.id₂ f))) r = W l (pack u) r :=
  W_congr l r (congrArg (pack (A := M)) (Vid u))

theorem W_hcomp (l : Ctx M) {x y z : M.Obj} {f g : M.Hom y z} {h k : M.Hom x y}
    (u : M.Hom2 f g) (v : M.Hom2 h k) (r : Ctx M) :
    W l (pack (M.hcomp u v)) r =
      V (W l (pack u) (arr k ⋄ r)) (W (l ⋄ arr f) (pack v) r) :=
  (W_congr l r (ph u v)).trans (W_H l u v r)

theorem W_arrL {x y : M.Obj} (p : M.Hom x y) (X : SetC M) : H (I p) X = W (arr p) X one := by
  funext z; apply propext; constructor
  · rintro ⟨_, _, _, _, _, _, _, _, t, hp, hX, rfl⟩
    change Box.of (A := M) _ = Box.of (M.id₂ p) at hp; cases hp
    refine ⟨_, _, _, _, p, M.id₁ _, _, _, t, rfl, ⟨_, rfl⟩, hX, ?_⟩
    rw [pre_id, ← ph]; exact rfl
  · rintro ⟨_, _, _, _, _, _, _, _, t, hp, ⟨_, hq⟩, hX, hz⟩
    cases hp; cases hq
    rw [pre_id, ← ph] at hz
    unfold pack at hz; cases hz
    exact ⟨_, _, _, _, _, _, _, _, _, rfl, hX, rfl⟩

theorem W_arrR {x y : M.Obj} (X : SetC M) (q : M.Hom x y) : H X (I q) = W one X (arr q) := by
  funext z; apply propext; constructor
  · rintro ⟨_, _, _, _, _, _, _, t, _, hX, hq, rfl⟩
    change Box.of (A := M) _ = Box.of (M.id₂ q) at hq; cases hq
    refine ⟨_, _, _, _, M.id₁ _, q, _, _, t, ⟨_, rfl⟩, rfl, hX, ?_⟩
    rw [← ph, post_id]; exact rfl
  · rintro ⟨_, _, _, _, _, _, _, _, t, ⟨_, hp⟩, hq, hX, hz⟩
    cases hp; cases hq
    rw [← ph, post_id] at hz
    unfold pack at hz; cases hz
    exact ⟨_, _, _, _, _, _, _, _, _, hX, rfl, rfl⟩

theorem W_HL (l : Ctx M) {x y : M.Obj} (p : M.Hom x y) (X : SetC M) (r : Ctx M) :
    W l (H (I p) X) r = W (l ⋄ arr p) X r := by rw [W_arrL, W_W, Ctx.one_comp]
theorem W_HR (l : Ctx M) {x y : M.Obj} (X : SetC M) (q : M.Hom x y) (r : Ctx M) :
    W l (H X (I q)) r = W l X (arr q ⋄ r) := by rw [W_arrR, W_W, Ctx.comp_one]

theorem W_preW (l : Ctx M) {x y z : M.Obj} (p : M.Hom y z) {f g : M.Hom x y} (u : M.Hom2 f g)
    (r : Ctx M) : W l (pack (M.hcomp (M.id₂ p) u)) r = W (l ⋄ arr p) (pack u) r := by
  rw [ph, W_HL]
theorem W_postW (l : Ctx M) {x y z : M.Obj} {f g : M.Hom y z} (u : M.Hom2 f g) (q : M.Hom x y)
    (r : Ctx M) : W l (pack (M.hcomp u (M.id₂ q))) r = W l (pack u) (arr q ⋄ r) := by
  rw [ph, W_HR]
theorem W_preC (l : Ctx M) {x y z : M.Obj} {p p' : M.Hom y z} (e : p = p') {f g : M.Hom x y}
    (u : M.Hom2 f g) (r : Ctx M) :
    W l (pack (M.hcomp (M.eqToHom₂ e) u)) r = W (l ⋄ arr p) (pack u) r := by
  cases e; exact W_preW l p u r
theorem W_postC (l : Ctx M) {x y z : M.Obj} {f g : M.Hom y z} (u : M.Hom2 f g) {q q' : M.Hom x y}
    (e : q = q') (r : Ctx M) :
    W l (pack (M.hcomp u (M.eqToHom₂ e))) r = W l (pack u) (arr q ⋄ r) := by
  cases e; exact W_postW l u q r
theorem W_wL (l : Ctx M) {x y z : M.Obj} (p : M.Hom y z) {f g : M.Hom x y} (u : M.Hom2 f g)
    (r : Ctx M) : W l (pack (M.whiskerL₁ p u)) r = W (l ⋄ arr p) (pack u) r := W_preW l p u r
theorem W_wR (l : Ctx M) {x y z : M.Obj} {f g : M.Hom y z} (u : M.Hom2 f g) (q : M.Hom x y)
    (r : Ctx M) : W l (pack (M.whiskerR₁ u q)) r = W l (pack u) (arr q ⋄ r) := W_postW l u q r

/-! ### Whiskering by objects -/

theorem oL_vcomp (a : M.Obj) {x y : M.Obj} {f g h : M.Hom x y} (u : M.Hom2 g h) (v : M.Hom2 f g) :
    M.whiskerL2 a (M.vcomp u v) = M.vcomp (M.whiskerL2 a u) (M.whiskerL2 a v) :=
  M.G.whiskerL₃_vcomp a u v
theorem oR_vcomp {x y : M.Obj} {f g h : M.Hom x y} (u : M.Hom2 g h) (v : M.Hom2 f g) (c : M.Obj) :
    M.whiskerR2 (M.vcomp u v) c = M.vcomp (M.whiskerR2 u c) (M.whiskerR2 v c) :=
  M.G.whiskerR₃_vcomp u v c
theorem oL_id (a : M.Obj) {x y : M.Obj} (f : M.Hom x y) :
    M.whiskerL2 a (M.id₂ f) = M.id₂ (M.whiskerL a f) := M.G.whiskerL₃_id a f
theorem oR_id {x y : M.Obj} (f : M.Hom x y) (c : M.Obj) :
    M.whiskerR2 (M.id₂ f) c = M.id₂ (M.whiskerR f c) := M.G.whiskerR₃_id f c
theorem oL_cast (a : M.Obj) {x y : M.Obj} {f g : M.Hom x y} (e : f = g) :
    M.whiskerL2 a (M.eqToHom₂ e) = M.eqToHom₂ (congrArg (M.whiskerL a) e) := by
  cases e; exact oL_id a f
theorem oR_cast {x y : M.Obj} {f g : M.Hom x y} (e : f = g) (c : M.Obj) :
    M.whiskerR2 (M.eqToHom₂ e) c = M.eqToHom₂ (congrArg (fun t => M.whiskerR t c) e) := by
  cases e; exact oR_id f c

theorem oL_hcomp (a : M.Obj) {x y z : M.Obj} {f g : M.Hom y z} {h k : M.Hom x y}
    (u : M.Hom2 f g) (v : M.Hom2 h k) :
    pack (M.whiskerL2 a (M.hcomp u v)) = pack (M.hcomp (M.whiskerL2 a u) (M.whiskerL2 a v)) :=
  (vl _ _).symm.trans ((congrArg (pack (A := M)) (M.G.whiskerL₃_hcomp a u v)).trans (vr _ _))
theorem oR_hcomp {x y z : M.Obj} {f g : M.Hom y z} {h k : M.Hom x y}
    (u : M.Hom2 f g) (v : M.Hom2 h k) (c : M.Obj) :
    pack (M.whiskerR2 (M.hcomp u v) c) = pack (M.hcomp (M.whiskerR2 u c) (M.whiskerR2 v c)) :=
  (vl _ _).symm.trans ((congrArg (pack (A := M)) (M.G.whiskerR₃_hcomp u v c)).trans (vr _ _))
theorem oL_L (a b : M.Obj) {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) :
    pack (M.whiskerL2 a (M.whiskerL2 b u)) = pack (M.whiskerL2 (M.tensor a b) u) :=
  ((hl _ _).symm.trans ((vl _ _).symm.trans
    ((congrArg (pack (A := M)) (M.G.comp_whiskerL₃ a b u)).trans ((vr _ _).trans (hr _ _))))).symm
theorem oR_R {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) (b c : M.Obj) :
    pack (M.whiskerR2 (M.whiskerR2 u b) c) = pack (M.whiskerR2 u (M.tensor b c)) :=
  (hl _ _).symm.trans ((vl _ _).symm.trans
    ((congrArg (pack (A := M)) (M.G.whiskerR_comp₃ u b c)).trans ((vr _ _).trans (hr _ _))))
theorem oR_L (a : M.Obj) {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) (c : M.Obj) :
    pack (M.whiskerR2 (M.whiskerL2 a u) c) = pack (M.whiskerL2 a (M.whiskerR2 u c)) :=
  (hl _ _).symm.trans ((vl _ _).symm.trans
    ((congrArg (pack (A := M)) (M.G.whisker_mid₃ a u c)).trans ((vr _ _).trans (hr _ _))))
theorem oL_unit {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) :
    pack (M.whiskerL2 M.unit u) = pack u :=
  (hl _ _).symm.trans ((vl _ _).symm.trans
    ((congrArg (pack (A := M)) (M.G.id_whiskerL₃ u)).trans ((vr _ _).trans (hr _ _))))
theorem oR_unit {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) :
    pack (M.whiskerR2 u M.unit) = pack u :=
  (hl _ _).symm.trans ((vl _ _).symm.trans
    ((congrArg (pack (A := M)) (M.G.whiskerR_id₃ u)).trans ((vr _ _).trans (hr _ _))))

namespace Ctx
theorem L_comp (a : M.Obj) {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) :
    arr (M.whiskerL a (M.comp₁ g f)) = arr (M.whiskerL a g) ⋄ arr (M.whiskerL a f) :=
  (congrArg arr (M.G.whiskerL₂_comp a g f)).trans (arr_comp _ _)
theorem R_comp {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) (c : M.Obj) :
    arr (M.whiskerR (M.comp₁ g f) c) = arr (M.whiskerR g c) ⋄ arr (M.whiskerR f c) :=
  (congrArg arr (M.G.whiskerR₂_comp g f c)).trans (arr_comp _ _)
theorem L_id (a x : M.Obj) : arr (M.whiskerL a (M.id₁ x)) = arr (M.id₁ (M.tensor a x)) :=
  congrArg arr (M.G.whiskerL₂_id a x)
theorem R_id (x c : M.Obj) : arr (M.whiskerR (M.id₁ x) c) = arr (M.id₁ (M.tensor x c)) :=
  congrArg arr (M.G.whiskerR₂_id x c)
theorem L_cast (a : M.Obj) {x y : M.Obj} (e : x = y) :
    arr (M.whiskerL a (M.eqToHom₁ e)) = arr (M.eqToHom₁ (congrArg (M.tensor a) e)) := by
  cases e; exact L_id a x
theorem R_cast {x y : M.Obj} (e : x = y) (c : M.Obj) :
    arr (M.whiskerR (M.eqToHom₁ e) c) = arr (M.eqToHom₁ (congrArg (fun t => M.tensor t c) e)) := by
  cases e; exact R_id x c
theorem L_L (a b : M.Obj) {x y : M.Obj} (f : M.Hom x y) :
    arr (M.whiskerL a (M.whiskerL b f)) = arr (M.whiskerL (M.tensor a b) f) :=
  ((arr_cast_comp _ _).symm.trans ((arr_comp _ _).symm.trans
    ((congrArg arr (M.G.comp_whiskerL₂ a b f)).trans
      ((arr_comp _ _).trans (arr_comp_cast _ _))))).symm
theorem R_R {x y : M.Obj} (f : M.Hom x y) (b c : M.Obj) :
    arr (M.whiskerR (M.whiskerR f b) c) = arr (M.whiskerR f (M.tensor b c)) :=
  (arr_cast_comp _ _).symm.trans ((arr_comp _ _).symm.trans
    ((congrArg arr (M.G.whiskerR_comp₂ f b c)).trans
      ((arr_comp _ _).trans (arr_comp_cast _ _))))
theorem R_L (a : M.Obj) {x y : M.Obj} (f : M.Hom x y) (c : M.Obj) :
    arr (M.whiskerR (M.whiskerL a f) c) = arr (M.whiskerL a (M.whiskerR f c)) :=
  (arr_cast_comp _ _).symm.trans ((arr_comp _ _).symm.trans
    ((congrArg arr (M.G.whisker_mid₂ a f c)).trans
      ((arr_comp _ _).trans (arr_comp_cast _ _))))
theorem L_unit {x y : M.Obj} (f : M.Hom x y) : arr (M.whiskerL M.unit f) = arr f :=
  (arr_cast_comp _ _).symm.trans ((arr_comp _ _).symm.trans
    ((congrArg arr (M.G.id_whiskerL₂ f)).trans ((arr_comp _ _).trans (arr_comp_cast _ _))))
theorem R_unit {x y : M.Obj} (f : M.Hom x y) : arr (M.whiskerR f M.unit) = arr f :=
  (arr_cast_comp _ _).symm.trans ((arr_comp _ _).symm.trans
    ((congrArg arr (M.G.whiskerR_id₂ f)).trans ((arr_comp _ _).trans (arr_comp_cast _ _))))
end Ctx

/-! ### Identities next to a cell -/

theorem W_eL {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) (r : Ctx M) :
    W (arr (M.id₁ y)) (pack u) r = W one (pack u) r := by
  have h : H (I (M.id₁ y)) (pack u) = pack u := post_id u
  calc W (arr (M.id₁ y)) (pack u) r = W (one ⋄ arr (M.id₁ y)) (pack u) r := by rw [Ctx.one_comp]
    _ = W one (H (I (M.id₁ y)) (pack u)) r := (W_HL _ _ _ _).symm
    _ = _ := by rw [h]
theorem W_eR {x y : M.Obj} {f g : M.Hom x y} (l : Ctx M) (u : M.Hom2 f g) :
    W l (pack u) (arr (M.id₁ x)) = W l (pack u) one := by
  have h : H (pack u) (I (M.id₁ x)) = pack u := pre_id u
  calc W l (pack u) (arr (M.id₁ x)) = W l (pack u) (arr (M.id₁ x) ⋄ one) := by rw [Ctx.comp_one]
    _ = W l (H (pack u) (I (M.id₁ x))) one := (W_HR _ _ _ _).symm
    _ = _ := by rw [h]
theorem W_eR' {x y : M.Obj} {f g : M.Hom x y} (l : Ctx M) (u : M.Hom2 f g) (r : Ctx M) :
    W l (pack u) (arr (M.id₁ x) ⋄ r) = W l (pack u) r := by
  have h : H (pack u) (I (M.id₁ x)) = pack u := pre_id u
  calc W l (pack u) (arr (M.id₁ x) ⋄ r) = W l (H (pack u) (I (M.id₁ x))) r := (W_HR _ _ _ _).symm
    _ = _ := by rw [h]
theorem W_cL {x y z : M.Obj} {f g : M.Hom x y} (e : y = z) (u : M.Hom2 f g) (r : Ctx M) :
    W (arr (M.eqToHom₁ e)) (pack u) r = W one (pack u) r := by cases e; exact W_eL u r
theorem W_cR {w x y : M.Obj} {f g : M.Hom x y} (l : Ctx M) (u : M.Hom2 f g) (e : w = x) :
    W l (pack u) (arr (M.eqToHom₁ e)) = W l (pack u) one := by cases e; exact W_eR l u
theorem W_cR' {w x y : M.Obj} {f g : M.Hom x y} (l : Ctx M) (u : M.Hom2 f g) (e : w = x)
    (r : Ctx M) : W l (pack u) (arr (M.eqToHom₁ e) ⋄ r) = W l (pack u) r := by
  cases e; exact W_eR' l u r
end TriDHTT.CransPowers.Adjoint.Transport.Pasting
