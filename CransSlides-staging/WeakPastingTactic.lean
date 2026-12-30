import Lean
import WeakPasting

/-!
# Tactics for the pasting calculus

`paste_nf` rewrites an equation of 2-cells into an equation of vertical chains of
whiskered atoms. `slide` proves such an equation when the two chains differ by
exchanges of independent cells. `slide [h₁, h₂]` may also use the given equations,
each from left to right, inside any context. `slide` only builds a proof term from
the lemmas of `WeakPasting`; the kernel checks the result.
-/

namespace TriDHTT.CransPowers.Adjoint.Transport.Pasting
open Bridge Raw NormCoh
set_option autoImplicit false

variable {M : GrayMonoid}

/-- The identity cells on the 1-cells of a context. -/
def J (c : Ctx M) : SetC M := fun z =>
  ∃ (x y : M.Obj) (f : M.Hom x y), c.mem (.of f) ∧ z = .of (M.id₂ f)

theorem W_id (l : Ctx M) {x y : M.Obj} (f : M.Hom x y) (r : Ctx M) :
    W l (pack (M.id₂ f)) r = J (l ⋄ Ctx.arr f ⋄ r) := by
  funext z; apply propext; constructor
  · rintro ⟨_, _, _, _, p, q, _, _, t, hp, hq, hX, hz⟩
    change Box.of (A := M) _ = Box.of (M.id₂ f) at hX; cases hX
    change H (I p) (H (I f) (I q)) z at hz
    rw [hh, hh] at hz
    exact ⟨_, _, _, ⟨_, _, _, p, _, hp, ⟨_, _, _, f, q, rfl, hq, rfl⟩, rfl⟩, hz⟩
  · rintro ⟨_, _, _, ⟨_, _, _, p, _, hp, ⟨_, _, _, _, q, hf, hq, e⟩, e'⟩, rfl⟩
    cases e'; cases e; cases hf
    refine ⟨_, _, _, _, p, q, _, _, M.id₂ f, hp, hq, rfl, ?_⟩
    change H (I p) (H (I f) (I q)) _
    rw [hh, hh]; exact rfl

theorem W_cast (l : Ctx M) {x y : M.Obj} {f g : M.Hom x y} (e : f = g) (r : Ctx M) :
    W l (pack (M.eqToHom₂ e)) r = J (l ⋄ Ctx.arr f ⋄ r) := by cases e; exact W_id l f r

theorem W_J (l c r : Ctx M) : W l (J c) r = J (l ⋄ c ⋄ r) := by
  funext z; apply propext; constructor
  · rintro ⟨_, _, _, _, p, q, _, _, t, hp, hq, ⟨_, _, f, hf, e⟩, hz⟩
    cases e
    change H (I p) (H (I _) (I q)) z at hz
    rw [hh, hh] at hz
    exact ⟨_, _, _, ⟨_, _, _, p, _, hp, ⟨_, _, _, _, q, hf, hq, rfl⟩, rfl⟩, hz⟩
  · rintro ⟨_, _, _, ⟨_, _, _, p, _, hp, ⟨_, _, _, f, q, hf, hq, e⟩, e'⟩, rfl⟩
    cases e'; cases e
    refine ⟨_, _, _, _, p, q, _, _, M.id₂ _, hp, hq, ⟨_, _, _, hf, rfl⟩, ?_⟩
    change H (I p) (H (I _) (I q)) _
    rw [hh, hh]; exact rfl

theorem J_V {c l r : Ctx M} {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g)
    (h : c = l ⋄ Ctx.arr g ⋄ r) : V (J c) (W l (pack u) r) = W l (pack u) r := by
  subst h
  rw [← W_id, ← W_vcomp, W_idL]
theorem J_V' {c l r : Ctx M} {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g)
    (h : c = l ⋄ Ctx.arr g ⋄ r) (T : SetC M) :
    V (J c) (V (W l (pack u) r) T) = V (W l (pack u) r) T := by
  rw [← pv_assoc, J_V u h]
theorem V_J {c l r : Ctx M} {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g)
    (h : c = l ⋄ Ctx.arr f ⋄ r) : V (W l (pack u) r) (J c) = W l (pack u) r := by
  subst h
  rw [← W_id, ← W_vcomp, W_idR]

theorem V_J' {c l r : Ctx M} {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g)
    (h : c = l ⋄ Ctx.arr f ⋄ r) (T : SetC M) :
    V (W l (pack u) r) (V (J c) T) = V (W l (pack u) r) T := by
  rw [← pv_assoc, V_J u h]

theorem J_J {c c' : Ctx M} (h : c = c') : V (J c) (J c') = J c' := by
  subst h
  funext z; apply propext; constructor
  · rintro ⟨_, _, _, _, _, _, _, ⟨_, _, f, hf, e⟩, ⟨_, _, g, hg, e'⟩, rfl⟩
    cases e; cases e'
    exact ⟨_, _, _, hf, congrArg Box.of (M.hom2Cat.id_vcomp _)⟩
  · rintro ⟨_, _, f, hf, rfl⟩
    exact ⟨_, _, _, _, _, M.id₂ f, M.id₂ f, ⟨_, _, _, hf, rfl⟩, ⟨_, _, _, hf, rfl⟩,
      congrArg Box.of (M.hom2Cat.id_vcomp _).symm⟩

theorem W_cancel (l r : Ctx M) {x y : M.Obj} {f g : M.Hom x y} {s : M.Hom2 f g} {t : M.Hom2 g f}
    (h : M.vcomp t s = M.id₂ f) :
    V (W l (pack t) r) (W l (pack s) r) = J (l ⋄ Ctx.arr f ⋄ r) := by
  rw [← W_vcomp, h, W_id]
theorem cancelL (a : M.Obj) {x y : M.Obj} {f g : M.Hom x y} {s : M.Hom2 f g} {t : M.Hom2 g f}
    (h : M.vcomp t s = M.id₂ f) :
    M.vcomp (M.whiskerL2 a t) (M.whiskerL2 a s) = M.id₂ (M.whiskerL a f) := by
  rw [← oL_vcomp, h]; exact oL_id a f
theorem cancelR (a : M.Obj) {x y : M.Obj} {f g : M.Hom x y} {s : M.Hom2 f g} {t : M.Hom2 g f}
    (h : M.vcomp t s = M.id₂ f) :
    M.vcomp (M.whiskerR2 t a) (M.whiskerR2 s a) = M.id₂ (M.whiskerR f a) := by
  rw [← oR_vcomp, h]; exact oR_id f a

theorem swap_tail {a b a' b' : SetC M} (h : V a b = V b' a') (T : SetC M) :
    V a (V b T) = V b' (V a' T) := by rw [← pv_assoc, h, pv_assoc]
theorem block {k k' : SetC M} (h : k = k') (T : SetC M) : V k T = V k' T := by rw [h]
theorem unassoc (a b T : SetC M) : V a (V b T) = V (V a b) T := (pv_assoc a b T).symm

theorem pack_top {x y : M.Obj} {f g : M.Hom x y} {u v : M.Hom2 f g}
    (h : W Ctx.one (pack u) Ctx.one = W Ctx.one (pack v) Ctx.one) : u = v := by
  rw [W_one, W_one] at h; exact inj h
theorem set_top {X Y : SetC M} (h : W Ctx.one X Ctx.one = W Ctx.one Y Ctx.one) : X = Y := by
  rwa [W_one, W_one] at h
theorem pack_in {x y : M.Obj} {f g : M.Hom x y} {u v : M.Hom2 f g} (h : u = v) (l r : Ctx M) :
    W l (pack u) r = W l (pack v) r := by rw [h]
theorem set_in {X Y : SetC M} (h : X = Y) (l r : Ctx M) : W l X r = W l Y r := by rw [h]

theorem oL_congr (a : M.Obj) {x y x' y' : M.Obj} {f g : M.Hom x y} {f' g' : M.Hom x' y'}
    {u : M.Hom2 f g} {v : M.Hom2 f' g'} (h : pack u = pack v) :
    pack (M.whiskerL2 a u) = pack (M.whiskerL2 a v) := by rw [pl, pl, h]
theorem oR_congr (a : M.Obj) {x y x' y' : M.Obj} {f g : M.Hom x y} {f' g' : M.Hom x' y'}
    {u : M.Hom2 f g} {v : M.Hom2 f' g'} (h : pack u = pack v) :
    pack (M.whiskerR2 u a) = pack (M.whiskerR2 v a) := by rw [pr, pr, h]
theorem pack_congr {x y : M.Obj} {f g : M.Hom x y} {u v : M.Hom2 f g} (h : u = v) :
    pack u = pack v := by rw [h]
theorem W_pack (l r : Ctx M) {x y x' y' : M.Obj} {f g : M.Hom x y} {f' g' : M.Hom x' y'}
    {u : M.Hom2 f g} {v : M.Hom2 f' g'} (h : pack u = pack v) :
    W l (pack u) r = W l (pack v) r := by rw [h]

theorem underR {x y : M.Obj} {f g : M.Hom x y} {u v : M.Hom2 f g} (h : u = v) (a : M.Obj) :
    M.whiskerR2 u a = M.whiskerR2 v a := by rw [h]
theorem underL (a : M.Obj) {x y : M.Obj} {f g : M.Hom x y} {u v : M.Hom2 f g} (h : u = v) :
    M.whiskerL2 a u = M.whiskerL2 a v := by rw [h]
theorem underSR {X Y : SetC M} (h : X = Y) (a : M.Obj) : Rop a X = Rop a Y := by rw [h]
theorem underSL (a : M.Obj) {X Y : SetC M} (h : X = Y) : L a X = L a Y := by rw [h]

theorem W_topV (X Y : SetC M) :
    W Ctx.one (V X Y) Ctx.one = V (W Ctx.one X Ctx.one) (W Ctx.one Y Ctx.one) := by
  rw [W_one, W_one, W_one]

theorem oL_eq (a : M.Obj) {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) :
    L a (pack u) = pack (M.whiskerL2 a u) := (pl a u).symm
theorem oR_eq (a : M.Obj) {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) :
    Rop a (pack u) = pack (M.whiskerR2 u a) := (pr u a).symm

/-! ### Chains that are single cells -/

/-- `X` is one actual 2-cell. -/
def Ok (X : SetC M) : Prop :=
  ∃ (x y : M.Obj) (f g : M.Hom x y) (s : M.Hom2 f g), X = pack s
/-- `X` has at most one element. -/
def Sub (X : SetC M) : Prop := ∀ a b : Box M, X a → X b → a = b

theorem ok_pack {x y : M.Obj} {f g : M.Hom x y} (s : M.Hom2 f g) : Ok (pack s) :=
  ⟨_, _, _, _, s, rfl⟩
theorem ok_of {X : SetC M} {x y : M.Obj} {f g : M.Hom x y} (s : M.Hom2 f g) (h : pack s = X) :
    Ok X := ⟨_, _, _, _, s, h.symm⟩
theorem ok_eq {X Y : SetC M} (h : X = Y) (k : Ok X) : Ok Y := h ▸ k

theorem sub_W (l : Ctx M) {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) (r : Ctx M) :
    Sub (W l (pack u) r) := by
  intro a b
  rintro ⟨_, _, _, _, p, q, _, _, t, hp, hq, hX, hz⟩ ⟨_, _, _, _, p', q', _, _, t', hp', hq', hX', hz'⟩
  change Box.of (A := M) _ = Box.of u at hX; cases hX
  change Box.of (A := M) _ = Box.of u at hX'; cases hX'
  cases l.src hp hp'; cases r.tgt hq hq'
  change H (I p) (H (pack _) (I q)) a at hz
  change H (I p) (H (pack _) (I q)) b at hz'
  rw [show I q = pack (M.id₂ q) from rfl, show I p = pack (M.id₂ p) from rfl, ← ph, ← ph] at hz hz'
  exact Eq.trans hz (Eq.symm hz')

theorem sub_V {X Y : SetC M} (hX : Sub X) (hY : Sub Y) : Sub (V X Y) := by
  intro a b
  rintro ⟨_, _, _, _, _, p, q, h, k, rfl⟩ ⟨_, _, _, _, _, p', q', h', k', rfl⟩
  cases hX _ _ h h'; cases hY _ _ k k'; rfl

theorem ok_split {X Y : SetC M} (hX : Sub X) (hY : Sub Y) (h : Ok (V X Y)) :
    ∃ (x y : M.Obj) (e f g : M.Hom x y) (u : M.Hom2 f g) (v : M.Hom2 e f),
      X = pack u ∧ Y = pack v := by
  obtain ⟨_, _, _, _, s, e⟩ := h
  have k : V X Y (.of s) := e ▸ (show pack s (.of s) from rfl)
  obtain ⟨_, _, _, _, _, p, q, hp, hq, _⟩ := k
  refine ⟨_, _, _, _, _, p, q, ?_, ?_⟩
  · funext z; exact propext ⟨fun h => hX _ _ h hp, fun h => (show z = Box.of p from h) ▸ hp⟩
  · funext z; exact propext ⟨fun h => hY _ _ h hq, fun h => (show z = Box.of q from h) ▸ hq⟩

theorem ok_tail {X Y : SetC M} (hX : Sub X) (hY : Sub Y) (h : Ok (V X Y)) : Ok Y := by
  obtain ⟨_, _, _, _, _, _, v, _, e⟩ := ok_split hX hY h
  exact ⟨_, _, _, _, v, e⟩
/-- A context distributes over a composite that is an actual cell. -/
theorem ok_dist {X Y : SetC M} (hX : Sub X) (hY : Sub Y) (h : Ok (V X Y)) (l r : Ctx M) :
    W l (V X Y) r = V (W l X r) (W l Y r) := by
  obtain ⟨_, _, _, _, _, u, v, rfl, rfl⟩ := ok_split hX hY h
  rw [← pv, W_vcomp]

theorem arr_id_congr {x y : M.Obj} (h : x = y) : Ctx.arr (M.id₁ x) = Ctx.arr (M.id₁ y) := by
  rw [h]
theorem arr_inj {x y : M.Obj} {f g : M.Hom x y} (h : Ctx.arr f = Ctx.arr g) : f = g := by
  have k : (Ctx.arr g).mem (.of f) := h ▸ (show (Ctx.arr f).mem (.of f) from rfl)
  cases (show Arr.of f = Arr.of g from k); rfl

/-- The context `c` is one actual 1-cell. -/
def IsArr (c : Ctx M) (x y : M.Obj) : Prop := ∃ q : M.Hom x y, c = Ctx.arr q
theorem isArr_one {x y : M.Obj} (f : M.Hom x y) : IsArr (Ctx.arr f) x y := ⟨f, rfl⟩
theorem isArr_cons {x y y' z : M.Obj} {c : Ctx M} (f : M.Hom y z) (h : IsArr c x y') (e : y' = y) :
    IsArr (Ctx.arr f ⋄ c) x z := by
  cases e; obtain ⟨q, rfl⟩ := h
  exact ⟨M.comp₁ f q, (Ctx.arr_comp _ _).symm⟩
theorem isArr_eq {c d : Ctx M} {x y : M.Obj} (e : c = d) (h : IsArr d x y) : IsArr c x y := e ▸ h

/-- `X` is an actual cell with source `c` and target `d`. -/
def Bdy (X : SetC M) (c d : Ctx M) : Prop :=
  ∃ (x y : M.Obj) (f g : M.Hom x y) (s : M.Hom2 f g), X = pack s ∧ c = Ctx.arr f ∧ d = Ctx.arr g
theorem Bdy.ok {X : SetC M} {c d : Ctx M} (h : Bdy X c d) : Ok X := by
  obtain ⟨_, _, _, _, s, e, _⟩ := h; exact ⟨_, _, _, _, s, e⟩

theorem bdy_layer (l : Ctx M) {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) (r : Ctx M)
    {a b : M.Obj} (h : IsArr (l ⋄ Ctx.arr f ⋄ r) a b) :
    Bdy (W l (pack u) r) (l ⋄ Ctx.arr f ⋄ r) (l ⋄ Ctx.arr g ⋄ r) := by
  obtain ⟨q, hq⟩ := h
  have k : (l ⋄ Ctx.arr f ⋄ r).mem (.of q) := hq ▸ (show (Ctx.arr q).mem (.of q) from rfl)
  obtain ⟨_, _, _, p, _, hp, ⟨_, _, _, _, t, hf, ht, e⟩, e'⟩ := k
  cases e'; cases e; cases hf
  -- the unique members of `l` and `r`
  have w : W l (pack u) r = pack (M.hcomp (M.id₂ p) (M.hcomp u (M.id₂ t))) := by
    funext z; refine propext ⟨fun hz => ?_, fun hz => ?_⟩
    · refine sub_W l u r z _ hz ⟨_, _, _, _, p, t, _, _, u, hp, ht, rfl, ?_⟩
      rw [show I p = pack (M.id₂ p) from rfl, show I t = pack (M.id₂ t) from rfl, ← ph, ← ph]
      exact rfl
    · refine ⟨_, _, _, _, p, t, _, _, u, hp, ht, rfl, ?_⟩
      rw [show I p = pack (M.id₂ p) from rfl, show I t = pack (M.id₂ t) from rfl, ← ph, ← ph]
      exact hz
  refine ⟨_, _, _, _, _, w, hq, ?_⟩
  refine Ctx.ext fun b => ⟨?_, ?_⟩
  · rintro ⟨_, _, _, p', _, hp', ⟨_, _, _, _, t', hg, ht', e⟩, e'⟩
    cases e'; cases e; cases hg
    cases l.src hp hp'; cases r.tgt ht ht'; exact rfl
  · intro hb
    cases (show b = Arr.of _ from hb)
    exact ⟨_, _, _, p, _, hp, ⟨_, _, _, g, t, rfl, ht, rfl⟩, rfl⟩

theorem bdy_comp {X Y : SetC M} {c d d' e : Ctx M} (hX : Bdy X d' e) (hY : Bdy Y c d)
    (h : d = d') : Bdy (V X Y) c e := by
  subst h
  obtain ⟨_, _, _, _, s, rfl, h₁, rfl⟩ := hX
  obtain ⟨_, _, _, _, t, rfl, rfl, h₂⟩ := hY
  have k := h₁.symm.trans h₂
  have m : (Ctx.arr _).mem (.of _) := k ▸ (show (Ctx.arr _).mem (.of _) from rfl)
  cases (show Arr.of _ = Arr.of _ from m)
  exact ⟨_, _, _, _, M.vcomp s t, (pv s t).symm, rfl, rfl⟩
theorem bdy_src {X : SetC M} {c d : Ctx M} (h : Bdy X c d) : ∃ (x y : M.Obj), IsArr d x y := by
  obtain ⟨_, _, _, g, _, _, _, e⟩ := h; exact ⟨_, _, g, e⟩
/-- One more layer on top of an actual cell. -/
theorem bdy_cons (l : Ctx M) {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) (r : Ctx M)
    {Y : SetC M} {c d : Ctx M} (hY : Bdy Y c d) (h : l ⋄ Ctx.arr f ⋄ r = d) :
    Bdy (V (W l (pack u) r) Y) c (l ⋄ Ctx.arr g ⋄ r) := by
  obtain ⟨_, _, k⟩ := bdy_src hY
  exact bdy_comp (bdy_layer l u r (isArr_eq h k)) hY h.symm

/-! ### Canonical form of objects and object whiskers -/

theorem act_eq {x y z w : M.Obj} (f : M.Hom x y) (g : M.Hom z w) :
    (tensor M).mapHom (a := (x, z)) (b := (y, w)) (f, g) =
      M.comp₁ (M.whiskerR f w) (M.whiskerL x g) := rfl
theorem mul_eq (x y : M.Obj) : (tensor M).mapObj (x, y) = M.tensor x y := rfl
theorem tensor_assoc (a b c : M.Obj) :
    M.tensor (M.tensor a b) c = M.tensor a (M.tensor b c) := M.G.assoc₁ a b c
theorem tensor_unitL (a : M.Obj) : M.tensor M.unit a = a := M.G.id_comp₁ a
theorem tensor_unitR (a : M.Obj) : M.tensor a M.unit = a := M.G.comp₁_id a

theorem homL_id (a x : M.Obj) : M.whiskerL a (M.id₁ x) = M.id₁ (M.tensor a x) :=
  M.G.whiskerL₂_id a x
theorem homR_id (x c : M.Obj) : M.whiskerR (M.id₁ x) c = M.id₁ (M.tensor x c) :=
  M.G.whiskerR₂_id x c
theorem homL_cast (a : M.Obj) {x y : M.Obj} (e : x = y) :
    M.whiskerL a (M.eqToHom₁ e) = M.eqToHom₁ (congrArg (M.tensor a) e) := by
  cases e; exact homL_id a x
theorem homR_cast {x y : M.Obj} (e : x = y) (c : M.Obj) :
    M.whiskerR (M.eqToHom₁ e) c = M.eqToHom₁ (congrArg (fun t => M.tensor t c) e) := by
  cases e; exact homR_id x c
theorem homL_comp (a : M.Obj) {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) :
    M.whiskerL a (M.comp₁ g f) = M.comp₁ (M.whiskerL a g) (M.whiskerL a f) :=
  M.G.whiskerL₂_comp a g f
theorem homR_comp {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) (c : M.Obj) :
    M.whiskerR (M.comp₁ g f) c = M.comp₁ (M.whiskerR g c) (M.whiskerR f c) :=
  M.G.whiskerR₂_comp g f c
theorem hom_id_comp {x y : M.Obj} (f : M.Hom x y) : M.comp₁ (M.id₁ y) f = f :=
  M.hom2Cat.id_comp₁ f
theorem hom_comp_id {x y : M.Obj} (f : M.Hom x y) : M.comp₁ f (M.id₁ x) = f :=
  M.hom2Cat.comp₁_id f

theorem Ctx.L_split (a b : M.Obj) {x y : M.Obj} (f : M.Hom x y) :
    Ctx.arr (M.whiskerL (M.tensor a b) f) = Ctx.arr (M.whiskerL a (M.whiskerL b f)) :=
  (Ctx.L_L a b f).symm
theorem Ctx.R_split {x y : M.Obj} (f : M.Hom x y) (b c : M.Obj) :
    Ctx.arr (M.whiskerR f (M.tensor b c)) = Ctx.arr (M.whiskerR (M.whiskerR f b) c) :=
  (Ctx.R_R f b c).symm
theorem oL_split (a b : M.Obj) {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) :
    pack (M.whiskerL2 (M.tensor a b) u) = pack (M.whiskerL2 a (M.whiskerL2 b u)) :=
  (oL_L a b u).symm
theorem oR_split {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) (b c : M.Obj) :
    pack (M.whiskerR2 u (M.tensor b c)) = pack (M.whiskerR2 (M.whiskerR2 u b) c) :=
  (oR_R u b c).symm

theorem Ctx.comp_unit {x y w : M.Obj} (f : M.Hom x y) (h : w = x) :
    Ctx.arr f ⋄ Ctx.arr (M.id₁ w) = Ctx.arr f := by cases h; exact Ctx.arr_comp_id f
theorem Ctx.unit_comp {x y w : M.Obj} (f : M.Hom x y) (h : w = y) :
    Ctx.arr (M.id₁ w) ⋄ Ctx.arr f = Ctx.arr f := by cases h; exact Ctx.arr_id_comp f
theorem Ctx.comp_unit' {x y w : M.Obj} (f : M.Hom x y) (h : w = x) (r : Ctx M) :
    Ctx.arr f ⋄ Ctx.arr (M.id₁ w) ⋄ r = Ctx.arr f ⋄ r := by cases h; exact Ctx.arr_comp_id' f r
theorem Ctx.unit_comp' {x y w : M.Obj} (f : M.Hom x y) (h : w = y) (r : Ctx M) :
    Ctx.arr (M.id₁ w) ⋄ Ctx.arr f ⋄ r = Ctx.arr f ⋄ r := by cases h; exact Ctx.arr_id_comp' f r

theorem W_uL {x y w : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) (h : w = y) (r : Ctx M) :
    W (Ctx.arr (M.id₁ w)) (pack u) r = W Ctx.one (pack u) r := by cases h; exact W_eL u r
theorem W_uR {x y w : M.Obj} {f g : M.Hom x y} (l : Ctx M) (u : M.Hom2 f g) (h : w = x) :
    W l (pack u) (Ctx.arr (M.id₁ w)) = W l (pack u) Ctx.one := by cases h; exact W_eR l u
theorem W_uR' {x y w : M.Obj} {f g : M.Hom x y} (l : Ctx M) (u : M.Hom2 f g) (h : w = x)
    (r : Ctx M) : W l (pack u) (Ctx.arr (M.id₁ w) ⋄ r) = W l (pack u) r := by
  cases h; exact W_eR' l u r

theorem eqIso_hom {x y : M.Obj} {f g : M.Hom x y} (h : f = g) :
    (Frames.eqIso (C := M.homBicat) h).hom = M.eqToHom₂ h := by cases h; rfl
theorem eqIso_inv {x y : M.Obj} {f g : M.Hom x y} (h : f = g) :
    (Frames.eqIso (C := M.homBicat) h).inv = M.eqToHom₂ h.symm := by cases h; rfl

theorem W_assocHom (l r : Ctx M)
    {p q : (((Bicategory.ofStrict2Cat (M.G.hom M.o M.o)).prod
      (Bicategory.ofStrict2Cat (M.G.hom M.o M.o))).prod
      (Bicategory.ofStrict2Cat (M.G.hom M.o M.o))).Obj}
    (m : (((Bicategory.ofStrict2Cat (M.G.hom M.o M.o)).prod
      (Bicategory.ofStrict2Cat (M.G.hom M.o M.o))).prod
      (Bicategory.ofStrict2Cat (M.G.hom M.o M.o))).Hom p q) :
    W l (pack (A := M) ((M.G.assocEquiv M.o M.o M.o M.o).toFun.natHom m)) r =
      J (l ⋄ Ctx.arr (M := M) (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ q.1.1 q.1.2 q.2))
        (M.comp₁ (M.whiskerR (M.comp₁ (M.whiskerR m.1.1 q.1.2) (M.whiskerL p.1.1 m.1.2)) q.2)
          (M.whiskerL (M.tensor p.1.1 p.1.2) m.2))) ⋄ r) :=
  W_cast (M := M) l (M.G.assoc_homEq m.1.1 m.1.2 m.2) r
theorem W_assocInv (l r : Ctx M)
    {p q : (((Bicategory.ofStrict2Cat (M.G.hom M.o M.o)).prod
      (Bicategory.ofStrict2Cat (M.G.hom M.o M.o))).prod
      (Bicategory.ofStrict2Cat (M.G.hom M.o M.o))).Obj}
    (m : (((Bicategory.ofStrict2Cat (M.G.hom M.o M.o)).prod
      (Bicategory.ofStrict2Cat (M.G.hom M.o M.o))).prod
      (Bicategory.ofStrict2Cat (M.G.hom M.o M.o))).Hom p q) :
    W l (pack (A := M) ((M.G.assocEquiv M.o M.o M.o M.o).toFun.natInv m)) r =
      J (l ⋄ Ctx.arr (M := M) (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ q.1.1 q.1.2 q.2))
        (M.comp₁ (M.whiskerR (M.comp₁ (M.whiskerR m.1.1 q.1.2) (M.whiskerL p.1.1 m.1.2)) q.2)
          (M.whiskerL (M.tensor p.1.1 p.1.2) m.2))) ⋄ r) :=
  (W_cast (M := M) l (M.G.assoc_homEq m.1.1 m.1.2 m.2).symm r).trans
    (congrArg (fun f => J (l ⋄ Ctx.arr (M := M) f ⋄ r)) (M.G.assoc_homEq m.1.1 m.1.2 m.2).symm)

theorem arr_assocApp (p : (((Bicategory.ofStrict2Cat (M.G.hom M.o M.o)).prod
      (Bicategory.ofStrict2Cat (M.G.hom M.o M.o))).prod
      (Bicategory.ofStrict2Cat (M.G.hom M.o M.o))).Obj) :
    Ctx.arr (M := M) ((M.G.assocEquiv M.o M.o M.o M.o).toFun.app p) =
      Ctx.arr (M.id₁ (M.tensor (M.tensor p.1.1 p.1.2) p.2)) :=
  Ctx.arr_cast (M := M) (M.G.assoc₁ p.1.1 p.1.2 p.2)
theorem arr_assoc₂ (x y z : M.Obj) :
    Ctx.arr (M := M) (M.G.toGPSTricategoryData.assoc₂ (a := M.o) (b := M.o) (c := M.o) (d := M.o)
      x y z) = Ctx.arr (M.id₁ (M.tensor (M.tensor x y) z)) :=
  Ctx.arr_cast (M := M) (M.G.assoc₁ x y z)

/-- A tensor of 1-cells is two 1-cells one after the other. -/
theorem Ctx.arr_act {x y z w : M.Obj} (f : M.Hom x y) (g : M.Hom z w) :
    Ctx.arr (M := M) ((tensor M).mapHom (a := (x, z)) (b := (y, w)) (f, g)) =
      Ctx.arr (M.whiskerR f w) ⋄ Ctx.arr (M.whiskerL x g) := Ctx.arr_comp _ _
theorem Ctx.arr_interSrc {x y z w : M.Obj} (f : M.Hom x y) (g : M.Hom z w) :
    Ctx.arr (M := M) (M.G.interSrc f g) =
      Ctx.arr (M.whiskerR f w) ⋄ Ctx.arr (M.whiskerL x g) := Ctx.arr_comp _ _
theorem Ctx.arr_interTgt {x y z w : M.Obj} (f : M.Hom x y) (g : M.Hom z w) :
    Ctx.arr (M := M) (M.G.interTgt f g) =
      Ctx.arr (M.whiskerL y g) ⋄ Ctx.arr (M.whiskerR f z) := Ctx.arr_comp _ _

/-! ### Interchangers -/

theorem W_interL (l : Ctx M) {x y : M.Obj} (a : M.Obj) (v : M.Hom x y) (r : Ctx M) :
    W l (pack (M.inter (M.id₁ a) v)) r = J (l ⋄ Ctx.arr (M.whiskerL a v) ⋄ r) := by
  rw [Raw.unitL]; exact W_id _ _ _
theorem W_interR (l : Ctx M) {x y : M.Obj} (u : M.Hom x y) (a : M.Obj) (r : Ctx M) :
    W l (pack (M.inter u (M.id₁ a))) r = J (l ⋄ Ctx.arr (M.whiskerR u a) ⋄ r) := by
  rw [Raw.unitR]; exact W_id _ _ _
theorem inter_eqL {x y a b : M.Obj} {u u' : M.Hom x y} (h : u = u') (v : M.Hom a b) :
    pack (M.inter u v) = pack (M.inter u' v) := by rw [h]
theorem inter_eqR {x y a b : M.Obj} (u : M.Hom x y) {v v' : M.Hom a b} (h : v = v') :
    pack (M.inter u v) = pack (M.inter u v') := by rw [h]
theorem interInv_eqL {x y a b : M.Obj} {u u' : M.Hom x y} (h : u = u') (v : M.Hom a b) :
    pack (M.interInv u v) = pack (M.interInv u' v) := by rw [h]
theorem interInv_eqR {x y a b : M.Obj} (u : M.Hom x y) {v v' : M.Hom a b} (h : v = v') :
    pack (M.interInv u v) = pack (M.interInv u v') := by rw [h]
theorem inter_LcL (c : M.Obj) {x y z a b : M.Obj} (q : M.Hom y z) (p : M.Hom x y) (v : M.Hom a b) :
    pack (M.inter (M.whiskerL c (M.comp₁ q p)) v) =
      pack (M.inter (M.comp₁ (M.whiskerL c q) (M.whiskerL c p)) v) := inter_eqL (homL_comp _ _ _) v
theorem inter_LcR {x y z a b : M.Obj} (q : M.Hom y z) (p : M.Hom x y) (c : M.Obj) (v : M.Hom a b) :
    pack (M.inter (M.whiskerR (M.comp₁ q p) c) v) =
      pack (M.inter (M.comp₁ (M.whiskerR q c) (M.whiskerR p c)) v) := inter_eqL (homR_comp _ _ _) v
theorem inter_RcL (c : M.Obj) {x y z a b : M.Obj} (u : M.Hom a b) (q : M.Hom y z) (p : M.Hom x y) :
    pack (M.inter u (M.whiskerL c (M.comp₁ q p))) =
      pack (M.inter u (M.comp₁ (M.whiskerL c q) (M.whiskerL c p))) := inter_eqR u (homL_comp _ _ _)
theorem inter_RcR {x y z a b : M.Obj} (u : M.Hom a b) (q : M.Hom y z) (p : M.Hom x y) (c : M.Obj) :
    pack (M.inter u (M.whiskerR (M.comp₁ q p) c)) =
      pack (M.inter u (M.comp₁ (M.whiskerR q c) (M.whiskerR p c))) := inter_eqR u (homR_comp _ _ _)
theorem interInv_LcL (c : M.Obj) {x y z a b : M.Obj} (q : M.Hom y z) (p : M.Hom x y)
    (v : M.Hom a b) : pack (M.interInv (M.whiskerL c (M.comp₁ q p)) v) =
      pack (M.interInv (M.comp₁ (M.whiskerL c q) (M.whiskerL c p)) v) :=
  interInv_eqL (homL_comp _ _ _) v
theorem interInv_LcR {x y z a b : M.Obj} (q : M.Hom y z) (p : M.Hom x y) (c : M.Obj)
    (v : M.Hom a b) : pack (M.interInv (M.whiskerR (M.comp₁ q p) c) v) =
      pack (M.interInv (M.comp₁ (M.whiskerR q c) (M.whiskerR p c)) v) :=
  interInv_eqL (homR_comp _ _ _) v
theorem interInv_RcL (c : M.Obj) {x y z a b : M.Obj} (u : M.Hom a b) (q : M.Hom y z)
    (p : M.Hom x y) : pack (M.interInv u (M.whiskerL c (M.comp₁ q p))) =
      pack (M.interInv u (M.comp₁ (M.whiskerL c q) (M.whiskerL c p))) :=
  interInv_eqR u (homL_comp _ _ _)
theorem interInv_RcR {x y z a b : M.Obj} (u : M.Hom a b) (q : M.Hom y z) (p : M.Hom x y)
    (c : M.Obj) : pack (M.interInv u (M.whiskerR (M.comp₁ q p) c)) =
      pack (M.interInv u (M.comp₁ (M.whiskerR q c) (M.whiskerR p c))) :=
  interInv_eqR u (homR_comp _ _ _)

theorem W_interL' (l : Ctx M) {a b x y : M.Obj} (e : a = b) (v : M.Hom x y) (r : Ctx M) :
    W l (pack (M.inter (M.eqToHom₁ e) v)) r = J (l ⋄ Ctx.arr (M.whiskerL a v) ⋄ r) := by
  cases e; exact W_interL l a v r
theorem W_interR' (l : Ctx M) {a b x y : M.Obj} (u : M.Hom x y) (e : a = b) (r : Ctx M) :
    W l (pack (M.inter u (M.eqToHom₁ e))) r = J (l ⋄ Ctx.arr (M.whiskerR u a) ⋄ r) := by
  cases e; exact W_interR l u a r

theorem inv_flat {x y : M.Obj} {f g : M.Hom x y} {u : M.Hom2 f g} {v : M.Hom2 g f}
    (h : M.vcomp v u = M.id₂ f) {q : M.Hom x y} (e : pack u = I q) : pack v = I q := by
  obtain ⟨a, rfl⟩ := Raw.pure e
  cases a
  have k : M.vcomp v (M.eqToHom₂ rfl) = v := M.hom2Cat.vcomp_id v
  rw [← k, h]
  exact e
theorem flat_interL {a b x y : M.Obj} (e : a = b) (v : M.Hom x y) :
    pack (M.inter (M.eqToHom₁ e) v) = pack (M.id₂ (M.whiskerL a v)) := by
  cases e; exact Raw.unitL a v
theorem flat_interR {a b x y : M.Obj} (u : M.Hom x y) (e : a = b) :
    pack (M.inter u (M.eqToHom₁ e)) = pack (M.id₂ (M.whiskerR u a)) := by
  cases e; exact Raw.unitR u a
theorem flat_interInvL {a b x y : M.Obj} (e : a = b) (v : M.Hom x y) :
    pack (M.interInv (M.eqToHom₁ e) v) = pack (M.id₂ (M.whiskerL a v)) := by
  cases e; exact inv_flat (M.G.inter_inv_comp (M.id₁ a) v) (Raw.unitL a v)
theorem flat_interInvR {a b x y : M.Obj} (u : M.Hom x y) (e : a = b) :
    pack (M.interInv u (M.eqToHom₁ e)) = pack (M.id₂ (M.whiskerR u a)) := by
  cases e; exact inv_flat (M.G.inter_inv_comp u (M.id₁ a)) (Raw.unitR u a)
theorem flat_interL₁ (a : M.Obj) {x y : M.Obj} (v : M.Hom x y) :
    pack (M.inter (M.id₁ a) v) = pack (M.id₂ (M.whiskerL a v)) := flat_interL rfl v
theorem flat_interR₁ {x y : M.Obj} (u : M.Hom x y) (a : M.Obj) :
    pack (M.inter u (M.id₁ a)) = pack (M.id₂ (M.whiskerR u a)) := flat_interR u rfl
theorem flat_interInvL₁ (a : M.Obj) {x y : M.Obj} (v : M.Hom x y) :
    pack (M.interInv (M.id₁ a) v) = pack (M.id₂ (M.whiskerL a v)) := flat_interInvL rfl v
theorem flat_interInvR₁ {x y : M.Obj} (u : M.Hom x y) (a : M.Obj) :
    pack (M.interInv u (M.id₁ a)) = pack (M.id₂ (M.whiskerR u a)) := flat_interInvR u rfl
theorem W_interInvL (l : Ctx M) {x y : M.Obj} (a : M.Obj) (v : M.Hom x y) (r : Ctx M) :
    W l (pack (M.interInv (M.id₁ a) v)) r = J (l ⋄ Ctx.arr (M.whiskerL a v) ⋄ r) := by
  rw [show pack (M.interInv (M.id₁ a) v) = I (M.whiskerL a v) from
    inv_flat (M.G.inter_inv_comp (M.id₁ a) v) (Raw.unitL a v)]
  exact W_id _ _ _
theorem W_interInvR (l : Ctx M) {x y : M.Obj} (u : M.Hom x y) (a : M.Obj) (r : Ctx M) :
    W l (pack (M.interInv u (M.id₁ a))) r = J (l ⋄ Ctx.arr (M.whiskerR u a) ⋄ r) := by
  rw [show pack (M.interInv u (M.id₁ a)) = I (M.whiskerR u a) from
    inv_flat (M.G.inter_inv_comp u (M.id₁ a)) (Raw.unitR u a)]
  exact W_id _ _ _
theorem W_interInvL' (l : Ctx M) {a b x y : M.Obj} (e : a = b) (v : M.Hom x y) (r : Ctx M) :
    W l (pack (M.interInv (M.eqToHom₁ e) v)) r = J (l ⋄ Ctx.arr (M.whiskerL a v) ⋄ r) := by
  cases e; exact W_interInvL l a v r
theorem W_interInvR' (l : Ctx M) {a b x y : M.Obj} (u : M.Hom x y) (e : a = b) (r : Ctx M) :
    W l (pack (M.interInv u (M.eqToHom₁ e))) r = J (l ⋄ Ctx.arr (M.whiskerR u a) ⋄ r) := by
  cases e; exact W_interInvR l u a r

/-! ### Whiskers inside interchangers -/

theorem arr_congrL (a : M.Obj) {x y x' y' : M.Obj} {f : M.Hom x y} {g : M.Hom x' y'}
    (h : Ctx.arr f = Ctx.arr g) : Ctx.arr (M.whiskerL a f) = Ctx.arr (M.whiskerL a g) := by
  have k : (Ctx.arr g).mem (.of f) := h ▸ (show (Ctx.arr f).mem (.of f) from rfl)
  cases (show Arr.of f = Arr.of g from k); rfl
theorem arr_congrR (a : M.Obj) {x y x' y' : M.Obj} {f : M.Hom x y} {g : M.Hom x' y'}
    (h : Ctx.arr f = Ctx.arr g) : Ctx.arr (M.whiskerR f a) = Ctx.arr (M.whiskerR g a) := by
  have k : (Ctx.arr g).mem (.of f) := h ▸ (show (Ctx.arr f).mem (.of f) from rfl)
  cases (show Arr.of f = Arr.of g from k); rfl
theorem inter_congr {x y a b x' y' a' b' : M.Obj} {u : M.Hom x y} {v : M.Hom a b}
    {u' : M.Hom x' y'} {v' : M.Hom a' b'} (h : Ctx.arr u = Ctx.arr u') (k : Ctx.arr v = Ctx.arr v') :
    pack (M.inter u v) = pack (M.inter u' v') := by
  have m : (Ctx.arr u').mem (.of u) := h ▸ (show (Ctx.arr u).mem (.of u) from rfl)
  have n : (Ctx.arr v').mem (.of v) := k ▸ (show (Ctx.arr v).mem (.of v) from rfl)
  cases (show Arr.of u = Arr.of u' from m); cases (show Arr.of v = Arr.of v' from n); rfl
theorem interInv_congr {x y a b x' y' a' b' : M.Obj} {u : M.Hom x y} {v : M.Hom a b}
    {u' : M.Hom x' y'} {v' : M.Hom a' b'} (h : Ctx.arr u = Ctx.arr u') (k : Ctx.arr v = Ctx.arr v') :
    pack (M.interInv u v) = pack (M.interInv u' v') := by
  have m : (Ctx.arr u').mem (.of u) := h ▸ (show (Ctx.arr u).mem (.of u) from rfl)
  have n : (Ctx.arr v').mem (.of v) := k ▸ (show (Ctx.arr v).mem (.of v) from rfl)
  cases (show Arr.of u = Arr.of u' from m); cases (show Arr.of v = Arr.of v' from n); rfl

theorem inter_wL (h : M.Obj) {x y a b : M.Obj} (u : M.Hom x y) (v : M.Hom a b) :
    pack (M.inter (M.whiskerL h u) v) = pack (M.whiskerL2 h (M.inter u v)) := by
  have k := congrArg (pack (A := M)) (M.G.inter_whiskerL h u v)
  exact ((hl _ _).symm.trans ((vl _ _).symm.trans k)).trans ((vr _ _).trans (hr _ _))
theorem inter_wR {x y a b : M.Obj} (u : M.Hom x y) (v : M.Hom a b) (e : M.Obj) :
    pack (M.inter u (M.whiskerR v e)) = pack (M.whiskerR2 (M.inter u v) e) := by
  have k := congrArg (pack (A := M)) (M.G.inter_whiskerR u v e)
  exact (((hl _ _).symm.trans ((vl _ _).symm.trans k)).trans ((vr _ _).trans (hr _ _))).symm
theorem inter_wM {x y a b : M.Obj} (u : M.Hom x y) (g : M.Obj) (v : M.Hom a b) :
    pack (M.inter (M.whiskerR u g) v) = pack (M.inter u (M.whiskerL g v)) := by
  have k := congrArg (pack (A := M)) (M.G.inter_whiskerMid u g v)
  exact ((hl _ _).symm.trans ((vl _ _).symm.trans k)).trans ((vr _ _).trans (hr _ _))

/-- Uniqueness of inverses. -/
theorem inv_unique {x y : M.Obj} {f g : M.Hom x y} {u : M.Hom2 f g} {v w : M.Hom2 g f}
    (h : M.vcomp v u = M.id₂ f) (k : M.vcomp u w = M.id₂ g) : v = w :=
  calc v = M.vcomp v (M.vcomp u w) := by rw [k]; exact (Vid v).symm
    _ = M.vcomp (M.vcomp v u) w := (M.hom2Cat.vcomp_assoc v u w).symm
    _ = w := by rw [h]; exact idV w
/-- Packed inverses agree when the packed cells do. -/
theorem pack_inv {x y x' y' : M.Obj} {f g : M.Hom x y} {f' g' : M.Hom x' y'}
    {u : M.Hom2 f g} {v : M.Hom2 g f} {u' : M.Hom2 f' g'} {v' : M.Hom2 g' f'}
    (h : pack u = pack u') (a : M.vcomp v u = M.id₂ f) (b : M.vcomp u' v' = M.id₂ g') :
    pack v = pack v' := by
  have k : pack u' (.of u) := h ▸ (show pack u (.of u) from rfl)
  change Box.of (A := M) u = Box.of u' at k
  cases k
  rw [inv_unique a b]
theorem interInv_wL (h : M.Obj) {x y a b : M.Obj} (u : M.Hom x y) (v : M.Hom a b) :
    pack (M.interInv (M.whiskerL h u) v) = pack (M.whiskerL2 h (M.interInv u v)) := by
  refine pack_inv (inter_wL h u v) (M.G.inter_inv_comp _ _) ?_
  rw [← oL_vcomp, show M.vcomp (M.inter u v) (M.interInv u v) = _ from M.G.inter_comp_inv u v]
  exact oL_id _ _
theorem interInv_wR {x y a b : M.Obj} (u : M.Hom x y) (v : M.Hom a b) (e : M.Obj) :
    pack (M.interInv u (M.whiskerR v e)) = pack (M.whiskerR2 (M.interInv u v) e) := by
  refine pack_inv (inter_wR u v e) (M.G.inter_inv_comp _ _) ?_
  rw [← oR_vcomp, show M.vcomp (M.inter u v) (M.interInv u v) = _ from M.G.inter_comp_inv u v]
  exact oR_id _ _
theorem interInv_wM {x y a b : M.Obj} (u : M.Hom x y) (g : M.Obj) (v : M.Hom a b) :
    pack (M.interInv (M.whiskerR u g) v) = pack (M.interInv u (M.whiskerL g v)) :=
  pack_inv (inter_wM u g v) (M.G.inter_inv_comp _ _) (M.G.inter_comp_inv _ _)

theorem arrL_id (a x : M.Obj) : Ctx.arr (M.whiskerL a (M.id₁ x)) = Ctx.arr (M.id₁ (M.tensor a x)) :=
  congrArg Ctx.arr (homL_id a x)
theorem arrR_id (x c : M.Obj) : Ctx.arr (M.whiskerR (M.id₁ x) c) = Ctx.arr (M.id₁ (M.tensor x c)) :=
  congrArg Ctx.arr (homR_id x c)
theorem arrL_cast (a : M.Obj) {x y : M.Obj} (e : x = y) : Ctx.arr (M.whiskerL a (M.eqToHom₁ e)) =
    Ctx.arr (M.eqToHom₁ (congrArg (M.tensor a) e)) := congrArg Ctx.arr (homL_cast a e)
theorem arrR_cast {x y : M.Obj} (e : x = y) (c : M.Obj) : Ctx.arr (M.whiskerR (M.eqToHom₁ e) c) =
    Ctx.arr (M.eqToHom₁ (congrArg (fun t => M.tensor t c) e)) := congrArg Ctx.arr (homR_cast e c)
theorem arrL_comp (a : M.Obj) {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) :
    Ctx.arr (M.whiskerL a (M.comp₁ g f)) = Ctx.arr (M.comp₁ (M.whiskerL a g) (M.whiskerL a f)) :=
  congrArg Ctx.arr (homL_comp a g f)
theorem arrR_comp {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) (c : M.Obj) :
    Ctx.arr (M.whiskerR (M.comp₁ g f) c) = Ctx.arr (M.comp₁ (M.whiskerR g c) (M.whiskerR f c)) :=
  congrArg Ctx.arr (homR_comp g f c)

/-- Images of inverse cells are inverse. -/
theorem map_cancel {B : Bicategory} (F : Pseudofunctor B M.homBicat) {a b : B.Obj}
    {f g : B.Hom a b} {k : B.Hom2 g f} {l : B.Hom2 f g} (h : B.vcomp k l = B.id₂ f) :
    M.vcomp (F.mapHom2 k) (F.mapHom2 l) = M.id₂ (F.mapHom f) :=
  (F.map_vcomp k l).symm.trans ((congrArg F.mapHom2 h).trans (F.map_id₂ f))

theorem ctx_congr {a a' b b' : Ctx M} (h : a = a') (k : b = b') : a ⋄ b = a' ⋄ b' := by rw [h, k]
theorem W_congr3 {l l' r r' : Ctx M} {X X' : SetC M} (h : l = l') (k : X = X') (m : r = r') :
    W l X r = W l' X' r' := by rw [h, k, m]
theorem J_congr {c c' : Ctx M} (h : c = c') : J c = J c' := by rw [h]

namespace Tac
open Lean Meta Elab Tactic

initialize registerTraceClass `slide

/-- Rewriting rules for the normal form. -/
def rules : List Name :=
  [``W_castL, ``W_castR, ``W_idL, ``W_idR, ``W_preW, ``W_postW, ``W_preC, ``W_postC, ``W_wL, ``W_wR,
   ``W_vcomp, ``W_hcomp, ``W_id, ``W_cast, ``W_J, ``pv_assoc, ``W_W,
   ``oL_vcomp, ``oR_vcomp, ``oL_id, ``oR_id, ``oL_cast, ``oR_cast, ``oL_hcomp, ``oR_hcomp,
   ``oL_unit, ``oR_unit, ``oL_eq, ``oR_eq,
   ``W_topV, ``W_HL, ``W_HR, ``W_H,
   ``Ctx.assoc, ``Ctx.one_comp, ``Ctx.comp_one, ``Ctx.arr_comp, ``Ctx.arr_cast,
   ``Ctx.comp_unit, ``Ctx.unit_comp, ``Ctx.comp_unit', ``Ctx.unit_comp',
   ``Ctx.L_comp, ``Ctx.R_comp, ``Ctx.L_id, ``Ctx.R_id, ``Ctx.L_cast, ``Ctx.R_cast,
   ``Ctx.L_unit, ``Ctx.R_unit,
   ``Ctx.arr_act, ``Ctx.arr_interSrc, ``Ctx.arr_interTgt,
   ``W_uL, ``W_uR, ``W_uR', ``eqIso_hom, ``eqIso_inv,
   ``arr_assocApp, ``arr_assoc₂, ``act_eq, ``mul_eq, ``tensor_assoc, ``tensor_unitL, ``tensor_unitR, ``eq_self,
   ``homL_id, ``homR_id, ``homL_cast, ``homR_cast, ``homL_comp, ``homR_comp, ``hom_id_comp, ``hom_comp_id,
   ``W_interL, ``W_interR, ``W_interL', ``W_interR',
   ``W_interInvL, ``W_interInvR, ``W_interInvL', ``W_interInvR',
   ``inter_LcL, ``inter_LcR, ``inter_RcL, ``inter_RcR,
   ``interInv_LcL, ``interInv_LcR, ``interInv_RcL, ``interInv_RcR]

/-- Rules proved with the tactic itself, used as soon as they are available. -/
def lateRules : List Name :=
  [`W_interCL, `W_interCR, `W_interInvCL, `W_interInvCR].map
    (`TriDHTT.CransPowers.Adjoint.Transport.Pasting ++ ·)

/-- The simplifier context, and extra rules with the shape of the cells that they expand. -/
structure Cfg where
  ctx : Simp.Context
  sigs : List (List Name × Name)

/-- The shape of a cell: its whiskers and the constants at its head. -/
def sig : Nat → Expr → List Name
  | 0, _ => []
  | n + 1, u =>
    let args := u.getAppArgs
    match u.getAppFn.constName? with
    | some ``GrayMonoid.whiskerL2 | some ``GrayCore.whiskerL₃ => `L :: sig n args.back!
    | some ``GrayMonoid.whiskerR2 | some ``GrayCore.whiskerR₃ =>
      `R :: sig n args[args.size - 2]!
    | some ``Bicategory.Iso2.hom => `hom :: sig n args.back!
    | some ``Bicategory.Iso2.inv => `inv :: sig n args.back!
    | some h => [h]
    | none => []

/-- The shape of the cell on the left side of a rule `W l (pack u) r = …`. -/
def ruleSig? (n : Name) : MetaM (Option (List Name)) := do
  forallTelescope (← inferType (mkConst n)) fun _ ty => do
    let some (_, x, _) := ty.eq? | return none
    let (``W, #[_, _, X, _]) := x.getAppFnArgs | return none
    let (``Raw.pack, #[_, _, _, _, _, u]) := X.getAppFnArgs | return none
    return some (sig 20 u)

/-- Bookkeeping definitions that are always unfolded. -/
def unfolds : List Name :=
  [``chain, ``flip, ``send, ``comp, ``unitor, ``Replace.horizontal, ``Replace.ident,
   ``Frames.preI, ``Frames.postI, ``GrayCategory.compMapCompHom, ``GrayCategory.compMapCompInv,
   ``Bicategory.assoc, ``Bicategory.leftUnitor, ``Bicategory.rightUnitor]

/-- When the ambient Gray monoid is an explicit pair, unfold its operations to those of the
Gray category, so that all terms have one shape. -/
def flat (M : Expr) (e : Expr) : MetaM Expr := do
  if M.isFVar then return e
  let some (G, o) ← (do
    let (``GrayMonoid.mk, #[G, o]) := (← whnfR M).getAppFnArgs | return none
    return some (G, o)) | return e
  let env ← getEnv
  Meta.transform e (pre := fun e => do
    let some n := e.getAppFn.constName? | return .continue
    unless (``GrayMonoid).isPrefixOf n do return .continue
    let args := e.getAppArgs
    if args.isEmpty then return .continue
    unless args[0]! == M do return .continue
    if n == ``GrayMonoid.G then return .visit (mkAppN G args[1:])
    if n == ``GrayMonoid.o then return .visit (mkAppN o args[1:])
    if (getReducibilityStatusCore env n) == .reducible then
      if let some e' ← delta? e then return .visit e'.headBeta
    return .continue)

/-- Add a rule, instantiated at the ambient Gray monoid. -/
def addRule (M : Expr) (s : SimpTheorems) (n : Name) (prio : Nat := 1000) : MetaM SimpTheorems := do
  let info ← getConstInfo n
  match info.type with
  | .forallE _ d _ _ =>
    if d.isConstOf ``GrayMonoid && info.levelParams.isEmpty && !M.isFVar then
      let pf := mkApp (mkConst n) M
      let pf ← mkExpectedTypeHint pf (← flat M (← inferType pf))
      s.add (.other n) #[] pf (prio := prio)
    else s.addConst n (prio := prio)
  | _ => s.addConst n (prio := prio)

def simpCtx (M : Expr) (extra : Array Name) : MetaM Cfg := do
  let mut s : SimpTheorems := {}
  for n in rules do
    let late := [``W_vcomp, ``W_hcomp, ``W_H]
    s ← addRule M s n (if late.contains n then 500 else 1000)
  for n in lateRules do
    if (← getEnv).contains n then s ← addRule M s n
  for n in unfolds.toArray ++ extra do
    let info ← getConstInfo n
    if ← isProp info.type then s ← addRule M s n
    else s ← s.addDeclToUnfold n
  let mut sigs := []
  for n in extra do
    let info ← getConstInfo n
    if ← isProp info.type then
      if let some g ← ruleSig? n then sigs := (g, n) :: sigs
  let ctx ← Simp.mkContext (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
  return { ctx, sigs }

def chain : Nat → Expr → List Expr
  | 0, e => [e]
  | n + 1, e => match e.getAppFnArgs with
    | (``Raw.V, #[_, a, b]) => a :: chain n b
    | _ => [e]

/-- Apply a lemma at a given ambient Gray monoid. -/
def mkM (M : Expr) (n : Name) (xs : Array Expr) : MetaM Expr :=
  mkAppM' (mkApp (mkConst n) M) xs

/-- The head constant after unfolding abbreviations, but not projections. -/
def headR : Nat → Expr → MetaM (Option Name)
  | 0, _ => return none
  | n + 1, e => do
    let some h := e.getAppFn.constName? | return none
    if (← getProjectionFnInfo? h).isSome then return some h
    unless ← isReducible h do return some h
    let some e' ← unfoldDefinition? e | return some h
    headR n e'.headBeta

/-- An object whisker on the outside of a cell. -/
def peel? (u : Expr) : MetaM (Option (Bool × Expr × Expr)) := do
  let args := u.getAppArgs
  match u.getAppFn.constName? with
  | some ``GrayMonoid.whiskerL2 => return some (true, args[1]!, args.back!)
  | some ``GrayMonoid.whiskerR2 => return some (false, args.back!, args[args.size - 2]!)
  | some ``GrayCore.whiskerL₃ => return some (true, args[4]!, args.back!)
  | some ``GrayCore.whiskerR₃ => return some (false, args.back!, args[args.size - 2]!)
  | _ => return none

/-- Rules that may have to be applied up to unfolding of the boundaries. -/
def forced : List (Name × Name) :=
  [(``Strict2CatCore.vcomp, ``W_vcomp), (``Strict2CatCore.hcomp, ``W_hcomp),
   (``Strict2Cat.eqToHom₂, ``W_cast), (``Strict2CatCore.id₂, ``W_id),
   (``Bicategory.vcomp, ``W_vcomp), (``Bicategory.hcomp, ``W_hcomp),
   (``Bicategory.id₂, ``W_id),
   (``GPSTricategoryData.vcomp₃, ``W_vcomp), (``GPSTricategoryData.hcomp₃, ``W_hcomp),
   (``GPSTricategoryData.id₃, ``W_id),
   (``GrayMonoid.vcomp, ``W_vcomp), (``GrayMonoid.hcomp, ``W_hcomp),
   (``GrayMonoid.eqToHom₂, ``W_cast), (``GrayMonoid.id₂, ``W_id),
   (``Strict2Cat.whiskerL, ``W_wL), (``Strict2Cat.whiskerR, ``W_wR),
   (``PseudonaturalTrans.natHom, ``W_assocHom), (``PseudonaturalTrans.natInv, ``W_assocInv)]

/-- The heads of compound cells. -/
def compound : List Name :=
  [``Strict2CatCore.vcomp, ``Bicategory.vcomp, ``GPSTricategoryData.vcomp₃,
   ``Strict2CatCore.hcomp, ``Bicategory.hcomp, ``GPSTricategoryData.hcomp₃,
   ``Strict2CatCore.id₂, ``Bicategory.id₂, ``GPSTricategoryData.id₃, ``Strict2Cat.eqToHom₂]

def compoundHead? (u : Expr) : MetaM (Option Name) := do
  let some h := u.getAppFn.constName? | return none
  if compound.contains h then return some h
  let some h ← headR 20 u | return none
  if compound.contains h then return some h else return none

/-- The outermost object whisker of a 1-cell. -/
def peel₁? (f : Expr) : Option (Bool × Expr × Expr) :=
  let args := f.getAppArgs
  match f.getAppFn.constName? with
  | some ``GrayMonoid.whiskerL => some (true, args[1]!, args.back!)
  | some ``GrayCore.whiskerL₂ => some (true, args[4]!, args.back!)
  | some ``GrayMonoid.whiskerR | some ``GrayCore.whiskerR₂ =>
    some (false, args.back!, args[args.size - 2]!)
  | _ => none

/-- Is a 1-cell an identity (0), a cast (1) or a composite (2)? -/
def kind₁ (f : Expr) : MetaM (Option Nat) := do
  match ← headR 20 f with
  | some ``Strict2CatCore.id₁ | some ``Bicategory.id₁ => return some 0
  | some ``Strict2CatCore.eqToHom₁ => return some 1
  | some ``Strict2CatCore.comp₁ | some ``Bicategory.comp₁ => return some 2
  | _ => return none

/-- Push object whiskers into an identity, a cast or a composite of 1-cells. -/
def push₁ (M : Expr) : Nat → Expr → MetaM (Option (Expr × Expr))
  | 0, _ => return none
  | n + 1, f => do
    let some (left, a, g) := peel₁? f | return none
    let mut g := g
    let mut p₀ : Option Expr := none
    if (← kind₁ g).isNone then
      let some (g', p) ← push₁ M n g | return none
      g := g'
      p₀ := some (← mkM M (if left then ``arr_congrL else ``arr_congrR) #[a, p])
    let args := g.getAppArgs
    let at_ (xs : Array Expr) : Array Expr := if left then #[a] ++ xs else xs ++ #[a]
    let k ← kind₁ g
    let one := at_ #[args.back!]
    let q ← if k == some 0 then mkM M (if left then ``arrL_id else ``arrR_id) one
      else if k == some 1 then mkM M (if left then ``arrL_cast else ``arrR_cast) one
      else mkM M (if left then ``arrL_comp else ``arrR_comp) (at_ #[args[args.size - 2]!, args.back!])
    let some (_, _, y) := (← instantiateMVars (← inferType q)).eq? | return none
    let q ← match p₀ with
      | some p => mkEqTrans p q
      | none => pure q
    return some (← flat M y.getAppArgs.back!, q)

/-- Expand an interchanger whose 1-cells are not atoms. -/
def pushInter (M u : Expr) : MetaM (Option (Expr × Expr)) := do
  let some h ← headR 20 u | return none
  let inv ← if h == ``GrayCategory.inter then pure false
    else if h == ``GrayCategory.interInv then pure true else return none
  let args := u.getAppArgs
  let a₀ := args[args.size - 2]!
  let b₀ := args.back!
  let refl (f : Expr) : MetaM Expr := do mkEqRefl (← mkAppOptM ``Ctx.arr #[M, none, none, f])
  let pa ← push₁ M 40 a₀
  let pb ← push₁ M 40 b₀
  let a := (pa.map (·.1)).getD a₀
  let b := (pb.map (·.1)).getD b₀
  let pre ← if pa.isNone && pb.isNone then pure none else
    pure (some (← mkM M (if inv then ``interInv_congr else ``inter_congr)
      #[← (pa.map (·.2)).getDM (refl a₀), ← (pb.map (·.2)).getDM (refl b₀)]))
  let kind := kind₁
  let after (q : Expr) : MetaM Expr := match pre with
    | some p => mkEqTrans p q
    | none => pure q
  let two (f : Expr) : Array Expr := #[f.getAppArgs[f.getAppArgs.size - 2]!, f.getAppArgs.back!]
  let finish (n : Name) (xs : Array Expr) : MetaM (Option (Expr × Expr)) := do
    let q ← mkM M n xs
    let some (_, _, y) := (← instantiateMVars (← inferType q)).eq? | return none
    return some (y.getAppArgs.back!, ← after q)
  let split (n : Name) (xs : Array Expr) : MetaM (Option (Expr × Expr)) := do
    let G ← flat M (mkApp (mkConst ``GrayMonoid.G) M)
    let q ← mkM M ``pack_congr #[← mkAppM n (#[G] ++ xs)]
    let some (_, _, y) := (← instantiateMVars (← inferType q)).eq? | return none
    return some (y.getAppArgs.back!, ← after q)
  match ← kind a, ← kind b with
  | some 0, _ => finish (if inv then ``flat_interInvL₁ else ``flat_interL₁) #[a.getAppArgs.back!, b]
  | _, some 0 => finish (if inv then ``flat_interInvR₁ else ``flat_interR₁) #[a, b.getAppArgs.back!]
  | some 1, _ => finish (if inv then ``flat_interInvL else ``flat_interL) #[a.getAppArgs.back!, b]
  | _, some 1 => finish (if inv then ``flat_interInvR else ``flat_interR) #[a, b.getAppArgs.back!]
  | some 2, _ => split (if inv then ``GrayCategory.interInv_comp_left
      else ``GrayCategory.inter_comp_left) (two a ++ #[b])
  | _, some 2 => split (if inv then ``GrayCategory.interInv_comp_right
      else ``GrayCategory.inter_comp_right) (#[a] ++ two b)
  | _, _ => return none

/-- Push object whiskers into a compound cell. The result `(u', p)` has a compound head and
`p : pack u = pack u'`. -/
def pushW (M : Expr) : Nat → Expr → MetaM (Option (Expr × Expr))
  | 0, _ => return none
  | n + 1, u => do
    let some (left, a, v) ← peel? u | do
      if (← compoundHead? u).isSome then
        let pk ← mkM M ``Raw.pack #[u]
        return some (u, ← mkEqRefl pk)
      return ← pushInter M u
    let some (v', p) ← pushW M n v | return none
    let p₁ ← mkM M (if left then ``oL_congr else ``oR_congr) #[a, p]
    let some h ← compoundHead? v' | return none
    let args := v'.getAppArgs
    let two := #[args[args.size - 2]!, args.back!]
    let one := #[args.back!]
    let at_ (xs : Array Expr) : Array Expr := if left then #[a] ++ xs else xs ++ #[a]
    let q ← if [``Strict2CatCore.vcomp, ``Bicategory.vcomp, ``GPSTricategoryData.vcomp₃].contains h then
        mkM M ``pack_congr #[← mkM M (if left then ``oL_vcomp else ``oR_vcomp) (at_ two)]
      else if [``Strict2CatCore.hcomp, ``Bicategory.hcomp, ``GPSTricategoryData.hcomp₃].contains h then
        mkM M (if left then ``oL_hcomp else ``oR_hcomp) (at_ two)
      else if h == ``Strict2Cat.eqToHom₂ then
        mkM M ``pack_congr #[← mkM M (if left then ``oL_cast else ``oR_cast) (at_ one)]
      else
        mkM M ``pack_congr #[← mkM M (if left then ``oL_id else ``oR_id) (at_ one)]
    let some (_, _, y) := (← instantiateMVars (← inferType q)).eq? | return none
    return some (y.getAppArgs.back!, ← mkEqTrans p₁ q)

/-- A quick test before unification: the named squares in a rule occur in the target. -/
def shapeOk (sq : List Name) : Nat → Expr → Expr → Bool
  | 0, _, _ => true
  | n + 1, x, e =>
    match x.getAppFn.constName?, e.getAppFn.constName? with
    | some h, some k =>
      if h != k then !(sq.contains h)
      else
        let xs := x.getAppArgs
        let es := e.getAppArgs
        xs.size != es.size || (List.zip xs.toList es.toList).all fun (a, b) =>
          match a.getAppFn.constName? with
          | some c => if sq.contains c || c == ``Bicategory.Iso2.hom || c == ``Bicategory.Iso2.inv
              then b.getAppFn.constName? == some c && shapeOk sq n a b else true
          | none => true
    | some h, none => !(sq.contains h)
    | none, _ => true

/-- Does the cell on the left side of a rule have the shape of the cell `u`? -/
def cellShape (sq : List Name) (x u : Expr) : Bool :=
  let rec go : Nat → Expr → Expr → Bool
    | 0, _, _ => true
    | n + 1, a, b =>
      let as := a.getAppArgs
      let bs := b.getAppArgs
      match a.getAppFn.constName? with
      | some ``GrayMonoid.whiskerL2 => go n as.back! bs.back!
      | some ``GrayMonoid.whiskerR2 =>
        if bs.size < 2 then true else go n as[as.size - 2]! bs[bs.size - 2]!
      | some ``Bicategory.Iso2.hom | some ``Bicategory.Iso2.inv => go n as.back! bs.back!
      | _ => shapeOk sq 6 a b
  match x.getAppFnArgs with
  | (``W, #[_, _, X, _]) => match X.getAppFnArgs with
    | (``Raw.pack, #[_, _, _, _, _, v]) => go 10 v u
    | _ => true
  | _ => true

/-- Merge object whiskers into at most one on each side. `pack u = pack u'`. -/
def mergeW (M : Expr) : Nat → Expr → MetaM (Option (Expr × Expr))
  | 0, _ => return none
  | n + 1, u => do
    let some (left, a, v) ← peel? u | return none
    -- merge below first
    let (v, p₀) ← match ← mergeW M n v with
      | some (v', p) => pure (v', some (← mkM M (if left then ``oL_congr else ``oR_congr) #[a, p]))
      | none => pure (v, none)
    let some (left', b, t) ← peel? v | do
      let some p := p₀ | return none
      let some (_, _, y) := (← instantiateMVars (← inferType p)).eq? | return none
      return some (y.getAppArgs.back!, p)
    unless left == left' do
      let some p := p₀ | return none
      let some (_, _, y) := (← instantiateMVars (← inferType p)).eq? | return none
      return some (y.getAppArgs.back!, p)
    let q ← if left then mkM M ``oL_L #[a, b, t] else mkM M ``oR_R #[t, b, a]
    let some (_, _, y) := (← instantiateMVars (← inferType q)).eq? | return none
    let q ← match p₀ with
      | some p => mkEqTrans p q
      | none => pure q
    return some (y.getAppArgs.back!, q)

/-- Apply a basic rule to one layer, with full unfolding. -/
def force? (c : Cfg) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let (``W, #[M, l, X, r]) := e.getAppFnArgs | return none
  let (``Raw.pack, #[_, _, _, _, _, u]) := X.getAppFnArgs | return none
  let sq := (c.sigs.flatMap (·.1)).filter (fun n => n != `L && n != `R && n != `hom && n != `inv) ++
    [``Frames.seq, ``Frames.idle, ``Frames.fork, ``Frames.reassoc, ``Frames.reassocInv,
     ``Frames.onFrames, ``Frames.onBase]
  if !c.sigs.isEmpty then
    if let some (u', p) ← mergeW M 8 u then
      let g := sig 20 u'
      if c.sigs.any (·.1 == g) then
        let pf ← mkM M ``W_pack #[l, r, p]
        let e' ← mkAppM ``W #[l, ← mkM M ``Raw.pack #[u'], r]
        for (g', n) in c.sigs do
          if g == g' then
            let pf' ← mkConstWithFreshMVarLevels n
            let (xs, _, ty) ← forallMetaTelescope (← inferType pf')
            let some (_, x, y) := ty.eq? | continue
            unless cellShape sq x u' do continue
            if ← isDefEq x e' then
              let q ← mkEqTrans pf (← instantiateMVars (mkAppN pf' xs))
              return some (← instantiateMVars y, q)
  let g := sig 20 u
  for (g', n) in c.sigs do
    if g == g' then
      let pf ← mkConstWithFreshMVarLevels n
      let (xs, _, ty) ← forallMetaTelescope (← inferType pf)
      let some (_, x, y) := ty.eq? | continue
      unless cellShape sq x u do continue
      if ← isDefEq x e then
        return some (← instantiateMVars y, ← instantiateMVars (mkAppN pf xs))
  if (← peel? u).isSome || (← pushInter M u).isSome then
    let some (u', p) ← pushW M 8 u | return none
    let pf ← mkM M ``W_pack #[l, r, p]
    return some (← mkAppM ``W #[l, ← mkM M ``Raw.pack #[u'], r], pf)
  let some h := u.getAppFn.constName? | return none
  if h == ``PseudonaturalTrans.natHom || h == ``PseudonaturalTrans.natInv then
    unless (u.find? (·.isConstOf ``GrayCategory.assocEquiv)).isSome do return none
  for (k, n) in forced do
    if k == h then
      let pf ← mkConstWithFreshMVarLevels n
      let (xs, _, ty) ← forallMetaTelescope (← inferType pf)
      let some (_, x, y) := ty.eq? | return none
      if ← isDefEq x e then
        return some (← instantiateMVars y, ← instantiateMVars (mkAppN pf xs))
  return none

/-- Two terms are the same up to abbreviations, or they are the same operation with the same
explicit arguments, so that only the implicit boundaries may differ by unfolding. -/
def sameN : Nat → Expr → Expr → MetaM Bool
  | 0, a, b => withReducible (isDefEq a b)
  | n + 1, a, b => do
    if a == b then return true
    if ← withReducible (isDefEq a b) then return true
    let some h := a.getAppFn.constName? | return false
    unless b.getAppFn.constName? == some h && a.getAppNumArgs == b.getAppNumArgs do return false
    let info ← getFunInfoNArgs a.getAppFn a.getAppNumArgs
    let as := a.getAppArgs
    let bs := b.getAppArgs
    let mut seen := false
    for i in [0:info.paramInfo.size] do
      if info.paramInfo[i]!.isExplicit then
        seen := true
        unless ← sameN n as[i]! bs[i]! do return false
    if seen then isDefEq a b else return false

def same (a b : Expr) : MetaM Bool := sameN 8 a b

/-! ### Canonical whiskers -/

/-- The right side of an equation of contexts `arr f = arr g`, as the 1-cell `g`. -/
def rhsArr (M p : Expr) : MetaM Expr := do
  let some (_, _, y) := (← instantiateMVars (← inferType p)).eq? | throwError "slide: canon"
  flat M y.getAppArgs.back!
/-- The right side of an equation `pack u = pack v`, as the cell `v`. -/
def rhsCell (M p : Expr) : MetaM Expr := rhsArr M p

/-- Is an object a tensor, the unit, or an atom? -/
inductive ObjView
  | tensor (a b : Expr) | unit | atom
def objView (a : Expr) : ObjView :=
  let args := a.getAppArgs
  match a.getAppFn.constName? with
  | some ``GrayMonoid.tensor => .tensor args[1]! args[2]!
  | some ``GrayCore.comp₁ => .tensor args[4]! args[5]!
  | some ``GPSTricategoryData.comp₁ => .tensor args[4]! args[5]!
  | some ``GrayMonoid.unit => .unit
  | some ``GrayCore.id₁ => .unit
  | _ => .atom

/-- The names of the lemmas for whiskered 1-cells or for whiskered 2-cells. -/
structure Names where
  congrL : Name
  congrR : Name
  splitL : Name
  splitR : Name
  swap : Name
  unitL : Name
  unitR : Name
def names₁ : Names := ⟨``arr_congrL, ``arr_congrR, ``Ctx.L_split, ``Ctx.R_split, ``Ctx.R_L,
  ``Ctx.L_unit, ``Ctx.R_unit⟩
def names₂ : Names := ⟨``oL_congr, ``oR_congr, ``oL_split, ``oR_split, ``oR_L, ``oL_unit, ``oR_unit⟩

/-- A term together with a proof that it equals the original one; `none` for no change. -/
abbrev Step := Expr × Option Expr
def Step.trans (p : Option Expr) (q : Option Expr) : MetaM (Option Expr) := do
  match p, q with
  | none, q => return q
  | p, none => return p
  | some p, some q => return some (← mkEqTrans p q)

def whisk₁ (M : Expr) (two left : Bool) (a f : Expr) : MetaM Expr := do
  if two then flat M (← mkAppM' (mkApp (mkConst
      (if left then ``GrayMonoid.whiskerL2 else ``GrayMonoid.whiskerR2)) M) (if left then #[a, f] else #[f, a]))
  else flat M (← mkAppM' (mkApp (mkConst
      (if left then ``GrayMonoid.whiskerL else ``GrayMonoid.whiskerR)) M) (if left then #[a, f] else #[f, a]))

/-- Whisker the canonical cell `f` by the object `a` on the left. -/
def pushL (M : Expr) (two : Bool) : Nat → Expr → Expr → MetaM Step
  | 0, _, _ => throwError "slide: canon"
  | n + 1, a, f => do
    let N := if two then names₂ else names₁
    match objView a with
    | .atom => return (← whisk₁ M two true a f, none)
    | .unit => return (f, some (← mkM M N.unitL #[f]))
    | .tensor b c =>
      let q ← mkM M N.splitL #[b, c, f]
      let (g, p₁) ← pushL M two n c f
      let p₁ ← p₁.mapM fun p => mkM M N.congrL #[b, p]
      let (h, p₂) ← pushL M two n b g
      return (h, ← Step.trans (some q) (← Step.trans p₁ p₂))

/-- Whisker the canonical cell `f` by the object `c` on the right. -/
def pushR (M : Expr) (two : Bool) : Nat → Expr → Expr → MetaM Step
  | 0, _, _ => throwError "slide: canon"
  | n + 1, f, c => do
    let N := if two then names₂ else names₁
    let pl ← if two then peel? f else pure (peel₁? f)
    match pl with
    | some (true, a, g) =>
      let q ← mkM M N.swap #[a, g, c]
      let (h, p) ← pushR M two n g c
      let p ← p.mapM fun p => mkM M N.congrL #[a, p]
      return (← whisk₁ M two true a h, ← Step.trans (some q) p)
    | _ =>
      match objView c with
      | .atom => return (← whisk₁ M two false c f, none)
      | .unit => return (f, some (← mkM M N.unitR #[f]))
      | .tensor b d =>
        let q ← mkM M N.splitR #[f, b, d]
        let (g, p₁) ← pushR M two n f b
        let p₁ ← p₁.mapM fun p => mkM M N.congrR #[d, p]
        let (h, p₂) ← pushR M two n g d
        return (h, ← Step.trans (some q) (← Step.trans p₁ p₂))

/-- The canonical form of a 1-cell: left whiskers, then right whiskers, by atomic objects. -/
def canon₁ (M : Expr) : Nat → Expr → MetaM Step
  | 0, f => return (f, none)
  | n + 1, f => do
    match peel₁? f with
    | none => return (f, none)
    | some (left, a, g) =>
      let (g', p) ← canon₁ M n g
      let p ← p.mapM fun p => mkM M (if left then ``arr_congrL else ``arr_congrR) #[a, p]
      let (h, q) ← if left then pushL M false 40 a g' else pushR M false 40 g' a
      let p ← Step.trans p q
      if p.isNone then return (f, none)
      return (h, p)

/-- Pull whiskers out of an interchanger. -/
def interN (M : Expr) (inv : Bool) : Nat → Expr → Expr → MetaM Step
  | 0, _, _ => throwError "slide: canon"
  | n + 1, x, y => do
    match peel₁? y, peel₁? x with
    | some (false, d, y₁), _ =>
      let q ← mkM M (if inv then ``interInv_wR else ``inter_wR) #[x, y₁, d]
      let (t, p) ← interN M inv n x y₁
      let p ← p.mapM fun p => mkM M ``oR_congr #[d, p]
      return (← whisk₁ M true false d t, ← Step.trans (some q) p)
    | _, some (true, a, x₁) =>
      let q ← mkM M (if inv then ``interInv_wL else ``inter_wL) #[a, x₁, y]
      let (t, p) ← interN M inv n x₁ y
      let p ← p.mapM fun p => mkM M ``oL_congr #[a, p]
      return (← whisk₁ M true true a t, ← Step.trans (some q) p)
    | _, some (false, c, x₁) =>
      let q ← mkM M (if inv then ``interInv_wM else ``inter_wM) #[x₁, c, y]
      let (t, p) ← interN M inv n x₁ (← whisk₁ M false true c y)
      return (t, ← Step.trans (some q) p)
    | _, _ =>
      return (← flat M (← mkM M (if inv then ``GrayMonoid.interInv else ``GrayMonoid.inter) #[x, y]), none)

/-- Move right whiskers of a canonical 1-cell to the outside. -/
def outR (M : Expr) : Nat → Expr → MetaM Expr
  | 0, f => return f
  | n + 1, f => do
    -- collect left whiskers, then rebuild below the right ones
    let rec go : Nat → List Expr → Expr → MetaM Expr
      | 0, _, g => return g
      | k + 1, ls, g => do
        match peel₁? g with
        | some (true, a, h) => go k (a :: ls) h
        | some (false, c, h) => whisk₁ M false false c (← go k ls h)
        | none => ls.foldlM (fun acc a => whisk₁ M false true a acc) g
    go (n + 1) [] f

/-- Canonical form of the core of a cell. -/
def canonCore (M u : Expr) : MetaM Step := do
  let some h ← headR 20 u | return (u, none)
  let inv ← if h == ``GrayCategory.inter then pure false
    else if h == ``GrayCategory.interInv then pure true else return (u, none)
  let args := u.getAppArgs
  let x := args[args.size - 2]!
  let y := args.back!
  let (x', px) ← canon₁ M 40 x
  let (y', py) ← canon₁ M 40 y
  if px.isNone && py.isNone && (peel₁? x').isNone then
    -- only right whiskers of `y` can be moved
    let hasR := ((peel₁? y').any fun p => !p.1) || (y'.find? fun e =>
      e.isConstOf ``GrayMonoid.whiskerR || e.isConstOf ``GrayCore.whiskerR₂).isSome
    unless hasR do return (u, none)
  let yR ← outR M 40 y'
  let (y'', q) ← canon₁ M 40 yR
  unless ← same y'' y' do throwError "slide: canon {y''} {y'}"
  let q ← q.mapM mkEqSymm
  let py ← Step.trans py q
  let refl (f : Expr) : MetaM Expr := do mkEqRefl (← mkAppOptM ``Ctx.arr #[M, none, none, f])
  let px ← px.getDM (refl x)
  let py ← py.getDM (refl y)
  let p₀ ← mkM M (if inv then ``interInv_congr else ``inter_congr) #[px, py]
  let (t, p) ← interN M inv 80 x' yR
  return (t, ← Step.trans (some p₀) p)

/-- The canonical form of a cell. -/
def canon₂ (M : Expr) : Nat → Expr → MetaM Step
  | 0, u => return (u, none)
  | n + 1, u => do
    match ← peel? u with
    | none =>
      let (v, p) ← canonCore M u
      let some p := p | return (u, none)
      -- the result may have right whiskers outside left ones
      let (w, q) ← rewhisk 80 v
      return (w, ← Step.trans (some p) q)
    | some (left, a, g) =>
      let (g', p) ← canon₂ M n g
      let p ← p.mapM fun p => mkM M (if left then ``oL_congr else ``oR_congr) #[a, p]
      let (h, q) ← if left then pushL M true 40 a g' else pushR M true 40 g' a
      let p ← Step.trans p q
      if p.isNone then return (u, none)
      return (h, p)
where
  /-- Normalize whiskers only. -/
  rewhisk : Nat → Expr → MetaM Step
  | 0, u => return (u, none)
  | n + 1, u => do
    match ← peel? u with
    | none => return (u, none)
    | some (left, a, g) =>
      let (g', p) ← rewhisk n g
      let p ← p.mapM fun p => mkM M (if left then ``oL_congr else ``oR_congr) #[a, p]
      let (h, q) ← if left then pushL M true 40 a g' else pushR M true 40 g' a
      let p ← Step.trans p q
      if p.isNone then return (u, none)
      return (h, p)

/-- Is a 1-cell visibly a composite? -/
def isComp₁ (f : Expr) : Bool :=
  match f.getAppFn.constName? with
  | some h => h == ``GrayMonoid.comp₁ || h == ``Strict2CatCore.comp₁ || h == ``Bicategory.comp₁
  | none => false

/-- Does a context still contain a composite 1-cell? -/
def hasComp₁ (e : Expr) : Bool :=
  (e.find? fun t => t.isAppOfArity ``Ctx.arr 4 && isComp₁ t.appArg!).isSome

/-- Canonical form of a context. -/
def canonCtx (M : Expr) : Nat → Expr → MetaM Step
  | 0, e => return (e, none)
  | n + 1, e => do
    match e.getAppFnArgs with
    | (``Ctx.comp, #[_, a, b]) =>
      let (a', p) ← canonCtx M n a
      let (b', q) ← canonCtx M n b
      if p.isNone && q.isNone then return (e, none)
      let p ← p.getDM (mkEqRefl a)
      let q ← q.getDM (mkEqRefl b)
      return (mkApp3 (mkConst ``Ctx.comp) M a' b', some (← mkM M ``ctx_congr #[p, q]))
    | (``Ctx.arr, #[_, _, _, f]) =>
      if isComp₁ f then
        -- a composite that the simplifier missed because of its boundaries
        let args := f.getAppArgs
        let g := args[args.size - 2]!
        let h := args.back!
        let q ← mkM M ``Ctx.arr_comp #[g, h]
        let q ← mkExpectedTypeHint q (← mkEq e (← mkAppM ``Ctx.comp #[
          ← mkAppOptM ``Ctx.arr #[M, none, none, g], ← mkAppOptM ``Ctx.arr #[M, none, none, h]]))
        let some (_, _, y) := (← instantiateMVars (← inferType q)).eq? | throwError "slide: canon"
        let (z, p) ← canonCtx M n y
        return (z, ← Step.trans (some q) p)
      let (f', p) ← canon₁ M 40 f
      let some p := p | return (e, none)
      return (← mkAppOptM ``Ctx.arr #[M, none, none, f'], some p)
    | _ => return (e, none)

/-- Canonical form of a layer. -/
def canonLayer (M e : Expr) : MetaM Step := do
  match e.getAppFnArgs with
  | (``W, #[_, l, X, r]) =>
    let (l', p) ← canonCtx M 400 l
    let (r', q) ← canonCtx M 400 r
    let (X', t) ← match X.getAppFnArgs with
      | (``Raw.pack, #[_, _, _, _, _, u]) => do
        let (u', t) ← canon₂ M 40 u
        match t with
        | none => pure (X, none)
        | some t => pure (← mkAppM' (mkApp (mkConst ``Raw.pack) M) #[u'], some t)
      | _ => pure (X, none)
    if p.isNone && q.isNone && t.isNone then return (e, none)
    let p ← p.getDM (mkEqRefl l)
    let q ← q.getDM (mkEqRefl r)
    let t ← t.getDM (mkEqRefl X)
    return (mkApp4 (mkConst ``W) M l' X' r', some (← mkM M ``W_congr3 #[p, t, q]))
  | (``J, #[_, c]) =>
    let (c', p) ← canonCtx M 400 c
    let some p := p | return (e, none)
    return (mkApp2 (mkConst ``J) M c', some (← mkM M ``J_congr #[p]))
  | _ => canonCtx M 400 e

/-- Canonical form of a chain of layers or of a context. -/
def canonAll (M : Expr) : Nat → Expr → MetaM Step
  | 0, e => return (e, none)
  | n + 1, e => do
    match e.getAppFnArgs with
    | (``Raw.V, #[_, a, b]) =>
      let (a', p) ← canonLayer M a
      let (b', q) ← canonAll M n b
      if p.isNone && q.isNone then return (e, none)
      let p ← p.getDM (mkEqRefl a)
      let q ← q.getDM (mkEqRefl b)
      return (mkApp3 (mkConst ``Raw.V) M a' b',
        some (← mkCongr (← mkCongrArg (mkApp (mkConst ``Raw.V) M) p) q))
    | _ => canonLayer M e

/-- The ambient Gray monoid of a set or a context. -/
def ambient? (e : Expr) : Option Expr :=
  match e.getAppFnArgs with
  | (``Raw.V, #[M, _, _]) | (``W, #[M, _, _, _]) | (``J, #[M, _]) | (``Ctx.comp, #[M, _, _])
  | (``Ctx.arr, #[M, _, _, _]) | (``Raw.pack, #[M, _, _, _, _, _]) => some M
  | _ => none

/-- Simplify, then apply the basic rules layer by layer. -/
def nfLoop (c : Cfg) (e : Expr) : MetaM Simp.Result := do
  let (r, _) ← simp e c.ctx
  let mut cur ← instantiateMVars r.expr
  let mut res : Simp.Result := { r with expr := cur }
  for _ in [0:200] do
    let L := chain 400 cur
    let mut hit := false
    for i in [0:L.length] do
      if let some (y, p) ← force? c L[i]! then
        -- congruence under the prefix and before the tail
        let M := L[i]!.getAppArgs[0]!
        let y ← flat M y
        let tail := L.drop (i + 1)
        let mk (l : List Expr) : Option Expr := l.foldr (init := none) fun a b =>
          match b with
          | none => some a
          | some b => some (mkApp3 (mkConst ``Raw.V) M a b)
        let mut q := p
        let mut z := y
        if let some T := mk tail then
          q ← mkAppM ``block #[p, T]
          z := mkApp3 (mkConst ``Raw.V) M y T
        for a in (L.take i).reverse do
          q ← mkCongrArg (mkApp2 (mkConst ``Raw.V) M a) q
          z := mkApp3 (mkConst ``Raw.V) M a z
        res ← res.mkEqTrans { expr := z, proof? := some q }
        let (r', _) ← simp z c.ctx
        cur ← instantiateMVars r'.expr
        res ← res.mkEqTrans { r' with expr := cur }
        hit := true
        break
    unless hit do break
  return res

/-- An interchanger with an identity 1-cell below object whiskers. -/
def flatInter (e : Expr) : Bool :=
  let bad (f : Expr) : Bool :=
    let rec core : Nat → Expr → Bool
      | 0, _ => false
      | n + 1, f => match peel₁? f with
        | some (_, _, g) => core n g
        | none => match f.getAppFn.constName? with
          | some h => h == ``GrayMonoid.id₁ || h == ``Strict2CatCore.id₁ || h == ``Bicategory.id₁
          | none => false
    core 40 f
  (e.find? fun t => match t.getAppFn.constName? with
    | some h => (h == ``GrayCategory.inter || h == ``GrayCategory.interInv ||
        h == ``GrayMonoid.inter || h == ``GrayMonoid.interInv) &&
        t.getAppNumArgs ≥ 2 && (bad t.getAppArgs.back! || bad t.getAppArgs[t.getAppNumArgs - 2]!)
    | none => false).isSome

/-- Normal form with a proof. -/
def nf (c : Cfg) (e : Expr) : MetaM Simp.Result := do
  let e ← instantiateMVars e
  let e ← match ambient? e with
    | some M => flat M e
    | none => pure e
  let mut res ← nfLoop c e
  for _ in [0:4] do
    let some M := ambient? res.expr | break
    let again := hasComp₁ res.expr
    let (z, p) ← canonAll M 400 res.expr
    let some p := p | break
    res ← res.mkEqTrans { expr := z, proof? := some p }
    unless again || flatInter z do break
    res ← res.mkEqTrans (← nfLoop c z)
  return res

def atoms : Nat → Expr → List Expr
  | 0, e => [e]
  | n + 1, e => match e.getAppFnArgs with
    | (``Ctx.comp, #[_, a, b]) => atoms n a ++ atoms n b
    | (``Ctx.one, _) => []
    | _ => [e]

structure Layer where
  M : Expr
  l : List Expr
  cell : Expr
  src : Expr
  tgt : Expr
  r : List Expr
  whole : Expr
  deriving Inhabited

def layer? (e : Expr) : Option Layer :=
  match e.getAppFnArgs with
  | (``W, #[M, l, X, r]) => match X.getAppFnArgs with
    | (``Raw.pack, #[_, _, _, f, g, u]) =>
      some { M, l := atoms 200 l, cell := u, src := f, tgt := g, r := atoms 200 r, whole := e }
    | _ => none
  | _ => none

def sameList : List Expr → List Expr → MetaM Bool
  | [], [] => return true
  | a :: as, b :: bs => do if ← same a b then sameList as bs else return false
  | _, _ => return false

/-- Remove `p` from the front. -/
def dropPre : List Expr → List Expr → MetaM (Option (List Expr))
  | [], bs => return some bs
  | a :: as, b :: bs => do if ← same a b then dropPre as bs else return none
  | _, _ => return none

def dropSuf (s l : List Expr) : MetaM (Option (List Expr)) := do
  if l.length < s.length then return none
  let n := l.length - s.length
  if ← sameList (l.drop n) s then return some (l.take n) else return none

def isUnitArr (e : Expr) : Bool :=
  match e.getAppFnArgs with
  | (``Ctx.arr, #[_, _, _, f]) =>
    match f.getAppFn.constName? with
    | some n => n == ``GrayMonoid.id₁ || n == ``Strict2CatCore.id₁ || n == ``Bicategory.id₁
    | none => false
  | _ => false

def mkArr (M f : Expr) : MetaM Expr := mkAppOptM ``Ctx.arr #[M, none, none, f]

/-- The atomic factors of a 1-cell. -/
def arrows (c : Cfg) (M f : Expr) : MetaM (List Expr) := do
  let e ← mkArr M f
  let r ← nf c e
  return (atoms 200 r.expr).filter fun a => !isUnitArr a

def mkCtx (M : Expr) : List Expr → MetaM Expr
  | [] => return mkApp (mkConst ``Ctx.one) M
  | [a] => return a
  | a :: as => do return mkApp3 (mkConst ``Ctx.comp) M a (← mkCtx M as)

def mkV (M a b : Expr) : Expr := mkApp3 (mkConst ``Raw.V) M a b

def mkChain (M : Expr) : List Expr → Expr
  | [] => M
  | [a] => a
  | a :: as => mkV M a (mkChain M as)

def isJ? (e : Expr) : Option Expr :=
  match e.getAppFnArgs with
  | (``J, #[_, c]) => some c
  | _ => none

/-- A proof of `c = l ⋄ arr f ⋄ r`, by normalizing the right side. -/
def edge? (c : Cfg) (d : Expr) (A : Expr) (f : Expr) : MetaM (Option Expr) := do
  let args := A.getAppArgs
  let e ← mkAppM ``Ctx.comp #[args[1]!, ← mkAppM ``Ctx.comp #[← mkArr args[0]! f, args[3]!]]
  let r ← nf c e
  if ← withReducible (isDefEq r.expr d) then return some (← mkEqSymm (← r.getProof))
  -- the boundaries of a chain agree, so unfolding may only be needed in indices
  if (atoms 200 r.expr).length == (atoms 200 d).length then
    if ← isDefEq r.expr d then
      return some (← mkExpectedTypeHint (← mkEqSymm (← r.getProof)) (← mkEq d e))
  return none

/-- Remove identity layers from a chain. -/
def dropJ (c : Cfg) (M : Expr) : List Expr → MetaM (List Expr × Expr)
  | [] => throwError "slide: empty chain"
  | [a] => return ([a], ← mkEqRefl a)
  | a :: as => do
    let (as', p) ← dropJ c M as
    let p ← mkCongrArg (mkApp2 (mkConst ``Raw.V) M a) p
    let b := as'.head!
    match isJ? a, isJ? b with
    | some d, some _ =>
      let q ← mkM M ``J_J #[← mkEqRefl d]
      if ← withReducible (isDefEq a b) then return (as', ← mkEqTrans p q)
      return (a :: as', p)
    | some d, none =>
      let some B := layer? b | return (a :: as', p)
      let some h ← edge? c d b B.tgt | return (a :: as', p)
      let tail := as'.tail!
      let q ← if tail.isEmpty then mkM M ``J_V #[B.cell, h]
        else mkM M ``J_V' #[B.cell, h, mkChain M tail]
      return (as', ← mkEqTrans p q)
    | none, some d =>
      let some A := layer? a | return (a :: as', p)
      let some h ← edge? c d a A.src | return (a :: as', p)
      let tail := as'.tail!
      let q ← if tail.isEmpty then mkM M ``V_J #[A.cell, h]
        else mkM M ``V_J' #[A.cell, h, mkChain M tail]
      return (a :: tail, ← mkEqTrans p q)
    | none, none => return (a :: as', p)

/-- Normal form of a set, as a chain without identity layers. -/
def nfC (c : Cfg) (M e : Expr) : MetaM (Expr × Expr) := do
  let r ← nf c e
  let (l, p) ← dropJ c M (chain 400 r.expr)
  return (mkChain M l, ← mkEqTrans (← r.getProof) p)

/-- Restate `pf : x = y` between the normal forms of `x` and `y`. -/
def nfEq (c : Cfg) (M pf : Expr) : MetaM (Expr × Expr × Expr) := do
  let some (_, x, y) := (← instantiateMVars (← inferType pf)).eq? | throwError "slide: not an equation"
  let (x', px) ← nfC c M x
  let (y', py) ← nfC c M y
  return (x', y', ← mkEqTrans (← mkEqSymm px) (← mkEqTrans pf py))

/-- Swap two adjacent layers, if they are independent. -/
def swap? (c : Cfg) (A B : Layer) : MetaM (Option (Expr × Expr × Expr)) := do
  let M := A.M
  let f ← arrows c M A.src
  let k ← arrows c M B.tgt
  -- `A` on the left
  if let some x ← dropPre A.l B.l then
    if let some mid ← dropPre f x then
      if let some y ← dropPre mid A.r then
        if let some z ← dropPre k y then
          if ← sameList z B.r then
            let pf ← mkM M ``exch #[← mkCtx M A.l, A.cell, B.cell, ← mkCtx M mid, ← mkCtx M B.r]
            let (x, y, pf) ← nfEq c M pf
            if ← withReducible (isDefEq x (mkV M A.whole B.whole)) then
              if let [b', a'] := chain 200 y then return some (b', a', pf)
  -- `A` on the right
  if let some x ← dropPre B.l A.l then
    if let some mid ← dropPre k x then
      if let some y ← dropPre mid B.r then
        if let some z ← dropPre f y then
          if ← sameList z A.r then
            let pf ← mkEqSymm (← mkM M ``exch
              #[← mkCtx M B.l, B.cell, A.cell, ← mkCtx M mid, ← mkCtx M A.r])
            let (x, y, pf) ← nfEq c M pf
            if ← withReducible (isDefEq x (mkV M A.whole B.whole)) then
              if let [b', a'] := chain 200 y then return some (b', a', pf)
  return none

/-- Lift an equality of tails under a prefix. -/
def underPre (M : Expr) : List Expr → Expr → MetaM Expr
  | [], p => return p
  | a :: as, p => do mkCongrArg (mkApp2 (mkConst ``Raw.V) M a) (← underPre M as p)

/-- Move the layer at position `i` up to position `j ≤ i`. -/
def bubble (c : Cfg) (M : Expr) (L : List Expr) (j : Nat) :
    Nat → MetaM (Option (List Expr × Expr))
  | 0 => do return some (L, ← mkEqRefl (mkChain M L))
  | i + 1 => do
    if i + 1 ≤ j then return some (L, ← mkEqRefl (mkChain M L))
    let some A := layer? L[i]! | return none
    let some B := layer? L[i + 1]! | return none
    let some (b', a', p) ← swap? c A B | return none
    let tail := L.drop (i + 2)
    let p ← if tail.isEmpty then pure p else mkAppM ``swap_tail #[p, mkChain M tail]
    let p ← underPre M (L.take i) p
    let L' := L.take i ++ [b', a'] ++ tail
    let some (L'', q) ← bubble c M L' j i | return none
    return some (L'', ← mkEqTrans p q)

/-- Bring to position `j` a layer equal to `b`. -/
def fetch (c : Cfg) (M : Expr) (L : List Expr) (j : Nat) (b : Expr) :
    MetaM (Option (List Expr × Expr)) := do
  let some B := layer? b | do
    if j < L.length then
      if ← same L[j]! b then return some (L, ← mkEqRefl (mkChain M L))
    return none
  for i in [j:L.length] do
    let some A := layer? L[i]! | continue
    if ← same A.cell B.cell then
      if let some (L', p) ← bubble c M L j i then
        if ← withReducible (isDefEq L'[j]! b) then return some (L', p)
  return none

/-- `mkChain (K ++ T) = V (mkChain K) (mkChain T)`. -/
def splitChain (M : Expr) (T : Expr) : List Expr → MetaM Expr
  | [] => throwError "slide: empty block"
  | [a] => mkEqRefl (mkV M a T)
  | a :: as => do
    let p ← splitChain M T as
    let p ← mkCongrArg (mkApp2 (mkConst ``Raw.V) M a) p
    mkEqTrans p (← mkAppM ``unassoc #[a, mkChain M as, T])

def showLayer (e : Expr) : MetaM MessageData := do
  match layer? e with
  | some a =>
    let f (e : Expr) : Expr := if e.isApp then e.appArg! else e
    return m!"{a.l.map f} | {a.cell} | {a.r.map f}"
  | none => return m!"{e}"

structure Key where
  /-- the equation -/
  pf : Expr
  /-- is it an equation of sets? -/
  set : Bool
  deriving Inhabited

def Key.symm (k : Key) : MetaM Key := do
  return { k with pf := ← mkEqSymm k.pf }

/-- The equation inside a context. -/
def Key.at_ (M : Expr) (k : Key) (l r : Expr) : MetaM Expr :=
  mkM M (if k.set then ``set_in else ``pack_in) #[k.pf, l, r]

def mkKey (h : Expr) : MetaM Key := do
  let some (ty, _, _) := (← whnfR (← instantiateMVars (← inferType h))).eq? | throwError "slide: not an equation"
  if ty.getAppFn.constName? == some ``Raw.SetC || (← whnfR ty).isForall then
    return { pf := h, set := true }
  else
    return { pf := h, set := false }

/-- Whisker a key by objects until its cell is `b`. -/
def reach (M b cell : Expr) : Nat → Key → MetaM (Option Key)
  | 0, _ => return none
  | n + 1, k => do
    if ← same b cell then return some k
    if k.set then return none
    let some (left, a, u) ← peel? b | return none
    let some k ← reach M u cell n k | return none
    if left then
      return some { k with pf := ← mkM M (if k.set then ``underSL else ``underL) #[a, k.pf] }
    else
      return some { k with pf := ← mkM M (if k.set then ``underSR else ``underR) #[k.pf, a] }

/-- Equations saying that two cells are inverse. -/
def inverses : List Name :=
  [``GrayCategory.inter_comp_inv, ``GrayCategory.inter_inv_comp,
   ``Bicategory.Iso2.hom_inv, ``Bicategory.Iso2.inv_hom,
   ``Pseudofunctor.mapComp_hom_inv, ``Pseudofunctor.mapComp_inv_hom,
   ``Pseudofunctor.mapId_hom_inv, ``Pseudofunctor.mapId_inv_hom,
   ``PseudonaturalTrans.nat_hom_inv, ``PseudonaturalTrans.nat_inv_hom,
   ``BicatAdjEquiv.unit_hom_inv, ``BicatAdjEquiv.unit_inv_hom,
   ``BicatAdjEquiv.counit_hom_inv, ``BicatAdjEquiv.counit_inv_hom,
   ``InvertibleModification.hom_inv, ``InvertibleModification.inv_hom]

/-- Find an equation in the list that says that `t` after `s` is an identity. -/
def inverseAtom? (t s : Expr) : MetaM (Option Expr) := do
  let some ht ← headR 20 t | return none
  let some hs ← headR 20 s | return none
  for n in inverses do
    let pf ← mkConstWithFreshMVarLevels n
    let (xs, _, ty) ← forallMetaTelescope (← inferType pf)
    let some (_, lhs, _) := ty.eq? | continue
    let args := lhs.getAppArgs
    if args.size < 2 then continue
    let a := args[args.size - 2]!
    let b := args.back!
    unless a.getAppFn.constName? == some ht && b.getAppFn.constName? == some hs do continue
    if ← withReducible (isDefEq a t) then
      let b ← instantiateMVars b
      if ← withReducible (isDefEq b s) then
        return some (← instantiateMVars (mkAppN pf xs))
    -- the boundaries may differ by unfolding
    if ← same t.getAppArgs.back! s.getAppArgs.back! then
      if ← isDefEq a t then
        if ← isDefEq (← instantiateMVars b) s then
          return some (← instantiateMVars (mkAppN pf xs))
  return none

/-- A proof that `t` after `s` is an identity. -/
def inverse? (M t s : Expr) : Nat → MetaM (Option Expr)
  | 0 => return none
  | n + 1 => do
    match ← peel? t, ← peel? s with
    | some (l, a, t'), some (l', a', s') =>
      if l == l' then
        if ← same a a' then
          let some h ← inverse? M t' s' n | return none
          return some (← mkM M (if l then ``cancelL else ``cancelR) #[a, h])
      return none
    | some _, none => return none
    | none, some _ => return none
    | none, none =>
      if let some h ← inverseAtom? t s then return some h
      if t.isAppOf ``Pseudofunctor.mapHom2 && s.isAppOf ``Pseudofunctor.mapHom2 then
        let some h ← inverseAtom? t.appArg! s.appArg! | return none
        return some (← mkM M ``map_cancel #[t.getAppArgs[2]!, h])
      return none

/-- Cancel one pair of inverse layers. -/
def cancelOne (c : Cfg) (M : Expr) (L : List Expr) :
    MetaM (Option (List Expr × Expr)) := do
  for i in [0:L.length] do
    let some A := layer? L[i]! | continue
    for j in [i + 1:L.length] do
      let some B := layer? L[j]! | continue
      let some h ← inverse? M A.cell B.cell 6 | continue
      -- state the boundary as it occurs in the chain
      let h ← mkExpectedTypeHint h (← flat M (← mkEq (← mkM M ``GrayMonoid.vcomp #[A.cell, B.cell])
        (← mkM M ``GrayMonoid.id₂ #[B.src])))
      let some (L', p) ← bubble c M L (i + 1) j | continue
      let some B' := layer? L'[i + 1]! | continue
      unless ← sameList A.l B'.l do continue
      unless ← sameList A.r B'.r do continue
      let ab := A.whole.getAppArgs
      let q ← mkM M ``W_cancel #[ab[1]!, ab[3]!, h]
      let some (_, _, d) := (← instantiateMVars (← inferType q)).eq? | continue
      let r ← nf c d
      let q ← mkEqTrans q (← r.getProof)
      let tail := L'.drop (i + 2)
      let mut q := q
      unless tail.isEmpty do
        let e₁ ← mkAppM ``unassoc #[L'[i]!, L'[i + 1]!, mkChain M tail]
        let e₂ ← mkAppM ``block #[q, mkChain M tail]
        q ← mkEqTrans e₁ e₂
      q ← underPre M (L'.take i) q
      let (L'', p') ← dropJ c M (L'.take i ++ [r.expr] ++ tail)
      return some (L'', ← mkEqTrans p (← mkEqTrans q p'))
  return none

def cancelAll (c : Cfg) (M : Expr) : Nat → List Expr → MetaM (List Expr × Expr)
  | 0, L => return (L, ← mkEqRefl (mkChain M L))
  | n + 1, L => do
    match ← cancelOne c M L with
    | none => return (L, ← mkEqRefl (mkChain M L))
    | some (L', p) =>
      let (L'', q) ← cancelAll c M n L'
      return (L'', ← mkEqTrans p q)

/-- `nfEq`, with inverse pairs cancelled. -/
def nfEqC (c : Cfg) (M pf : Expr) : MetaM (Expr × Expr × Expr) := do
  let (x, y, p) ← nfEq c M pf
  let (x', px) ← cancelAll c M 40 (chain 200 x)
  let (y', py) ← cancelAll c M 40 (chain 200 y)
  return (mkChain M x', mkChain M y', ← mkEqTrans (← mkEqSymm px) (← mkEqTrans p py))

/-- The inverse `s` of an invertible cell `t`, with a proof that `t` after `s` is an identity. -/
def invert? (M t : Expr) : Nat → MetaM (Option Expr)
  | 0 => return none
  | n + 1 => do
    if let some (l, a, t') ← peel? t then
      let some h ← invert? M t' n | return none
      return some (← mkM M (if l then ``cancelL else ``cancelR) #[a, h])
    let some ht ← headR 20 t | return none
    for n in inverses do
      let pf ← mkConstWithFreshMVarLevels n
      let (xs, _, ty) ← forallMetaTelescope (← inferType pf)
      let some (_, lhs, _) := ty.eq? | continue
      let args := lhs.getAppArgs
      if args.size < 2 then continue
      let a := args[args.size - 2]!
      unless a.getAppFn.constName? == some ht do continue
      if ← withReducible (isDefEq a t) then
        return some (← instantiateMVars (mkAppN pf xs))
    return none

/-- Multiply an equation `K ++ [t] = Y` on the right by the inverse of the layer `t`. -/
def dropLast (c : Cfg) (M : Expr) (ks : List Expr) (pf : Expr) :
    MetaM (Option (List Expr × Expr × Expr)) := do
  if ks.length < 2 then return none
  let t := ks.getLast!
  let some T := layer? t | return none
  let some h ← invert? M T.cell 8 | return none
  -- `h : vcomp cell s = id`
  let some (_, lhs, _) := (← instantiateMVars (← inferType h)).eq? | return none
  let s := lhs.getAppArgs.back!
  let args := t.getAppArgs
  let S ← mkAppM ``W #[args[1]!, ← mkAppM' (mkApp (mkConst ``Raw.pack) M) #[s], args[3]!]
  let pf ← mkCongrArg (← withLocalDeclD `z (← inferType S) fun z => mkLambdaFVars #[z] (mkV M z S)) pf
  let (x, y, pf) ← nfEqC c M pf
  return some (chain 200 x, y, pf)

/-- Multiply an equation `t :: K = Y` on the left by the inverse of the layer `t`. -/
def dropFirst (c : Cfg) (M : Expr) (ks : List Expr) (pf : Expr) :
    MetaM (Option (List Expr × Expr × Expr)) := do
  if ks.length < 2 then return none
  let t := ks.head!
  let some T := layer? t | return none
  let some h ← invert? M T.cell 8 | return none
  let some (_, lhs, _) := (← instantiateMVars (← inferType h)).eq? | return none
  let s := lhs.getAppArgs.back!
  let args := t.getAppArgs
  let S ← mkAppM ``W #[args[1]!, ← mkAppM' (mkApp (mkConst ``Raw.pack) M) #[s], args[3]!]
  let pf ← mkCongrArg (mkApp2 (mkConst ``Raw.V) M S) pf
  let (x, y, pf) ← nfEqC c M pf
  return some (chain 200 x, y, pf)

/-- Move the layer at position `i` to the end of a chain. -/
def sink (c : Cfg) (M : Expr) (L : List Expr) (i : Nat) :
    Nat → MetaM (Option (List Expr × Expr))
  | 0 => return none
  | n + 1 => do
    if i + 1 ≥ L.length then return some (L, ← mkEqRefl (mkChain M L))
    let some (L', p) ← bubble c M L i (i + 1) | return none
    let some (L'', q) ← sink c M L' (i + 1) n | return none
    return some (L'', ← mkEqTrans p q)

/-- Bring all layers of `ks` to the front of `L`; on failure report the bad position. -/
def fetchAll (c : Cfg) (M : Expr) (L ks : List Expr) :
    MetaM (Sum (List Expr × Expr) Nat) := do
  let mut cur := L
  let mut prf ← mkEqRefl (mkChain M L)
  let mut j := 0
  for k in ks do
    let some (L', p) ← fetch c M cur j k | return .inr j
    prf ← mkEqTrans prf p
    cur := L'
    j := j + 1
  return .inl (cur, prf)

/-- Match the left side of an equation at the front of `L`. Up to `miss` layers that are missing
are moved to the other side as inverses. -/
def matchKey (c : Cfg) (M : Expr) (L : List Expr) :
    Nat → Nat → List Expr → Expr → Expr → MetaM (Option (List Expr × Expr))
  | 0, _, _, _, _ => return none
  | n + 1, miss, ks, y, pf => do
    match ← fetchAll c M L ks with
    | .inl (cur, prf) =>
      let tail := cur.drop ks.length
      let ys := chain 200 y
      if tail.isEmpty then
        return some (ys, ← mkEqTrans prf pf)
      let T := mkChain M tail
      let p1 ← splitChain M T ks
      let p2 ← mkAppM ``block #[pf, T]
      let p3 ← mkEqSymm (← splitChain M T ys)
      return some (ys ++ tail, ← mkEqTrans prf (← mkEqTrans p1 (← mkEqTrans p2 p3)))
    | .inr i =>
      trace[slide] "missing layer {i}: {← showLayer ks[i]!}"
      if miss == 0 then return none
      if let some (ks', q) ← sink c M ks i 100 then
        let some (ks, y, pf) ← dropLast c M ks' (← mkEqTrans (← mkEqSymm q) pf) | return none
        return ← matchKey c M L n (miss - 1) ks y pf
      if let some (ks', q) ← bubble c M ks 0 i then
        let some (ks, y, pf) ← dropFirst c M ks' (← mkEqTrans (← mkEqSymm q) pf) | return none
        return ← matchKey c M L n (miss - 1) ks y pf
      let some (ks, y, pf) ← dropLast c M ks pf | return none
      matchKey c M L n (miss - 1) ks y pf

/-- A proof that a chain of layers has at most one element. -/
def subPf₁ (M a : Expr) : MetaM Expr := do
  let some A := layer? a | throwError "slide: not a layer {a}"
  let args := a.getAppArgs
  mkM M ``sub_W #[args[1]!, A.cell, args[3]!]
def subPf (M : Expr) : List Expr → MetaM Expr
  | [] => throwError "slide: empty chain"
  | [a] => subPf₁ M a
  | a :: as => do mkM M ``sub_V #[← subPf₁ M a, ← subPf M as]

/-- Distribute a context over a chain that is an actual cell. -/
def distr (M l r : Expr) : List Expr → Expr → MetaM (List Expr × Expr)
  | [], _ => throwError "slide: empty chain"
  | [a], _ => do
    let x ← mkAppM ``W #[l, a, r]
    return ([x], ← mkEqRefl x)
  | a :: as, ok => do
    let sa ← subPf₁ M a
    let sb ← subPf M as
    let p ← mkM M ``ok_dist #[sa, sb, ok, l, r]
    let (bs, q) ← distr M l r as (← mkM M ``ok_tail #[sa, sb, ok])
    let x ← mkAppM ``W #[l, a, r]
    let q ← mkCongrArg (mkApp2 (mkConst ``Raw.V) M x) q
    return (x :: bs, ← mkEqTrans p q)

/-- Prove an equation of objects by simplification. -/
def objEq? (c : Cfg) (M a b : Expr) : MetaM (Option Expr) := do
  if ← same a b then return some (← mkEqRefl a)
  let p ← flat M (← mkEq a b)
  let (r, _) ← simp p c.ctx
  if r.expr.isTrue then return some (← mkOfEqTrue (← r.getProof))
  return none

/-- A proof that a context is one actual 1-cell. -/
def arrPf (c : Cfg) (M : Expr) : List Expr → MetaM (Option (Expr × Expr × Expr))
  | [] => return none
  | [a] => do
    let (``Ctx.arr, #[_, x, y, f]) := a.getAppFnArgs | return none
    return some (x, y, ← mkM M ``isArr_one #[f])
  | a :: as => do
    let some (x', y', p) ← arrPf c M as | return none
    let (``Ctx.arr, #[_, y, z, f]) := a.getAppFnArgs | return none
    let some e ← objEq? c M y' y | return none
    return some (x', z, ← mkM M ``isArr_cons #[f, p, e])

/-- The context `l ⋄ arr f ⋄ r` of a layer. -/
def bdCtx (M a f : Expr) : MetaM Expr := do
  let args := a.getAppArgs
  mkAppM ``Ctx.comp #[args[1]!, ← mkAppM ``Ctx.comp #[← mkArr M f, args[3]!]]

/-- A proof `Bdy chain src tgt`, together with the target context. -/
def okChain (c : Cfg) (M : Expr) : List Expr → MetaM (Option (Expr × Expr))
  | [] => return none
  | [a] => do
    let some A := layer? a | return none
    let s ← bdCtx M a A.src
    let r ← nf c s
    let some (_, _, p) ← arrPf c M (atoms 200 r.expr) | return none
    let p ← mkM M ``isArr_eq #[← r.getProof, p]
    let args := a.getAppArgs
    return some (← mkM M ``bdy_layer #[args[1]!, A.cell, args[3]!, p], ← bdCtx M a A.tgt)
  | a :: as => do
    let some (hY, d) ← okChain c M as | return none
    let some A := layer? a | return none
    let r ← nf c (← bdCtx M a A.src)
    let r' ← nf c d
    unless ← withReducible (isDefEq r.expr r'.expr) do return none
    let h ← mkEqTrans (← r.getProof) (← mkEqSymm (← r'.getProof))
    let args := a.getAppArgs
    return some (← mkM M ``bdy_cons #[args[1]!, A.cell, args[3]!, hY, h], ← bdCtx M a A.tgt)

/-- The equation of a key in a context, between normal forms. -/
def Key.inCtx (c : Cfg) (M : Expr) (k : Key) (l r : Expr) :
    MetaM (Expr × Expr × Expr) := do
  let one := mkApp (mkConst ``Ctx.one) M
  if !k.set || (l == one && r == one) then return ← nfEqC c M (← Key.at_ M k l r)
  let (x, y, pf) ← nfEqC c M (← Key.at_ M k one one)
  let some (h, _) ← okChain c M (chain 200 x) | throwError "slide: a key is not an actual cell"
  let ok ← mkM M ``Bdy.ok #[h]
  let ok' ← mkM M ``ok_eq #[pf, ok]
  let (_, dx) ← distr M l r (chain 200 x) ok
  let (_, dy) ← distr M l r (chain 200 y) ok'
  let mid ← mkM M ``set_in #[pf, l, r]
  nfEqC c M (← mkEqTrans (← mkEqSymm dx) (← mkEqTrans mid dy))

/-- Use a key whose right side starts with the layer `b`. -/
def useKey (c : Cfg) (M : Expr) (L : List Expr) (b : Expr) (strict : Bool) (key : Key) :
    MetaM (Option (List Expr × Expr)) := do
  let one := mkApp (mkConst ``Ctx.one) M
  let (_, y, _) ← nfEqC c M (← Key.at_ M key one one)
  let some B := layer? b | return none
  let some K := layer? (chain 200 y).head! | return none
  let some key ← reach M B.cell K.cell 6 key | return none
  let (_, y, _) ← nfEqC c M (← Key.at_ M key one one)
  let some K := layer? (chain 200 y).head! | return none
  unless ← same B.cell K.cell do return none
  let some l ← dropSuf K.l B.l | return none
  let some r ← dropPre K.r B.r | return none
  let (x, y, pf) ← key.inCtx c M (← mkCtx M l) (← mkCtx M r)
  matchKey c M L 40 (if strict then 0 else 40) (chain 200 x) y pf

/-- All ways to bring a layer of `R` to the front. -/
def fronts (c : Cfg) (M : Expr) (R : List Expr) : MetaM (List (List Expr × Expr)) := do
  let mut out := []
  for j in [0:R.length] do
    if let some r ← bubble c M R 0 j then out := out ++ [r]
  return out

/-- Rewrite with a key, one of whose layers on the left is the first layer of `L`. -/
def useKeyL (c : Cfg) (M : Expr) (L : List Expr) (miss : Nat) (key : Key) :
    MetaM (Option (List Expr × Expr)) := do
  let one := mkApp (mkConst ``Ctx.one) M
  let some B := layer? L.head! | return none
  let (x, _, _) ← nfEqC c M (← Key.at_ M key one one)
  let ks := chain 200 x
  for m in [0:min ks.length (miss + 1)] do
    let some K := layer? ks[m]! | continue
    let some key ← reach M B.cell K.cell 6 key | continue
    let (x, _, _) ← nfEqC c M (← Key.at_ M key one one)
    let ks := chain 200 x
    if m ≥ ks.length then continue
    let some K := layer? ks[m]! | continue
    unless ← same B.cell K.cell do continue
    let some l ← dropSuf K.l B.l | continue
    let some r ← dropPre K.r B.r | continue
    let (x, y, pf) ← key.inCtx c M (← mkCtx M l) (← mkCtx M r)
    if let some z ← matchKey c M L 40 miss (chain 200 x) y pf then return some z
  return none

/-- Rewrite with a key anywhere in a chain, with as few missing layers as possible. -/
def rwKey (c : Cfg) (M : Expr) (L : List Expr) (key : Key) (misses : List Nat := [0, 1, 2, 3, 4, 5]) :
    MetaM (Option (List Expr × Expr)) := do
  for miss in misses do
    for k in [key, ← key.symm] do
      for j in [0:L.length] do
        for (S, p) in ← fronts c M (L.drop j) do
          if let some (S', q) ← useKeyL c M S miss k then
            let q ← underPre M (L.take j) (← mkEqTrans p q)
            let L' := L.take j ++ S'
            let (L₁, q₁) ← dropJ c M L'
            let (L'', q') ← cancelAll c M 40 L₁
            return some (L'', ← mkEqTrans q (← mkEqTrans q₁ q'))
  return none

def slideCore (c : Cfg) (M : Expr) : Nat → List Expr → List Expr → List Key → MetaM Expr
  | 0, _, _, _ => throwError "slide: out of fuel"
  | n + 1, L, R, keys => do
    if L.isEmpty || R.isEmpty then throwError "slide: empty chains"
    if L.length == 1 && R.length == 1 then
      if ← withReducible (isDefEq L.head! R.head!) then return ← mkEqRefl L.head!
    let fs ← fronts c M R
    if L.length > 1 && R.length > 1 then
      for (R', r) in fs do
        if let some (L', p) ← fetch c M L 0 R'.head! then
          let q ← slideCore c M n L'.tail! R'.tail! keys
          let q ← mkCongrArg (mkApp2 (mkConst ``Raw.V) M L'.head!) q
          return ← mkEqTrans p (← mkEqTrans q (← mkEqSymm r))
    for strict in [true, false] do
      for (R', r) in fs do
        for i in [0:keys.length] do
          let k := keys[i]!
          for k in [k, ← k.symm] do
            if let some (L', p) ← useKey c M L R'.head! strict k then
              let (L₁, p₁) ← dropJ c M L'
              let (L'', p') ← cancelAll c M 40 L₁
              let q ← slideCore c M n L'' R' (keys.eraseIdx i)
              return ← mkEqTrans p (← mkEqTrans p₁ (← mkEqTrans p' (← mkEqTrans q (← mkEqSymm r))))
    if L.length == R.length then
      let mut ok := true
      for (a, b) in L.zip R do
        if ok then ok ← isDefEq a b
      if ok then
        let x := mkChain M L
        return ← mkExpectedTypeHint (← mkEqRefl x) (← mkEq x (mkChain M R))
    for i in [0:keys.length] do
      if let some (L', p) ← rwKey c M L keys[i]! [0] then
        return ← mkEqTrans p (← slideCore c M n L' R (keys.eraseIdx i))
      if let some (R', p) ← rwKey c M R keys[i]! [0] then
        return ← mkEqTrans (← slideCore c M n L R' (keys.eraseIdx i)) (← mkEqSymm p)
    let ls ← L.mapM showLayer
    let rs ← R.mapM showLayer
    throwError "slide: stuck, {keys.length} keys left\nleft:{indentD (MessageData.joinSep ls "\n")}\nright:{indentD (MessageData.joinSep rs "\n")}"

/-- Turn the goal into an equation between whiskered sets. -/
def topGoal (g : MVarId) : MetaM (MVarId × Expr × Expr × Expr) := g.withContext do
  let some (ty, u, v) := (← whnfR (← instantiateMVars (← g.getType))).eq? | throwError "slide: goal is not an equation"
  let isSet := ty.getAppFn.constName? == some ``Raw.SetC || (← whnfR ty).isForall
  let g' ← if isSet then do
      let [g'] ← g.applyConst ``set_top | throwError "slide: goal"
      pure g'
    else do
      unless ty.getAppFn.constName? == some ``GrayMonoid.Hom2 do
        throwError "slide: the goal is not an equation of 2-cells of a Gray monoid"
      let args := ty.getAppArgs
      let W' (t : Expr) : MetaM Expr := do
        let X ← mkAppOptM ``Raw.pack #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, t]
        let one := mkApp (mkConst ``Ctx.one) args[0]!
        mkAppM ``W #[one, X, one]
      let new ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← W' u) (← W' v))
      g.assign (← mkAppOptM ``pack_top
        #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, u, v, new])
      pure new.mvarId!
  let some (_, x, y) := (← instantiateMVars (← g'.getType)).eq? | throwError "slide: goal"
  let M := x.getAppArgs[0]!
  return (g', M, x, y)

syntax slideUnf := " using " ident,+
syntax (name := pathEq) "path_eq" (slideUnf)? : tactic
syntax (name := pasteNf) "paste_nf" (slideUnf)? : tactic
syntax (name := slideTac) "slide" (" [" term,* "]")? (slideUnf)? : tactic
/-- `slide_rw [h₁, …] then [k₁, …]` rewrites the left side with the equations `hᵢ`, in order,
and then proves the goal like `slide [k₁, …]`. -/
syntax (name := slideRw) "slide_rw" " [" term,* "]" (" then" " [" term,* "]")? (slideUnf)? : tactic

def unfNames (s : Option (TSyntax ``slideUnf)) : TacticM (Array Name) := do
  match s with
  | some s => match s with
    | `(slideUnf| using $ids,*) => ids.getElems.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
    | _ => return #[]
  | none => return #[]

/-- Prove an equation of 1-cells of a Gray monoid by normalizing both sides. -/
@[tactic pathEq] def evalPathEq : Tactic := fun stx => do
  match stx with
  | `(tactic| path_eq $[$u]?) => do
    let names ← unfNames u
    let g ← getMainGoal
    g.withContext do
      let some (ty, a, b) := (← whnfR (← instantiateMVars (← g.getType))).eq? | throwError "path_eq: goal"
      unless ty.getAppFn.constName? == some ``GrayMonoid.Hom do throwError "path_eq: goal"
      let M := ty.getAppArgs[0]!
      let c ← simpCtx M names
      let ra ← nf c (← mkArr M a)
      let rb ← nf c (← mkArr M b)
      let mid ← if ← withReducible (isDefEq ra.expr rb.expr) then mkEqRefl ra.expr
        else do
          unless isUnitArr ra.expr && isUnitArr rb.expr do
            throwError "path_eq: {ra.expr}\nis not\n{rb.expr}"
          let some h ← objEq? c M ra.expr.appArg!.appArg! rb.expr.appArg!.appArg!
            | throwError "path_eq: {ra.expr}\nis not\n{rb.expr}"
          mkM M ``arr_id_congr #[h]
      let p ← mkEqTrans (← ra.getProof) (← mkEqTrans mid (← mkEqSymm (← rb.getProof)))
      g.assign (← mkM M ``arr_inj #[p])
      replaceMainGoal []
  | _ => throwUnsupportedSyntax

@[tactic pasteNf] def evalPasteNf : Tactic := fun stx => do
  match stx with
  | `(tactic| paste_nf $[$u]?) => do
    let names ← unfNames u
    let g ← getMainGoal
    let (g', M, x, y) ← topGoal g
    g'.withContext do
      let c ← simpCtx M names
      let (x', px) ← nfC c M x
      let (y', py) ← nfC c M y
      let new ← mkFreshExprSyntheticOpaqueMVar (← mkEq x' y')
      g'.assign (← mkEqTrans px (← mkEqTrans new (← mkEqSymm py)))
      replaceMainGoal [new.mvarId!]
  | _ => throwUnsupportedSyntax

@[tactic slideTac] def evalSlide : Tactic := fun stx => do
  match stx with
  | `(tactic| slide $[[$ts,*]]? $[$u]?) => do
    let names ← unfNames u
    let g ← getMainGoal
    let (g', M, x, y) ← topGoal g
    g'.withContext do
      let c ← simpCtx M names
      let keys ← match ts with
        | some ts => ts.getElems.toList.mapM fun t => do mkKey (← elabTerm t.raw none)
        | none => pure []
      let (x', px) ← nfC c M x
      let (y', py) ← nfC c M y
      let (L, qx) ← cancelAll c M 40 (chain 200 x')
      let (R, qy) ← cancelAll c M 40 (chain 200 y')
      let p ← slideCore c M 200 L R keys
      let p ← mkEqTrans qx (← mkEqTrans p (← mkEqSymm qy))
      g'.assign (← mkEqTrans px (← mkEqTrans p (← mkEqSymm py)))
      replaceMainGoal []
  | _ => throwUnsupportedSyntax

@[tactic slideRw] def evalSlideRw : Tactic := fun stx => do
  match stx with
  | `(tactic| slide_rw [$ts,*] $[then [$us,*]]? $[$u]?) => do
    let names ← unfNames u
    let g ← getMainGoal
    let (g', M, x, y) ← topGoal g
    g'.withContext do
      let c ← simpCtx M names
      let keys ← match us with
        | some us => us.getElems.toList.mapM fun t => do mkKey (← elabTerm t.raw none)
        | none => pure []
      let (x', px) ← nfC c M x
      let (y', py) ← nfC c M y
      let mut (L, qx) ← cancelAll c M 40 (chain 200 x')
      let mut (R, qy) ← cancelAll c M 40 (chain 200 y')
      for t in ts.getElems do
        let k ← mkKey (← elabTerm t.raw none)
        if let some (L', q) ← rwKey c M L k then
          L := L'
          qx ← mkEqTrans qx q
        else if let some (R', q) ← rwKey c M R k then
          R := R'
          qy ← mkEqTrans qy q
        else
          let ls ← L.mapM fun a => (showLayer a : TacticM MessageData)
          let rs ← R.mapM fun a => (showLayer a : TacticM MessageData)
          throwErrorAt t "slide_rw: no match\nleft:{indentD (MessageData.joinSep ls "\n")}\nright:{indentD (MessageData.joinSep rs "\n")}"
      let p ← slideCore c M 200 L R keys
      let p ← mkEqTrans qx (← mkEqTrans p (← mkEqSymm qy))
      g'.assign (← mkEqTrans px (← mkEqTrans p (← mkEqSymm py)))
      replaceMainGoal []
  | _ => throwUnsupportedSyntax
end Tac

/-! ### Interchangers of composite and whiskered 1-cells -/

theorem W_interCL (l : Ctx M) {x y z a b : M.Obj} (q : M.Hom y z) (p : M.Hom x y) (v : M.Hom a b)
    (r : Ctx M) : W l (pack (M.inter (M.comp₁ q p) v)) r =
      V (W l (pack (M.inter q v)) (Ctx.arr (M.whiskerR p a) ⋄ r))
        (W (l ⋄ Ctx.arr (M.whiskerR q b)) (pack (M.inter p v)) r) := by
  rw [show M.inter (M.comp₁ q p) v = _ from M.G.inter_comp_left q p v]
  slide

theorem W_interCR (l : Ctx M) {x y a b c : M.Obj} (u : M.Hom x y) (q : M.Hom b c) (p : M.Hom a b)
    (r : Ctx M) : W l (pack (M.inter u (M.comp₁ q p))) r =
      V (W (l ⋄ Ctx.arr (M.whiskerL y q)) (pack (M.inter u p)) r)
        (W l (pack (M.inter u q)) (Ctx.arr (M.whiskerL x p) ⋄ r)) := by
  rw [show M.inter u (M.comp₁ q p) = _ from M.G.inter_comp_right u q p]
  slide

theorem W_interInvCL (l : Ctx M) {x y z a b : M.Obj} (q : M.Hom y z) (p : M.Hom x y)
    (v : M.Hom a b) (r : Ctx M) : W l (pack (M.interInv (M.comp₁ q p) v)) r =
      V (W (l ⋄ Ctx.arr (M.whiskerR q b)) (pack (M.interInv p v)) r)
        (W l (pack (M.interInv q v)) (Ctx.arr (M.whiskerR p a) ⋄ r)) := by
  rw [show M.interInv (M.comp₁ q p) v = _ from M.G.interInv_comp_left q p v]
  slide

theorem W_interInvCR (l : Ctx M) {x y a b c : M.Obj} (u : M.Hom x y) (q : M.Hom b c)
    (p : M.Hom a b) (r : Ctx M) : W l (pack (M.interInv u (M.comp₁ q p))) r =
      V (W l (pack (M.interInv u q)) (Ctx.arr (M.whiskerL x p) ⋄ r))
        (W (l ⋄ Ctx.arr (M.whiskerL y q)) (pack (M.interInv u p)) r) := by
  rw [show M.interInv u (M.comp₁ q p) = _ from M.G.interInv_comp_right u q p]
  slide

/-- The compositor of the tensor is an interchanger. -/
theorem W_compHom (l : Ctx M) {a b c x y z : M.Obj} (q : M.Hom b c) (p : M.Hom a b)
    (v : M.Hom y z) (u : M.Hom x y) (r : Ctx M) :
    W l (pack (A := M) (M.G.compMapCompHom q p v u)) r =
      W (l ⋄ Ctx.arr (M.whiskerR q z)) (pack (M.interInv p v)) (Ctx.arr (M.whiskerL a u) ⋄ r) := by
  slide using GrayCategory.compMapCompHom
theorem W_compInv (l : Ctx M) {a b c x y z : M.Obj} (q : M.Hom b c) (p : M.Hom a b)
    (v : M.Hom y z) (u : M.Hom x y) (r : Ctx M) :
    W l (pack (A := M) (M.G.compMapCompInv q p v u)) r =
      W (l ⋄ Ctx.arr (M.whiskerR q z)) (pack (M.inter p v)) (Ctx.arr (M.whiskerL a u) ⋄ r) := by
  slide using GrayCategory.compMapCompInv
end TriDHTT.CransPowers.Adjoint.Transport.Pasting
