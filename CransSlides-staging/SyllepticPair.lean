import CransDichotomy.Bridge

/-!
# A Gray-monoid carrying the free syllepsis on one crossing, with sign coefficients

The objects are the degrees `0, 1, 2, ∞` under truncated addition. All 2-cells
outside degree `2` are identities, so the only content is the strict monoidal
category of endomorphisms of degree `2`, that is, of `x ⊗ x` for the generator
`x` of degree `1`.

Its 1-cells form the cyclic group of order four, written `(low, high)` as in
`Four`. A 2-cell `p ⟹ q` is a sign, and exists when `p` and `q` have the same
parity. Horizontal composition carries the twist

  `low p · (high q' - high q)`,

which makes the odd 1-cell `β` satisfy `β ∗ c = - c ∗ β` for every `c : β² ⟹ 1`.

Heuristically, and not used below: `β² = 1` holds up to isomorphism, and the obstruction
to making it strict is the class of the two-type of `ℝP²`, reduced mod two. Up to
homotopy `ℝP²` is the space of unordered pairs of points in `ℝ³`, which governs a
syllepsis on one generator.
-/

namespace TriDHTT.CransPowers.Pair
open Bridge

set_option autoImplicit false

/-! ## Scalars -/

abbrev Z := Bool × Bool
abbrev z0 : Z := (false, false)

/-- Addition modulo four. -/
def add (a b : Z) : Z := (xor a.1 b.1, xor (xor a.2 b.2) (a.1 && b.1))

/-- Degrees: `(false,false) = 0`, `(true,false) = 1`, `(false,true) = 2`, `(true,true) = ∞`. -/
abbrev Deg := Bool × Bool

/-- Truncated addition of degrees. -/
def plus (a b : Deg) : Deg :=
  let s := (a.2 && b.2) || ((a.1 && b.1) && (a.2 || b.2))
  (s || xor a.1 b.1, s || xor (xor a.2 b.2) (a.1 && b.1))

def live (x : Deg) : Bool := !x.1 && x.2
def nil (x : Deg) : Bool := !x.1 && !x.2

/-- Restrict a 1-cell or a sign to whiskering by the unit. -/
def keep (g : Deg) (a : Z) : Z := (nil g && a.1, nil g && a.2)

/-- Admissible signs for a 2-cell `p ⟹ q` in degree `x`. -/
def ok (x : Deg) (p q : Z) (s : Bool) : Bool :=
  (live x && (p.1 == q.1)) || (!live x && !s)

/-- The twist in horizontal composition. -/
def twist (x : Deg) (m n n' : Z) : Bool := live x && (m.1 && xor n.2 n'.2)

structure Two (x : Deg) (p q : Z) : Type where
  sign : Bool
  good : ok x p q sign = true

theorem Two.ext {x : Deg} {p q : Z} {s t : Two x p q} (h : s.sign = t.sign) : s = t := by
  cases s; cases t; cases h; rfl

/-- Quantification over pairs of bits is checked case by case. -/
instance decAll {p : Bool × Bool → Prop} [DecidablePred p] : Decidable (∀ a, p a) :=
  decidable_of_iff (∀ a b : Bool, p (a, b)) ⟨fun h a => h a.1 a.2, fun h a b => h (a, b)⟩

/-! Finite checks. Each is a statement about Booleans. -/

theorem add_assoc : ∀ a b c : Z, add (add a b) c = add a (add b c) := by decide
theorem add_zero : ∀ a : Z, add a z0 = a := by decide
theorem zero_add : ∀ a : Z, add z0 a = a := by decide
theorem plus_assoc : ∀ a b c : Deg, plus (plus a b) c = plus a (plus b c) := by decide
theorem plus_zero : ∀ a : Deg, plus a (false, false) = a := by decide
theorem zero_plus : ∀ a : Deg, plus (false, false) a = a := by decide
theorem plus_comm : ∀ a b : Deg, plus a b = plus b a := by decide

theorem ok_id : ∀ (x : Deg) (p : Z), ok x p p false = true := by decide
theorem ok_symm : ∀ (x : Deg) (p q : Z) (s : Bool), ok x p q s = true → ok x q p s = true := by
  decide
theorem ok_trans : ∀ (x : Deg) (p q r : Z) (s t : Bool),
    ok x q r s = true → ok x p q t = true → ok x p r (xor s t) = true := by decide

theorem ok_hcomp : ∀ (x : Deg) (m m' n n' : Z) (s t : Bool),
    ok x m m' s = true → ok x n n' t = true →
      ok x (add m n) (add m' n') (xor (xor s t) (twist x m n n')) = true := by decide

theorem twist_self : ∀ (x : Deg) (m n : Z), twist x m n n = false := by decide

/-! ## The endomorphism 2-category -/

/-- 1-cells record an equality of degrees and an element of the group. -/
structure One (x y : Deg) : Type where
  eq : x = y
  val : Z

theorem One.ext {x y : Deg} {a b : One x y} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

def idTwo {x : Deg} (p : Z) : Two x p p := ⟨false, ok_id x p⟩
def vTwo {x : Deg} {p q r : Z} (u : Two x q r) (v : Two x p q) : Two x p r :=
  ⟨xor u.sign v.sign, ok_trans x p q r _ _ u.good v.good⟩
def hTwo {x y : Deg} (e : x = y) {m m' n n' : Z} (u : Two y m m') (v : Two x n n') :
    Two x (add m n) (add m' n') :=
  ⟨xor (xor u.sign v.sign) (twist x m n n'),
    ok_hcomp x m m' n n' _ _ (by rw [e]; exact u.good) v.good⟩

theorem interchange_bits : ∀ l p q u v w a b c d : Bool,
    ((l && (p == q)) || (!l && !b)) = true →
    xor (xor (xor a c) (l && (q && xor v w))) (xor (xor b d) (l && (p && xor u v))) =
      xor (xor (xor a b) (xor c d)) (l && (p && xor u w)) := by decide

theorem interchange_sign (x : Deg) (m₁ m₂ n₁ n₂ n₃ : Z) (a b c d : Bool)
    (h : ok x m₁ m₂ b = true) :
    xor (xor (xor a c) (twist x m₂ n₂ n₃)) (xor (xor b d) (twist x m₁ n₁ n₂)) =
      xor (xor (xor a b) (xor c d)) (twist x m₁ n₁ n₃) :=
  interchange_bits (live x) m₁.1 m₂.1 n₁.2 n₂.2 n₃.2 a b c d h

abbrev core : Strict2CatCore where
  Obj := Deg
  Hom := One
  Hom2 {x _} a b := Two x a.val b.val
  id₁ _ := ⟨rfl, z0⟩
  comp₁ g f := ⟨f.eq.trans g.eq, add g.val f.val⟩
  id_comp₁ f := One.ext (zero_add f.val)
  comp₁_id f := One.ext (add_zero f.val)
  assoc₁ h g f := One.ext (add_assoc h.val g.val f.val)
  id₂ f := idTwo f.val
  vcomp u v := vTwo u v
  id_vcomp u := Two.ext (Bool.false_xor _)
  vcomp_id u := Two.ext (Bool.xor_false _)
  vcomp_assoc u v w := Two.ext (Bool.xor_assoc _ _ _)
  hcomp {_ _ _ _ _ f _} u v := hTwo f.eq u v
  hcomp_id g f := Two.ext (by
    change xor (xor false false) (twist _ _ _ _) = false
    rw [twist_self]; rfl)
  interchange {_ _ _ m₁ m₂ _ n₁ n₂ n₃} a b c d := by
    rename_i f _ _
    refine Two.ext (interchange_sign _ m₁.val m₂.val n₁.val n₂.val n₃.val _ _ _ _ ?_)
    rw [n₁.eq]; exact b.good

/-! ### Signs of composites -/

theorem sE {x y : Deg} {f g : One x y} (e : f = g) :
    Two.sign (x := x) (p := f.val) (q := g.val) (core.eqToHom₂ (f := x) (g := y) e) = false := by
  cases e; rfl
theorem oE {x y : Deg} (e : x = y) : One.val (core.eqToHom₁ (f := x) (g := y) e) = z0 := by
  cases e; rfl

theorem twist_z0 : ∀ (x : Deg) (n n' : Z), twist x z0 n n' = false := by decide
theorem ok_parity : ∀ (x : Deg) (p q : Z) (s : Bool), ok x p q s = true →
    (live x && xor p.1 q.1) = false := by decide

theorem assoc_bits : ∀ l k m m' a a' n n' b b' : Bool,
    (l && xor m m') = false → (l && xor n n') = false →
    xor (l && (k && xor a a')) (l && (xor k m && xor b b')) =
      xor (l && (m && xor b b'))
        (l && (k && xor (xor (xor a b) (m && n)) (xor (xor a' b') (m' && n')))) := by decide

theorem twist_assoc (x : Deg) (k m m' n n' : Z) (s t : Bool)
    (h : ok x m m' s = true) (h' : ok x n n' t = true) :
    xor (twist x k m m') (twist x (add k m) n n') =
      xor (twist x m n n') (twist x k (add m n) (add m' n')) :=
  assoc_bits (live x) k.1 m.1 m'.1 m.2 m'.2 n.1 n'.1 n.2 n'.2
    (ok_parity _ _ _ _ h) (ok_parity _ _ _ _ h')

theorem xor_shuffle : ∀ a b c t₁ t₂ t₃ t₄ : Bool, xor t₁ t₂ = xor t₃ t₄ →
    xor (xor (xor (xor a b) t₁) c) t₂ = xor (xor a (xor (xor b c) t₃)) t₄ := by decide

abbrev homs : Strict2Cat where
  toStrict2CatCore := core
  id_hcomp {x y f g} u := Two.ext (by
    change xor (Two.sign (core.eqToHom₂ _)) (xor (xor false u.sign) (twist _ z0 _ _)) =
      xor u.sign (Two.sign (core.eqToHom₂ _))
    rw [twist_z0, sE, sE]
    simp only [Bool.false_xor, Bool.xor_false])
  hcomp_id_right {x y f g} u := Two.ext (by
    change xor (Two.sign (core.eqToHom₂ _)) (xor (xor u.sign false) (twist _ _ z0 z0)) =
      xor u.sign (Two.sign (core.eqToHom₂ _))
    rw [twist_self, sE, sE]
    simp only [Bool.false_xor, Bool.xor_false])
  hcomp_assoc {_ _ _ _ k k' m m' n n'} u v w := by
    obtain ⟨e, m⟩ := m; obtain ⟨_, m'⟩ := m'
    obtain ⟨d, n⟩ := n; obtain ⟨_, n'⟩ := n'
    cases e; cases d
    apply Two.ext
    change xor (Two.sign (core.eqToHom₂ _)) (xor (xor (xor (xor u.sign v.sign)
        (twist _ _ _ _)) w.sign) (twist _ (add _ _) _ _)) =
      xor (xor (xor u.sign (xor (xor v.sign w.sign) (twist _ _ _ _)))
        (twist _ _ (add _ _) (add _ _))) (Two.sign (core.eqToHom₂ _))
    rw [sE, sE, Bool.false_xor, Bool.xor_false]
    exact xor_shuffle _ _ _ _ _ _ _ (twist_assoc _ _ _ _ _ _ _ _ v.good w.good)

theorem ok_keep : ∀ (g x : Deg) (p q : Z) (s : Bool), ok x p q s = true →
    ok (plus g x) (keep g p) (keep g q) (nil g && s) = true := by decide
theorem ok_keepR : ∀ (g x : Deg) (p q : Z) (s : Bool), ok x p q s = true →
    ok (plus x g) (keep g p) (keep g q) (nil g && s) = true := by decide
theorem keep_add : ∀ (g : Deg) (a b : Z), keep g (add a b) = add (keep g a) (keep g b) := by decide
theorem keep_z0 : ∀ g : Deg, keep g z0 = z0 := by decide
theorem keep_nil : ∀ a : Z, keep (false, false) a = a := by decide
theorem keep_keep : ∀ (g h : Deg) (a : Z), keep h (keep g a) = keep (plus h g) a := by decide
theorem nil_nil : ∀ (g h : Deg) (s : Bool), (nil h && (nil g && s)) = (nil (plus h g) && s) := by decide
theorem twist_keep : ∀ (g x : Deg) (m n n' : Z),
    twist (plus g x) (keep g m) (keep g n) (keep g n') = (nil g && twist x m n n') := by decide
theorem twist_keepR : ∀ (g x : Deg) (m n n' : Z),
    twist (plus x g) (keep g m) (keep g n) (keep g n') = (nil g && twist x m n n') := by decide
theorem add_comm : ∀ a b : Z, add a b = add b a := by decide

theorem twist_comm : ∀ (x : Deg) (m a b : Z), twist x m (add a b) (add b a) = false := by decide
theorem twist_LR : ∀ (g f : Deg) (b a a' : Z),
    twist (plus g f) (keep g b) (keep f a) (keep f a') = false := by decide
theorem twist_RL : ∀ (g f : Deg) (a b b' : Z),
    twist (plus g f) (keep f a) (keep g b) (keep g b') = false := by decide

theorem sWL {x y z : Deg} (g : One y z) {f f' : One x y} (u : Two x f.val f'.val) :
    Two.sign (x := x) (p := add g.val f.val) (q := add g.val f'.val)
      (homs.whiskerL (f := x) (g := y) (h := z) (α₁ := f) (α₂ := f') g u) =
      xor u.sign (twist x g.val f.val f'.val) := by
  change xor (xor false u.sign) _ = _
  rw [Bool.false_xor]
theorem sWR {x y z : Deg} {g g' : One y z} (u : Two y g.val g'.val) (f : One x y) :
    Two.sign (x := x) (p := add g.val f.val) (q := add g'.val f.val)
      (homs.whiskerR (f := x) (g := y) (h := z) (β₁ := g) (β₂ := g') u f) = u.sign := by
  change xor (xor u.sign false) (twist _ _ _ _) = _
  rw [twist_self, Bool.xor_false, Bool.xor_false]

abbrev lift₁ (g : Deg) {x y : Deg} (a : One x y) : One (plus g x) (plus g y) :=
  ⟨congrArg (plus g) a.eq, keep g a.val⟩
abbrev lift₂ {x y : Deg} (a : One x y) (g : Deg) : One (plus x g) (plus y g) :=
  ⟨congrArg (fun t => plus t g) a.eq, keep g a.val⟩
abbrev cell₁ (g : Deg) {x : Deg} {p q : Z} (u : Two x p q) :
    Two (plus g x) (keep g p) (keep g q) := ⟨nil g && u.sign, ok_keep g x p q _ u.good⟩
abbrev cell₂ {x : Deg} {p q : Z} (u : Two x p q) (g : Deg) :
    Two (plus x g) (keep g p) (keep g q) := ⟨nil g && u.sign, ok_keepR g x p q _ u.good⟩

theorem keep_twice : ∀ (g h : Deg) (a : Z), keep h (keep g a) = keep (plus g h) a := by decide
theorem nil_twice : ∀ (g h : Deg) (s : Bool), (nil h && (nil g && s)) = (nil (plus g h) && s) := by decide
theorem keep_swap : ∀ (g h : Deg) (a : Z), keep h (keep g a) = keep g (keep h a) := by decide
theorem nil_swap : ∀ (g h : Deg) (s : Bool), (nil h && (nil g && s)) = (nil g && (nil h && s)) := by decide

/-- The sides of a whiskering coherence carry the signs of the two whiskered cells. -/
theorem peel {x x' y y' : Deg} (d : x = x') (e : y' = y)
    {p p' : One x y'} {q q' : One x' y} (u : Two x p.val p'.val) (v : Two x' q.val q'.val)
    (h : core.comp₁ (core.eqToHom₁ e) p = core.comp₁ q (core.eqToHom₁ d))
    (h' : core.comp₁ (core.eqToHom₁ e) p' = core.comp₁ q' (core.eqToHom₁ d)) :
    (Two.sign (homs.vcomp (homs.eqToHom₂ h')
        (homs.whiskerL (homs.eqToHom₁ e) (α₁ := p) (α₂ := p') u)) =
      Two.sign (homs.vcomp (homs.whiskerR (β₁ := q) (β₂ := q') v (homs.eqToHom₁ d))
        (homs.eqToHom₂ h))) = (u.sign = v.sign) := by
  change (xor (Two.sign (core.eqToHom₂ _)) (Two.sign (homs.whiskerL _ _)) =
    xor (Two.sign (homs.whiskerR _ _)) (Two.sign (core.eqToHom₂ _))) = _
  rw [sE, sE, sWL, sWR, oE, twist_z0, Bool.false_xor, Bool.xor_false, Bool.xor_false]

/-- Evaluate the values of structural 1-cells. -/
local macro "vals" : tactic => `(tactic|
  (intros
   apply One.ext
   change add _ _ = add _ _
   rw [oE, oE, zero_add, add_zero]))

/-- The underlying one-object Gray core. -/
abbrev grayCore : GrayCore where
  Obj := Unit
  hom _ _ := homs
  id₁ _ := (false, false)
  comp₁ := plus
  id_comp₁ := zero_plus
  comp₁_id := plus_zero
  assoc₁ := plus_assoc
  whiskerL₂ := fun {_ _ _} g {_ _} a => lift₁ g a
  whiskerR₂ := fun {_ _ _ _ _} a g => lift₂ a g
  whiskerL₃ := fun {_ _ _} g {_ _ _ _} u => cell₁ g u
  whiskerR₃ := fun {_ _ _ _ _ _ _} u g => cell₂ u g
  whiskerL₂_id g _ := One.ext (keep_z0 g)
  whiskerL₂_comp g _ _ _ _ _ := One.ext (keep_add g _ _)
  whiskerL₃_id g _ _ _ := Two.ext (Bool.and_false _)
  whiskerL₃_vcomp := by intros; exact Two.ext (Bool.and_xor_distrib_left _ _ _)
  whiskerL₃_hcomp := by
    intro _ _ _ g x y z m m' n n' u v
    obtain ⟨e, n⟩ := n; obtain ⟨_, n'⟩ := n'
    cases e
    apply Two.ext
    change xor (Two.sign (core.eqToHom₂ _)) (nil g && xor (xor u.sign v.sign) (twist _ _ _ _)) =
      xor (xor (xor (nil g && u.sign) (nil g && v.sign)) (twist (plus g _) (keep g _) (keep g _) (keep g _)))
        (Two.sign (core.eqToHom₂ _))
    rw [sE, sE, twist_keep, Bool.false_xor, Bool.xor_false, Bool.and_xor_distrib_left,
      Bool.and_xor_distrib_left]
  whiskerR₂_id _ g := One.ext (keep_z0 g)
  whiskerR₂_comp := by intros; exact One.ext (keep_add _ _ _)
  whiskerR₃_id _ g := Two.ext (Bool.and_false _)
  whiskerR₃_vcomp := by intros; exact Two.ext (Bool.and_xor_distrib_left _ _ _)
  whiskerR₃_hcomp := by
    intro _ _ _ x y z m m' n n' u v g
    obtain ⟨e, n⟩ := n; obtain ⟨_, n'⟩ := n'
    cases e
    apply Two.ext
    change xor (Two.sign (core.eqToHom₂ _)) (nil g && xor (xor u.sign v.sign) (twist _ _ _ _)) =
      xor (xor (xor (nil g && u.sign) (nil g && v.sign)) (twist (plus _ g) (keep g _) (keep g _) (keep g _)))
        (Two.sign (core.eqToHom₂ _))
    rw [sE, sE, twist_keepR, Bool.false_xor, Bool.xor_false, Bool.and_xor_distrib_left,
      Bool.and_xor_distrib_left]
  id_whiskerL₂ := by vals; exact keep_nil _
  whiskerR_id₂ := by vals; exact keep_nil _
  comp_whiskerL₂ := by vals; exact (keep_keep _ _ _).symm
  whiskerR_comp₂ := by vals; exact keep_twice _ _ _
  whisker_mid₂ := by vals; exact keep_swap _ _ _
  id_whiskerL₃ := by intros; apply Two.ext; rw [peel]; rfl
  whiskerR_id₃ := by intros; apply Two.ext; rw [peel]; rfl
  comp_whiskerL₃ := by intros; apply Two.ext; rw [peel]; exact (nil_nil _ _ _).symm
  whiskerR_comp₃ := by intros; apply Two.ext; rw [peel]; exact nil_twice _ _ _
  whisker_mid₃ := by intros; apply Two.ext; rw [peel]; exact nil_swap _ _ _

theorem cross_ok {g g' f f' : Deg} (a : One g g') (b : One f f') :
    ok (plus g f) (add (keep f' a.val) (keep g b.val)) (add (keep g' b.val) (keep f a.val))
      false = true := by
  obtain ⟨e, a⟩ := a; obtain ⟨d, b⟩ := b; cases e; cases d
  change ok _ (add _ _) (add _ _) _ = _
  rw [add_comm (keep g b)]; exact ok_id _ _

theorem natural_bits : ∀ s t : Bool,
    xor (xor (xor s t) false) false = xor false (xor (xor t s) false) := by decide

/-- A composite of structural cells whose inner cells carry no sign. -/
theorem quietL {x y z : Deg} (g : One y z) {f f' : One x y} (u : Two x f.val f'.val)
    (h : u.sign = false) (k : twist x g.val f.val f'.val = false) :
    Two.sign (homs.whiskerL (f := x) (g := y) (h := z) (α₁ := f) (α₂ := f') g u) = false := by
  rw [sWL, h, k]; rfl
theorem quietR {x y z : Deg} {g g' : One y z} (u : Two y g.val g'.val) (f : One x y)
    (h : u.sign = false) :
    Two.sign (homs.whiskerR (f := x) (g := y) (h := z) (β₁ := g) (β₂ := g') u f) = false := by
  rw [sWR, h]
theorem quietV {x y : Deg} {f g h : One x y} (u : Two x g.val h.val) (v : Two x f.val g.val)
    (a : u.sign = false) (b : v.sign = false) :
    Two.sign (homs.vcomp (f := x) (g := y) (α := f) (β := g) (γ := h) u v) = false := by
  change xor _ _ = _; rw [a, b]; rfl

theorem twist_cross {g g' f f' : Deg} (x : Deg) (m : Z) (a : One g g') (b : One f f') :
    twist x m (add (keep f' a.val) (keep g b.val)) (add (keep g' b.val) (keep f a.val)) = false := by
  obtain ⟨e, a⟩ := a; obtain ⟨d, b⟩ := b; cases e; cases d
  exact twist_comm _ _ _ _

abbrev gray : GrayCategory where
  toGrayCore := grayCore
  inter a b := ⟨false, cross_ok a b⟩
  interInv a b := ⟨false, ok_symm _ _ _ _ (cross_ok a b)⟩
  inter_inv_comp := by intros; exact Two.ext rfl
  inter_comp_inv := by intros; exact Two.ext rfl
  inter_natural := by
    intro _ _ _ g g' f f' a a' b b' u v
    obtain ⟨e, a⟩ := a; obtain ⟨_, a'⟩ := a'; obtain ⟨d, b⟩ := b; obtain ⟨_, b'⟩ := b'
    cases e; cases d
    apply Two.ext
    change xor (xor (xor (nil g && v.sign) (nil f && u.sign))
        (twist (plus g f) (keep g b) (keep f a) (keep f a'))) false =
      xor false (xor (xor (nil f && u.sign) (nil g && v.sign))
        (twist (plus g f) (keep f a) (keep g b) (keep g b')))
    rw [twist_LR, twist_RL]; exact natural_bits _ _
  inter_id_left := by
    intros; apply Two.ext; exact (quietV _ _ (sE _) rfl).trans (sE _).symm
  inter_id_right := by
    intros; apply Two.ext; exact (quietV _ _ (sE _) rfl).trans (sE _).symm
  inter_comp_left := by
    intros; apply Two.ext; symm
    exact quietV _ _ (sE _) (quietV _ _ (quietR _ _ rfl) (quietV _ _ (sE _)
      (quietV _ _ (quietL _ _ rfl (twist_cross _ _ _ _)) (sE _))))
  inter_comp_right := by
    intros; apply Two.ext; symm
    exact quietV _ _ (sE _) (quietV _ _ (quietL _ _ rfl (twist_cross _ _ _ _))
      (quietV _ _ (sE _) (quietV _ _ (quietR _ _ rfl) (sE _))))
  inter_whiskerL := by
    intros; apply Two.ext
    exact (quietV _ _ (sE _) (quietL _ _ rfl (by rw [oE, twist_z0]))).trans
      (quietV _ _ (quietR _ _ (Bool.and_false _)) (sE _)).symm
  inter_whiskerR := by
    intros; apply Two.ext
    exact (quietV _ _ (sE _) (quietL _ _ (Bool.and_false _) (by rw [oE, twist_z0]))).trans
      (quietV _ _ (quietR _ _ rfl) (sE _)).symm
  inter_whiskerMid := by
    intros; apply Two.ext
    exact (quietV _ _ (sE _) (quietL _ _ rfl (by rw [oE, twist_z0]))).trans
      (quietV _ _ (quietR _ _ rfl) (sE _)).symm


/-! ## The braiding -/

/-- Both strands are the generator. -/
def both (x y : Deg) : Bool := (x.1 && !x.2) && (y.1 && !y.2)
/-- The crossing of two generators is the odd 1-cell `β = 1` in `ℤ/4`. -/
abbrev cross (x y : Deg) : Z := (both x y, false)
abbrev uncross (x y : Deg) : Z := (both x y, both x y)

theorem inv_val : ∀ x y : Deg, add (uncross x y) (cross x y) = z0 := by decide
theorem rev_val : ∀ x y : Deg, add (cross x y) (uncross x y) = z0 := by decide
theorem first_val : ∀ x y z : Deg, cross (plus x y) z =
    add z0 (add (keep y (cross x z)) (add z0 (add (keep x (cross y z)) z0))) := by decide
theorem second_val : ∀ x y z : Deg, cross x (plus y z) =
    add z0 (add (keep y (cross x z)) (add z0 (add (keep z (cross x y)) z0))) := by decide
theorem unitL_val : ∀ x : Deg, cross (false, false) x = z0 := by decide
theorem unitR_val : ∀ x : Deg, cross x (false, false) = z0 := by decide
theorem both_comm : ∀ x y : Deg, both x y = both y x := by decide

abbrev gmon : GrayMonoid := ⟨gray, ()⟩

abbrev R (x y : Deg) : One (plus x y) (plus y x) := ⟨plus_comm x y, cross x y⟩
abbrev S (x y : Deg) : One (plus y x) (plus x y) := ⟨plus_comm y x, uncross x y⟩

/-- The unique cell between equal values, with trivial sign. -/
def still {x y : Deg} {f g : One x y} (e : f.val = g.val) : gmon.homBicat.Iso2 f g where
  hom := ⟨false, by rw [e]; exact ok_id _ _⟩
  inv := ⟨false, by rw [e]; exact ok_id _ _⟩
  inv_hom := Two.ext rfl
  hom_inv := Two.ext rfl

theorem split₁ (x y z : Deg) : (gmon.splitFirst R x y z).val =
    add z0 (add (keep y (cross x z)) (add z0 (add (keep x (cross y z)) z0))) := by
  change add (One.val (core.eqToHom₁ _)) (add _ (add (One.val (core.eqToHom₁ _))
    (add _ (One.val (core.eqToHom₁ _))))) = _
  rw [oE, oE, oE]
theorem split₂ (x y z : Deg) : (gmon.splitSecond R x y z).val =
    add z0 (add (keep y (cross x z)) (add z0 (add (keep z (cross x y)) z0))) := by
  change add (One.val (core.eqToHom₁ _)) (add _ (add (One.val (core.eqToHom₁ _))
    (add _ (One.val (core.eqToHom₁ _))))) = _
  rw [oE, oE, oE]

theorem first_eq (x y z : Deg) : R (plus x y) z = gmon.splitFirst R x y z :=
  One.ext ((first_val x y z).trans (split₁ x y z).symm)
theorem second_eq (x y z : Deg) : R x (plus y z) = gmon.splitSecond R x y z :=
  One.ext ((second_val x y z).trans (split₂ x y z).symm)

def strictIso {x y : Deg} {f g : One x y} (e : f = g) : gmon.homBicat.Iso2 f g where
  hom := gmon.eqToHom₂ e
  inv := gmon.eqToHom₂ e.symm
  inv_hom := by cases e; exact gmon.hom2Cat.id_vcomp _
  hom_inv := by cases e; exact gmon.hom2Cat.id_vcomp _

theorem comm_keep {x x' : Deg} (u : One x x') (y : Deg) :
    add (cross x' y) (keep y u.val) = add (keep y u.val) (cross x y) := by
  obtain ⟨e, u⟩ := u; cases e; exact add_comm _ _
theorem comm_keep' {y y' : Deg} (x : Deg) (v : One y y') :
    add (cross x y') (keep x v.val) = add (keep x v.val) (cross x y) := by
  obtain ⟨e, v⟩ := v; cases e; exact add_comm _ _

theorem twist_cross_keep : ∀ (x y : Deg) (a b : Z),
    twist (plus x y) (cross x y) (keep y a) (keep y b) = false := by decide
theorem twist_cross_keep' : ∀ (x y : Deg) (a b : Z),
    twist (plus x y) (cross x y) (keep x a) (keep x b) = false := by decide

theorem pass2 : ∀ s : Bool, xor s false = xor false (xor s false) := by decide

theorem twist_eq {x : Deg} {m n n' : Z} (e : n = n') : twist x m n n' = false := by
  cases e; exact twist_self _ _ _

theorem plain_of {x y : Deg} {f g : One x y} (u : Two x f.val g.val) (e : f = g)
    (h : u.sign = false) : gmon.hom2Cat.IsEqToHom₂ (f := f) (g := g) u :=
  ⟨e, Two.ext (h.trans (sE e).symm)⟩

/-- The braided Gray-monoid. Its crossings are strictly invertible. -/
abbrev braidedPair : BraidedGrayMonoid where
  toGrayMonoid := gmon
  R := R
  S := S
  R_inv x y := One.ext (inv_val x y)
  R_rev x y := One.ext (rev_val x y)
  move₁ u y := still (comm_keep u y)
  move₂ x _ _ v := still (comm_keep' x v)
  hex₁ x y z := strictIso (first_eq x y z)
  hex₂ x y z := strictIso (second_eq x y z)
  R_unitL x := One.ext ((unitL_val x).trans (oE _).symm)
  R_unitR x := One.ext ((unitR_val x).trans (oE _).symm)
  move₁_nat2 {x x' u v} a y := by
    obtain ⟨e, u⟩ := u; obtain ⟨_, v⟩ := v; cases e
    apply Two.ext
    change xor (Two.sign (homs.whiskerR _ _)) false = xor false (Two.sign (homs.whiskerL _ _))
    rw [sWR, sWL, twist_cross_keep]; exact pass2 _
  move₂_nat2 {x y y' u v} a := by
    obtain ⟨e, u⟩ := u; obtain ⟨_, v⟩ := v; cases e
    apply Two.ext
    change xor (Two.sign (homs.whiskerR _ _)) false = xor false (Two.sign (homs.whiskerL _ _))
    rw [sWR, sWL, twist_cross_keep']; exact pass2 _
  move₁_id x y := plain_of _ (One.ext (comm_keep (homs.id₁ x) y)) rfl
  move₂_id x y := plain_of _ (One.ext (comm_keep' x (homs.id₁ y))) rfl
  move₁_comp g f y := Two.ext ((quietV _ _ (sE _) (quietV _ _ rfl (sE _))).trans
    (quietV _ _ (quietL _ _ rfl (twist_eq (comm_keep f y)))
      (quietV _ _ (sE _) (quietR _ _ rfl))).symm)
  move₂_comp x _ _ _ g f := Two.ext ((quietV _ _ (sE _) (quietV _ _ rfl (sE _))).trans
    (quietV _ _ (quietL _ _ rfl (twist_eq (comm_keep' x f)))
      (quietV _ _ (sE _) (quietR _ _ rfl))).symm)
  move_interchange {x x' y y'} u v := Two.ext
    ((quietV _ _ (quietR _ _ rfl) (quietV _ _ (sE _)
      (quietV _ _ (quietL _ _ rfl (twist_eq (comm_keep u y)))
        (quietV _ _ (sE _) (quietV _ _ (quietR _ _ rfl) (quietV _ _ (sE _)
          (quietL _ _ rfl (twist_cross _ _ _ _)))))))).trans
    (quietV _ _ (sE _) (quietV _ _ (quietL _ _ rfl (twist_eq (comm_keep' x v)))
      (quietV _ _ (sE _) (quietV _ _ (quietR _ _ rfl) (sE _))))).symm)

end TriDHTT.CransPowers.Pair

#print axioms TriDHTT.CransPowers.Pair.homs
#print axioms TriDHTT.CransPowers.Pair.gray
#print axioms TriDHTT.CransPowers.Pair.braidedPair
