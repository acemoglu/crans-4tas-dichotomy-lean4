import TriDHTT.DisplayedGray
import TriDHTT.Coherence.GPSLocalBiequivEnd

/-!
# An obstruction to periodic tensor powers in sharp presentations

Conventions: Crans (2000), On braidings, syllapses and symmetries, §1,
and Bourke–Lobbia (2026), arXiv:2610.31448, Example 4.12, §4.2.5,
Appendix A. In the one-object, one-arrow case, the hom is a Gray
monoid. Its 1-, 2-, 3-cells have ambient dimensions 2, 3, 4.

## Scope

Crans's 4-tas question allows a change of presentation with arbitrarily
many objects in the double loop. We test the stronger requirement of a
finite orbit under tensor powers. See also Miranda, arXiv:2311.11403,
Thm 6.0.2 (one-sided strictness), and Gurski–Johnson–Osorno–Stephan,
arXiv:1606.07032 (skeletal Picard obstruction).

We use explicit fragments of the diagrams. We do not formalize general
tetracategories, or a reduction theorem for all definitions of braided
monoidal biequivalence. In particular these results do not rule out
infinite 4-tas replacements. Finiteness means finitely many *literal*
objects on the orbit. Distinct but equivalent powers are allowed.

## Proof map

* In the mixed diagram (A1,A2 : B1,B2) take the four blocks to be
  X^(n+1), X, X, X. With both triangle families strict, the two routes
  differ by the interchange of the two inner crossings. Framed retains
  the two exterior crossings, and unframe cancels them.
* G5 peels a single crossing from a block. G7 and G8 add exterior
  padding. At a period a = a+2+k of the orbit, the separated copies at
  offsets a and a+2+k are the very same 3-cell. Both comparison
  compositors are then equal, contradicting the odd interchanger sign.
* powers_injective and no_finite_sharp_lift give the global tests.
  recurrent_obstruction uses only two neighbouring mixed squares.
* Four verifies the specialized scalar equations on C4 with nontrivial
  3- and 4-automorphisms. Wires realizes the simultaneous hypotheses of
  the power theorem, including unequal weak compositor phases.
-/

set_option autoImplicit false
namespace TriDHTT.CransPowers

/-! ## Cancellation of canonical 2-cells, including horizontal cancellation -/
section Cancel
variable {K : Strict2Cat} {a b : K.Obj} {f g h : K.Hom a b}

private theorem dropLeft {u : K.Hom2 g h} {v : K.Hom2 f g}
    (hu : K.IsEqToHom₂ u) (w : K.IsEqToHom₂ (K.vcomp u v)) : K.IsEqToHom₂ v := by
  obtain ⟨rfl,rfl⟩ := hu
  change K.IsEqToHom₂ (K.vcomp (K.id₂ _) v) at w
  rwa [K.id_vcomp] at w

private theorem dropRight {u : K.Hom2 g h} {v : K.Hom2 f g}
    (hv : K.IsEqToHom₂ v) (w : K.IsEqToHom₂ (K.vcomp u v)) : K.IsEqToHom₂ u := by
  obtain ⟨rfl,rfl⟩ := hv
  change K.IsEqToHom₂ (K.vcomp u (K.id₂ _)) at w
  rwa [K.vcomp_id] at w

private theorem dropUnitL (t : K.Hom2 f g)
    (w : K.IsEqToHom₂ (K.hcomp (K.id₂ (K.id₁ b)) t)) : K.IsEqToHom₂ t := by
  have z := (K.isEqToHom₂_eqToHom₂ (K.id_comp₁ g)).vcomp w
  rw [K.id_hcomp] at z
  exact dropRight (K.isEqToHom₂_eqToHom₂ _) z

private theorem dropUnitR (t : K.Hom2 f g)
    (w : K.IsEqToHom₂ (K.hcomp t (K.id₂ (K.id₁ a)))) : K.IsEqToHom₂ t := by
  have z := (K.isEqToHom₂_eqToHom₂ (K.comp₁_id g)).vcomp w
  rw [K.hcomp_id_right] at z
  exact dropRight (K.isEqToHom₂_eqToHom₂ _) z

private theorem dropEqL {c : K.Obj} (p : b = c) (t : K.Hom2 f g)
    (w : K.IsEqToHom₂ (K.whiskerL (K.eqToHom₁ p) t)) : K.IsEqToHom₂ t := by
  cases p
  exact dropUnitL t w

private theorem dropEqR {c : K.Obj} (p : c = a) (t : K.Hom2 f g)
    (w : K.IsEqToHom₂ (K.whiskerR t (K.eqToHom₁ p))) : K.IsEqToHom₂ t := by
  cases p
  exact dropUnitR t w

private theorem cancelIsoR (t : K.Hom2 f g) (u v : K.Hom a a)
    (iv : K.comp₁ u v = K.id₁ a)
    (w : K.IsEqToHom₂ (K.whiskerR t u)) : K.IsEqToHom₂ t := by
  have z := (K.isEqToHom₂_eqToHom₂ (K.assoc₁ g u v)).vcomp
    (w.hcomp (K.isEqToHom₂_id₂ v))
  change K.IsEqToHom₂ (K.vcomp _ (K.hcomp (K.hcomp t (K.id₂ u)) (K.id₂ v))) at z
  rw [K.hcomp_assoc, K.hcomp_id] at z
  have k := dropRight (K.isEqToHom₂_eqToHom₂ _) z
  rw [iv] at k
  exact dropUnitR t k
end Cancel

variable {G : GrayCategory} {o : G.Obj}

/-- A 3-endomorphism with its 2-dimensional support. -/
structure Loop (G : GrayCategory) (o : G.Obj) where
  base : G.Hom₁ o o
  cell : G.Hom₂ base base

namespace Loop
def left (x : G.Hom₁ o o) (u : Loop G o) : Loop G o :=
  ⟨G.comp₁ x u.base, G.whiskerL₂ x u.cell⟩
def right (u : Loop G o) (x : G.Hom₁ o o) : Loop G o :=
  ⟨G.comp₁ u.base x, G.whiskerR₂ u.cell x⟩

private theorem pack {x y : G.Hom₁ o o} {f : G.Hom₂ x x} {g : G.Hom₂ y y}
    (p : x = y) (h : (G.hom o o).comp₁ (G.eqToHom₂ p) f =
                      (G.hom o o).comp₁ g (G.eqToHom₂ p)) :
    (⟨x,f⟩ : Loop G o) = ⟨y,g⟩ := by
  cases p
  change (G.hom o o).comp₁ ((G.hom o o).id₁ x) f =
    (G.hom o o).comp₁ g ((G.hom o o).id₁ x) at h
  rw [(G.hom o o).id_comp₁, (G.hom o o).comp₁_id] at h
  cases h
  rfl

theorem ll (x y : G.Hom₁ o o) (u : Loop G o) :
    left x (left y u) = left (G.comp₁ x y) u :=
  (pack (G.assoc₁ x y _) (G.comp_whiskerL₂ x y u.cell)).symm

theorem rr (u : Loop G o) (x y : G.Hom₁ o o) :
    right (right u x) y = right u (G.comp₁ x y) :=
  pack (G.assoc₁ _ x y) (G.whiskerR_comp₂ u.cell x y)

theorem lr (x : G.Hom₁ o o) (u : Loop G o) (y : G.Hom₁ o o) :
    right (left x u) y = left x (right u y) :=
  pack (G.assoc₁ x _ y) (G.whisker_mid₂ x u.cell y)

/-- A 4-cell is canonical, with the boundary equality included. -/
def Clean (u v : Loop G o) : Prop :=
  (G.hom o o).IsEqToHom₂ (G.inter u.cell v.cell)

theorem Clean.leftPad {u v : Loop G o} (w : Clean u v) (x : G.Hom₁ o o) :
    Clean (left x u) v := by
  let K := G.hom o o
  have z := ((G.isEqToHom₂_whiskerL₃ x w).hcomp
    (K.isEqToHom₂_id₂ (G.eqToHom₂ (G.assoc₁ x u.base v.base)))).vcomp
      (K.isEqToHom₂_eqToHom₂ (G.interSrc_whiskerL x u.cell v.cell))
  erw [← G.inter_whiskerL] at z
  exact dropEqL (K := K) (G.assoc₁ x u.base v.base) _
    (dropLeft (K.isEqToHom₂_eqToHom₂ _) z)

theorem Clean.rightPad {u v : Loop G o} (w : Clean u v) (x : G.Hom₁ o o) :
    Clean u (right v x) := by
  let K := G.hom o o
  have z := (K.isEqToHom₂_eqToHom₂ (G.interTgt_whiskerR u.cell v.cell x)).vcomp
    ((K.isEqToHom₂_id₂ (G.eqToHom₂ (G.assoc₁ u.base v.base x))).hcomp
      (G.isEqToHom₂_whiskerR₃ w x))
  erw [G.inter_whiskerR] at z
  exact dropEqR (K := K) (G.assoc₁ u.base v.base x) _
    (dropRight (K.isEqToHom₂_eqToHom₂ _) z)

end Loop

namespace Loop
/-- Factorization with right-cancellable second factor. The equality of
supports is encoded by a single constructor, avoiding arbitrary transports. -/
inductive Factors : Loop G o → Loop G o → Loop G o → Prop where
  | mk {x : G.Hom₁ o o} (u v w : G.Hom₂ x x)
      (e : (G.hom o o).comp₁ v w = (G.hom o o).id₁ x) :
      Factors ⟨x, (G.hom o o).comp₁ u v⟩ ⟨x,u⟩ ⟨x,v⟩

/-- Peel one crossing off the mixed 2-by-2 pasting using G5. -/
theorem peel {b u v t : Loop G o} (p : Factors b u v)
    (h : Clean b t) (k : Clean v t) : Clean u t := by
  cases p with
  | @mk x u v w e =>
    let K := G.hom o o
    change K.IsEqToHom₂ (G.inter (K.comp₁ u v) t.cell) at h
    change K.IsEqToHom₂ (G.inter v t.cell) at k
    erw [G.inter_comp_left] at h
    have a := dropLeft (K.isEqToHom₂_eqToHom₂ _) h
    have b := dropRight ((K.isEqToHom₂_eqToHom₂ _).vcomp
      (((K.isEqToHom₂_id₂ (G.whiskerR₂ u t.base)).hcomp k).vcomp
        (K.isEqToHom₂_eqToHom₂ _))) a
    exact cancelIsoR (K := K) (G.inter u t.cell)
      (G.whiskerR₂ v t.base) (G.whiskerR₂ w t.base)
      (by rw [← G.whiskerR₂_comp, e, G.whiskerR₂_id]) b
end Loop

open Loop

/-- Restrictions of the sharp braiding diagrams to a single generator.
power n represents X^n and block n represents R(X^(n+1),X).
No finiteness or discreteness of cells is assumed. -/
structure Spine (G : GrayCategory) (o : G.Obj) where
  power : Nat → G.Hom₁ o o
  unit : power 0 = G.id₁ o
  mul : ∀ m n, G.comp₁ (power m) (power n) = power (m+n)
  block : Nat → Loop G o
  support : ∀ n, (block n).base = power (n+2)
  split : ∀ n, Factors (block (n+1))
    (right (block 0) (power (n+1))) (left (power 1) (block n))

/-- The mixed law is the inner square after cancellation of the exterior
crossings. The proof of that cancellation is unframe below. -/
structure BlockTower (G : GrayCategory) (o : G.Obj) extends Spine G o where
  mixed : ∀ n, Clean (block n) (block 0)

def Spine.cross (B : Spine G o) := B.block 0

theorem separated (B : BlockTower G o) (k : Nat) :
    Clean (right B.cross (B.power k)) B.cross := by
  cases k with
  | zero =>
    rw [B.unit]
    have e : right B.cross (G.id₁ o) = B.cross :=
      Loop.pack (G.comp₁_id _) (G.whiskerR_id₂ B.cross.cell)
    rw [e]
    exact B.mixed 0
  | succ k =>
    exact peel (B.split k) (B.mixed (k+1)) ((B.mixed k).leftPad _)

/-- On the endomorphisms at o take a weak pseudofunctor into the
one-object super 2-category. The square compares its two compositors
with the two interchangers. On loops the individual tensor comparison
phases occur on both sides and cancel in Z/2. -/
abbrev SuperB := Bicategory.ofStrict2Cat SuperGray.homStrict2Cat
abbrev Readout (G : GrayCategory) (o : G.Obj) :=
  Pseudofunctor (Bicategory.ofStrict2Cat (G.hom o o)) SuperB

def degree (P : Readout G o) (u : Loop G o) : Bool := P.mapHom u.cell
def phase (P : Readout G o) {x : G.Hom₁ o o} (u v : G.Hom₂ x x) : Bool :=
  (P.mapCompHom u v).1

structure KoszulComparison (G : GrayCategory) (o : G.Obj) where
  P : Readout G o
  padL : ∀ x u, degree P (left x u) = degree P u
  padR : ∀ u x, degree P (right u x) = degree P u
  square : ∀ u v : Loop G o,
    xor (P.mapHom2 (G.inter u.cell v.cell)).1
      (phase P (G.whiskerR₂ u.cell v.base) (G.whiskerL₂ u.base v.cell)) =
    xor (phase P (G.whiskerL₂ u.base v.cell) (G.whiskerR₂ u.cell v.base))
      (SuperGray.inter (degree P u) (degree P v)).1

def KoszulComparison.parity (F : KoszulComparison G o) := degree F.P

private theorem canonical_even (P : Readout G o) {x : G.Hom₁ o o}
    {f g : G.Hom₂ x x} {t : G.Hom₃ f g} (e : (G.hom o o).IsEqToHom₂ t) :
    (P.mapHom2 t).1 = false := by
  obtain ⟨rfl,rfl⟩ := e
  exact congrArg Subtype.val (P.map_id₂ f)

private theorem unpack {x : G.Hom₁ o o} (f g : G.Hom₂ x x)
    (e : (⟨x,f⟩ : Loop G o) = ⟨x,g⟩) : f = g := by
  cases e
  rfl

/-- Compositors can contribute signs for distinct placements. On the
diagonal both occurrences are the very same compositor. -/
theorem disjoint_ne (F : KoszulComparison G o) {u v : Loop G o}
    (h : Clean u v) (hu : degree F.P u = true) (hv : degree F.P v = true) :
    right u v.base ≠ left u.base v := by
  intro eq
  have d := unpack (G := G) (G.whiskerR₂ u.cell v.base) (G.whiskerL₂ u.base v.cell) eq
  have s := F.square u v
  rw [canonical_even F.P h, d, hu, hv] at s
  have impossible (b : Bool) : xor false b ≠ xor b true := by cases b <;> decide
  exact impossible _ s

private theorem space_of_clean (B : Spine G o) (F : KoszulComparison G o)
    (odd : F.parity B.cross = true) (a k : Nat)
    (sep : Clean (right B.cross (B.power k)) B.cross) :
    B.power a ≠ B.power (a+2+k) := by
  let u := left (B.power a) (right B.cross (B.power k))
  let v := right B.cross (B.power a)
  have clean : Clean u v :=
    (sep.leftPad (B.power a)).rightPad (B.power a)
  have du : degree F.P u = true := by unfold u; rw [F.padL,F.padR]; exact odd
  have dv : degree F.P v = true := by unfold v; rw [F.padR]; exact odd
  intro eq
  apply disjoint_ne F clean du dv
  have base : B.cross.base = B.power 2 := B.support 0
  change right (left (B.power a) (right B.cross (B.power k)))
      (G.comp₁ B.cross.base (B.power a)) =
    left (G.comp₁ (B.power a) (G.comp₁ B.cross.base (B.power k))) (right B.cross (B.power a))
  rw [lr, rr, base, B.mul, B.mul, B.mul, B.mul,
    show k + (2 + a) = a + 2 + k by omega, ← Nat.add_assoc, ← eq]

theorem spaced (B : BlockTower G o) (F : KoszulComparison G o)
    (odd : F.parity B.cross = true) (a k : Nat) :
    B.power a ≠ B.power (a+2+k) :=
  space_of_clean B.toSpine F odd a k (separated B k)

/-- No relation among powers of the generating object is possible.
A period of one is doubled before we put down two disjoint crossings. -/
theorem powers_injective {G : GrayCategory} {o : G.Obj}
    (B : BlockTower G o) (F : KoszulComparison G o)
    (odd : F.parity B.cross = true) {m n : Nat}
    (h : B.power m = B.power n) : m = n := by
  have inc (a b : Nat) (lt : a < b) (e : B.power a = B.power b) : False := by
    apply spaced B F odd a (2*(b-a)-2)
    rw [show a + 2 + (2*(b-a)-2) = b + (b-a) by omega, ← B.mul, ← e,
      B.mul, show a + (b-a) = b by omega]
    exact e
  cases Nat.lt_trichotomy m n with
  | inl lt => exact False.elim (inc m n lt h)
  | inr he =>
    cases he with
    | inl eq => exact eq
    | inr gt => exact False.elim (inc n m gt h.symm)

#print axioms powers_injective

/-! ## A finite test with genuine 3- and 4-automorphisms

The Gray monoid is discrete C4 times TriDHTT's super Gray monoid.
Coordinates (p,h) are the low and high bits of an integer modulo four.
Unlike the low bit, the high bit has a nonzero second difference.
-/
namespace Four
abbrev Z := Bool × Bool
def zero : Z := (false,false)
def one : Z := (true,false)
def add (x y : Z) : Z := (xor x.1 y.1, xor (xor x.2 y.2) (x.1 && y.1))
local infixl:65 " +₄ " => add
theorem add_assoc (x y z : Z) : (x +₄ y) +₄ z = x +₄ (y +₄ z) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  rcases z with ⟨e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem add_comm (x y : Z) : x +₄ y = y +₄ x := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem add_zero (x : Z) : x +₄ zero = x := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private abbrev discHom : Strict2Cat where
  Obj := Z
  Hom x y := PLift (x = y)
  Hom2 _ _ := Unit
  id₁ _ := ⟨rfl⟩
  comp₁ g f := ⟨f.down.trans g.down⟩
  id_comp₁ _ := rfl
  comp₁_id _ := rfl
  assoc₁ _ _ _ := rfl
  id₂ _ := ()
  vcomp _ _ := ()
  id_vcomp _ := rfl
  vcomp_id _ := rfl
  vcomp_assoc _ _ _ := rfl
  hcomp _ _ := ()
  hcomp_id _ _ := rfl
  interchange _ _ _ _ := rfl
  id_hcomp _ := rfl
  hcomp_id_right _ := rfl
  hcomp_assoc _ _ _ := rfl

def cyclic : GrayCategory where
  Obj := Unit
  hom _ _ := discHom
  id₁ _ := zero
  comp₁ := add
  id_comp₁ x := (add_comm zero x).trans (add_zero x)
  comp₁_id := add_zero
  assoc₁ := add_assoc
  whiskerL₂ := fun {_ _ _} g {_ _} u => ⟨congrArg (add g) u.down⟩
  whiskerR₂ v f := ⟨congrArg (fun x => x +₄ f) v.down⟩
  whiskerL₃ := by intros; exact ()
  whiskerR₃ := by intros; exact ()
  whiskerL₂_id := by intros; rfl
  whiskerL₂_comp := by intros; rfl
  whiskerL₃_id := by intros; rfl
  whiskerL₃_vcomp := by intros; rfl
  whiskerL₃_hcomp := by intros; rfl
  whiskerR₂_id := by intros; rfl
  whiskerR₂_comp := by intros; rfl
  whiskerR₃_id := by intros; rfl
  whiskerR₃_vcomp := by intros; rfl
  whiskerR₃_hcomp := by intros; rfl
  id_whiskerL₂ := by intros; rfl
  whiskerR_id₂ := by intros; rfl
  comp_whiskerL₂ := by intros; rfl
  whiskerR_comp₂ := by intros; rfl
  whisker_mid₂ := by intros; rfl
  id_whiskerL₃ := by intros; rfl
  whiskerR_id₃ := by intros; rfl
  comp_whiskerL₃ := by intros; rfl
  whiskerR_comp₃ := by intros; rfl
  whisker_mid₃ := by intros; rfl
  inter := by intros; exact ()
  interInv := by intros; exact ()
  inter_inv_comp := by intros; rfl
  inter_comp_inv := by intros; rfl
  inter_natural := by intros; rfl
  inter_id_left := by intros; rfl
  inter_id_right := by intros; rfl
  inter_comp_left := by intros; rfl
  inter_comp_right := by intros; rfl
  inter_whiskerL := by intros; rfl
  inter_whiskerR := by intros; rfl
  inter_whiskerMid := by intros; rfl

abbrev model := GrayCategory.prod cyclic SuperGray.superGrayCategory
abbrev pt : model.Obj := ⟨(),()⟩
abbrev obj (x : Z) : model.Hom₁ pt pt := ⟨x,()⟩
abbrev line (x : Z) (p : Bool) : model.Hom₂ (obj x) (obj x) := ⟨⟨rfl⟩,p⟩

def projection : Strict2Functor (model.hom pt pt) SuperGray.homStrict2Cat where
  mapObj _ := ()
  mapHom f := f.2
  mapHom2 u := u.2
  map_id₁ _ := rfl
  map_comp₁ _ _ := rfl
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  map_hcomp v u := by
    apply SuperGray.Super3.ext
    change xor v.2.1 u.2.1 = xor false (xor (xor v.2.1 u.2.1) false)
    rw [Bool.false_xor, Bool.xor_false]

def detector : KoszulComparison model pt where
  P := ofStrict2Functor projection
  padL _ _ := rfl
  padR _ _ := rfl
  square u v := by
    change xor (u.cell.2 && v.cell.2) false = xor false (u.cell.2 && v.cell.2)
    rw [Bool.false_xor, Bool.xor_false]

/-! ### Scalar form of the braiding diagrams

All 3-cells are loops at a color and are determined by one bit. A 4-cell
exists only at equal bits and is then determined by its sign. Composition
is xor and either whisker preserves the bit. Thus inverse phases have the
same sign, and every interchange contributes the product of the two bits.

r is the bit of R(x,y), p and q the signs for naturality in the first and
second variables. H and J split the first and second blocks respectively.
The equations below are a scalar specialization, not a general-purpose
formalization of the equivalence in Bourke–Lobbia Example 4.12.
-/
def r (x y : Z) := x.1 && y.1
def p (x y : Z) (u : Bool) := r x y && u
def q (x y : Z) (v : Bool) := r x y && v
def H (x y z : Z) := x.1 && y.1 && z.2
def J (_ _ _ : Z) := false

def braid (x y : Z) : model.Hom₂ (obj (x +₄ y)) (obj (y +₄ x)) :=
  ⟨⟨add_comm x y⟩, r x y⟩

def self : Loop model pt := ⟨obj (one +₄ one), braid one one⟩

theorem self_odd : detector.parity self = true := rfl

/-- The two factorizations of the four-strand block crossing.
The last term is the 4-dimensional interchange between disjoint crossings. -/
def Mixed (h j : Z → Z → Z → Bool) : Prop :=
  ∀ a b c d : Z,
    xor (h a b (c +₄ d)) (xor (j a c d) (j b c d)) =
    xor (j (a +₄ b) c d) (xor (h a b c) (xor (h a b d) (r a c && r b d)))

/-- Scalar coherence for this fixed Gray monoid and crossing bit. The
naturality equations include both placements in each split block.
Naturality at a 4-cell is translation by its sign on both sides. -/
structure Diagrams (h j : Z → Z → Z → Bool) : Prop where
  boundaries : ∀ a b c, r (a +₄ b) c = xor (r a c) (r b c) ∧
    r a (b +₄ c) = xor (r a b) (r a c)
  unit : ∀ x y u, r zero x = false ∧ r x zero = false ∧
    p x zero u = false ∧ q zero x u = false ∧
    h zero x y = false ∧ h x zero y = false ∧ h x y zero = false ∧
    j zero x y = false ∧ j x zero y = false ∧ j x y zero = false
  natural : ∀ a b u v, p a b false = false ∧ q a b false = false ∧
    p a b (xor u v) = xor (p a b u) (p a b v) ∧
    q a b (xor u v) = xor (q a b u) (q a b v) ∧
    xor (p a b u) v = xor v (p a b u) ∧ xor (q a b u) v = xor v (q a b u) ∧
    xor (u && v) (xor (p a b u) (q a b v)) =
      xor (xor (q a b v) (p a b u)) (v && u)
  splitNat : ∀ a b c u,
    p (a +₄ b) c u = xor (p a c u) (u && r b c) ∧
    p (a +₄ b) c u = xor (p b c u) (r a c && u) ∧
    q (a +₄ b) c u = xor (q a c u) (q b c u) ∧
    q a (b +₄ c) u = xor (q a b u) (u && r a c) ∧
    q a (b +₄ c) u = xor (q a c u) (r a b && u) ∧
    p a (b +₄ c) u = xor (p a b u) (p a c u)
  first : ∀ a b c d,
    xor (h a b d) (h (a +₄ b) c d) = xor (h b c d) (h a (b +₄ c) d)
  second : ∀ a b c d,
    xor (j a b c) (j a (b +₄ c) d) = xor (j a c d) (j a b (c +₄ d))
  mixed : Mixed h j
  incubator : ∀ a b c,
    xor (h a b c) (xor (p (a +₄ b) c (r a b)) (h b a c)) =
    xor (j a b c) (xor (q a (b +₄ c) (r b c)) (j a c b))

theorem finite_diagrams : Diagrams H J where
  boundaries := by
    intro a b c
    unfold r add
    dsimp
    cases a.1 <;> cases b.1 <;> cases c.1 <;> decide
  unit := by
    intro x y u
    unfold H J p q r zero
    dsimp
    cases x.1 <;> cases y.1 <;> cases u <;> simp
  natural := by
    intro a b u v
    unfold p q
    cases r a b <;> cases u <;> cases v <;> decide
  splitNat := by
    intro a b c u
    unfold p q r add
    dsimp
    cases a.1 <;> cases b.1 <;> cases c.1 <;> cases u <;> decide
  first := by
    intro a b c d
    unfold H add
    dsimp
    cases a.1 <;> cases b.1 <;> cases c.1 <;> cases d.2 <;> rfl
  second := by intros; rfl
  mixed := by
    intro a b c d
    unfold H J r add
    dsimp
    cases a.1 <;> cases b.1 <;> cases c.1 <;> cases d.1 <;>
      cases c.2 <;> cases d.2 <;> rfl
  incubator := by
    intro a b c
    unfold H J p q r add
    dsimp
    cases a.1 <;> cases b.1 <;> cases c.1 <;> cases c.2 <;> rfl

/-- Every solution, even with arbitrary choices of the two triangle
phases, has a forced nonzero combination on two repeated pairs. -/
theorem carry_forced {h j : Z → Z → Z → Bool} (m : Mixed h j) :
    h one one (one +₄ one) ≠ j (one +₄ one) one one := by
  have e := m one one one one
  change xor _ (xor _ _) = xor _ (xor _ (xor _ true)) at e
  intro k
  rw [k] at e
  generalize j (one +₄ one) one one = a at e
  generalize h one one one = b at e
  generalize j one one one = c at e
  cases a <;> cases b <;> cases c <;> contradiction

/-- A nontrivial 3-automorphism and two genuinely distinct 4-endomorphisms.
The braiding itself is the nontrivial automorphism. -/
theorem noncollapse :
    self.cell ≠ (model.hom pt pt).id₁ self.base ∧
    (model.hom pt pt).comp₁ self.cell self.cell = (model.hom pt pt).id₁ self.base ∧
    ¬ Clean self self ∧ H one one (one +₄ one) ≠ J (one +₄ one) one one := by
  refine ⟨fun e => Bool.false_ne_true (congrArg Sigma.snd e.symm), rfl,
    fun h => disjoint_ne detector h self_odd self_odd rfl, carry_forced finite_diagrams.mixed⟩

#print axioms finite_diagrams
#print axioms noncollapse


end Four

/-! ## From framed squares and unreduced comparison data to the obstruction -/
section Outside
variable {K : Strict2Cat} {a : K.Obj} {f g : K.Hom a a}

private theorem cancelIsoL (t : K.Hom2 f g) (u v : K.Hom a a)
    (iv : K.comp₁ v u = K.id₁ a)
    (w : K.IsEqToHom₂ (K.whiskerL u t)) : K.IsEqToHom₂ t := by
  have z := ((K.isEqToHom₂_id₂ v).hcomp w).vcomp
    (K.isEqToHom₂_eqToHom₂ (K.assoc₁ v u f))
  change K.IsEqToHom₂ (K.vcomp (K.hcomp (K.id₂ v) (K.hcomp (K.id₂ u) t)) _) at z
  rw [← K.hcomp_assoc, K.hcomp_id] at z
  have k := dropLeft (K.isEqToHom₂_eqToHom₂ _) z
  rw [iv] at k
  exact dropUnitL t k

/-- In the sharp mixed pasting both triangle families are identities.
The surviving middle interchange is whiskered by the common first and
last crossings. It suffices that these have one-sided inverses. -/
def Framed (K : Strict2Cat) {a : K.Obj} {f g : K.Hom a a} (t : K.Hom2 f g) : Prop :=
  ∃ l l' r r' : K.Hom a a, K.comp₁ l' l = K.id₁ a ∧ K.comp₁ r r' = K.id₁ a ∧
    K.IsEqToHom₂ (K.whiskerL l (K.whiskerR t r))

theorem unframe {t : K.Hom2 f g} (h : Framed K t) : K.IsEqToHom₂ t := by
  obtain ⟨l,l',r,r',hl,hr,k⟩ := h
  exact cancelIsoR t r r' hr (cancelIsoL _ l l' hl k)
end Outside

/-- Restrict the tensor constraint to loops. The bit t(x,y) is the
tensorator component. L and R are its two naturality 4-cells. In the
square, the two paths meet the same naturality cells in opposite orders.
The signs of the compositor of P need not vanish. -/
structure TensorData (G : GrayCategory) (o : G.Obj) where
  P : Readout G o
  t : G.Hom₁ o o → G.Hom₁ o o → Bool
  L : ∀ x u, SuperGray.Super3 (xor (t x u.base) (degree P u))
    (xor (degree P (left x u)) (t x u.base))
  R : ∀ u x, SuperGray.Super3 (xor (t u.base x) (degree P u))
    (xor (degree P (right u x)) (t u.base x))
  square : ∀ u v : Loop G o,
    xor (xor (R u v.base).1 (L u.base v).1)
      (xor (P.mapHom2 (G.inter u.cell v.cell)).1
        (phase P (G.whiskerR₂ u.cell v.base) (G.whiskerL₂ u.base v.cell))) =
    xor (xor (L u.base v).1 (R u v.base).1)
      (xor (phase P (G.whiskerL₂ u.base v.cell) (G.whiskerR₂ u.cell v.base))
        (SuperGray.inter (degree P u) (degree P v)).1)

private theorem bitCancel {t a b : Bool} (h : xor t a = xor b t) : b = a := by
  cases t <;> cases a <;> cases b <;> first | rfl | contradiction

def TensorData.reduce (D : TensorData G o) : KoszulComparison G o where
  P := D.P
  padL x u := bitCancel (D.L x u).2
  padR u x := bitCancel (D.R u x).2
  square u v := by
    have h := D.square u v
    rw [Bool.xor_comm (D.R u v.base).1] at h
    exact Bool.xor_right_inj.mp h

/-- Comparison of the lifted self-braiding with R(1,1) in Four.model.
The two tensorator components are literally the same at the diagonal. -/
def Matches (S : Spine G o) (D : TensorData G o) : Type :=
  SuperGray.Super3 (xor (D.t (S.power 1) (S.power 1)) Four.self.cell.2)
    (xor (degree D.P (S.block 0)) (D.t (S.power 1) (S.power 1)))

def SharpSquares (S : Spine G o) : Prop :=
  ∀ n, Framed (G.hom o o) (G.inter (S.block n).cell (S.block 0).cell)

theorem comparison_injective (S : Spine G o) (D : TensorData G o) (b : Matches S D)
    (sharp : SharpSquares S) {i j : Nat} (e : S.power i = S.power j) : i = j :=
  powers_injective ⟨S,fun n => unframe (sharp n)⟩ D.reduce (bitCancel b.2) e

/-- Constructive pigeonhole by deleting the value at zero. -/
private theorem unbounded (n : Nat) (v : Nat → Nat) (bd : ∀ i, v i < n)
    (inj : ∀ i j, v i = v j → i = j) : False := by
  induction n generalizing v with
  | zero => exact Nat.not_lt_zero _ (bd 0)
  | succ n ih =>
    let f := fun i => if v (i+1) = n then v 0 else v (i+1)
    have ne (i : Nat) : v (i+1) ≠ v 0 := fun h => Nat.succ_ne_zero _ (inj _ _ h)
    apply ih f
    · intro i
      have bi := bd (i+1)
      have bz := bd 0
      have ni := ne i
      unfold f
      split <;> omega
    · intro i j h
      have ni := ne i
      have nj := ne j
      apply Nat.succ.inj
      apply inj
      change v (i+1) = v (j+1)
      unfold f at h
      split at h <;> split at h <;> omega

/-- Finiteness even just on the orbit contradicts the framed squares.
The code only needs to distinguish literal objects, not isomorphism classes. -/
theorem no_finite_sharp_lift (S : Spine G o) (D : TensorData G o) (b : Matches S D)
    (n : Nat) (code : G.Hom₁ o o → Fin n)
    (faithful : ∀ i j, code (S.power i) = code (S.power j) → S.power i = S.power j) :
    SharpSquares S → False := by
  intro sharp
  exact unbounded n (fun i => (code (S.power i)).val) (fun i => (code (S.power i)).isLt)
    (fun i j h => comparison_injective S D b sharp (faithful i j (Fin.ext h)))

#print axioms no_finite_sharp_lift

namespace Four
local infixl:65 " +₄ " => add

def color : Nat → Z
  | 0 => zero
  | n+1 => color n +₄ one

theorem color_add (m n : Nat) : color m +₄ color n = color (m+n) := by
  induction n with
  | zero => exact add_zero _
  | succ n ih =>
    change color m +₄ (color n +₄ one) = color (m+n) +₄ one
    rw [← add_assoc,ih]

def atColor (x : Z) (p : Bool) : Loop model pt := ⟨obj x,line x p⟩

private theorem factorBits (x : Z) (a b c : Bool) (e : a = xor b c) :
    Factors (atColor x a) (atColor x b) (atColor x c) := by
  subst a
  exact .mk (line x b) (line x c) (line x c)
    (by cases c <;> rfl)

/-- e=true gives the actual crossing. e=false is a strict control with
the same objects, the same automorphisms and the same Gray interchanger. -/
def blocks (e : Bool) : Spine model pt where
  power k := obj (color k)
  unit := rfl
  mul m n := congrArg obj (color_add m n)
  block n := atColor (color (n+2)) (e && r (color (n+1)) one)
  support _ := rfl
  split n := by
    change Factors (atColor (color (n+3)) (e && r (color (n+2)) one))
      (atColor (color 2 +₄ color (n+1)) (e && r (color 1) one))
      (atColor (color 1 +₄ color (n+2)) (e && r (color (n+1)) one))
    rw [color_add, color_add, Nat.add_comm 2 (n+1), Nat.add_comm 1 (n+2)]
    apply factorBits
    change (e && r (color (n+1) +₄ one) one) =
      xor (e && r one one) (e && r (color (n+1)) one)
    rw [(finite_diagrams.boundaries _ _ _).1]
    cases e <;> cases r (color (n+1)) one <;> rfl

theorem block_is_braid (n : Nat) :
    (blocks true).block n =
      (⟨obj (color (n+1) +₄ one), line (color (n+1) +₄ one) (r (color (n+1)) one)⟩ :
        Loop model pt) := by
  change atColor _ (true && r (color (n+1)) one) = atColor _ _
  rw [Bool.true_and]
  rfl

def identityData : TensorData model pt where
  P := detector.P
  t _ _ := false
  L _ u := ⟨false, by
    change xor false u.cell.2 = xor u.cell.2 false
    rw [Bool.false_xor,Bool.xor_false]⟩
  R u _ := ⟨false, by
    change xor false u.cell.2 = xor u.cell.2 false
    rw [Bool.false_xor,Bool.xor_false]⟩
  square u v := congrArg (xor (xor false false)) (detector.square u v)

def identityMatch : Matches (blocks true) identityData := ⟨false,rfl⟩

def encode : Z → Fin 4
  | (false,false) => 0
  | (true,false) => 1
  | (false,true) => 2
  | (true,true) => 3

private theorem encode_inj (x y : Z) (e : encode x = encode y) : x = y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction

/-- The sharp mixed diagram fails on the very same spine that has
strict factorization at the level of 3-cells. Even a different weak
tensor comparison matching the same odd crossing cannot make it sharp. -/
theorem finite_failure (D : TensorData model pt) (b : Matches (blocks true) D) :
    SharpSquares (blocks true) → False :=
  no_finite_sharp_lift _ D b 4 (fun x => encode x.1)
    (fun _ _ h => congrArg obj (encode_inj _ _ h))

private theorem framedId {K : Strict2Cat} {a : K.Obj} (f : K.Hom a a) :
    Framed K (K.id₂ f) := by
  let i := K.id₁ a
  refine ⟨i,i,i,i,K.id_comp₁ i,K.id_comp₁ i,?_⟩
  exact (K.isEqToHom₂_id₂ _).hcomp ((K.isEqToHom₂_id₂ _).hcomp (K.isEqToHom₂_id₂ _))

theorem evenSharp : SharpSquares (blocks false) := by
  intro n
  exact framedId (K := model.hom pt pt)
    (model.interSrc ((blocks false).block n).cell ((blocks false).block 0).cell)

/-- A nonzero Reidemeister 4-cell, with its actual type in the hom Gray
category. At equal colors, 4-cell signs can be tested against identity. -/
def carryCell : model.Hom₃ (line zero false) (line zero false) :=
  ⟨(),⟨H one one (one +₄ one),rfl⟩⟩

theorem carry_nonzero : carryCell ≠ (model.hom pt pt).id₂ (line zero false) := by
  intro e
  exact Bool.false_ne_true (congrArg (fun t => t.2.1) e.symm)

/-- Two independent tests of the obstruction. The weak example has a
non-identity comparison and an odd crossing. Making only the crossing
even gives a sharp control on the same non-discrete Gray monoid. -/
theorem finite_witness :
    Diagrams H J ∧ Nonempty (Matches (blocks true) identityData) ∧
    (blocks true).power 0 = (blocks true).power 4 ∧
    ¬ SharpSquares (blocks true) ∧ SharpSquares (blocks false) ∧
    carryCell ≠ (model.hom pt pt).id₂ (line zero false) ∧
    self.cell ≠ (model.hom pt pt).id₁ self.base ∧
    (model.hom pt pt).comp₁ self.cell self.cell = (model.hom pt pt).id₁ self.base :=
  ⟨finite_diagrams,⟨identityMatch⟩,rfl,finite_failure identityData identityMatch,
    evenSharp,carry_nonzero,noncollapse.1,noncollapse.2.1⟩

#print axioms finite_failure
#print axioms finite_witness
end Four


/-! ## Local and recurrent failure

A finite obstruction might in principle be absorbed by allowing just a
few exceptional small block sizes. This cannot happen. We can specify a
pair of neighbouring squares at arbitrarily large sizes. Constructively,
we refute their conjunction, without assuming decidability of cell equality.
-/
def SquareAt (S : Spine G o) (k : Nat) :=
  Framed (G.hom o o) (G.inter (S.block k).cell S.cross.cell)

theorem adjacent_obstruction (S : Spine G o) (D : TensorData G o) (b : Matches S D)
    (a k : Nat) (period : S.power a = S.power (a + (k+3))) :
    ¬ (SquareAt S k ∧ SquareAt S (k+1)) := by
  rintro ⟨l,r⟩
  have hk : Clean (S.block k) S.cross := unframe l
  have h := peel (S.split k) (t := S.cross) (unframe r) (hk.leftPad (S.power 1))
  apply space_of_clean S D.reduce (bitCancel b.2) a (k+1) h
  rw [show a+2+(k+1) = a+(k+3) by omega]
  exact period

private theorem period_mul (S : Spine G o) (a d : Nat) (h : S.power a = S.power (a+d))
    (n : Nat) : S.power a = S.power (a + d*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ← S.mul, ← ih, S.mul]
    exact h

theorem recurrent_obstruction (S : Spine G o) (D : TensorData G o) (b : Matches S D)
    (a d : Nat) (pos : 0 < d) (period : S.power a = S.power (a+d)) (N : Nat) :
    ∃ k, N ≤ k ∧ ¬ (SquareAt S k ∧ SquareAt S (k+1)) := by
  have bound : N+3 ≤ d*(N+3) :=
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ pos)
  refine ⟨d*(N+3)-3, by omega, adjacent_obstruction S D b a _ ?_⟩
  rw [Nat.sub_add_cancel (by omega : 3 ≤ d*(N+3))]
  exact period_mul S a d period _

theorem four_recurrent (N : Nat) :
    ∃ k, N ≤ k ∧ ¬ (SquareAt (Four.blocks true) k ∧ SquareAt (Four.blocks true) (k+1)) :=
  recurrent_obstruction _ Four.identityData Four.identityMatch 0 4 (by decide) rfl N

#print axioms adjacent_obstruction
#print axioms recurrent_obstruction
#print axioms four_recurrent

namespace Four
local infixl:65 " +₄ " => add

/-- Identifying the endpoints of the braiding uses commutativity on
colors only. The crossing bit is retained. -/
def diagonalBraid (x y : Z) : Loop model pt :=
  ⟨obj (x +₄ y), (model.hom pt pt).comp₁
    (model.eqToHom₂ (congrArg obj (add_comm y x))) (braid x y)⟩

private theorem transport_bit {x y : Z} (e : x = y) :
    (model.eqToHom₂ (congrArg obj e)).2 = false := by cases e; rfl

theorem read_block (n : Nat) :
    (blocks true).block n = diagonalBraid (color (n+1)) one := by
  rw [block_is_braid]
  unfold diagonalBraid
  congr 1
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    change r _ _ = xor (model.eqToHom₂ (congrArg obj (add_comm _ _))).2 (r _ _)
    rw [transport_bit (add_comm one (color (n+1))), Bool.false_xor]

/-- The actual naturality 4-cells in the finite Gray monoid. -/
def moveLeft (x y : Z) (u : Bool) :
    model.Hom₃
      ((model.hom pt pt).comp₁ (braid x y) (model.whiskerR₂ (line x u) (obj y)))
      ((model.hom pt pt).comp₁ (model.whiskerL₂ (obj y) (line x u)) (braid x y)) :=
  ⟨(),⟨p x y u,Bool.xor_comm _ _⟩⟩

def moveRight (x y : Z) (v : Bool) :
    model.Hom₃
      ((model.hom pt pt).comp₁ (braid x y) (model.whiskerL₂ (obj x) (line y v)))
      ((model.hom pt pt).comp₁ (model.whiskerR₂ (line y v) (obj x)) (braid x y)) :=
  ⟨(),⟨q x y v,Bool.xor_comm _ _⟩⟩

/-- Reassociate the target of a 3-cell without changing its bit. -/
def changeTarget {x y z : Z} (h : y = z) (u : model.Hom₂ (obj x) (obj y)) :
    model.Hom₂ (obj x) (obj z) := ⟨⟨u.1.down.trans h⟩,u.2⟩

def changeSource {x y z : Z} (h : x = y) (u : model.Hom₂ (obj x) (obj z)) :
    model.Hom₂ (obj y) (obj z) := ⟨⟨h.symm.trans u.1.down⟩,u.2⟩

def splitFirst (x y z : Z) :
    model.Hom₂ (obj ((x +₄ y) +₄ z)) (obj (z +₄ (x +₄ y))) :=
  changeTarget (add_assoc z x y)
    ((model.hom pt pt).comp₁ (model.whiskerR₂ (braid x z) (obj y))
      (changeTarget (add_assoc x z y).symm
        (changeSource (add_assoc x y z).symm (model.whiskerL₂ (obj x) (braid y z)))))

def splitSecond (x y z : Z) :
    model.Hom₂ (obj (x +₄ (y +₄ z))) (obj ((y +₄ z) +₄ x)) :=
  changeTarget (add_assoc y z x).symm
    ((model.hom pt pt).comp₁ (model.whiskerL₂ (obj y) (braid x z))
      (changeTarget (add_assoc y x z)
        (changeSource (add_assoc x y z) (model.whiskerR₂ (braid x y) (obj z)))))

def firstCell (x y z : Z) : model.Hom₃ (braid (x +₄ y) z) (splitFirst x y z) :=
  ⟨(),⟨H x y z,(finite_diagrams.boundaries x y z).1⟩⟩

def secondCell (x y z : Z) : model.Hom₃ (braid x (y +₄ z)) (splitSecond x y z) :=
  ⟨(),⟨J x y z,((finite_diagrams.boundaries x y z).2).trans (Bool.xor_comm _ _)⟩⟩

theorem carry_is_firstCell : firstCell one one (one +₄ one) = carryCell := rfl

/-- The mixed diagram as a comparison of 4-cell signs taken from typed
pasting constituents. All maps here are those of the concrete Gray monoid. -/
theorem typed_mixed (a b c d : Z) :
    xor (firstCell a b (c +₄ d)).2.1
      (xor (secondCell a c d).2.1 (secondCell b c d).2.1) =
    xor (secondCell (a +₄ b) c d).2.1
      (xor (firstCell a b c).2.1 (xor (firstCell a b d).2.1
        (model.inter (braid a c) (braid b d)).2.1)) :=
  finite_diagrams.mixed a b c d

private theorem bit_square (x : Z) (s : Bool) :
    Framed (model.hom pt pt) (model.inter (line x s) self.cell) ↔ s = false := by
  cases s
  · exact ⟨fun _ => rfl, fun _ => framedId (K := model.hom pt pt)
      (model.interSrc (line x false) self.cell)⟩
  · constructor
    · intro h
      have k := canonical_even detector.P (unframe h)
      exact k
    · intro h; contradiction

theorem square_criterion (n : Nat) :
    SquareAt (blocks true) n ↔ (color (n+1)).1 = false := by
  change Framed (model.hom pt pt)
    (model.inter (line (color (n+2)) (true && r (color (n+1)) one)) self.cell) ↔ _
  rw [bit_square]
  change (true && ((color (n+1)).1 && true)) = false ↔ _
  rw [Bool.true_and, Bool.and_true]

theorem alternating (n : Nat) :
    SquareAt (blocks true) (n+1) ↔ ¬ SquareAt (blocks true) n := by
  rw [square_criterion,square_criterion]
  change xor (color (n+1)).1 true = false ↔ _
  cases (color (n+1)).1 <;> decide

#print axioms read_block
#print axioms moveLeft
#print axioms moveRight
#print axioms carry_is_firstCell
#print axioms typed_mixed
#print axioms alternating
end Four

/-! ## Realizability of the tower assumptions

On n wires put the group of n-bit strings. Juxtaposition is concatenation.
All middle interchanges are strict. The comparison reads the total parity
and has an ordered-pair compositor. On disjoint blocks it records their
product in one order and zero in the other. This is a model of the tested
restrictions only. No extension to a full sharp braided structure is claimed.
-/
namespace Wires

abbrev Bits := List Bool
def zeros (n : Nat) := List.replicate n false
def plus := List.zipWith xor
def wt : Bits → Bool
  | [] => false
  | b :: xs => xor b (wt xs)
def pairs : Bits → Bits → Bool
  | a :: xs, _ :: ys => xor (a && wt ys) (pairs xs ys)
  | _, _ => false

theorem lzero (x : Bits) : plus (zeros x.length) x = x := by
  induction x with
  | nil => rfl
  | cons a x ih => change (xor false a) :: plus (zeros x.length) x = _; rw [ih,Bool.false_xor]

theorem rzero (x : Bits) : plus x (zeros x.length) = x := by
  induction x with
  | nil => rfl
  | cons a x ih => change (xor a false) :: plus x (zeros x.length) = _; rw [ih,Bool.xor_false]

theorem plus_self (x : Bits) : plus x x = zeros x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => change (xor a a) :: plus x x = _; rw [ih,Bool.xor_self]; rfl

theorem plus_assoc (x y z : Bits) : plus (plus x y) z = plus x (plus y z) := by
  induction x generalizing y z with
  | nil => rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      cases z with
      | nil => rfl
      | cons c z =>
        change xor (xor a b) c :: plus (plus x y) z = xor a (xor b c) :: plus x (plus y z)
        rw [ih, Bool.xor_assoc]

theorem plus_append (x y a b : Bits) (e : x.length = y.length) :
    plus (x ++ a) (y ++ b) = plus x y ++ plus a b := by
  induction x generalizing y with
  | nil => cases y <;> first | rfl | contradiction
  | cons u x ih =>
    cases y with
    | nil => contradiction
    | cons v y =>
      change xor u v :: plus (x ++ a) (y ++ b) = xor u v :: (plus x y ++ plus a b)
      rw [ih y (Nat.succ.inj e)]

theorem zadd (m n : Nat) : zeros (m+n) = zeros m ++ zeros n := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact congrArg (List.cons false) ih

theorem wt_z (n : Nat) : wt (zeros n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => change xor false (wt (zeros n)) = _; rw [ih]; rfl

theorem wt_append (x y : Bits) : wt (x ++ y) = xor (wt x) (wt y) := by
  induction x with
  | nil => exact (Bool.false_xor _).symm
  | cons a x ih =>
    change xor a (wt (x ++ y)) = xor (xor a (wt x)) (wt y)
    rw [ih,Bool.xor_assoc]

private theorem swap (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem wt_plus (x y : Bits) (e : x.length = y.length) :
    wt (plus x y) = xor (wt x) (wt y) := by
  induction x generalizing y with
  | nil => cases y <;> first | rfl | contradiction
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      change xor (xor a b) (wt (plus x y)) = xor (xor a (wt x)) (xor b (wt y))
      rw [ih y (Nat.succ.inj e), swap]


theorem pairs_left (x y z : Bits) (e : x.length = y.length) :
    pairs (plus x y) z = xor (pairs x z) (pairs y z) := by
  induction x generalizing y z with
  | nil => cases y <;> first | rfl | contradiction
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      cases z with
      | nil => rfl
      | cons c z =>
        change xor (xor a b && wt z) (pairs (plus x y) z) =
          xor (xor (a && wt z) (pairs x z)) (xor (b && wt z) (pairs y z))
        rw [ih y z (Nat.succ.inj e), swap (a && _) (pairs x z)]
        cases a <;> cases b <;> cases wt z <;> rfl

theorem pairs_right (x y z : Bits) (e : y.length = z.length) :
    pairs x (plus y z) = xor (pairs x y) (pairs x z) := by
  induction x generalizing y z with
  | nil => rfl
  | cons a x ih =>
    cases y with
    | nil => cases z <;> first | rfl | contradiction
    | cons b y =>
      cases z with
      | nil => contradiction
      | cons c z =>
        change xor (a && wt (plus y z)) (pairs x (plus y z)) =
          xor (xor (a && wt y) (pairs x y)) (xor (a && wt z) (pairs x z))
        rw [ih y z (Nat.succ.inj e), wt_plus y z (Nat.succ.inj e), swap (a && _) (pairs x y)]
        cases a <;> simp

theorem pairs_zl (m : Nat) (y : Bits) : pairs (zeros m) y = false := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    cases y with
    | nil => rfl
    | cons b y => change xor (false && wt y) (pairs (zeros m) y) = _; rw [ih]; rfl

theorem pairs_zr (x : Bits) (m : Nat) : pairs x (zeros m) = false := by
  induction x generalizing m with
  | nil => rfl
  | cons a x ih =>
    cases m with
    | zero => rfl
    | succ m => change xor (a && wt (zeros _)) (pairs x (zeros _)) = _; rw [ih,wt_z,Bool.and_false]; rfl

theorem disjoint_pairs (x y : Bits) :
    pairs (x ++ zeros y.length) (zeros x.length ++ y) = (wt x && wt y) ∧
    pairs (zeros x.length ++ y) (x ++ zeros y.length) = false := by
  induction x with
  | nil => exact ⟨pairs_zl _ _, pairs_zr _ _⟩
  | cons a x ih =>
    constructor
    · change xor (a && wt (zeros x.length ++ y))
        (pairs (x ++ zeros y.length) (zeros x.length ++ y)) = (xor a (wt x) && wt y)
      rw [wt_append,wt_z,Bool.false_xor,ih.1]
      cases a <;> cases wt x <;> cases wt y <;> rfl
    · change xor false (pairs (zeros x.length ++ y) (x ++ zeros y.length)) = false
      rw [ih.2]; rfl

structure Row (m n : Nat) where
  bits : Bits
  len : bits.length = m
  eq : m = n

namespace Row
variable {i j k : Nat}
theorem ext {x y : Row i j} (h : x.bits = y.bits) : x = y := by
  cases x
  cases y
  cases h
  rfl

def ident (i : Nat) : Row i i := ⟨zeros i, List.length_replicate, rfl⟩

def comp (x : Row j k) (y : Row i j) : Row i k :=
  ⟨plus x.bits y.bits, by
    rw [plus,List.length_zipWith,x.len,y.len,← y.eq,Nat.min_self], y.eq.trans x.eq⟩

def front (n : Nat) (x : Row i j) : Row (n+i) (n+j) :=
  ⟨zeros n ++ x.bits,by simp [zeros,x.len], congrArg (n+·) x.eq⟩

def back (x : Row i j) (n : Nat) : Row (i+n) (j+n) :=
  ⟨x.bits ++ zeros n, by simp [zeros,x.len], congrArg (·+n) x.eq⟩

theorem zleft (x : Row i j) : comp (ident j) x = x := by
  apply ext
  change plus (zeros j) x.bits = x.bits
  exact (congrArg (fun n => plus (zeros n) x.bits) (x.len.trans x.eq).symm).trans (lzero _)

theorem zright (x : Row i j) : comp x (ident i) = x := by
  apply ext
  change plus x.bits (zeros i) = x.bits
  exact (congrArg (fun n => plus x.bits (zeros n)) x.len.symm).trans (rzero _)

theorem invol (x : Row i i) : comp x x = ident i :=
  ext ((plus_self x.bits).trans (congrArg zeros x.len))
end Row

open Row
abbrev hom : Strict2Cat where
  Obj := Nat
  Hom := Row
  Hom2 x y := PLift (x = y)
  id₁ := ident
  comp₁ := comp
  id_comp₁ := zleft
  comp₁_id := zright
  assoc₁ z y x := Row.ext (plus_assoc z.bits y.bits x.bits)
  id₂ _ := ⟨rfl⟩
  vcomp v u := ⟨u.down.trans v.down⟩
  id_vcomp _ := rfl
  vcomp_id _ := rfl
  vcomp_assoc _ _ _ := rfl
  hcomp v u := ⟨congr (congrArg comp v.down) u.down⟩
  hcomp_id _ _ := rfl
  interchange _ _ _ _ := rfl
  id_hcomp _ := rfl
  hcomp_id_right _ := rfl
  hcomp_assoc _ _ _ := rfl

private theorem pad_eq {a b c d : Nat} (p : a = c) (q : b = d)
    (u : Row a b) (v : Row c d) (h : u.bits = v.bits) :
    comp (hom.eqToHom₁ q) u = comp v (hom.eqToHom₁ p) := by
  cases p; cases q
  change comp (ident _) u = comp v (ident _)
  rw [zleft,zright,Row.ext h]

private theorem inter_eq {m n i j : Nat} (u : Row m n) (v : Row i j) :
    comp (back u j) (front m v) = comp (front n v) (back u i) := by
  apply Row.ext
  change plus (u.bits ++ zeros j) (zeros m ++ v.bits) =
    plus (zeros n ++ v.bits) (u.bits ++ zeros i)
  have h : u.bits.length = (zeros m).length := by simp [zeros,u.len]
  have k : (zeros n).length = u.bits.length := by simp [zeros,u.len,u.eq]
  rw [plus_append _ _ _ _ h,plus_append _ _ _ _ k,
      congrArg zeros (u.len.trans u.eq).symm, congrArg zeros (v.len.trans v.eq).symm,
      congrArg zeros u.len.symm,congrArg zeros v.len.symm,rzero,lzero,lzero,rzero]

abbrev gray : GrayCategory where
  Obj := Unit
  hom _ _ := hom
  id₁ _ := 0
  comp₁ := Nat.add
  id_comp₁ := Nat.zero_add
  comp₁_id := Nat.add_zero
  assoc₁ := Nat.add_assoc
  whiskerL₂ := fun {_ _ _} n {_ _} x => front n x
  whiskerR₂ x n := back x n
  whiskerL₃ := fun {_ _ _} n {_ _ _ _} u => ⟨congrArg (front n) u.down⟩
  whiskerR₃ v n := ⟨congrArg (fun x => back x n) v.down⟩
  whiskerL₂_id n m := Row.ext (zadd n m).symm
  whiskerR₂_id n m := Row.ext (zadd n m).symm
  whiskerL₂_comp := by
    intro _ _ _ n _ _ _ x y
    apply Row.ext
    change zeros n ++ plus x.bits y.bits = plus (zeros n ++ x.bits) (zeros n ++ y.bits)
    rw [plus_append _ _ _ _ rfl,plus_self,show (zeros n).length = n from List.length_replicate]
  whiskerR₂_comp := by
    intro _ _ _ _ _ _ x y n
    apply Row.ext
    change plus x.bits y.bits ++ zeros n = plus (x.bits ++ zeros n) (y.bits ++ zeros n)
    rw [plus_append _ _ _ _ (x.len.trans (y.len.trans y.eq).symm),plus_self,
      show (zeros n).length = n from List.length_replicate]
  whiskerL₃_id := by intros; rfl
  whiskerL₃_vcomp := by intros; rfl
  whiskerL₃_hcomp := by intros; rfl
  whiskerR₃_id := by intros; rfl
  whiskerR₃_vcomp := by intros; rfl
  whiskerR₃_hcomp := by intros; rfl
  id_whiskerL₂ := by intros; apply pad_eq; rfl
  whiskerR_id₂ := by intros; apply pad_eq; exact List.append_nil _
  comp_whiskerL₂ := by
    intro _ _ _ _ x y _ _ u
    apply pad_eq
    change zeros (x+y) ++ u.bits = zeros x ++ (zeros y ++ u.bits)
    rw [zadd,List.append_assoc]
  whiskerR_comp₂ := by
    intro _ _ _ _ _ _ u x y
    apply pad_eq
    change (u.bits ++ zeros x) ++ zeros y = u.bits ++ zeros (x+y)
    rw [zadd,List.append_assoc]
  whisker_mid₂ := by intros; apply pad_eq; exact List.append_assoc _ _ _
  id_whiskerL₃ := by intros; rfl
  whiskerR_id₃ := by intros; rfl
  comp_whiskerL₃ := by intros; rfl
  whiskerR_comp₃ := by intros; rfl
  whisker_mid₃ := by intros; rfl
  inter x y := ⟨inter_eq x y⟩
  interInv x y := ⟨(inter_eq x y).symm⟩
  inter_inv_comp := by intros; rfl
  inter_comp_inv := by intros; rfl
  inter_natural := by intros; rfl
  inter_id_left := by intros; rfl
  inter_id_right := by intros; rfl
  inter_comp_left := by intros; rfl
  inter_comp_right := by intros; rfl
  inter_whiskerL := by intros; rfl
  inter_whiskerR := by intros; rfl
  inter_whiskerMid := by intros; rfl

#print axioms gray


private theorem wt_comp {i j k : Nat} (x : Row j k) (y : Row i j) :
    wt (comp x y).bits = xor (wt x.bits) (wt y.bits) :=
  wt_plus x.bits y.bits (x.len.trans (y.len.trans y.eq).symm)

private theorem cocycle {i j k l : Nat} (x : Row k l) (y : Row j k) (z : Row i j) :
    xor (pairs (comp x y).bits z.bits) (pairs x.bits y.bits) =
    xor (pairs x.bits (comp y z).bits) (pairs y.bits z.bits) := by
  change xor (pairs (plus _ _) _) _ = xor (pairs _ (plus _ _)) _
  rw [pairs_left _ _ _ (x.len.trans (y.len.trans y.eq).symm),
      pairs_right _ _ _ (y.len.trans (z.len.trans z.eq).symm)]
  cases pairs x.bits z.bits <;> cases pairs x.bits y.bits <;> cases pairs y.bits z.bits <;> rfl

private theorem flat {x y : Bool} (h : x = y) :
    (SuperGray.homStrict2Cat.eqToHom₂ (f := ()) (g := ()) h).1 = false := by cases h; rfl

def read : Readout gray () where
  mapObj _ := ()
  mapHom f := wt f.bits
  mapHom2 t := ⟨false,congrArg (fun x => wt x.bits) t.down⟩
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapCompHom x y := ⟨pairs x.bits y.bits,(wt_comp x y).symm⟩
  mapCompInv x y := ⟨pairs x.bits y.bits,wt_comp x y⟩
  mapComp_inv_hom x y := SuperGray.Super3.ext (Bool.xor_self _)
  mapComp_hom_inv x y := SuperGray.Super3.ext (Bool.xor_self _)
  mapComp_natural := by
    intro _ _ _ g h f k v u
    apply SuperGray.Super3.ext
    change xor false (pairs g.bits f.bits) = xor (pairs h.bits k.bits) false
    rw [v.down,u.down,Bool.false_xor,Bool.xor_false]
  mapIdHom n := ⟨false,(wt_z n).symm⟩
  mapIdInv n := ⟨false,wt_z n⟩
  mapId_inv_hom _ := rfl
  mapId_hom_inv _ := rfl
  map_assoc x y z := by
    apply SuperGray.Super3.ext
    change xor false (xor (pairs (comp x y).bits z.bits) (xor (pairs x.bits y.bits) false)) =
      xor (pairs x.bits (comp y z).bits) (xor (xor false (pairs y.bits z.bits))
        (SuperGray.homStrict2Cat.eqToHom₂ (f := ()) (g := ()) _).1)
    rw [flat,Bool.false_xor,Bool.xor_false,Bool.false_xor,Bool.xor_false,cocycle]
  map_leftUnitor := by
    intro i j f
    apply SuperGray.Super3.ext
    change xor false (xor (pairs (zeros j) f.bits) false) =
      (SuperGray.homStrict2Cat.eqToHom₂ (f := ()) (g := ()) _).1
    rw [flat,pairs_zl]; rfl
  map_rightUnitor := by
    intro i j f
    apply SuperGray.Super3.ext
    change xor false (xor (pairs f.bits (zeros i)) false) =
      (SuperGray.homStrict2Cat.eqToHom₂ (f := ()) (g := ()) _).1
    rw [flat,pairs_zr]; rfl

def comparison : KoszulComparison gray () where
  P := read
  padL x u := by
    change wt (zeros x ++ u.cell.bits) = wt u.cell.bits
    rw [wt_append,wt_z,Bool.false_xor]
  padR u x := by
    change wt (u.cell.bits ++ zeros x) = wt u.cell.bits
    rw [wt_append,wt_z,Bool.xor_false]
  square u v := by
    change xor false (pairs (u.cell.bits ++ zeros v.base) (zeros u.base ++ v.cell.bits)) =
      xor (pairs (zeros u.base ++ v.cell.bits) (u.cell.bits ++ zeros v.base))
        (wt u.cell.bits && wt v.cell.bits)
    have h := disjoint_pairs u.cell.bits v.cell.bits
    rw [u.cell.len,v.cell.len] at h
    rw [h.1,h.2]

#print axioms comparison

def row (n : Nat) : Row (n+2) (n+2) :=
  ⟨List.replicate (n+1) true ++ [false], by simp, rfl⟩

private def placed {i : Nat} (f : Row i i) : Loop gray () := ⟨i,f⟩

private theorem bits_eq {i j : Nat} (x : Row i i) (y : Row j j)
    (h : x.bits = y.bits) : placed x = placed y := by
  have e := x.len.symm.trans ((congrArg List.length h).trans y.len)
  subst j
  rw [Row.ext h]

private theorem makeFactors {i j k : Nat} (x : Row i i) (y : Row j j) (z : Row k k)
    (ij : i = j) (ik : i = k) (h : x.bits = plus y.bits z.bits) :
    Factors (placed x) (placed y) (placed z) := by
  subst j k
  rw [bits_eq x (comp y z) h]
  exact Factors.mk (G := gray) (o := ()) (x := i) y z z (invol z)

private theorem splitRow (n : Nat) :
    Factors (placed (row (n+1))) (right (placed (row 0)) (n+1)) (left 1 (placed (row n))) := by
  apply makeFactors (row (n+1)) (back (row 0) (n+1)) (front 1 (row n))
    (by omega) (by omega)
  change true :: (row n).bits =
    xor true false :: plus (zeros (n+2)) (row n).bits
  rw [congrArg zeros (row n).len.symm,lzero]
  rfl

def tower : BlockTower gray () where
  power n := n
  unit := rfl
  mul _ _ := rfl
  block n := placed (row n)
  support _ := rfl
  split := splitRow
  mixed n := ⟨inter_eq (row n) (row 0), rfl⟩

/-- All assumptions hold simultaneously. The two compositor values for
the same pair of disjoint crossing placements are genuinely different. -/
theorem realized :
    comparison.parity tower.cross = true ∧
    phase comparison.P (gray.whiskerR₂ tower.cross.cell tower.cross.base)
      (gray.whiskerL₂ tower.cross.base tower.cross.cell) = true ∧
    phase comparison.P (gray.whiskerL₂ tower.cross.base tower.cross.cell)
      (gray.whiskerR₂ tower.cross.cell tower.cross.base) = false ∧
    tower.cross.cell ≠ (gray.hom () ()).id₁ tower.cross.base ∧
    (gray.hom () ()).comp₁ tower.cross.cell tower.cross.cell =
      (gray.hom () ()).id₁ tower.cross.base ∧
    ∀ m n, tower.power m = tower.power n → m = n := by
  refine ⟨rfl,rfl,rfl,?_,invol _,fun _ _ => powers_injective tower comparison rfl⟩
  intro h
  have q := congrArg Row.bits h
  contradiction


/-- The unreduced tensor-square data are also realizable. -/
def wireData : TensorData gray () where
  P := read
  t _ _ := false
  L x u := ⟨false, by
    rw [Bool.false_xor,Bool.xor_false]
    exact (comparison.padL x u).symm⟩
  R u x := ⟨false, by
    rw [Bool.false_xor,Bool.xor_false]
    exact (comparison.padR u x).symm⟩
  square u v := congrArg (xor (xor false false)) (comparison.square u v)

theorem infinite_witness :
    Nonempty (Matches tower.toSpine wireData) ∧ SharpSquares tower.toSpine ∧
    comparison.parity tower.cross = true ∧
    ∀ m n, tower.power m = tower.power n → m = n := by
  have b : Matches tower.toSpine wireData := ⟨false,rfl⟩
  have sharp : SharpSquares tower.toSpine := by
    intro n
    obtain ⟨e,h⟩ := tower.mixed n
    change Framed hom (gray.inter (tower.block n).cell (tower.block 0).cell)
    rw [h]
    exact ⟨_,_,_,_,hom.id_comp₁ (hom.id₁ _),hom.id_comp₁ (hom.id₁ _),
      (hom.isEqToHom₂_id₂ _).hcomp
        ((hom.isEqToHom₂_eqToHom₂ e).hcomp (hom.isEqToHom₂_id₂ _))⟩
  exact ⟨⟨b⟩,sharp,realized.1,fun _ _ => comparison_injective _ wireData b sharp⟩

#print axioms tower
#print axioms realized
#print axioms infinite_witness
end Wires
end TriDHTT.CransPowers
