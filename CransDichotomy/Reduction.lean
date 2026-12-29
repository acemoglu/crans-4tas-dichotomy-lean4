import CransDichotomy.CransPowers

/-!
# Pulling a braided comparison back from Four

We use the cubical presentation of tensor. A naturality square is given
on each axis, with the interchange relation for crossing the axes.
All target calculations use coordinates in Four.model. A horizontal
arrow there is exactly an equality of colors and a bit. Between parallel
arrows a cell is exactly an equality of bits and a sign. In particular
all target arrows are equivalences and all its cells are invertible.

The underlying pseudofunctor can be highly non-strict. Neither the
tensorator nor the comparison of braidings needs to be an identity.
The finiteness test only uses part of the structure. We separate that
part so the result applies even without the higher coherence laws.
-/

namespace TriDHTT.CransPowers.Reduction

open Four Loop
variable {G : GrayCategory} {o : G.Obj}

abbrev Obj (G : GrayCategory) (o : G.Obj) := G.Hom₁ o o
abbrev Arr {G : GrayCategory} {o : G.Obj} (x y : Obj G o) := G.Hom₂ x y
abbrev FB := Bicategory.ofStrict2Cat (model.hom pt pt)
abbrev MapToFour (G : GrayCategory) (o : G.Obj) :=
  Pseudofunctor (Bicategory.ofStrict2Cat (G.hom o o)) FB

namespace MapToFour
variable (F : MapToFour G o)
abbrev col (x : Obj G o) : Z := (F.mapObj x).1
abbrev bit {x y : Obj G o} (f : Arr x y) : Bool := (F.mapHom f).2
abbrev sign {x y : Obj G o} {f g : Arr x y} (u : G.Hom₃ f g) : Bool := (F.mapHom2 u).2.1
abbrev c {x y z : Obj G o} (g : Arr y z) (f : Arr x y) : Bool := (F.mapCompHom g f).2.1
abbrev i (x : Obj G o) : Bool := (F.mapIdHom x).2.1
def read : Readout G o := detector.P.comp F

/-- Equivalence of every hom category, by full faithfulness and chosen
essential preimages. In Four an isomorphism is exactly a signed cell.
The lift of a color also supplies a biessential preimage (identity bit). -/
structure LocalEquivalence where
  lift : Z → Obj G o
  covers : ∀ z, F.col (lift z) = z
  arrow : ∀ x y, FB.Hom (F.mapObj x) (F.mapObj y) → Arr x y
  iso : ∀ x y f, FB.Hom2 (F.mapHom (arrow x y f)) f
  full : ∀ {x y : Obj G o} {f g : Arr x y},
    FB.Hom2 (F.mapHom f) (F.mapHom g) → G.Hom₃ f g
  section₂ : ∀ {x y : Obj G o} {f g : Arr x y} (v : FB.Hom2 (F.mapHom f) (F.mapHom g)),
    F.mapHom2 (full v) = v
  retract₂ : ∀ {x y : Obj G o} {f g : Arr x y} (u : G.Hom₃ f g),
    full (F.mapHom2 u) = u

/-- Components and naturality cells of the tensor equivalence. -/
structure Tensor where
  colors : ∀ x y, add (F.col x) (F.col y) = F.col (G.comp₁ x y)
  t : Obj G o → Obj G o → Bool
  l : ∀ (x) {y y'} (v : Arr y y'), SuperGray.Super3
    (xor (t x y') (F.bit v)) (xor (F.bit (G.whiskerL₂ x v)) (t x y))
  r : ∀ {x x'} (u : Arr x x') (y), SuperGray.Super3
    (xor (t x' y) (F.bit u)) (xor (F.bit (G.whiskerR₂ u y)) (t x y))

/-- Naturality on the generating interchange of the Gray tensor.
The two paths have different intermediate objects in general. -/
def Tensor.Interchange (T : F.Tensor) : Prop :=
  ∀ {x x' y y' : Obj G o} (u : Arr x x') (v : Arr y y'),
    xor ((T.r u y').1 ^^ (T.l x v).1)
      (F.sign (G.inter u v) ^^ F.c (G.whiskerR₂ u y') (G.whiskerL₂ x v)) =
    xor ((T.l x' v).1 ^^ (T.r u y).1)
      (F.c (G.whiskerL₂ x' v) (G.whiskerR₂ u y) ^^ (F.bit u && F.bit v))

theorem read_c {x y z : Obj G o} (g : Arr y z) (f : Arr x y) :
    (F.read.mapCompHom g f).1 = F.c g f := by
  change xor (F.c g f) false = _
  exact Bool.xor_false _

def pullTensor (T : F.Tensor) (law : T.Interchange F) : TensorData G o where
  P := F.read
  t := T.t
  L x u := T.l x u.cell
  R u x := T.r u.cell x
  square u v := by
    unfold phase
    rw [read_c, read_c]
    exact law u.cell v.cell

end MapToFour


/-- Data on the source. R is an isomorphism. The two hexagon
boundaries agree as arrows, so their comparison cells are identities.
The two naturalities are genuine 4-cells, including for arrows between
different objects. -/
structure Sharp (G : GrayCategory) (o : G.Obj) where
  R : ∀ x y : Obj G o, Arr (G.comp₁ x y) (G.comp₁ y x)
  S : ∀ x y : Obj G o, Arr (G.comp₁ y x) (G.comp₁ x y)
  inv : ∀ x y, (G.hom o o).comp₁ (S x y) (R x y) = (G.hom o o).id₁ _
  rev : ∀ x y, (G.hom o o).comp₁ (R x y) (S x y) = (G.hom o o).id₁ _
  first : ∀ x y z, R (G.comp₁ x y) z =
    (G.hom o o).comp₁ (G.eqToHom₂ (G.assoc₁ z x y))
      ((G.hom o o).comp₁ (G.whiskerR₂ (R x z) y)
        ((G.hom o o).comp₁ (G.eqToHom₂ (G.assoc₁ x z y).symm)
          ((G.hom o o).comp₁ (G.whiskerL₂ x (R y z)) (G.eqToHom₂ (G.assoc₁ x y z)))))
  second : ∀ x y z, R x (G.comp₁ y z) =
    (G.hom o o).comp₁ (G.eqToHom₂ (G.assoc₁ y z x).symm)
      ((G.hom o o).comp₁ (G.whiskerL₂ y (R x z))
        ((G.hom o o).comp₁ (G.eqToHom₂ (G.assoc₁ y x z))
          ((G.hom o o).comp₁ (G.whiskerR₂ (R x y) z) (G.eqToHom₂ (G.assoc₁ x y z).symm))))
  move₁ : ∀ {x x'} (u : Arr x x') y, G.Hom₃
    ((G.hom o o).comp₁ (R x' y) (G.whiskerR₂ u y))
    ((G.hom o o).comp₁ (G.whiskerL₂ y u) (R x y))
  move₂ : ∀ x {y y'} (v : Arr y y'), G.Hom₃
    ((G.hom o o).comp₁ (R x y') (G.whiskerL₂ x v))
    ((G.hom o o).comp₁ (G.whiskerR₂ v x) (R x y))
  mixed : ∀ a b c d, (G.hom o o).IsEqToHom₂ (G.inter (R a c) (R b d))

/-- A tower at a specified generator. -/
structure At (A : Sharp G o) (x : Obj G o) extends BlockTower G o where
  generator : power 1 = x
  diagonal : block 0 = ⟨G.comp₁ x x,A.R x x⟩

namespace MapToFour
variable (F : MapToFour G o) (T : F.Tensor)

local infixr:60 " ⊕ₛ " => Bool.xor
local infixl:70 " ⊗₀ " => G.comp₁

/-- Cubical naturality on both axes. -/
structure Cubical : Prop where
  swap : T.Interchange F
  cellsL : ∀ x {y z} {v w : Arr y z} (f : G.Hom₃ v w),
    (T.l x v).1 ⊕ₛ F.sign (G.whiskerL₃ x f) = F.sign f ⊕ₛ (T.l x w).1
  cellsR : ∀ {x y} {u v : Arr x y} (f : G.Hom₃ u v) z,
    (T.r u z).1 ⊕ₛ F.sign (G.whiskerR₃ f z) = F.sign f ⊕ₛ (T.r v z).1
  idL : ∀ x y, (T.l x ((G.hom o o).id₁ y)).1 = F.i y ⊕ₛ F.i (x ⊗₀ y)
  idR : ∀ x y, (T.r ((G.hom o o).id₁ x) y).1 = F.i x ⊕ₛ F.i (x ⊗₀ y)
  compL : ∀ x {a b d} (g : Arr b d) (f : Arr a b),
    (T.l x ((G.hom o o).comp₁ g f)).1 ⊕ₛ F.c g f =
    (T.l x g).1 ⊕ₛ (T.l x f).1 ⊕ₛ F.c (G.whiskerL₂ x g) (G.whiskerL₂ x f)
  compR : ∀ {a b d} (g : Arr b d) (f : Arr a b) x,
    (T.r ((G.hom o o).comp₁ g f) x).1 ⊕ₛ F.c g f =
    (T.r g x).1 ⊕ₛ (T.r f x).1 ⊕ₛ F.c (G.whiskerR₂ g x) (G.whiskerR₂ f x)

/-- Associativity and unit modifications. Equality transports of objects
are suppressed, using the identity constraint of F at that object.
The product in the pentagon interchanges the two disjoint tensorators. -/
structure Monoidal where
  cube : F.Cubical T
  unit : F.col (G.id₁ o) = zero
  e : Bool
  a : ∀ x y z, SuperGray.Super3 (T.t (x ⊗₀ y) z ⊕ₛ T.t x y)
    (T.t x (y ⊗₀ z) ⊕ₛ T.t y z)
  l : ∀ x, SuperGray.Super3 (T.t (G.id₁ o) x ⊕ₛ e) false
  r : ∀ x, SuperGray.Super3 (T.t x (G.id₁ o) ⊕ₛ e) false
  nat₁ : ∀ {x x'} (u : Arr x x') y z,
    (a x' y z).1 ⊕ₛ (T.r u (y ⊗₀ z)).1 ⊕ₛ (F.bit u && T.t y z) =
    (a x y z).1 ⊕ₛ (T.r u y).1 ⊕ₛ (T.r (G.whiskerR₂ u y) z).1
  nat₂ : ∀ x {y y'} (v : Arr y y') z,
    (a x y' z).1 ⊕ₛ (T.r v z).1 ⊕ₛ (T.l x (G.whiskerR₂ v z)).1 =
    (a x y z).1 ⊕ₛ (T.l x v).1 ⊕ₛ (T.r (G.whiskerL₂ x v) z).1
  nat₃ : ∀ x y {z z'} (w : Arr z z'),
    (a x y z').1 ⊕ₛ (T.l y w).1 ⊕ₛ (T.l x (G.whiskerL₂ y w)).1 =
    (a x y z).1 ⊕ₛ (T.l (x ⊗₀ y) w).1 ⊕ₛ (T.t x y && F.bit w)
  left : ∀ {x y} (u : Arr x y), (l y).1 ⊕ₛ (l x).1 =
    (T.l (G.id₁ o) u).1 ⊕ₛ (e && F.bit u)
  right : ∀ {x y} (u : Arr x y), (r y).1 ⊕ₛ (r x).1 =
    (T.r u (G.id₁ o)).1 ⊕ₛ (F.bit u && e)
  pentagon : ∀ x y z w,
    (a (x ⊗₀ y) z w).1 ⊕ₛ (a x y (z ⊗₀ w)).1 ⊕ₛ (T.t x y && T.t z w) =
    (a x y z).1 ⊕ₛ (a x (y ⊗₀ z) w).1 ⊕ₛ (a y z w).1
  triangle : ∀ x y, (a x (G.id₁ o) y).1 = (r x).1 ⊕ₛ (l y).1
  unitL : ∀ x y, (a (G.id₁ o) x y).1 =
    (l (x ⊗₀ y)).1 ⊕ₛ (l x).1 ⊕ₛ (e && T.t x y)
  unitR : ∀ x y, (a x y (G.id₁ o)).1 =
    (r (x ⊗₀ y)).1 ⊕ₛ (r y).1 ⊕ₛ (T.t x y && e)

/-- Normalized compositor, for splicing two arrows at propositionally
equal objects. The unit phase removes the extra identity at the seam. -/
def seam {x y z w : Obj G o} (g : Arr z w) (f : Arr x y) (h : y = z) : Bool :=
  F.c g ((G.hom o o).comp₁ (G.eqToHom₂ h) f) ⊕ₛ F.i z

/-- In the split diagrams the direct route slides the inner tensorator
past the crossing. The other route uses three reassociations, both
smaller crossing comparisons, two axis cells and one compositor. -/
structure Braided (M : F.Monoidal T) (A : Sharp G o) where
  b : ∀ x y, SuperGray.Super3 (T.t y x ⊕ₛ Four.r (F.col x) (F.col y))
    (F.bit (A.R x y) ⊕ₛ T.t x y)
  unitL : ∀ x, (b (G.id₁ o) x).1 = (M.l x).1 ⊕ₛ (M.r x).1 ⊕ₛ F.i x
  unitR : ∀ x, (b x (G.id₁ o)).1 = (M.l x).1 ⊕ₛ (M.r x).1 ⊕ₛ F.i x
  move₁ : ∀ {x x'} (u : Arr x x') y,
    F.sign (A.move₁ u y) ⊕ₛ F.c (A.R x' y) (G.whiskerR₂ u y) ⊕ₛ
      (T.r u y).1 ⊕ₛ (b x' y).1 =
    Four.p (F.col x) (F.col y) (F.bit u) ⊕ₛ F.c (G.whiskerL₂ y u) (A.R x y) ⊕ₛ
      (T.l y u).1 ⊕ₛ (b x y).1
  move₂ : ∀ x {y y'} (v : Arr y y'),
    F.sign (A.move₂ x v) ⊕ₛ F.c (A.R x y') (G.whiskerL₂ x v) ⊕ₛ
      (T.l x v).1 ⊕ₛ (b x y').1 =
    Four.q (F.col x) (F.col y) (F.bit v) ⊕ₛ F.c (G.whiskerR₂ v x) (A.R x y) ⊕ₛ
      (T.r v x).1 ⊕ₛ (b x y).1
  hex₁ : ∀ x y z,
    (b (x ⊗₀ y) z).1 ⊕ₛ p (add (F.col x) (F.col y)) (F.col z) (T.t x y) =
    H (F.col x) (F.col y) (F.col z) ⊕ₛ (b y z).1 ⊕ₛ (b x z).1 ⊕ₛ
      (M.a x y z).1 ⊕ₛ (M.a x z y).1 ⊕ₛ (M.a z x y).1 ⊕ₛ
      (T.l x (A.R y z)).1 ⊕ₛ (T.r (A.R x z) y).1 ⊕ₛ
      F.seam (G.whiskerR₂ (A.R x z) y) (G.whiskerL₂ x (A.R y z)) (G.assoc₁ x z y).symm
  hex₂ : ∀ x y z,
    (b x (y ⊗₀ z)).1 ⊕ₛ q (F.col x) (add (F.col y) (F.col z)) (T.t y z) =
    J (F.col x) (F.col y) (F.col z) ⊕ₛ (b x y).1 ⊕ₛ (b x z).1 ⊕ₛ
      (M.a x y z).1 ⊕ₛ (M.a y x z).1 ⊕ₛ (M.a y z x).1 ⊕ₛ
      (T.r (A.R x y) z).1 ⊕ₛ (T.l y (A.R x z)).1 ⊕ₛ
      F.seam (G.whiskerL₂ y (A.R x z)) (G.whiskerR₂ (A.R x y) z) (G.assoc₁ y x z)

end MapToFour


structure BraidedBiequivalence (A : Sharp G o) where
  F : MapToFour G o
  equiv : F.LocalEquivalence
  tensor : F.Tensor
  monoidal : F.Monoidal tensor
  braided : F.Braided tensor monoidal A

namespace BraidedBiequivalence
variable {A : Sharp G o} (E : BraidedBiequivalence A)

def pullback : KoszulComparison G o :=
  (E.F.pullTensor E.tensor E.monoidal.cube.swap).reduce

def oddObject := E.equiv.lift one

theorem detects {x} (B : At A x) (odd : E.F.col x = one) :
    E.pullback.parity B.cross = true := by
  have h := (E.braided.b x x).2
  rw [odd, Bool.xor_comm (E.F.bit _)] at h
  unfold Spine.cross
  rw [B.diagonal]
  exact (Bool.xor_right_inj.mp h).symm

theorem injective {x} (B : At A x) (odd : E.F.col x = one)
    {m n} (h : B.power m = B.power n) : m = n :=
  powers_injective B.toBlockTower E.pullback (E.detects B odd) h

theorem no_period (B : At A E.oddObject) {m n} (ne : m ≠ n)
    (h : B.power m = B.power n) : False :=
  ne (E.injective B (E.equiv.covers one) h)

theorem no_periodic_presentation (towers : ∀ x, At A x)
    (periodic : ∀ x, ∃ m n, m ≠ n ∧ (towers x).power m = (towers x).power n) :
    BraidedBiequivalence A → False := by
  intro e
  obtain ⟨m,n,ne,h⟩ := periodic e.oddObject
  exact e.no_period (towers _) ne h

theorem no_finite (towers : ∀ x, At A x) (n : Nat) (code : Obj G o → Fin n)
    (faithful : ∀ x y, code x = code y → x = y) : BraidedBiequivalence A → False := by
  intro e
  let B := towers e.oddObject
  let D := e.F.pullTensor e.tensor e.monoidal.cube.swap
  have d : degree D.P (B.block 0) = true := e.detects B (e.equiv.covers one)
  have b : Matches B.toSpine D := by
    refine ⟨false, ?_⟩
    rw [d]
    exact Bool.xor_comm _ _
  apply no_finite_sharp_lift B.toSpine D b n code (fun _ _ => faithful _ _)
  intro k
  obtain ⟨eq,hs⟩ := B.mixed k
  unfold Framed
  rw [hs]
  let K := G.hom o o
  let j := K.id₁ (G.comp₁ (B.block k).base (B.block 0).base)
  refine ⟨j,j,j,j,K.id_comp₁ j,K.id_comp₁ j,?_⟩
  exact (K.isEqToHom₂_id₂ _).hcomp ((K.isEqToHom₂_eqToHom₂ eq).hcomp (K.isEqToHom₂_id₂ _))

end BraidedBiequivalence

#print axioms BraidedBiequivalence.pullback
#print axioms BraidedBiequivalence.detects
#print axioms BraidedBiequivalence.injective
#print axioms BraidedBiequivalence.no_periodic_presentation
#print axioms BraidedBiequivalence.no_finite


/-! ## A length resolution of Four

Unlike Wires, the resolution has arrows between *all* lengths of
equal color. Labels are linear forms on sequences over F₂. The
crossings only use finite sums of evaluations. Using forms avoids
choosing lengths of representatives modulo trailing zeroes.
-/
namespace Resolution
local infixr:60 " ⊕ₛ " => Bool.xor

private theorem twice (x y : Bool) : (x ⊕ₛ x ⊕ₛ y) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private theorem dist (x y z : Bool) : ((x ⊕ₛ y) && z) = ((x && z) ⊕ₛ (y && z)) := by
  cases z <;> simp

private theorem dist' (x y z : Bool) : (x && (y ⊕ₛ z)) = ((x && y) ⊕ₛ (x && z)) := by
  cases x <;> simp

structure Label where
  run : (Nat → Bool) → Bool
  linear : ∀ f g, run (fun i => f i ⊕ₛ g i) = (run f ⊕ₛ run g)

namespace Label
theorem ext {x y : Label} (h : ∀ f, x.run f = y.run f) : x = y := by
  cases x; cases y
  congr 1
  exact funext h

def nil : Label := ⟨fun _ => false,fun _ _ => rfl⟩
def dot (i : Nat) : Label := ⟨fun f => f i,fun _ _ => rfl⟩
def plus (x y : Label) : Label :=
  ⟨fun f => x.run f ⊕ₛ y.run f, by
    intro f g
    rw [x.linear, y.linear]
    simp only [Bool.xor_assoc, Bool.xor_left_comm]⟩

def sh (n : Nat) (v : Label) : Label :=
  ⟨fun f => v.run (fun i => f (n+i)), fun f g =>
    v.linear (fun i => f (n+i)) (fun i => g (n+i))⟩

def wt (x : Label) := x.run (fun _ => true)
def c (x y : Label) := x.run (fun i => y.run (fun j => decide (j < i)))

theorem van (v : Label) : v.run (fun _ => false) = false := by
  have h := v.linear (fun _ => false) (fun _ => false)
  exact h.trans (Bool.xor_self _)

@[simp] theorem lz (x) : plus nil x = x := ext fun _ => Bool.false_xor _
@[simp] theorem rz (x) : plus x nil = x := ext fun _ => Bool.xor_false _
@[simp] theorem dbl (x) : plus x x = nil := ext fun _ => Bool.xor_self _
theorem comm (x y) : plus x y = plus y x := ext fun _ => Bool.xor_comm _ _
theorem assoc (x y z) : plus (plus x y) z = plus x (plus y z) := ext fun _ => Bool.xor_assoc _ _ _
@[simp] theorem sh0 (x) : sh 0 x = x := by apply ext; simp [sh]
@[simp] theorem shnil (n) : sh n nil = nil := rfl
theorem shadd (n m v) : sh (n+m) v = sh n (sh m v) := by
  apply ext; simp [sh,Nat.add_assoc]
theorem shNat (n m v) : sh (Nat.add n m) v = sh n (sh m v) := shadd n m v
theorem shp (n x y) : sh n (plus x y) = plus (sh n x) (sh n y) := rfl
@[simp] theorem wt0 : wt nil = false := rfl
@[simp] theorem wts (n x) : wt (sh n x) = wt x := rfl
theorem wtp (x y) : wt (plus x y) = (wt x ⊕ₛ wt y) := rfl
@[simp] theorem cz (v) : c nil v = false := rfl
@[simp] theorem zc (v) : c v nil = false := van v
theorem cl (x y z) : c (plus x y) z = (c x z ⊕ₛ c y z) := rfl
theorem cr (x y z) : c x (plus y z) = (c x y ⊕ₛ c x z) :=
  x.linear (fun i => y.run (fun j => decide (j < i))) (fun i => z.run (fun j => decide (j < i)))
@[simp] theorem cs (n x y) : c (sh n x) (sh n y) = c x y := by
  simp [sh,c]

end Label
open Label
structure Arrow (m n : Nat) where
  val : Label
  ok : color m = color n

namespace Arrow
variable {a b d e : Nat}
theorem ext {x y : Arrow a b} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr
def idA (i) : Arrow i i := ⟨nil,rfl⟩
def mul (x : Arrow b d) (y : Arrow a b) : Arrow a d :=
  ⟨plus x.val y.val,y.ok.trans x.ok⟩
def front (n) (x : Arrow a b) : Arrow (n+a) (n+b) :=
  ⟨sh n x.val, by rw [← color_add,← color_add,x.ok]⟩
def back (x : Arrow a b) (n) : Arrow (a+n) (b+n) :=
  ⟨x.val,by rw [← color_add,← color_add,x.ok]⟩
abbrev Cell (x y : Arrow a b) := SuperGray.Super3 (wt x.val) (wt y.val)
def hor {x x' : Arrow b d} {y y' : Arrow a b} (s : Cell x x') (t : Cell y y') :
    Cell (mul x y) (mul x' y') :=
  ⟨s.1 ⊕ₛ t.1 ⊕ₛ c x.val y.val ⊕ₛ c x'.val y'.val,by change (wt x.val ⊕ₛ wt y.val) = (wt x'.val ⊕ₛ wt y'.val); rw [s.2,t.2]⟩


end Arrow
open Arrow

local macro "bits_nf" : tactic => `(tactic|
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, twice, Bool.xor_self,
    Bool.xor_false, Bool.false_xor, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true])

abbrev core : Strict2CatCore where
  Obj := Nat
  Hom := Arrow
  Hom2 := Cell
  id₁ := idA
  comp₁ := mul
  id₂ _ := ⟨false,rfl⟩
  vcomp v u := ⟨v.1 ⊕ₛ u.1,u.2.trans v.2⟩
  id_comp₁ x := Arrow.ext (lz x.val)
  comp₁_id x := Arrow.ext (rz x.val)
  assoc₁ x y z := Arrow.ext (assoc x.val y.val z.val)
  id_vcomp u := SuperGray.Super3.ext (Bool.false_xor _)
  vcomp_id u := SuperGray.Super3.ext (Bool.xor_false _)
  vcomp_assoc u v w := SuperGray.Super3.ext (Bool.xor_assoc _ _ _)
  hcomp := hor
  hcomp_id x y := by apply SuperGray.Super3.ext; simp [hor]
  interchange := by
    intros
    apply SuperGray.Super3.ext
    dsimp only [hor]
    bits_nf

theorem flat {i j : Nat} {x y : Arrow i j} (h : x = y) :
    (core.eqToHom₂ h).1 = false := by cases h; rfl


theorem empty {i j : Nat} (h : i = j) : (core.eqToHom₁ h).val = nil := by cases h; rfl

theorem vs {i j : Nat} {x y z : Arrow i j} (v : Cell y z) (u : Cell x y) :
    (core.vcomp v u).1 = (v.1 ⊕ₛ u.1) := rfl
theorem ids {i j : Nat} (x : Arrow i j) : (core.id₂ x).1 = false := rfl
theorem hs {i j k : Nat} {x y : Arrow j k} {v w : Arrow i j} (s : Cell x y) (t : Cell v w) :
    (core.hcomp s t).1 = (s.1 ⊕ₛ t.1 ⊕ₛ c x.val v.val ⊕ₛ c y.val w.val) := rfl
theorem prodVal {i j k : Nat} (x : Arrow j k) (y : Arrow i j) :
    (core.comp₁ x y).val = plus x.val y.val := rfl
theorem idVal (i : Nat) : (core.id₁ i).val = nil := rfl

local macro "cells_nf" : tactic => `(tactic|
  (apply SuperGray.Super3.ext
   simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL,
     Strict2CatCore.whiskerR, Strict2Cat.eqToHom₁, Strict2Cat.eqToHom₂, vs, ids, hs, prodVal, idVal,
     hor, mul, idA, front, back, ↓flat, ↓empty, wts, wt0, wtp, cl, cr, cz, zc, cs,
     dist, dist', shnil, shp, lz, rz]
   repeat first | erw [flat] | erw [empty]
   try simp only [zc, cz, shnil, lz, rz, shadd, shNat, cs]
   try bits_nf))

set_option maxHeartbeats 1500000

abbrev hom : Strict2Cat where
  toStrict2CatCore := core
  id_hcomp := by intros; cells_nf
  hcomp_id_right := by intros; cells_nf
  hcomp_assoc := by intros; cells_nf

def interchangeSign (m n : Nat) (u v : Label) :=
  (wt u && wt v) ⊕ₛ c u (sh m v) ⊕ₛ c (sh n v) u

abbrev base : GrayCore where
  Obj := Unit
  hom _ _ := hom
  id₁ _ := 0
  comp₁ := Nat.add
  id_comp₁ := Nat.zero_add
  comp₁_id := Nat.add_zero
  assoc₁ := Nat.add_assoc
  whiskerL₂ := fun {_ _ _} n {_ _} f => front n f
  whiskerR₂ f n := back f n
  whiskerL₃ := fun {_ _ _} _ {_ _ _ _} u => u
  whiskerR₃ u _ := u
  whiskerL₂_id _ _ := rfl
  whiskerL₂_comp := by intros; rfl
  whiskerR₂_id _ _ := rfl
  whiskerR₂_comp _ _ _ := rfl
  whiskerL₃_id := by intros; rfl
  whiskerR₃_id := by intros; rfl
  whiskerL₃_vcomp := by intros; rfl
  whiskerR₃_vcomp := by intros; rfl
  whiskerL₃_hcomp := by intros; unfold hom; cells_nf
  whiskerR₃_hcomp := by intros; unfold hom; cells_nf
  id_whiskerL₂ := by
    intros; apply Arrow.ext; simp [hom,Strict2Cat.eqToHom₁,mul,empty,front]
  whiskerR_id₂ := by
    intros; apply Arrow.ext; simp [hom,Strict2Cat.eqToHom₁,mul,idA,back]
  comp_whiskerL₂ := by
    intros; apply Arrow.ext; simp [hom,Strict2Cat.eqToHom₁,mul,empty,front,shadd]
  whiskerR_comp₂ := by
    intros; apply Arrow.ext; simp [hom,Strict2Cat.eqToHom₁,mul,empty,back]
  whisker_mid₂ := by
    intros; apply Arrow.ext; simp [hom,Strict2Cat.eqToHom₁,mul,empty,front,back]
  id_whiskerL₃ := by intros; unfold hom; cells_nf
  whiskerR_id₃ := by intros; unfold hom; cells_nf
  comp_whiskerL₃ := by intros; unfold hom; cells_nf
  whiskerR_comp₃ := by intros; unfold hom; cells_nf
  whisker_mid₃ := by intros; unfold hom; cells_nf

def swap {m n a b : Nat} (u : Arrow m n) (v : Arrow a b) :
    Cell (mul (back u b) (front m v)) (mul (front n v) (back u a)) :=
  ⟨interchangeSign m n u.val v.val,Bool.xor_comm (wt u.val) (wt v.val)⟩

local macro "gray_nf" : tactic => `(tactic|
  (intros
   simp only [GrayCore.interSrc, GrayCore.interTgt, GrayCore.eqToHom₂, base, hom,
     swap, interchangeSign, shadd, shNat]
   cells_nf))

abbrev gray : GrayCategory where
  toGrayCore := base
  inter u v := swap u v
  interInv u v := ⟨(swap u v).1,(swap u v).2.symm⟩
  inter_inv_comp _ _ := SuperGray.Super3.ext (Bool.xor_self _)
  inter_comp_inv _ _ := SuperGray.Super3.ext (Bool.xor_self _)
  inter_natural := by
    intro _ _ _ _ _ _ _ u u' v v' s t
    have hs : wt u.val = wt u'.val := s.2
    have ht : wt v.val = wt v'.val := t.2
    gray_nf
    simp only [hs,ht]
  inter_id_left := by gray_nf
  inter_id_right := by gray_nf
  inter_comp_left := by gray_nf
  inter_comp_right := by gray_nf
  inter_whiskerL := by gray_nf
  inter_whiskerR := by gray_nf
  inter_whiskerMid := by gray_nf

#print axioms gray

/-! Crossing an m by n rectangle. The elementary crossing at (i,j)
is placed at offset i+j. -/

def stretch (x : Label) : Nat → Label
  | 0 => nil
  | n+1 => plus (stretch x n) (sh n x)

theorem stretch_add (x : Label) (n k : Nat) :
    stretch x (n+k) = plus (stretch x n) (sh n (stretch x k)) := by
  induction k with
  | zero => simp [stretch]
  | succ k ih =>
    rw [Nat.add_succ,stretch,ih,stretch.eq_2 x k,shp,shadd,assoc]

theorem stretch_plus (x y : Label) (n : Nat) :
    stretch (plus x y) n = plus (stretch x n) (stretch y n) := by
  induction n with
  | zero => simp [stretch]
  | succ n ih =>
    rw [stretch,ih,shp,stretch.eq_2 x n,stretch.eq_2 y n]
    apply Label.ext
    intro f
    dsimp only [plus]
    bits_nf

theorem stretch_sh (x : Label) (k n : Nat) :
    stretch (sh k x) n = sh k (stretch x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stretch,ih,stretch.eq_2 x n,shp,← shadd,← shadd,Nat.add_comm k n]

def grid (m n : Nat) := stretch (stretch (dot 0) n) m

theorem split₁ (m n k : Nat) :
    grid (m+n) k = plus (grid m k) (sh m (grid n k)) := stretch_add _ _ _

theorem split₂ (m n k : Nat) :
    grid m (n+k) = plus (sh n (grid m k)) (grid m n) := by
  unfold grid
  rw [stretch_add,stretch_plus,stretch_sh,comm]

@[simp] theorem stretch_nil (n) : stretch nil n = nil := by
  induction n <;> simp_all [stretch]
@[simp] theorem grid₀ (n) : grid 0 n = nil := rfl
@[simp] theorem grid₀' (m) : grid m 0 = nil := stretch_nil _
theorem grid11 : grid 1 1 = dot 0 := by simp [grid,stretch]
theorem bitGrid (m n) : wt (grid m n) = Four.r (color m) (color n) := by
  have line (k) : wt (grid 1 k) = (color k).1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [split₂,wtp,wts,grid11,ih,Bool.xor_comm]
      rfl
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [split₁,wtp,wts,ih,line,← color_add,(finite_diagrams.boundaries _ _ _).1]
    simp [Four.r,color,one,zero,add]


def Below (x : Label) (n : Nat) : Prop :=
  ∀ f g, (∀ i, i < n → f i = g i) → x.run f = x.run g

theorem bounded (x : Label) (k n : Nat) (h : Below x k) :
    Below (stretch x n) (n+k-1) := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro f g e
    change ( (stretch x n).run f ⊕ₛ x.run (fun i => f (n+i))) =
      ((stretch x n).run g ⊕ₛ x.run (fun i => g (n+i)))
    rw [ih f g (fun i hi => e i (by omega))]
    exact congrArg _ (h _ _ (fun i hi => e (n+i) (by omega)))

theorem gridBound (m n) : Below (grid m n) (m+n-1) := by
  have h : Below (stretch (dot 0) n) n := by
    simpa using bounded (dot 0) 1 n (fun f g e => e 0 (by decide))
  exact bounded _ n m h

theorem apart {x : Label} {k} (h : Below x k) (y : Label) :
    c x (sh k y) = false ∧ c (sh k y) x = (wt x && wt y) := by
  constructor
  · refine (h _ (fun _ => false) ?_).trans (van x)
    intro i hi
    change y.run (fun j => decide (k+j < i)) = false
    have a : ∀ j, ¬ k+j < i := by omega
    simp [a,van]
  · have e (i : Nat) : x.run (fun j => decide (j < k+i)) = wt x := by
      apply h
      intro j hj
      exact decide_eq_true (by omega)
    change y.run (fun i => x.run (fun j => decide (j < k+i))) = _
    simp only [e]
    cases wt x <;> simp [van,wt]

theorem separatedGrid (m n) (y : Label) :
    interchangeSign (m+n) (n+m) (grid m n) y = false := by
  have b : Below (grid m n) (m+n) :=
    fun f g e => gridBound m n f g (fun i hi => e i (by omega))
  unfold interchangeSign
  rw [Nat.add_comm n m,(apart b y).1,(apart b y).2]
  bits_nf


def h (m n k : Nat) := H (color m) (color n) (color k) ⊕ₛ c (grid m k) (sh m (grid n k))
def j (m n k : Nat) := c (sh n (grid m k)) (grid m n)

theorem second (m n k l) : (j m n (k+l) ⊕ₛ j m k l) =
    (j m (n+k) l ⊕ₛ j m n k) := by
  unfold j
  rw [split₂ m k l,split₂ m n k,shp,shadd,cl,cr,cs]
  bits_nf

theorem mixed (m n k l) :
    (h m n (k+l) ⊕ₛ j m k l ⊕ₛ j n k l) =
    (j (m+n) k l ⊕ₛ h m n k ⊕ₛ h m n l) := by
  have carry := finite_diagrams.mixed (color m) (color n) (color k) (color l)
  simp only [J,Bool.false_xor,Bool.xor_false,color_add,← bitGrid] at carry
  have far : Below (grid m k) (m+k) :=
    fun f g e => gridBound m k f g (fun i hi => e i (by omega))
  obtain ⟨a,b⟩ := apart far (grid n l)
  unfold h j
  rw [carry,split₂ m k l,split₂ n k l,split₁ m n l,split₁ m n k,shp,shp,
    ← shadd m k,← shadd k m,Nat.add_comm k m]
  simp only [cl,cr,a,b]
  simp only [shadd,cs]
  rw [← shadd m k,Nat.add_comm m k,shadd k m,cs k]
  bits_nf

def beta (m : Nat) : Nat → Bool
  | 0 => false
  | n+1 => beta m n ⊕ₛ j m n 1

theorem beta₂ (m n k) :
    beta m (n+k) = (beta m n ⊕ₛ beta m k ⊕ₛ j m n k) := by
  induction k with
  | zero => simp [beta,j]
  | succ k ih =>
    rw [Nat.add_succ,beta,ih,beta.eq_2 m k]
    have t := second m n k 1
    rw [Bool.xor_assoc (beta m k) (j m k 1),
      Bool.xor_comm (j m k 1),t]
    bits_nf

theorem beta₁ (m n k) :
    beta (m+n) k = (beta n k ⊕ₛ beta m k ⊕ₛ h m n k) := by
  induction k with
  | zero => simp [h,H,color,zero,beta]
  | succ k ih =>
    have t := mixed m n k 1
    have e : h m n 1 = false := by
      have bd : Below (grid m 1) m := by simpa using gridBound m 1
      unfold h
      rw [(apart bd _).1]
      simp [H,color,one,zero,add]
    rw [e,Bool.xor_false] at t
    have s : h m n (k+1) = (j (m+n) k 1 ⊕ₛ h m n k ⊕ₛ j m k 1 ⊕ₛ j n k 1) := by
      rw [← Bool.xor_assoc (j (m+n) k 1),← t]
      bits_nf
    rw [beta,ih,beta.eq_2 n k,beta.eq_2 m k,s]
    bits_nf


/-! ## The weak map and its local equivalences -/

theorem fourExt {x y : FB.Obj} {u v : FB.Hom x y} {s t : FB.Hom2 u v}
    (e : s.2.1 = t.2.1) : s = t := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (SuperGray.Super3.ext e)

theorem targetFlat {x y : FB.Obj} {u v : FB.Hom x y} (e : u = v) :
    ((model.hom pt pt).eqToHom₂ e).2.1 = false := by cases e; rfl

def project : MapToFour gray () where
  mapObj n := obj (color n)
  mapHom u := ⟨⟨u.ok⟩,wt u.val⟩
  mapHom2 t := ⟨(),t⟩
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapCompHom x y := ⟨(),⟨c x.val y.val,rfl⟩⟩
  mapCompInv x y := ⟨(),⟨c x.val y.val,rfl⟩⟩
  mapComp_inv_hom x y := fourExt (Bool.xor_self _)
  mapComp_hom_inv x y := fourExt (Bool.xor_self _)
  mapComp_natural := by
    intro _ _ _ x x' y y' s t
    apply fourExt
    change ((s.1 ⊕ₛ t.1 ⊕ₛ c x.val y.val ⊕ₛ c x'.val y'.val) ⊕ₛ c x.val y.val) =
      (c x'.val y'.val ⊕ₛ s.1 ⊕ₛ t.1)
    bits_nf
  mapIdHom _ := ⟨(),⟨false,rfl⟩⟩
  mapIdInv _ := ⟨(),⟨false,rfl⟩⟩
  mapId_inv_hom _ := rfl
  mapId_hom_inv _ := rfl
  map_assoc x y z := by
    apply fourExt
    change ((core.eqToHom₂ _).1 ⊕ₛ c (plus x.val y.val) z.val ⊕ₛ (c x.val y.val ⊕ₛ false)) =
      (c x.val (plus y.val z.val) ⊕ₛ (false ⊕ₛ c y.val z.val) ⊕ₛ
        ((model.hom pt pt).eqToHom₂ _).2.1)
    erw [flat,targetFlat,cl,cr]
    bits_nf
  map_leftUnitor := by
    intro _ _ x
    apply fourExt
    change ((core.eqToHom₂ _).1 ⊕ₛ c nil x.val ⊕ₛ false) =
      ((model.hom pt pt).eqToHom₂ _).2.1
    erw [flat,targetFlat]
    rfl
  map_rightUnitor := by
    intro _ _ x
    apply fourExt
    change ((core.eqToHom₂ _).1 ⊕ₛ c x.val nil ⊕ₛ false) =
      ((model.hom pt pt).eqToHom₂ _).2.1
    erw [flat,targetFlat,zc]
    rfl

def represent : Z → Nat
  | (false,false) => 0
  | (true,false) => 1
  | (false,true) => 2
  | (true,true) => 3

def localEquiv : project.LocalEquivalence where
  lift := represent
  covers z := by rcases z with ⟨a,b⟩; cases a <;> cases b <;> rfl
  arrow _ _ u := ⟨if u.2 then dot 0 else nil,u.1.down⟩
  iso _ _ u := ⟨(),⟨false,by
    change wt (if u.2 then dot 0 else nil) = u.2
    cases u.2 <;> rfl⟩⟩
  full t := t.2
  section₂ _ := rfl
  retract₂ _ := rfl

#print axioms project
#print axioms localEquiv


def tensor : project.Tensor where
  colors := color_add
  t _ _ := false
  l := fun _ {_ _} v => ⟨false,(Bool.false_xor (wt v.val)).trans (Bool.xor_false _).symm⟩
  r u _ := ⟨false,(Bool.false_xor (wt u.val)).trans (Bool.xor_false _).symm⟩

theorem cube : project.Cubical tensor where
  swap := by
    intro x y _ _ u v
    change (false ⊕ₛ interchangeSign x y u.val v.val ⊕ₛ c u.val (sh x v.val)) =
      (false ⊕ₛ c (sh y v.val) u.val ⊕ₛ (wt u.val && wt v.val))
    unfold interchangeSign
    bits_nf
  cellsL := by intros; exact Bool.xor_comm false _
  cellsR := by intros; exact Bool.xor_comm false _
  idL _ _ := rfl
  idR _ _ := rfl
  compL := by
    intro x _ _ _ g f
    change (false ⊕ₛ c g.val f.val) = (false ⊕ₛ false ⊕ₛ c (sh x g.val) (sh x f.val))
    simp only [cs,Bool.false_xor]
  compR := by
    intro _ _ _ g f x
    exact (Bool.false_xor _).symm

def monoidal : project.Monoidal tensor where
  cube := cube
  unit := rfl
  e := false
  a _ _ _ := ⟨false,rfl⟩
  l _ := ⟨false,rfl⟩
  r _ := ⟨false,rfl⟩
  nat₁ := by
    intro _ _ u y z
    change (false ⊕ₛ false ⊕ₛ (wt u.val && false)) = false
    simp
  nat₂ := by intros; rfl
  nat₃ := by intros; rfl
  left := by intros; rfl
  right := by
    intro _ _ u
    change false = (false ⊕ₛ (wt u.val && false))
    simp
  pentagon := by intros; rfl
  triangle := by intros; rfl
  unitL := by intros; rfl
  unitR := by intros; rfl

def cross (x y : Nat) : Arrow (x+y) (y+x) :=
  ⟨grid x y,congrArg color (Nat.add_comm x y)⟩

def slide₁ {x x' : Nat} (u : Arrow x x') (y : Nat) :
    Cell (mul (cross x' y) (back u y)) (mul (front y u) (cross x y)) :=
  ⟨p (color x) (color y) (wt u.val) ⊕ₛ beta x y ⊕ₛ beta x' y ⊕ₛ
    c (grid x' y) u.val ⊕ₛ c (sh y u.val) (grid x y), by
    change (wt (grid x' y) ⊕ₛ wt u.val) = (wt u.val ⊕ₛ wt (grid x y))
    rw [bitGrid,bitGrid,u.ok,Bool.xor_comm]⟩

def slide₂ (x : Nat) {y y' : Nat} (v : Arrow y y') :
    Cell (mul (cross x y') (front x v)) (mul (back v x) (cross x y)) :=
  ⟨q (color x) (color y) (wt v.val) ⊕ₛ beta x y ⊕ₛ beta x y' ⊕ₛ
    c (grid x y') (sh x v.val) ⊕ₛ c v.val (grid x y), by
    change (wt (grid x y') ⊕ₛ wt v.val) = (wt v.val ⊕ₛ wt (grid x y))
    rw [bitGrid,bitGrid,v.ok,Bool.xor_comm]⟩


theorem sharpSwap (a b d e : Nat) :
    hom.IsEqToHom₂ (swap (cross a d) (cross b e)) := by
  have eq : mul (back (cross a d) (e+b)) (front (a+d) (cross b e)) =
      mul (front (d+a) (cross b e)) (back (cross a d) (b+e)) := by
    apply Arrow.ext
    change plus (grid a d) (sh (a+d) (grid b e)) = plus (sh (d+a) (grid b e)) (grid a d)
    rw [Nat.add_comm d a,comm]
  refine ⟨eq,SuperGray.Super3.ext ?_⟩
  exact (separatedGrid a d (grid b e)).trans (flat eq).symm

def sharp : Sharp gray () where
  R := cross
  S x y := ⟨grid x y,congrArg color (Nat.add_comm y x)⟩
  inv _ _ := Arrow.ext (dbl _)
  rev _ _ := Arrow.ext (dbl _)
  first x y z := by
    apply Arrow.ext
    change grid (x+y) z = plus (core.eqToHom₁ _).val
      (plus (grid x z) (plus (core.eqToHom₁ _).val
        (plus (sh x (grid y z)) (core.eqToHom₁ _).val)))
    simp only [empty,lz,rz,split₁]
  second x y z := by
    apply Arrow.ext
    change grid x (y+z) = plus (core.eqToHom₁ _).val
      (plus (sh y (grid x z)) (plus (core.eqToHom₁ _).val
        (plus (grid x y) (core.eqToHom₁ _).val)))
    simp only [empty,lz,rz,split₂]
  move₁ u y := slide₁ u y
  move₂ := fun x {_ _} v => slide₂ x v
  mixed := sharpSwap

theorem seamVal {i j k l : Nat} (g : Arrow k l) (f : Arrow i j) (e : j = k) :
    project.seam g f e = c g.val f.val := by
  change (c g.val (plus (core.eqToHom₁ e).val f.val) ⊕ₛ false) = _
  rw [empty,lz,Bool.xor_false]

theorem betaZero (n) : beta 0 n = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [beta,ih,j]

def braided : project.Braided tensor monoidal sharp where
  b x y := ⟨beta x y,by
    change (false ⊕ₛ Four.r (color x) (color y)) = (wt (grid x y) ⊕ₛ false)
    rw [bitGrid,Bool.false_xor,Bool.xor_false]⟩
  unitL x := betaZero x
  unitR _ := rfl
  move₁ := by
    intro x x' u y
    change ((slide₁ u y).1 ⊕ₛ c (grid x' y) u.val ⊕ₛ false ⊕ₛ beta x' y) =
      (p (color x) (color y) (wt u.val) ⊕ₛ c (sh y u.val) (grid x y) ⊕ₛ false ⊕ₛ beta x y)
    dsimp only [slide₁]
    bits_nf
  move₂ := by
    intro x y y' v
    change ((slide₂ x v).1 ⊕ₛ c (grid x y') (sh x v.val) ⊕ₛ false ⊕ₛ beta x y') =
      (q (color x) (color y) (wt v.val) ⊕ₛ c v.val (grid x y) ⊕ₛ false ⊕ₛ beta x y)
    dsimp only [slide₂]
    bits_nf
  hex₁ x y z := by
    erw [seamVal]
    change (beta (x+y) z ⊕ₛ p (add (color x) (color y)) (color z) false) =
      (H (color x) (color y) (color z) ⊕ₛ beta y z ⊕ₛ beta x z ⊕ₛ
        false ⊕ₛ false ⊕ₛ false ⊕ₛ false ⊕ₛ false ⊕ₛ c (grid x z) (sh x (grid y z)))
    rw [beta₁]
    unfold h p
    bits_nf
  hex₂ x y z := by
    erw [seamVal]
    change (beta x (y+z) ⊕ₛ q (color x) (add (color y) (color z)) false) =
      (false ⊕ₛ beta x y ⊕ₛ beta x z ⊕ₛ
        false ⊕ₛ false ⊕ₛ false ⊕ₛ false ⊕ₛ false ⊕ₛ j x y z)
    rw [beta₂]
    unfold q
    bits_nf

def equivalence : BraidedBiequivalence sharp :=
  ⟨project,localEquiv,tensor,monoidal,braided⟩

#print axioms sharp
#print axioms equivalence


def placed (m : Nat) (x : Label) : Loop gray () := ⟨m,⟨x,rfl⟩⟩

theorem factor {i j k : Nat} {x y z : Label} (ij : i = j) (ik : i = k)
    (hx : x = plus y z) : Factors (placed i x) (placed j y) (placed k z) := by
  subst j k x
  exact Factors.mk (G := gray) (o := ()) (x := i) ⟨y,rfl⟩ ⟨z,rfl⟩ ⟨z,rfl⟩ (Arrow.ext (dbl z))

theorem clean (m n a : Nat) (y : Label) :
    Clean (placed (m+n) (grid m n)) (placed a y) := by
  let u : Arrow (m+n) (m+n) := ⟨grid m n,rfl⟩
  let v : Arrow a a := ⟨y,rfl⟩
  have eq : mul (back u a) (front (m+n) v) = mul (front (m+n) v) (back u a) :=
    Arrow.ext (comm _ _)
  refine ⟨eq,SuperGray.Super3.ext ?_⟩
  have t := separatedGrid m n y
  rw [Nat.add_comm n m] at t
  exact t.trans (flat eq).symm

def towers (x : Nat) : At sharp x where
  power n := x*n
  generator := Nat.mul_one _
  unit := Nat.mul_zero _
  mul m n := (Nat.mul_add x m n).symm
  block n := placed (x*(n+1)+x) (grid (x*(n+1)) x)
  diagonal := by
    change placed (x*1+x) (grid (x*1) x) = placed (x+x) (grid x x)
    rw [Nat.mul_one]
  support n := (Nat.mul_succ x (n+1)).symm
  mixed n := clean _ _ _ _
  split n := by
    change Factors (placed (x*(n+2)+x) (grid (x*(n+2)) x))
      (placed (x*1+x+x*(n+1)) (grid (x*1) x))
      (placed (x*1+(x*(n+1)+x)) (sh (x*1) (grid (x*(n+1)) x)))
    rw [Nat.mul_one, Nat.mul_succ x (n+1)]
    apply factor (by omega) (by omega)
    rw [Nat.add_comm (x*(n+1)) x,split₁]

theorem infinite :
    (∀ {m n}, (towers 1).power m = (towers 1).power n → m = n) ∧
    equivalence.pullback.parity (towers 1).cross = true ∧
    (∃ u : Arrow 0 4, project.bit u = false) ∧
    (∃ f g : Arrow 4 4, project.c g f ≠ project.c f g) ∧
    (∃ u v : Arrow 0 0, project.sign (gray.inter (a := ()) (b := ()) (c := ()) u v) = true) := by
  refine ⟨fun h => equivalence.injective (towers 1) rfl h,
    equivalence.detects (towers 1) rfl,⟨⟨nil,rfl⟩,rfl⟩,?_,?_⟩
  · exact ⟨⟨dot 0,rfl⟩,⟨dot 2,rfl⟩,by decide⟩
  · exact ⟨⟨dot 0,rfl⟩,⟨dot 0,rfl⟩,rfl⟩

#print axioms towers
#print axioms infinite


/-! ## Source coherence in faithful coordinates

These coordinates remove the compositor at both ends of a path.
For example, on two steps x then y the boundary correction is c(y,x).
The cocycle law makes this independent of association. It telescopes
on vertical pasting and hor gives horizontal additivity. Thus the
coordinates can also be used when the top and bottom words differ.
No braiding comparison beta is included in this change of coordinates.
-/

def coord {a b : Nat} {f g : Arrow a b} (s : Cell f g) (top bottom : Bool) :=
  s.1 ⊕ₛ top ⊕ₛ bottom

theorem reflects {a b : Nat} {f g : Arrow a b} {s t : Cell f g} {u v : Bool}
    (e : coord s u v = coord t u v) : s = t :=
  SuperGray.Super3.ext (Bool.xor_left_inj.mp e)

theorem along {a b : Nat} {f g k : Arrow a b} (t : Cell g k) (s : Cell f g) (i j l : Bool) :
    coord (hom.vcomp t s) i l = (coord t j l ⊕ₛ coord s i j) := by
  change ((t.1 ⊕ₛ s.1) ⊕ₛ i ⊕ₛ l) = _
  unfold coord
  bits_nf

theorem across {a b d : Nat} {x y : Arrow b d} {u v : Arrow a b}
    (s : Cell x y) (t : Cell u v) (i j k l : Bool) :
    coord (hor s t) (i ⊕ₛ k ⊕ₛ c x.val u.val) (j ⊕ₛ l ⊕ₛ c y.val v.val) =
    (coord s i j ⊕ₛ coord t k l) := by
  unfold coord hor
  bits_nf

theorem coordSwap {a b d e : Nat} (u : Arrow a b) (v : Arrow d e) :
    coord (swap u v) (c u.val (sh a v.val)) (c (sh b v.val) u.val) =
      (wt u.val && wt v.val) := by
  unfold coord swap interchangeSign
  bits_nf

def P {x x'} (u : Arrow x x') (y : Nat) :=
  coord (slide₁ u y) (c (grid x' y) u.val) (c (sh y u.val) (grid x y))
def Q (x : Nat) {y y'} (v : Arrow y y') :=
  coord (slide₂ x v) (c (grid x y') (sh x v.val)) (c v.val (grid x y))

/-- Both split cells are strict, so only the compositor of the
two-step boundary remains. -/
def D (x y z : Nat) := c (grid x z) (sh x (grid y z))
def K (x y z : Nat) := c (sh y (grid x z)) (grid x y)

theorem evalP {x x'} (u : Arrow x x') (y : Nat) :
    P u y = (p (color x) (color y) (wt u.val) ⊕ₛ beta x y ⊕ₛ beta x' y) := by
  unfold P coord slide₁
  bits_nf

theorem evalQ (x : Nat) {y y'} (v : Arrow y y') :
    Q x v = (q (color x) (color y) (wt v.val) ⊕ₛ beta x y ⊕ₛ beta x y') := by
  unfold Q coord slide₂
  bits_nf

theorem evalD (x y z) :
    D x y z = (H (color x) (color y) (color z) ⊕ₛ beta (x+y) z ⊕ₛ beta y z ⊕ₛ beta x z) := by
  rw [beta₁]
  unfold D h
  bits_nf

theorem evalK (x y z) :
    K x y z = (beta x (y+z) ⊕ₛ beta x y ⊕ₛ beta x z) := by
  rw [beta₂]
  unfold K j
  bits_nf

theorem natural {x x' x'' y y' : Nat} (f : Arrow x x') (g : Arrow x' x'')
    (v : Arrow y y') :
    P (idA x) y = false ∧ Q y (idA x) = false ∧
    P (mul g f) y = (P g y ⊕ₛ P f y) ∧
    Q y (mul g f) = (Q y g ⊕ₛ Q y f) ∧
    (P f y ⊕ₛ Q x' v ⊕ₛ (wt f.val && wt v.val)) =
      (Q x v ⊕ₛ P f y' ⊕ₛ (wt v.val && wt f.val)) := by
  simp only [evalP,evalQ,p,q,idA,wt0,mul,wtp,dist',← f.ok,← v.ok,
    Bool.and_comm (wt v.val) (wt f.val)]
  repeat' first | constructor | bits_nf

theorem naturalCell {x x' : Nat} {f g : Arrow x x'} (t : Cell f g) (y : Nat) :
    (t.1 ⊕ₛ P f y) = (P g y ⊕ₛ t.1) ∧ (t.1 ⊕ₛ Q y f) = (Q y g ⊕ₛ t.1) := by
  have eq : wt f.val = wt g.val := t.2
  simp only [evalP,evalQ,eq]
  constructor <;> exact Bool.xor_comm _ _

/-- Naturality of both strict hexagons on all three generating axes. -/
theorem splitNatural {x x' : Nat} (u : Arrow x x') (y z : Nat) :
    (P (back u y) z ⊕ₛ D x y z ⊕ₛ D x' y z) = (P u z ⊕ₛ (wt u.val && wt (grid y z))) ∧
    (P (front y u) z ⊕ₛ D y x z ⊕ₛ D y x' z) = (P u z ⊕ₛ (wt (grid y z) && wt u.val)) ∧
    (Q (y+z) u ⊕ₛ D y z x ⊕ₛ D y z x') = (Q y u ⊕ₛ Q z u) ∧
    (Q z (back u y) ⊕ₛ K z x y ⊕ₛ K z x' y) = (Q z u ⊕ₛ (wt u.val && wt (grid z y))) ∧
    (Q z (front y u) ⊕ₛ K z y x ⊕ₛ K z y x') = (Q z u ⊕ₛ (wt (grid z y) && wt u.val)) ∧
    (P u (y+z) ⊕ₛ K x y z ⊕ₛ K x' y z) = (P u y ⊕ₛ P u z) := by
  simp only [evalP,evalQ,evalD,evalK,bitGrid,front,back,wts,← color_add,
    ← u.ok,p,q,Four.r,add,dist,dist',Bool.and_comm (wt u.val)]
  repeat' first | constructor | bits_nf

theorem blocks (a b d e : Nat) :
    (D a b e ⊕ₛ D (a+b) d e) = (D b d e ⊕ₛ D a (b+d) e) ∧
    (K a b d ⊕ₛ K a (b+d) e) = (K a d e ⊕ₛ K a b (d+e)) ∧
    (D a b (d+e) ⊕ₛ K a d e ⊕ₛ K b d e) =
      (K (a+b) d e ⊕ₛ D a b d ⊕ₛ D a b e ⊕ₛ (wt (grid a d) && wt (grid b e))) := by
  constructor
  · unfold D
    rw [split₁,split₁,shp,cl,cr,shadd,cs]
    bits_nf
  constructor
  · exact (Bool.xor_comm _ _).trans ((second a b d e).symm.trans (Bool.xor_comm _ _))
  · have h₀ := finite_diagrams.mixed (color a) (color b) (color d) (color e)
    simp only [J,Bool.false_xor,Bool.xor_false,color_add,← bitGrid] at h₀
    simp only [evalD,evalK,h₀]
    bits_nf

theorem incubator (x y z : Nat) :
    (D x y z ⊕ₛ P (cross x y) z ⊕ₛ D y x z) =
      (K x y z ⊕ₛ Q x (cross y z) ⊕ₛ K x z y) := by
  have t := finite_diagrams.incubator (color x) (color y) (color z)
  simp only [J,Bool.false_xor,Bool.xor_false,color_add] at t
  simp only [evalD,evalP,evalK,evalQ,cross,bitGrid]
  rw [← t]
  bits_nf

#print axioms reflects
#print axioms natural
#print axioms naturalCell
#print axioms splitNatural
#print axioms blocks
#print axioms incubator


theorem units {m n : Nat} (u : Arrow m n) :
    (cross m 0).val = nil ∧ (cross 0 m).val = nil ∧
    (slide₁ u 0).1 = false ∧ (slide₂ 0 u).1 = false := by
  simp [cross,slide₁,slide₂,betaZero,beta,p,q,Four.r,color,zero]

theorem strictSplits (x y z : Nat) :
    coord (hom.eqToHom₂ (sharp.first x y z)) false (D x y z) = D x y z ∧
    coord (hom.eqToHom₂ (sharp.second x y z)) false (K x y z) = K x y z := by
  unfold coord
  erw [flat,flat]
  simp

#print axioms units
#print axioms strictSplits
#print axioms coordSwap
#print axioms across
#print axioms along

/-- On the actual odd self-crossing both separated composites have
identical boundaries and strictly trivial interchange. Their two
compositor phases are opposite. -/
theorem odd_square :
    let B := towers 1
    let u := B.cross
    let f := gray.whiskerR₂ u.cell u.base
    let g := gray.whiskerL₂ u.base u.cell
    Clean u u ∧ equivalence.pullback.parity u = true ∧
    phase equivalence.pullback.P f g = false ∧
    phase equivalence.pullback.P g f = true := by
  refine ⟨(towers 1).mixed 0,equivalence.detects (towers 1) rfl,?_,?_⟩
  · rfl
  · rfl

/-- A single witness of the complete reduction, with the generator
selected by the local equivalence itself. -/
theorem infinite_presentation :
    ∃ E : BraidedBiequivalence sharp, E.oddObject = 1 ∧
      E.pullback.parity (towers E.oddObject).cross = true ∧
      ∀ m n, (towers E.oddObject).power m = (towers E.oddObject).power n → m = n :=
  ⟨equivalence,rfl,equivalence.detects (towers _) (equivalence.equiv.covers one),
    fun _ _ e => equivalence.injective (towers _) (equivalence.equiv.covers one) e⟩

#print axioms odd_square
#print axioms infinite_presentation
end Resolution

/-! ## Consequences of local equivalence -/

namespace MapToFour
variable {F : MapToFour G o} (L : F.LocalEquivalence)

def invert {x y : FB.Obj} {u v : FB.Hom x y} (s : FB.Hom2 u v) : FB.Iso2 u v where
  hom := s
  inv := ⟨(),⟨s.2.1,s.2.2.symm⟩⟩
  inv_hom := Resolution.fourExt (Bool.xor_self _)
  hom_inv := Resolution.fourExt (Bool.xor_self _)

def localIso (x y : Obj G o) (u : FB.Hom (F.mapObj x) (F.mapObj y)) :
    FB.Iso2 (F.mapHom (L.arrow x y u)) u := invert (L.iso x y u)

include L in
theorem onObjects (y : FB.Obj) : F.mapObj (L.lift y.1) = y := by
  apply Sigma.ext
  · exact L.covers _
  · exact heq_of_eq rfl

include L in
theorem faithful {x y : Obj G o} {u v : Arr x y} {s t : G.Hom₃ u v}
    (e : F.mapHom2 s = F.mapHom2 t) : s = t :=
  (L.retract₂ s).symm.trans ((congrArg L.full e).trans (L.retract₂ t))

/-- In particular both source slide cells have actual inverses. -/
def cellIso {x y : Obj G o} {u v : Arr x y} (s : G.Hom₃ u v) :
    (Bicategory.ofStrict2Cat (G.hom o o)).Iso2 u v where
  hom := s
  inv := L.full (invert (F.mapHom2 s)).inv
  inv_hom := by
    apply faithful L
    rw [F.map_vcomp,L.section₂,F.map_id₂]
    exact (invert (F.mapHom2 s)).inv_hom
  hom_inv := by
    apply faithful L
    rw [F.map_vcomp,L.section₂,F.map_id₂]
    exact (invert (F.mapHom2 s)).hom_inv

end MapToFour

/-- Original Wires has thin top homs. It cannot even supply the
local equivalence of an underlying pseudofunctor. -/
theorem no_original_wires (F : MapToFour Wires.gray ()) : F.LocalEquivalence → False := by
  intro L
  let u := Wires.Row.ident 0
  let s : FB.Hom2 (F.mapHom u) (F.mapHom u) := ⟨(),⟨false,rfl⟩⟩
  let t : FB.Hom2 (F.mapHom u) (F.mapHom u) := ⟨(),⟨true,rfl⟩⟩
  have eq : L.full s = L.full t := by
    change (L.full s : PLift (u = u)) = L.full t
    exact Subsingleton.elim _ _
  have neq : s = t := (L.section₂ s).symm.trans ((congrArg F.mapHom2 eq).trans (L.section₂ t))
  exact Bool.false_ne_true (congrArg (fun a => a.2.1) neq)

#print axioms MapToFour.localIso
#print axioms MapToFour.onObjects
#print axioms MapToFour.cellIso
#print axioms no_original_wires
end TriDHTT.CransPowers.Reduction
