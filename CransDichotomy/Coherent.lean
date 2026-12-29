import CransDichotomy.CyclicFamily

/-!
# A sign obstruction for cyclic braided Gray monoids

The existing Bridge records stop at move_interchange and b_move₂.
Here we test the additional diagrams in faithful sign coordinates.
Compare Bourke–Lobbia, arXiv:2610.31448, Example 4.12 and Appendix A.
No identification with a general theory of weak 4-categories is assumed.
-/
namespace TriDHTT.CransPowers.Coherent
open CyclicFamily Bridge Four
set_option autoImplicit false

/-- Test the actual cells, with all four arguments the generator. -/
theorem actual_mixed_fails (k : Nat) (hk : 0 < k) :
    let B := CyclicEven k hk
    let x : Fin (2*k) := ⟨1, by omega⟩
    let s := B.tensor x x
    let h := (B.hex₁ x x x).hom.val
    let j := (B.hex₂ x x x).hom.val
    let t := (B.inter (B.R x x) (B.R x x)).val
    xor (B.hex₁ x x s).hom.val (xor j j) ≠
      xor (B.hex₂ s x x).hom.val (xor h (xor h t)) := by
  exact Bool.false_ne_true
#print axioms actual_mixed_fails

private theorem low (n : Nat) : (color n).1 = decide (n%2 = 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change xor (color n).1 true = _
    rw [ih]
    by_cases e : n%2 = 1
    · rw [decide_eq_true e,decide_eq_false (show ¬ (n+1)%2 = 1 by omega)]; rfl
    · rw [decide_eq_false e,decide_eq_true (show (n+1)%2 = 1 by omega)]; rfl

private theorem period (n : Nat) : color (n%4) = color n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 4
    · rw [Nat.mod_eq_of_lt hn]
    have e := ih (n-4) (by omega)
    rw [show n%4 = (n-4)%4 by omega,e]
    exact (add_zero _).symm.trans ((color_add (n-4) 4).trans (congrArg color (by omega)))

/-- No normalization or unit conditions are required here. -/
def MixedOnly (k : Nat) (hk : 0 < k) : Prop :=
  let B := CyclicEven k hk
  ∃ h j : Fin (2*k) → Fin (2*k) → Fin (2*k) → Bool,
    ∀ a b c d,
      xor (h a b (B.tensor c d)) (xor (j a c d) (j b c d)) =
      xor (j (B.tensor a b) c d) (xor (h a b c) (xor (h a b d)
        (B.inter (B.R a c) (B.R b d)).val))

theorem mixed_criterion (k : Nat) (hk : 0 < k) : MixedOnly k hk ↔ k%2 = 0 := by
  constructor
  · rintro ⟨h,j,t⟩
    by_cases e : k%2 = 0
    · exact e
    let B := CyclicEven k hk
    let x : Fin (2*k) := ⟨k,by omega⟩
    let z : Fin (2*k) := ⟨0,by omega⟩
    have xx : B.tensor x x = z := by
      apply Fin.ext
      change (k+k) % (2*k) = 0
      rw [← Nat.two_mul,Nat.mod_self]
    have zz : B.tensor z z = z := rfl
    have a := t x x x x
    have b := t x x z z
    have c := t z z x x
    have d := t z z z z
    have odd : decide (k%2 = 1) = true := decide_eq_true (by omega)
    have o : (B.inter (B.R x x) (B.R x x)).val = true := by
      change ((decide (k%2 = 1) && decide (k%2 = 1)) &&
        (decide (k%2 = 1) && decide (k%2 = 1))) = true
      rw [odd]; rfl
    have m : (B.inter (B.R x z) (B.R x z)).val = false := by
      change ((decide (k%2 = 1) && false) && (decide (k%2 = 1) && false)) = false
      simp
    have n : (B.inter (B.R z x) (B.R z x)).val = false := rfl
    have l : (B.inter (B.R z z) (B.R z z)).val = false := rfl
    erw [o,xx] at a
    erw [m,xx,zz] at b
    erw [n,xx,zz] at c
    erw [l,zz] at d
    simp only [Bool.xor_false, Bool.xor_self] at b c d
    have same : h x x z = j z x x := b.trans (d.symm.trans c)
    rw [same,Bool.xor_self,← Bool.xor_assoc (h x x x),Bool.xor_self] at a
    cases s : j z x x <;> rw [s] at a <;> contradiction
  · intro even
    let B := CyclicEven k hk
    let f := fun x : Fin (2*k) => color x.val
    have addf (a b : Fin (2*k)) : f (B.tensor a b) = add (f a) (f b) := by
      change color ((a.val+b.val)%(2*k)) = add (color a.val) (color b.val)
      have dvd : 4 ∣ 2*k := ⟨k/2, by omega⟩
      rw [color_add, ← period ((a.val+b.val)%(2*k)), Nat.mod_mod_of_dvd _ dvd,period]
    refine ⟨fun a b c => H (f a) (f b) (f c),fun _ _ _ => false,?_⟩
    · intro a b c d
      have t := finite_diagrams.mixed (f a) (f b) (f c) (f d)
      rw [← addf c d] at t
      unfold r at t
      simp only [f,low] at t
      exact t
#print axioms mixed_criterion


/-! ## Changing signs of invertible cells

An involutive central action lets us reuse the original cubical equations
without copying their pastings. A change of sign on a naturality square
must be additive and the two changes must agree around a rectangle.
-/
local infixr:60 " ⊕ₛ " => Bool.xor

private theorem cancel (x y : Bool) : (x ⊕ₛ x ⊕ₛ y) = y := by
  rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

local macro "signs" : tactic => `(tactic|
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, cancel, Bool.xor_self,
    Bool.xor_false, Bool.false_xor, Bool.and_false, Bool.false_and])

structure Action (M : GrayMonoid) where
  act : ∀ {x y} {f g : M.Hom x y}, Bool → M.Hom2 f g → M.Hom2 f g
  zero : ∀ {x y} {f g : M.Hom x y} (s : M.Hom2 f g), act false s = s
  twice : ∀ {x y} {f g : M.Hom x y} (p q) (s : M.Hom2 f g),
    act p (act q s) = act (p ⊕ₛ q) s
  vl : ∀ {x y} {f g h : M.Hom x y} (p) (s : M.Hom2 g h) (t : M.Hom2 f g),
    M.vcomp (act p s) t = act p (M.vcomp s t)
  vr : ∀ {x y} {f g h : M.Hom x y} (p) (s : M.Hom2 g h) (t : M.Hom2 f g),
    M.vcomp s (act p t) = act p (M.vcomp s t)
  wl : ∀ {x y z} (g : M.Hom y z) {f h : M.Hom x y} (p) (t : M.Hom2 f h),
    M.whiskerL₁ g (act p t) = act p (M.whiskerL₁ g t)
  wr : ∀ {x y z} {g h : M.Hom y z} (p) (s : M.Hom2 g h) (f : M.Hom x y),
    M.whiskerR₁ (act p s) f = act p (M.whiskerR₁ s f)

def Action.iso {M : GrayMonoid} (C : Action M) {x y} {f g : M.Hom x y}
    (p : Bool) (s : M.homBicat.Iso2 f g) : M.homBicat.Iso2 f g where
  hom := C.act p s.hom
  inv := C.act p s.inv
  inv_hom := by
    change M.vcomp _ _ = _
    rw [C.vl,C.vr,C.twice,Bool.xor_self,C.zero]
    exact s.inv_hom
  hom_inv := by
    change M.vcomp _ _ = _
    rw [C.vl,C.vr,C.twice,Bool.xor_self,C.zero]
    exact s.hom_inv

structure Change (M : GrayMonoid) where
  l : ∀ {x x'}, M.Hom x x' → M.Obj → Bool
  r : M.Obj → ∀ {y y'}, M.Hom y y' → Bool
  lcell : ∀ {x x'} {u v : M.Hom x x'}, M.Hom2 u v → ∀ y, l u y = l v y
  rcell : ∀ x {y y'} {u v : M.Hom y y'}, M.Hom2 u v → r x u = r x v
  lid : ∀ x y, l (M.id₁ x) y = false
  rid : ∀ x y, r x (M.id₁ y) = false
  lcomp : ∀ {x y z} (g : M.Hom y z) (f : M.Hom x y) w,
    l (M.comp₁ g f) w = (l f w ⊕ₛ l g w)
  rcomp : ∀ w {x y z} (g : M.Hom y z) (f : M.Hom x y),
    r w (M.comp₁ g f) = (r w f ⊕ₛ r w g)
  square : ∀ {x x' y y'} (u : M.Hom x x') (v : M.Hom y y'),
    (l u y ⊕ₛ r x' v) = (r x v ⊕ₛ l u y')

def rephase (A : BraidedGrayMonoid) (C : Action A.toGrayMonoid)
    (s : Change A.toGrayMonoid) (h j : A.Obj → A.Obj → A.Obj → Bool) :
    BraidedGrayMonoid := { A with
  move₁ := fun u y => C.iso (s.l u y) (A.move₁ u y)
  move₂ := fun x {_ _} v => C.iso (s.r x v) (A.move₂ x v)
  hex₁ := fun x y z => C.iso (h x y z) (A.hex₁ x y z)
  hex₂ := fun x y z => C.iso (j x y z) (A.hex₂ x y z)
  move₁_nat2 := by
    intro _ _ _ _ t y
    simp only [Action.iso,C.vr,C.vl,A.move₁_nat2,s.lcell t]
  move₂_nat2 := by
    intro x _ _ _ _ t
    simp only [Action.iso,C.vr,C.vl,A.move₂_nat2,s.rcell x t]
  move₁_id := by
    intro x y
    simp only [Action.iso,s.lid,C.zero]
    exact A.move₁_id x y
  move₂_id := by
    intro x y
    simp only [Action.iso,s.rid,C.zero]
    exact A.move₂_id x y
  move₁_comp := by
    intros
    simp only [Action.iso,C.wl,C.wr,C.vl,C.vr,C.twice,s.lcomp,A.move₁_comp]
  move₂_comp := by
    intros
    simp only [Action.iso,C.wl,C.wr,C.vl,C.vr,C.twice,s.rcomp,A.move₂_comp]
  move_interchange := by
    intros
    simp only [Action.iso,C.wl,C.wr,C.vl,C.vr,C.twice,s.square,A.move_interchange] }



/-- Changing the braiding comparison by b gives a coboundary on slides.
All tensor, unit, associator and underlying biequivalence data are retained. -/
def rephaseMap {A B : BraidedGrayMonoid}
    (E : StandardBraidedMonoidalBiequiv A B)
    (C : Action A.toGrayMonoid) (D : Action B.toGrayMonoid)
    (s : Change A.toGrayMonoid) (t : Change B.toGrayMonoid)
    (h j : B.Obj → B.Obj → B.Obj → Bool) (b : A.Obj → A.Obj → Bool)
    (pres : ∀ {x y} {f g : A.Hom x y} p (v : A.Hom2 f g),
      E.F.mapHom2 (C.act p v) = D.act p (E.F.mapHom2 v))
    (l : ∀ {x x'} (u : A.Hom x x') y,
      (s.l u y ⊕ₛ b x' y) = (b x y ⊕ₛ t.l (E.F.mapHom u) (E.F.mapObj y)))
    (r : ∀ x {y y'} (v : A.Hom y y'),
      (s.r x v ⊕ₛ b x y') = (b x y ⊕ₛ t.r (E.F.mapObj x) (E.F.mapHom v))) :
    StandardBraidedMonoidalBiequiv (rephase A C s (fun _ _ _ => false) (fun _ _ _ => false))
      (rephase B D t h j) :=
  { E with
    b := fun x y => D.iso (b x y) (E.b x y)
    b_move₁ := by
      intros
      simp only [rephase,Action.iso,StandardBraidedMonoidalBiequiv.F] at pres l ⊢
      simp only [pres,D.wl,D.wr,D.vl,D.vr,D.twice]
      erw [l,E.b_move₁]
    b_move₂ := by
      intros
      simp only [rephase,Action.iso,StandardBraidedMonoidalBiequiv.F] at pres r ⊢
      simp only [pres,D.wl,D.wr,D.vl,D.vr,D.twice]
      erw [r,E.b_move₂] }

structure Grading (M : GrayMonoid) where
  col : M.Obj → Z
  bit : ∀ {x y}, M.Hom x y → Bool
  same : ∀ {x y} (_ : M.Hom x y), col x = col y
  cell : ∀ {x y} {u v : M.Hom x y}, M.Hom2 u v → bit u = bit v
  id : ∀ x, bit (M.id₁ x) = false
  comp : ∀ {x y z} (g : M.Hom y z) (f : M.Hom x y),
    bit (M.comp₁ g f) = (bit g ⊕ₛ bit f)

private theorem distribute (x y z : Bool) : (x && (y ⊕ₛ z)) = ((x && y) ⊕ₛ (x && z)) := by
  cases x <;> simp

def Grading.delta {M : GrayMonoid} (W : Grading M) (b : M.Obj → M.Obj → Bool) :
    Change M where
  l {x x'} u y := p (W.col x) (W.col y) (W.bit u) ⊕ₛ b x y ⊕ₛ b x' y
  r x {y y'} v := q (W.col x) (W.col y) (W.bit v) ⊕ₛ b x y ⊕ₛ b x y'
  lcell := by intros; rename_i t y; rw [W.cell t]
  rcell := by intros; rename_i t; rw [W.cell t]
  lid := by intros; unfold p; signs <;> simp [W.id]
  rid := by intros; unfold q; signs <;> simp [W.id]
  lcomp := by
    intro _ _ _ g f w
    unfold p
    rw [W.comp,distribute,← W.same f]
    signs
  rcomp := by
    intro w _ _ _ g f
    unfold q
    rw [W.comp,distribute,← W.same f]
    signs
  square := by
    intro _ _ _ _ u v
    rw [← W.same u,← W.same v]
    signs



/-! ## The corrected target and resolution -/
open Reduction.Resolution
variable (k : Nat) (hk : 0 < k)
local notation "T" => CyclicEven k hk
local notation "S" => InfiniteRes k hk
local notation "E₀" => infiniteResBiequiv k hk

def paintTarget : Action (T).toGrayMonoid where
  act a t := ⟨a ⊕ₛ t.1,t.2⟩
  zero t := SuperGray.Super3.ext (Bool.false_xor t.1)
  twice a b t := SuperGray.Super3.ext (Bool.xor_assoc a b t.1).symm
  vl a s t := SuperGray.Super3.ext (Bool.xor_assoc a s.1 t.1)
  vr a s t := SuperGray.Super3.ext (Bool.xor_left_comm s.1 a t.1)
  wl := by intros; apply SuperGray.Super3.ext; exact Bool.xor_left_comm false _ _
  wr a s _ := SuperGray.Super3.ext (Bool.xor_assoc a s.1 false)

def paintSource : Action (S).toGrayMonoid where
  act a t := ⟨a ⊕ₛ t.1,t.2⟩
  zero t := SuperGray.Super3.ext (Bool.false_xor t.1)
  twice a b t := SuperGray.Super3.ext (Bool.xor_assoc a b t.1).symm
  vl a s t := SuperGray.Super3.ext (Bool.xor_assoc a s.1 t.1)
  vr a s t := SuperGray.Super3.ext (Bool.xor_left_comm s.1 a t.1)
  wl := by
    intro _ _ _ _ _ _ a s
    apply SuperGray.Super3.ext
    have aux (d : Bool) :
        (false ⊕ₛ (a ⊕ₛ s.1) ⊕ₛ d) = (a ⊕ₛ false ⊕ₛ s.1 ⊕ₛ d) := by signs
    exact aux _
  wr a s _ := SuperGray.Super3.ext (Bool.xor_assoc a s.1 _)

def modFour (x : Fin (2*k)) := color x.val

theorem descend (even : k%2 = 0) (n : Nat) :
    color (n % (2*k)) = color n := by
  have dvd : 4 ∣ 2*k := ⟨k/2,by omega⟩
  rw [← period (n % (2*k)), Nat.mod_mod_of_dvd _ dvd,period]

theorem tensorColor (even : k%2 = 0) (x y : Fin (2*k)) :
    modFour k ((T).tensor x y) = add (modFour k x) (modFour k y) := by
  change color ((x.val+y.val)%(2*k)) = add (color x.val) (color y.val)
  rw [descend k even,color_add]

def targetGrade : Grading (T).toGrayMonoid where
  col := modFour k
  bit u := u.1
  same u := congrArg (modFour k) u.2
  cell t := t.2
  id _ := rfl
  comp _ _ := rfl

theorem objectColor (even : k%2 = 0) (x : Nat) :
    modFour k ((E₀).F.mapObj x) = color x := descend k even x

def sourceGrade (even : k%2 = 0) : Grading (S).toGrayMonoid where
  col := color
  bit u := ((E₀).F.mapHom u).1
  same := by
    intro x y u
    exact (objectColor k hk even x).symm.trans
      ((congrArg (modFour k) ((E₀).F.mapHom u).2).trans (objectColor k hk even y))
  cell t := t.2
  id _ := rfl
  comp _ _ := rfl



def target : BraidedGrayMonoid :=
  rephase T (paintTarget k hk) ((targetGrade k hk).delta (fun _ _ => false))
    (fun a b c => H (modFour k a) (modFour k b) (modFour k c))
    (fun _ _ _ => false)

def source (even : k%2 = 0) : StandardCrans4Tas where
  toBraidedGrayMonoid := rephase (S).toBraidedGrayMonoid (paintSource k hk)
    ((sourceGrade k hk even).delta beta) (fun _ _ _ => false) (fun _ _ _ => false)
  first_strict := (S).first_strict
  second_strict := (S).second_strict
  hex₁_strict x y z := ((paintSource k hk).zero _).trans ((S).hex₁_strict x y z)
  hex₂_strict x y z := ((paintSource k hk).zero _).trans ((S).hex₂_strict x y z)
  mixed_sharp := (S).mixed_sharp

def comparison (even : k%2 = 0) :
    StandardBraidedMonoidalBiequiv (source k hk even).toBraidedGrayMonoid (target k hk) :=
  rephaseMap E₀ (paintSource k hk) (paintTarget k hk)
    ((sourceGrade k hk even).delta beta) ((targetGrade k hk).delta (fun _ _ => false))
    (fun a b c => H (modFour k a) (modFour k b) (modFour k c))
    (fun _ _ _ => false) beta (by intros; rfl)
    (by
      intro x x' u y
      change ((p (color x) (color y) ((E₀).F.mapHom u).1 ⊕ₛ beta x y ⊕ₛ beta x' y) ⊕ₛ beta x' y) =
        (beta x y ⊕ₛ p (modFour k ((E₀).F.mapObj x)) (modFour k ((E₀).F.mapObj y))
          ((E₀).F.mapHom u).1 ⊕ₛ false ⊕ₛ false)
      erw [objectColor k hk even x, objectColor k hk even y]
      signs)
    (by
      intro x y y' v
      change ((q (color x) (color y) ((E₀).F.mapHom v).1 ⊕ₛ beta x y ⊕ₛ beta x y') ⊕ₛ beta x y') =
        (beta x y ⊕ₛ q (modFour k ((E₀).F.mapObj x)) (modFour k ((E₀).F.mapObj y))
          ((E₀).F.mapHom v).1 ⊕ₛ false ⊕ₛ false)
      erw [objectColor k hk even x, objectColor k hk even y]
      signs)

#print axioms target
#print axioms source
#print axioms comparison



/-! ## Coordinate tests for the diagrams absent from Bridge

All equations are about the given cells. To read a cell between words,
apply the pseudofunctor, adding the compositor on each two-step boundary.
In the hexagons one boundary has one step. Rebracketing the object in
the middle uses equality transport. A normalized readout has no phase
on identities. -/
namespace Check
abbrev Read (A : BraidedGrayMonoid) := Readout A.G A.o

def slideL (A : BraidedGrayMonoid) (F : Read A) {x x'} (u : A.Hom x x') y :=
  (F.mapHom2 (A.move₁ u y).hom).1 ⊕ₛ
  (F.mapCompHom (A.R x' y) (A.whiskerR u y)).1 ⊕ₛ
  (F.mapCompHom (A.whiskerL y u) (A.R x y)).1

def slideR (A : BraidedGrayMonoid) (F : Read A) x {y y'} (v : A.Hom y y') :=
  (F.mapHom2 (A.move₂ x v).hom).1 ⊕ₛ
  (F.mapCompHom (A.R x y') (A.whiskerL x v)).1 ⊕ₛ
  (F.mapCompHom (A.whiskerR v x) (A.R x y)).1

def splitL (A : BraidedGrayMonoid) (F : Read A) (x y z : A.Obj) :=
  (F.mapHom2 (A.hex₁ x y z).hom).1 ⊕ₛ
  (F.mapCompHom (A.whiskerR (A.R x z) y)
    (A.comp₁ (A.eqToHom₁ (A.G.assoc₁ x z y).symm) (A.whiskerL x (A.R y z)))).1

def splitR (A : BraidedGrayMonoid) (F : Read A) (x y z : A.Obj) :=
  (F.mapHom2 (A.hex₂ x y z).hom).1 ⊕ₛ
  (F.mapCompHom (A.whiskerL y (A.R x z))
    (A.comp₁ (A.eqToHom₁ (A.G.assoc₁ y x z)) (A.whiskerR (A.R x y) z))).1

/-- Check the color readout on all arrows, including changes of length.
The swap field identifies the actual interchange in these coordinates. -/
structure Coordinates (A : BraidedGrayMonoid) (F : Read A) : Prop where
  faithful : ∀ {x y} {u v : A.Hom x y} {s t : A.Hom2 u v},
    (F.mapHom2 s).1 = (F.mapHom2 t).1 → s = t
  normal : ∀ x, (F.mapIdHom x).1 = false
  left : ∀ x {y z} (f : A.Hom y z), F.mapHom (A.whiskerL x f) = F.mapHom f
  right : ∀ {y z} (f : A.Hom y z) x, F.mapHom (A.whiskerR f x) = F.mapHom f
  wl : ∀ x {y z} {f g : A.Hom y z} (v : A.Hom2 f g),
    (F.mapHom2 (A.whiskerL2 x v)).1 = (F.mapHom2 v).1
  wr : ∀ {y z} {f g : A.Hom y z} (v : A.Hom2 f g) x,
    (F.mapHom2 (A.whiskerR2 v x)).1 = (F.mapHom2 v).1
  cl : ∀ x {a b c} (g : A.Hom b c) (f : A.Hom a b),
    (F.mapCompHom (A.whiskerL x g) (A.whiskerL x f)).1 = (F.mapCompHom g f).1
  cr : ∀ {a b c} (g : A.Hom b c) (f : A.Hom a b) x,
    (F.mapCompHom (A.whiskerR g x) (A.whiskerR f x)).1 = (F.mapCompHom g f).1
  swap : ∀ {x x' y y'} (u : A.Hom x x') (v : A.Hom y y'),
    ((F.mapHom2 (A.inter u v)).1 ⊕ₛ (F.mapCompHom (A.whiskerR u y') (A.whiskerL x v)).1 ⊕ₛ
      (F.mapCompHom (A.whiskerL x' v) (A.whiskerR u y)).1) = (F.mapHom u && F.mapHom v)

section
variable (A : BraidedGrayMonoid) (F : Read A)
local notation "L₁" => slideL A F
local notation "L₂" => slideR A F
local notation "D₁" => splitL A F
local notation "D₂" => splitR A F
local infixl:70 " ⋆₀ " => A.tensor

/-- In addition to the move axioms of A. All six axes, both
associativities, the mixed four-object diagram, units and incubator. -/
structure Laws : Prop extends Coordinates A F where
  slideUnit : ∀ {x y} (u : A.Hom x y), L₁ u A.unit = false ∧ L₂ A.unit u = false
  splitUnit : ∀ x y, D₁ A.unit x y = false ∧ D₁ x A.unit y = false ∧
    D₁ x y A.unit = false ∧ D₂ A.unit x y = false ∧ D₂ x A.unit y = false ∧
    D₂ x y A.unit = false
  axes : ∀ {x x'} (u : A.Hom x x') y z,
    (L₁ (A.whiskerR u y) z ⊕ₛ D₁ x y z ⊕ₛ D₁ x' y z) =
      (L₁ u z ⊕ₛ (F.mapHom u && F.mapHom (A.R y z))) ∧
    (L₁ (A.whiskerL y u) z ⊕ₛ D₁ y x z ⊕ₛ D₁ y x' z) =
      (L₁ u z ⊕ₛ (F.mapHom (A.R y z) && F.mapHom u)) ∧
    (L₂ (y ⋆₀ z) u ⊕ₛ D₁ y z x ⊕ₛ D₁ y z x') = (L₂ y u ⊕ₛ L₂ z u) ∧
    (L₂ z (A.whiskerR u y) ⊕ₛ D₂ z x y ⊕ₛ D₂ z x' y) =
      (L₂ z u ⊕ₛ (F.mapHom u && F.mapHom (A.R z y))) ∧
    (L₂ z (A.whiskerL y u) ⊕ₛ D₂ z y x ⊕ₛ D₂ z y x') =
      (L₂ z u ⊕ₛ (F.mapHom (A.R z y) && F.mapHom u)) ∧
    (L₁ u (y ⋆₀ z) ⊕ₛ D₂ x y z ⊕ₛ D₂ x' y z) = (L₁ u y ⊕ₛ L₁ u z)
  blocks : ∀ a b c d,
    (D₁ a b d ⊕ₛ D₁ (a ⋆₀ b) c d) = (D₁ b c d ⊕ₛ D₁ a (b ⋆₀ c) d) ∧
    (D₂ a b c ⊕ₛ D₂ a (b ⋆₀ c) d) = (D₂ a c d ⊕ₛ D₂ a b (c ⋆₀ d)) ∧
    (D₁ a b (c ⋆₀ d) ⊕ₛ D₂ a c d ⊕ₛ D₂ b c d) =
      (D₂ (a ⋆₀ b) c d ⊕ₛ D₁ a b c ⊕ₛ D₁ a b d ⊕ₛ (F.mapHom (A.R a c) && F.mapHom (A.R b d)))
  braid : ∀ x y z,
    (D₁ x y z ⊕ₛ L₁ (A.R x y) z ⊕ₛ D₁ y x z) =
      (D₂ x y z ⊕ₛ L₂ x (A.R y z) ⊕ₛ D₂ x z y)
end
end Check



open Check General
abbrev targetRead : Read (target k hk) := (cyclicEvenKoszul k hk).P
local notation "B₀" => target k hk
local notation "F₀" => targetRead k hk

theorem targetCoords : Coordinates B₀ F₀ where
  faithful := by intros; apply SuperGray.Super3.ext; assumption
  normal := by intros; rfl
  left := by intros; rfl
  right := by intros; rfl
  wl := by intros; rfl
  wr := by intros; rfl
  cl := by intros; rfl
  cr := by intros; rfl
  swap := by
    intro _ _ _ _ u v
    change ((u.1 && v.1) ⊕ₛ false ⊕ₛ false) = (u.1 && v.1)
    simp

theorem targetR (x y : (B₀).Obj) :
    (F₀).mapHom ((B₀).R x y) = Four.r (modFour k x) (modFour k y) := by
  unfold Four.r modFour
  rw [low,low]; rfl

theorem targetL {x x' : (B₀).Obj} (u : (B₀).Hom x x') (y : (B₀).Obj) :
    slideL B₀ F₀ u y = p (modFour k x) (modFour k y) ((F₀).mapHom u) := by
  change (((p (modFour k x) (modFour k y) u.1 ⊕ₛ false ⊕ₛ false) ⊕ₛ false) ⊕ₛ
    false ⊕ₛ false) = p (modFour k x) (modFour k y) u.1
  simp

theorem targetQ (x : (B₀).Obj) {y y' : (B₀).Obj} (v : (B₀).Hom y y') :
    slideR B₀ F₀ x v = q (modFour k x) (modFour k y) ((F₀).mapHom v) := by
  change (((q (modFour k x) (modFour k y) v.1 ⊕ₛ false ⊕ₛ false) ⊕ₛ false) ⊕ₛ
    false ⊕ₛ false) = q (modFour k x) (modFour k y) v.1
  simp

theorem targetD (x y z : (B₀).Obj) :
    splitL B₀ F₀ x y z = H (modFour k x) (modFour k y) (modFour k z) := by
  change ((H (modFour k x) (modFour k y) (modFour k z) ⊕ₛ false) ⊕ₛ false) = _
  simp

theorem targetK (x y z : (B₀).Obj) :
    splitR B₀ F₀ x y z = J (modFour k x) (modFour k y) (modFour k z) := rfl

theorem targetLaws (even : k%2 = 0) : Laws B₀ F₀ where
  toCoordinates := targetCoords k hk
  slideUnit := by
    intro x y u
    rw [targetL,targetQ]
    change p _ zero _ = false ∧ q zero _ _ = false
    simp [p,q,Four.r,zero]
  splitUnit := by
    intro x y
    simp only [targetD,targetK]
    have e : modFour k (B₀).unit = zero := rfl
    rw [e]
    simp [H,J,zero]
  axes := by
    intro x x' u y z
    have same : modFour k x' = modFour k x := congrArg (modFour k) u.2.symm
    have sum (a b : (B₀).Obj) : modFour k ((B₀).tensor a b) =
        add (modFour k a) (modFour k b) := tensorColor k hk even a b
    simp only [targetL,targetQ,targetD,targetK,targetR,(targetCoords k hk).left,
      (targetCoords k hk).right,sum,same,Bool.xor_self,Bool.xor_false]
    have t := finite_diagrams.splitNat
    exact ⟨(t _ _ _ _).1,(t _ _ _ _).2.1,(t _ _ _ _).2.2.1,
      (t _ _ _ _).2.2.2.1,(t _ _ _ _).2.2.2.2.1,(t _ _ _ _).2.2.2.2.2⟩
  blocks := by
    intro a b c d
    have sum (x y : (B₀).Obj) : modFour k ((B₀).tensor x y) =
        add (modFour k x) (modFour k y) := tensorColor k hk even x y
    simp only [targetD,targetK,targetR,sum]
    exact ⟨finite_diagrams.first _ _ _ _,finite_diagrams.second _ _ _ _,
      finite_diagrams.mixed _ _ _ _⟩
  braid := by
    intro x y z
    have sum (a b : (B₀).Obj) : modFour k ((B₀).tensor a b) =
        add (modFour k a) (modFour k b) := tensorColor k hk even a b
    simp only [targetD,targetK,targetL,targetQ,targetR,sum]
    exact finite_diagrams.incubator _ _ _

#print axioms targetLaws



/-! For 4 | 2k every length-changing arrow has a well-defined image
in the length resolution of Four. The label is unchanged. -/
variable (even : k%2 = 0)
local notation "A₀" => source k hk even
local notation "E₁" => comparison k hk even

abbrev sourceRead : Read (A₀).toBraidedGrayMonoid :=
  (pullbackGeneral E₁ (cyclicEvenKoszul k hk)).P
local notation "F₁" => sourceRead k hk even
local notation "A₁" => StandardCrans4Tas.toBraidedGrayMonoid (source k hk even)

def shadow {x y : Nat} (u : (A₀).Hom x y) : Arrow x y :=
  ⟨by cases u; assumption,(sourceGrade k hk even).same u⟩

theorem compSign {x y z : Nat} (g : (A₀).Hom y z) (f : (A₀).Hom x y) :
    ((F₁).mapCompHom g f).1 =
      Label.c (shadow k hk even g).val (shadow k hk even f).val := by
  exact Bool.xor_false _

theorem sourceCoords : Coordinates A₁ F₁ where
  faithful := by intros; apply SuperGray.Super3.ext; assumption
  normal := by intros; rfl
  left := by intros; rfl
  right := by intros; rfl
  wl := by intros; rfl
  wr := by intros; rfl
  cl := by
    intro n _ _ _ g f
    erw [compSign k hk even,compSign k hk even g f]
    exact Label.cs n _ _
  cr := by intros; rfl
  swap := by
    intro x x' y y' u v
    erw [compSign k hk even,compSign k hk even]
    exact coordSwap (shadow k hk even u) (shadow k hk even v)

theorem sourceL {x x' : Nat} (u : (A₀).Hom x x') (y : Nat) :
    slideL A₁ F₁ u y = P (shadow k hk even u) y := by
  unfold slideL
  erw [compSign k hk even,compSign k hk even]
  let f := shadow k hk even u
  change (((p (color x) (color y) (Label.wt f.val) ⊕ₛ beta x y ⊕ₛ beta x' y) ⊕ₛ
    Label.c (grid x' y) f.val ⊕ₛ Label.c (Label.sh y f.val) (grid x y)) ⊕ₛ
    Label.c (grid x' y) f.val ⊕ₛ Label.c (Label.sh y f.val) (grid x y)) = P f y
  rw [evalP]
  signs

theorem sourceQ (x : Nat) {y y' : Nat} (v : (A₀).Hom y y') :
    slideR A₁ F₁ x v = Q x (shadow k hk even v) := by
  unfold slideR
  erw [compSign k hk even,compSign k hk even]
  let g := shadow k hk even v
  change (((q (color x) (color y) (Label.wt g.val) ⊕ₛ beta x y ⊕ₛ beta x y') ⊕ₛ
    Label.c (grid x y') (Label.sh x g.val) ⊕ₛ Label.c g.val (grid x y)) ⊕ₛ
    Label.c (grid x y') (Label.sh x g.val) ⊕ₛ Label.c g.val (grid x y)) = Q x g
  rw [evalQ]
  signs

private theorem transport {x y : Nat} (e : x = y) :
    (shadow k hk even ((A₀).eqToHom₁ e)).val = Label.nil := by cases e; rfl

private theorem product {x y z : Nat} (g : (A₀).Hom y z) (f : (A₀).Hom x y) :
    (shadow k hk even ((A₀).comp₁ g f)).val =
      Label.plus (shadow k hk even g).val (shadow k hk even f).val := rfl

private theorem canonical {x y : Nat} {f g : (A₀).Hom x y} (e : f = g) :
    ((F₁).mapHom2 ((A₀).eqToHom₂ e)).1 = false := by cases e; rfl

theorem sourceD (x y z : Nat) : splitL A₁ F₁ x y z = D x y z := by
  unfold splitL
  erw [(A₀).hex₁_strict x y z,canonical k hk even,compSign k hk even,
    product k hk even,transport k hk even,Label.lz,Bool.false_xor]
  rfl

theorem sourceK (x y z : Nat) : splitR A₁ F₁ x y z = K x y z := by
  unfold splitR
  erw [(A₀).hex₂_strict x y z,canonical k hk even,compSign k hk even,
    product k hk even,transport k hk even,Label.lz,Bool.false_xor]
  rfl

private theorem dRead (x y z : (A₁).Obj) :
    splitL A₁ F₁ x y z = D x y z := sourceD k hk even x y z
private theorem kRead (x y z : (A₁).Obj) :
    splitR A₁ F₁ x y z = K x y z := sourceK k hk even x y z
private theorem lRead {x x' : (A₁).Obj} (u : (A₁).Hom x x') (y : (A₁).Obj) :
    slideL A₁ F₁ u y = P (shadow k hk even u) y := sourceL k hk even u y
private theorem qRead (x : (A₁).Obj) {y y' : (A₁).Obj} (v : (A₁).Hom y y') :
    slideR A₁ F₁ x v = Q x (shadow k hk even v) := sourceQ k hk even x v

theorem sourceLaws : Laws A₁ F₁ where
  toCoordinates := sourceCoords k hk even
  slideUnit := by
    intro x y u
    erw [sourceL k hk even u 0,sourceQ k hk even 0 u,evalP,evalQ]
    erw [betaZero x,betaZero y]
    simp [p,q,Four.r,beta,color,zero]
  splitUnit := by
    intro x y
    have units (a b : Nat) : D 0 a b = false ∧ D a 0 b = false ∧ D a b 0 = false ∧
        K 0 a b = false ∧ K a 0 b = false ∧ K a b 0 = false := by simp [D,K]
    erw [sourceD k hk even 0 x y,sourceD k hk even x 0 y,sourceD k hk even x y 0,
      sourceK k hk even 0 x y,sourceK k hk even x 0 y,sourceK k hk even x y 0]
    exact units x y
  axes := by
    intro x x' u y z
    simp only [dRead k hk even,kRead k hk even,lRead k hk even,qRead k hk even]
    exact splitNatural (shadow k hk even u) y z
  blocks := by
    intro x y z w
    simp only [dRead k hk even,kRead k hk even]
    exact Reduction.Resolution.blocks x y z w
  braid := by
    intro x y z
    simp only [dRead k hk even,kRead k hk even,lRead k hk even,qRead k hk even]
    exact incubator x y z

#print axioms sourceLaws


end TriDHTT.CransPowers.Coherent

