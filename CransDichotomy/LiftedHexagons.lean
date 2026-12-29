import CransDichotomy.RigidQuotient
/-!
# Actual structural cells in the rigid quotient

The generators used here are the target hexagons and interchanger.
Every displayed split is built by marked multiplication, tensor padding
and transport. None of its phases is assigned from the desired equality.
-/
namespace TriDHTT.CransPowers.Coherent.Mark
open Bridge Check Reduction.Resolution Label
set_option autoImplicit false
local infixr:60 " ⊕ₛ " => Bool.xor
private theorem twice (x y : Bool) : (x ⊕ₛ x ⊕ₛ y) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

local macro "bits" : tactic => `(tactic|
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, twice, Bool.xor_self,
    Bool.xor_false, Bool.false_xor, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true])


variable {A : BraidedGrayMonoid} {F : Read A}
variable {x y z t : A.Obj}

open Word

def cast (A : BraidedGrayMonoid) {x y : A.Obj} (e : x = y) : Path A x y :=
  raw (A:=A) (A.eqToHom₁ e)

theorem phase_castL (w : Laws A F) (e : y = z) (p : Path A x y) :
    (mul F (cast A e) p).phase = p.phase := by
  cases e
  exact congrArg Path.phase (mul_left w p)

theorem phase_castR (w : Laws A F) (e : x = y) (p : Path A y z) :
    (mul F p (cast A e)).phase = p.phase := by
  cases e
  exact congrArg Path.phase (mul_right w p)

theorem pos_castL (F : Read A) (e : y = z) (p : Path A x y) :
    (mul F (cast A e) p).pos = p.pos := lz _
theorem pos_castR (F : Read A) (e : x = y) (p : Path A y z) :
    (mul F p (cast A e)).pos = p.pos := rz _

/-- Precomposition by transport does not change the compositor phase. -/
private theorem outer (w : Laws A F) (e : x = y) (b : Path A y z)
    {k : A.Obj} (d : z = k) (g : Path A k t) :
    (mul F g (mul F (cast A d) (mul F b (cast A e)))).phase =
      (g.phase ⊕ₛ b.phase ⊕ₛ c g.pos b.pos ⊕ₛ
      (F.mapCompHom g.run (A.comp₁ (A.eqToHom₁ d) b.run)).1) := by
  cases e
  have eq : mul F b (cast A (rfl : x = x)) = b := mul_right w b
  rw [eq]
  change (g.phase ⊕ₛ (mul F (cast A d) b).phase ⊕ₛ c g.pos (mul F (cast A d) b).pos ⊕ₛ _) = _
  rw [phase_castL w,pos_castL]
  rfl

section
variable {X : Type} (w : Laws A F) (f : X → A.Obj)
local notation "V" => Word.read (A:=A) f
local notation "T" => Word.pull w f
local notation "B" => beta (T)
local notation "G" => tiles (entry (T))

def cross (a b : List X) : Path A (A.tensor (V a) (V b)) (A.tensor (V b) (V a)) :=
  ⟨A.R (V a) (V b),G a b,B a b⟩

def wholeL (a b d : List X) :
    Path A (A.tensor (A.tensor (V a) (V b)) (V d)) (A.tensor (V d) (A.tensor (V a) (V b))) :=
  ⟨A.R (A.tensor (V a) (V b)) (V d),G (a++b) d,B (a++b) d⟩

def wholeR (a b d : List X) :
    Path A (A.tensor (V a) (A.tensor (V b) (V d))) (A.tensor (A.tensor (V b) (V d)) (V a)) :=
  ⟨A.R (V a) (A.tensor (V b) (V d)),G a (b++d),B a (b++d)⟩

def piecesL (a b d : List X) :=
  mul F (cast A (A.G.assoc₁ (V d) (V a) (V b)))
    (mul F (back (cross w f a d) (V b))
      (mul F (cast A (A.G.assoc₁ (V a) (V d) (V b)).symm)
        (mul F (front (V a) a.length (cross w f b d))
          (cast A (A.G.assoc₁ (V a) (V b) (V d))))))

def piecesR (a b d : List X) :=
  mul F (cast A (A.G.assoc₁ (V b) (V d) (V a)).symm)
    (mul F (front (V b) b.length (cross w f a d))
      (mul F (cast A (A.G.assoc₁ (V b) (V a) (V d)))
        (mul F (back (cross w f a b) (V d))
          (cast A (A.G.assoc₁ (V a) (V b) (V d)).symm))))

private theorem cancel {a b d e i j : Bool}
    (h : i = ((a ⊕ₛ b) ⊕ₛ d ⊕ₛ e ⊕ₛ j)) :
    (a ⊕ₛ d ⊕ₛ e ⊕ₛ j ⊕ₛ i ⊕ₛ b) = false ∧
    (a ⊕ₛ d ⊕ₛ j ⊕ₛ e ⊕ₛ i ⊕ₛ b) = false := by
  rw [h]
  constructor <;> bits

def hexL (a b d : List X) : Link F (wholeL w f a b d) (piecesL w f a b d) where
  cell := (A.hex₁ (V a) (V b) (V d)).hom
  pos := by
    unfold piecesL
    rw [pos_castL]
    simp only [mul,cast,raw,lz,rz]
    exact leftTiles _ _ _ _
  zero := by
    unfold norm piecesL
    rw [phase_castL w,outer w]
    exact (cancel (first_coord (T) a b d)).1

def hexR (a b d : List X) : Link F (wholeR w f a b d) (piecesR w f a b d) where
  cell := (A.hex₂ (V a) (V b) (V d)).hom
  pos := by
    unfold piecesR
    rw [pos_castL]
    simp only [mul,cast,raw,lz,rz]
    exact rightTiles _ _ _ _
  zero := by
    unfold norm piecesR
    rw [phase_castL w,outer w]
    exact (cancel (second_coord (T) a b d)).2


/-- The whole paths are the concatenated word crossings after boundary transport. -/
theorem wholeL_eq (a b d : List X) :
    (read_append (A:=A) f a b ▸ cross w f (a++b) d :
      Path A (A.tensor (A.tensor (V a) (V b)) (V d)) (A.tensor (V d) (A.tensor (V a) (V b)))) =
      wholeL w f a b d := by
  exact (show ∀ (x y : A.Obj) (e : x = y),
    (e ▸ (⟨A.R x (V d),G (a++b) d,B (a++b) d⟩ :
      Path A (A.tensor x (V d)) (A.tensor (V d) x)) :
      Path A (A.tensor y (V d)) (A.tensor (V d) y)) =
    ⟨A.R y (V d),G (a++b) d,B (a++b) d⟩ from by intro _ _ e; cases e; rfl)
    _ _ (read_append (A:=A) f a b)

theorem wholeR_eq (a b d : List X) :
    (read_append (A:=A) f b d ▸ cross w f a (b++d) :
      Path A (A.tensor (V a) (A.tensor (V b) (V d))) (A.tensor (A.tensor (V b) (V d)) (V a))) =
      wholeR w f a b d := by
  exact (show ∀ (x y : A.Obj) (e : x = y),
    (e ▸ (⟨A.R (V a) x,G a (b++d),B a (b++d)⟩ :
      Path A (A.tensor (V a) x) (A.tensor x (V a))) :
      Path A (A.tensor (V a) y) (A.tensor y (V a))) =
    ⟨A.R (V a) y,G a (b++d),B a (b++d)⟩ from by intro _ _ e; cases e; rfl)
    _ _ (read_append (A:=A) f b d)

theorem strict_hexagons (a b d : List X) :
    (quotient w).IsEqToHom₂ (push F (wholeL w f a b d) (piecesL w f a b d)
      (A.hex₁ (V a) (V b) (V d)).hom) ∧
    (quotient w).IsEqToHom₂ (push F (wholeR w f a b d) (piecesR w f a b d)
      (A.hex₂ (V a) (V b) (V d)).hom) := by
  let u := A.hex₁ (V a) (V b) (V d)
  let v := A.hex₂ (V a) (V b) (V d)
  exact ⟨⟨_,contracts w (hexL w f a b d) ((hexL w f a b d).reverse u.inv u.inv_hom)⟩,
    ⟨_,contracts w (hexR w f a b d) ((hexR w f a b d).reverse v.inv v.inv_hom)⟩⟩
end

def src (F : Read A) (n : Nat) (u : Path A x y) (v : Path A z t) :=
  mul F (back u t) (front x n v)
def dst (F : Read A) (n : Nat) (u : Path A x y) (v : Path A z t) :=
  mul F (front y n v) (back u z)

private theorem farZero {a b d e i j : Bool} (eq : (a ⊕ₛ b ⊕ₛ d) = e) :
    (a ⊕ₛ (i ⊕ₛ j ⊕ₛ false ⊕ₛ b) ⊕ₛ j ⊕ₛ i ⊕ₛ e ⊕ₛ d) = false := by
  rw [← eq]
  bits

def distant (w : Laws A F) (n : Nat) (u : Path A x y) (v : Path A z t)
    (bd : Below u.pos n) (hu : wt u.pos = F.mapHom u.run) (hv : wt v.pos = F.mapHom v.run) :
    Link F (src F n u v) (dst F n u v) where
  cell := A.inter u.run v.run
  pos := Label.comm _ _
  zero := by
    obtain ⟨l,r⟩ := apart bd v.pos
    rw [hu,hv] at r
    simp only [norm,src,dst,mul,front,back,l,r]
    exact farZero (w.swap u.run v.run)

theorem strict_mixed {X : Type} (w : Laws A F) (f : X → A.Obj) (a b d e : List X) :
    let u := cross w f a b
    let v := cross w f d e
    let n := a.length + b.length
    (quotient w).IsEqToHom₂ (push F (src F n u v) (dst F n u v) (A.inter u.run v.run)) := by
  let u := cross w f a b
  let v := cross w f d e
  let k := distant w (a.length + b.length) u v (bound _ a b)
    (recover (Word.pull w f) a b) (recover (Word.pull w f) d e)
  exact ⟨_,contracts w k (k.reverse (A.interInv u.run v.run) (A.G.inter_inv_comp _ _))⟩



/-- There is always a comparison from an undecorated arrow. The cell
used upstairs is the identity of the actual arrow. -/
def compare (w : Laws A F) (a : Path A x y) :
    (Bicategory.ofStrict2Cat (quotient w)).Iso2 (proj F (raw (A:=A) a.run)) (proj F a) where
  hom := push F (raw (A:=A) a.run) a (A.id₂ a.run)
  inv := push F a (raw (A:=A) a.run) (A.id₂ a.run)
  inv_hom := by
    apply Subtype.ext
    change (norm F a (raw (A:=A) a.run) (A.id₂ a.run) ⊕ₛ
      norm F (raw (A:=A) a.run) a (A.id₂ a.run)) = false
    simp only [norm,raw]
    bits
  hom_inv := by
    apply Subtype.ext
    change (norm F (raw (A:=A) a.run) a (A.id₂ a.run) ⊕ₛ
      norm F a (raw (A:=A) a.run) (A.id₂ a.run)) = false
    simp only [norm,raw]
    bits

theorem compare_phase (w : Laws A F) (a : Path A x y) :
    (compare w a).hom.val = a.phase := by
  change norm F (raw (A:=A) a.run) a (A.id₂ a.run) = a.phase
  have e : (F.mapHom2 (A.id₂ a.run)).1 = false := congrArg Subtype.val (F.map_id₂ _)
  simp [norm,raw,e]

theorem beta_realized {X : Type} (w : Laws A F) (f : X → A.Obj) (a b : List X) :
    (compare w (cross w f a b)).hom.val = beta (Word.pull w f) a b :=
  compare_phase w _

/-- The raw odd interchanger has phase one. It cannot be a transport
identity in the quotient, even when the two whiskered arrows coincide. -/
theorem odd_survives (w : Laws A F) (n : Nat) (u : A.Hom x y) (v : A.Hom z t)
    (hu : F.mapHom u = true) (hv : F.mapHom v = true) :
    let i := raw (A:=A) u
    let j := raw (A:=A) v
    ¬ (quotient w).IsEqToHom₂ (push F (src F n i j) (dst F n i j) (A.inter u v)) := by
  dsimp only
  rintro ⟨e,h⟩
  have eq := (congrArg Subtype.val h).trans (eqPhase w e)
  change norm F (src F n (raw (A:=A) u) (raw (A:=A) v))
    (dst F n (raw (A:=A) u) (raw (A:=A) v)) (A.inter u v) = false at eq
  have k := w.swap u v
  rw [hu,hv] at k
  simp only [norm,src,dst,mul,front,back,raw,shnil,cz,Bool.false_xor,k] at eq
  exact Bool.false_ne_true eq.symm

section
private abbrev M := target 2 (by decide)
private abbrev F₀ : Read M := targetRead 2 (by decide)
private abbrev w₀ : Laws M F₀ := targetLaws 2 (by decide) rfl
private abbrev letter (_ : Unit) : M.Obj := generator 2 (by decide)
private abbrev a := [()]
private abbrev o := Word.read (A:=M) letter a
private abbrev u := cross w₀ letter a a
private abbrev r := raw (A:=M) u.run

theorem four_separation :
    (compare w₀ (cross w₀ letter a (a++a))).hom.val = true ∧
    (F₀.mapHom2 (M.hex₁ o o (Word.read (A:=M) letter (a++a))).hom).1 = true ∧
    (quotient w₀).IsEqToHom₂ (push F₀ (wholeL w₀ letter a a (a++a))
      (piecesL w₀ letter a a (a++a))
      (M.hex₁ o o (Word.read (A:=M) letter (a++a))).hom) ∧
    (quotient w₀).IsEqToHom₂
      (push F₀ (src F₀ 2 u u) (dst F₀ 2 u u) (M.inter u.run u.run)) ∧
    ¬ (quotient w₀).IsEqToHom₂
      (push F₀ (src F₀ 2 r r) (dst F₀ 2 r r) (M.inter u.run u.run)) := by
  refine ⟨?_,rfl,(strict_hexagons w₀ letter a a (a++a)).1,
    strict_mixed w₀ letter a a a a,odd_survives w₀ 2 u.run u.run rfl rfl⟩
  rw [beta_realized]
  rfl
end
#print axioms hexL
#print axioms hexR
#print axioms strict_hexagons
#print axioms strict_mixed
#print axioms beta_realized
#print axioms odd_survives
#print axioms four_separation
end TriDHTT.CransPowers.Coherent.Mark

