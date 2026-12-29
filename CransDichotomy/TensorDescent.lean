import CransDichotomy.QuotientInclusion
/-!
# Descending tensor padding and the interchanger

The two lengths are independent. This includes arrows that change the
length of an evaluated word. G1 and G2 refer to the Gray-category laws
for the inverse and for naturality on cells.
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

variable (w : Laws A F)
def left (w : Laws A F) (a : A.Obj) (n : Nat) (p : Q F x y) :
    Q F (A.tensor a x) (A.tensor a y) :=
  Quotient.lift (fun f => proj F (front a n f)) (by
    intro f g e
    obtain ⟨⟨u⟩,⟨v⟩⟩ := (show Same F f g from e)
    exact sound ⟨⟨Link.frontCell w a n u⟩,⟨Link.frontCell w a n v⟩⟩) p
def right (w : Laws A F) (p : Q F x y) (a : A.Obj) :
    Q F (A.tensor x a) (A.tensor y a) :=
  Quotient.lift (fun f => proj F (back f a)) (by
    intro f g e
    obtain ⟨⟨u⟩,⟨v⟩⟩ := (show Same F f g from e)
    exact sound ⟨⟨Link.backCell w u a⟩,⟨Link.backCell w v a⟩⟩) p

theorem pos_left (a : A.Obj) (n : Nat) (p : Q F x y) :
    pos (left w a n p) = sh n (pos p) := by
  obtain ⟨_,rfl⟩ := covered p; rfl
theorem pos_right (p : Q F x y) (a : A.Obj) :
    pos (right w p a) = pos p := by
  obtain ⟨_,rfl⟩ := covered p; rfl

def left2 (w : Laws A F) (a : A.Obj) (n : Nat) {p q : Q F x y} (u : Two p q) :
    Two (left w a n p) (left w a n q) := ⟨u.val,by
  obtain ⟨f,rfl⟩ := covered p
  obtain ⟨g,rfl⟩ := covered q
  obtain ⟨v,e⟩ := u.property f g rfl rfl
  have r : norm F (front a n f) (front a n g) (A.whiskerL2 a v) = u.val := by
    simpa only [norm,front,w.wl] using e
  rw [← r]
  exact (push F (front a n f) (front a n g) (A.whiskerL2 a v)).property⟩

def right2 (w : Laws A F) {p q : Q F x y} (u : Two p q) (a : A.Obj) :
    Two (right w p a) (right w q a) := ⟨u.val,by
  obtain ⟨f,rfl⟩ := covered p
  obtain ⟨g,rfl⟩ := covered q
  obtain ⟨v,e⟩ := u.property f g rfl rfl
  have r : norm F (back f a) (back g a) (A.whiskerR2 v a) = u.val := by
    simpa only [norm,back,w.wr] using e
  rw [← r]
  exact (push F (back f a) (back g a) (A.whiskerR2 v a)).property⟩

theorem left_mul (a : A.Obj) (n : Nat) (g : Q F y z) (f : Q F x y) :
    left w a n (compose g f) = compose (left w a n g) (left w a n f) := by
  obtain ⟨i,rfl⟩ := covered g
  obtain ⟨j,rfl⟩ := covered f
  apply congrArg (proj F) (show front a n (mul F i j) = mul F (front a n i) (front a n j) from ?_)
  apply path_ext (A.G.whiskerL₂_comp a i.run j.run) (shp _ _ _)
  simp only [front,mul,cs,w.cl]

theorem right_mul (g : Q F y z) (f : Q F x y) (a : A.Obj) :
    right w (compose g f) a = compose (right w g a) (right w f a) := by
  obtain ⟨i,rfl⟩ := covered g
  obtain ⟨j,rfl⟩ := covered f
  apply congrArg (proj F) (show back (mul F i j) a = mul F (back i a) (back j a) from ?_)
  refine path_ext (A.G.whiskerR₂_comp i.run j.run a) rfl ?_
  simp only [back,mul,w.cr]

def deg (p : Q F x y) : Bool :=
  Quotient.lift (fun f : Path A x y => F.mapHom f.run) (by
    intro f g e
    obtain ⟨u⟩ := (show Same F f g from e).1
    exact (F.mapHom2 u.cell).2) p

theorem deg_eq {p q : Q F x y} (u : Two p q) : deg p = deg q := by
  obtain ⟨f,rfl⟩ := covered p
  obtain ⟨g,rfl⟩ := covered q
  obtain ⟨v,_⟩ := u.property f g rfl rfl
  exact (F.mapHom2 v).2

def swapPhase (n m : Nat) (p : Q F x y) (q : Q F z t) :=
  (deg p && deg q) ⊕ₛ c (pos p) (sh n (pos q)) ⊕ₛ c (sh m (pos q)) (pos p)

private theorem calcSwap (a b d p q i j : Bool) :
    (a ⊕ₛ (p ⊕ₛ q ⊕ₛ i ⊕ₛ b) ⊕ₛ q ⊕ₛ p ⊕ₛ j ⊕ₛ d) = ((a ⊕ₛ b ⊕ₛ d) ⊕ₛ i ⊕ₛ j) := by
  bits

include w in
theorem swap_eval (n m : Nat) (u : Path A x y) (v : Path A z t) :
    norm F (src F n u v) (dst F m u v) (A.inter u.run v.run) =
      swapPhase n m (proj F u) (proj F v) := by
  change _ = ((F.mapHom u.run && F.mapHom v.run) ⊕ₛ c u.pos (sh n v.pos) ⊕ₛ c (sh m v.pos) u.pos)
  rw [← w.swap]
  exact calcSwap _ _ _ u.phase v.phase _ _

def swap (w : Laws A F) (n m : Nat) (p : Q F x y) (q : Q F z t) :
    Two (compose (right w p t) (left w x n q)) (compose (left w y m q) (right w p z)) :=
  ⟨swapPhase n m p q,by
    obtain ⟨u,rfl⟩ := covered p
    obtain ⟨v,rfl⟩ := covered q
    rw [← swap_eval w]
    exact (push F (src F n u v) (dst F m u v) (A.inter u.run v.run)).property⟩


theorem swap_rep (n m : Nat) (u : Path A x y) (v : Path A z t) :
    swap w n m (proj F u) (proj F v) =
      push F (src F n u v) (dst F m u v) (A.inter u.run v.run) :=
  Subtype.ext (swap_eval w n m u v).symm

def swapInv (w : Laws A F) (n m : Nat) (p : Q F x y) (q : Q F z t) :
    Two (compose (left w y m q) (right w p z)) (compose (right w p t) (left w x n q)) :=
  ⟨swapPhase n m p q,by
    obtain ⟨u,rfl⟩ := covered p
    obtain ⟨v,rfl⟩ := covered q
    let i := src F n u v
    let j := dst F m u v
    have e := norm_v F i j i (A.interInv u.run v.run) (A.inter u.run v.run)
    have h : A.vcomp (A.interInv u.run v.run) (A.inter u.run v.run) = A.id₂ i.run :=
      A.G.inter_inv_comp _ _
    have e' := ((congrArg (norm F i i) h).trans (norm_id F i)).symm.trans e
    have cancel {a b : Bool} (h : false = (a ⊕ₛ b)) : a = b := by
      cases a <;> cases b <;> first | rfl | contradiction
    rw [← swap_eval w,← cancel e']
    exact (push F j i (A.interInv u.run v.run)).property⟩

def swapIso (w : Laws A F) (n m : Nat) (p : Q F x y) (q : Q F z t) :
    (Bicategory.ofStrict2Cat (quotient w)).Iso2
      (compose (right w p t) (left w x n q)) (compose (left w y m q) (right w p z)) where
  hom := swap w n m p q
  inv := swapInv w n m p q
  inv_hom := Subtype.ext (Bool.xor_self (swapPhase n m p q))
  hom_inv := Subtype.ext (Bool.xor_self (swapPhase n m p q))

private theorem calcNat (a b d i j k l : Bool) :
    ((a ⊕ₛ b ⊕ₛ i ⊕ₛ j) ⊕ₛ d ⊕ₛ k ⊕ₛ i) =
    ((d ⊕ₛ l ⊕ₛ j) ⊕ₛ b ⊕ₛ a ⊕ₛ k ⊕ₛ l) := by bits

theorem swap_natural (n m : Nat) {p p' : Q F x y} {q q' : Q F z t}
    (u : Two p p') (v : Two q q') :
    vert (horiz (left2 w y m v) (right2 w u z)) (swap w n m p q) =
    vert (swap w n m p' q') (horiz (right2 w u t) (left2 w x n v)) := by
  apply Subtype.ext
  simp only [vert,horiz,left2,right2,swap,swapPhase,pos_left,pos_right,deg_eq u,deg_eq v]
  exact calcNat _ _ _ _ _ _ _

open Word
theorem marked_swap {X : Type} (f : X → A.Obj) (a b d e : List X) :
    let u := proj F (cross w f a b)
    let v := proj F (cross w f d e)
    (quotient w).IsEqToHom₂ (swap w (a.length + b.length) (b.length + a.length) u v) := by
  dsimp only
  rw [Nat.add_comm b.length a.length,swap_rep]
  exact strict_mixed w f a b d e



section
private abbrev M := target 2 (by decide)
private abbrev F₀ : Read M := targetRead 2 (by decide)
private abbrev ok : Laws M F₀ := targetLaws 2 (by decide) rfl
private abbrev letter (_ : Unit) : M.Obj := generator 2 (by decide)
private abbrev ev := Word.read (A:=M) letter
private abbrev i : Path M (ev []) (ev [(),(),(),()]) := ⟨⟨true,rfl⟩,dot 1,false⟩
private abbrev k := cross ok letter [()] [()]
private abbrev p := proj F₀ i
private abbrev q := proj F₀ k

/-- The empty and length-four words evaluate to the same object. Changing
the output padding actually changes the coordinate of the interchanger. -/
theorem four_padding :
    ev [] = ev [(),(),(),()] ∧
    (swap ok 0 4 p q).val = true ∧ (swap ok 0 0 p q).val = false ∧
    (quotient ok).IsEqToHom₂ (swap ok 2 2 q q) ∧
    vert (swapInv ok 0 4 p q) (swap ok 0 4 p q) =
      ident (compose (right ok p _) (left ok _ 0 q)) := by
  exact ⟨rfl,rfl,rfl,marked_swap ok letter [()] [()] [()] [()],
    (swapIso ok 0 4 p q).inv_hom⟩
end
#print axioms left_mul
#print axioms right_mul
#print axioms swapIso
#print axioms swap_natural
#print axioms marked_swap
#print axioms four_padding
end TriDHTT.CransPowers.Coherent.Mark

