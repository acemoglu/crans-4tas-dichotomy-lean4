import CransDichotomy.WordTensorator
namespace TriDHTT.CransPowers.Coherent.Equiv
open Bridge Check GeneralWord Mark Reduction.Resolution Label Reverse WordBridge
set_option autoImplicit false
local infixr:60 " ⊕ₛ " => Bool.xor
private theorem twice (x y : Bool) : (x ⊕ₛ x ⊕ₛ y) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

local macro "bits" : tactic => `(tactic|
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, twice, Bool.xor_self,
    Bool.xor_false, Bool.false_xor, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true])

variable {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F)
local notation "D" => Bicategory.ofStrict2Cat (quotient w)
local notation "V" => Word.read (A:=A) (id : A.Obj → A.Obj)
local notation "W" => wordStrict2Cat w (id : A.Obj → A.Obj)
local notation "B" => Bicategory.ofStrict2Cat (W)

local notation "M" => model w
local notation "J" => embed w
local notation "j" => Pseudofunctor.mapObj (embed w)
variable {x y z t i l : A.Obj}

theorem swap_sign (u : A.Hom x y) (v : A.Hom z t) :
    ((M).inter ((J).mapHom u) ((J).mapHom v)).val = (F.mapHom u && F.mapHom v) := by
  change swapPhase (List.length (j x)) (List.length (j y)) ((J).mapHom u) ((J).mapHom v) = _
  unfold swapPhase
  erw [jpos,jpos,jdeg,jdeg,Bool.xor_false]

private theorem signStep (a b d i j' : Bool) :
    (a ⊕ₛ (b ⊕ₛ false ⊕ₛ false ⊕ₛ i) ⊕ₛ false ⊕ₛ d ⊕ₛ false ⊕ₛ j') =
    ((a ⊕ₛ i ⊕ₛ j') ⊕ₛ d ⊕ₛ b) := by bits

theorem moveL_inc (a b d : List A.Obj) (u : A.Hom (V a) (V b)) :
    ((M).move₁ (x:=a) (x':=b) (inc F u) d).hom.val =
      (Check.slideL A F u (V d) ⊕ₛ Word.beta (Word.pull w id) a d ⊕ₛ Word.beta (Word.pull w id) b d) := by
  change norm F (mul F (cross w id b d) (back (raw (A:=A) u) (V d)))
    (mul F (front (V d) d.length (raw (A:=A) u)) (cross w id a d))
    (A.move₁ u (V d)).hom = _
  simp only [norm,mul,Mark.cross,front,back,raw,shnil,zc,cz,Check.slideL]
  exact signStep _ _ _ _ _

theorem moveR_inc (a b d : List A.Obj) (u : A.Hom (V a) (V b)) :
    ((M).move₂ (y:=a) (y':=b) d (inc F u)).hom.val =
      (Check.slideR A F (V d) u ⊕ₛ Word.beta (Word.pull w id) d a ⊕ₛ Word.beta (Word.pull w id) d b) := by
  change norm F (mul F (cross w id d b) (front (V d) d.length (raw (A:=A) u)))
    (mul F (back (raw (A:=A) u) (V d)) (cross w id d a))
    (A.move₂ (V d) u).hom = _
  simp only [norm,mul,Mark.cross,front,back,raw,shnil,zc,cz,Check.slideR]
  exact signStep _ _ _ _ _

private theorem incTransport {x' y' : A.Obj} (hx : x = x') (hy : y = y') (u : A.Hom x y) :
    reidxQ (F:=F) hx hy (inc F u) =
      inc F (hx ▸ hy ▸ u : A.Hom x' y') := by cases hx; cases hy; rfl

private theorem slideTransport {x' y' : A.Obj} (hx : x = x') (hy : y = y')
    (u : A.Hom x y) (a : A.Obj) :
    Check.slideL A F (hx ▸ hy ▸ u : A.Hom x' y') a = Check.slideL A F u a ∧
    Check.slideR A F a (hx ▸ hy ▸ u : A.Hom x' y') = Check.slideR A F a u := by
  cases hx; cases hy; exact ⟨rfl,rfl⟩

theorem beta_j (x y : A.Obj) : Word.beta (Word.pull w id) (j x) (j y) = false := by
  erw [embed_obj,embed_obj]
  exact (Word.solves _).single _ _

theorem moveL_sign (u : A.Hom x y) (a : A.Obj) :
    ((M).move₁ ((J).mapHom u) (j a)).hom.val = Check.slideL A F u a := by
  obtain ⟨e,d,h⟩ := tracks_j w u
  erw [h,incTransport,moveL_inc,beta_j,beta_j,Bool.xor_false,
    (slideTransport (F:=F) e d u _).1,eval_j]

theorem moveR_sign (a : A.Obj) (u : A.Hom x y) :
    ((M).move₂ (j a) ((J).mapHom u)).hom.val = Check.slideR A F a u := by
  obtain ⟨e,d,h⟩ := tracks_j w u
  erw [h,incTransport,moveR_inc,beta_j,beta_j,Bool.xor_false,
    (slideTransport (F:=F) e d u _).2,eval_j]


section Rules
variable {a b d : (model w).Obj}
theorem zv {p q r : (M).Hom a b} (u : (M).Hom2 q r) (v : (M).Hom2 p q) :
    ((M).vcomp u v).val = (u.val ⊕ₛ v.val) := rfl
theorem zl (p : (M).Hom b d) {q r : (M).Hom a b} (u : (M).Hom2 q r) :
    ((M).whiskerL₁ p u).val = (false ⊕ₛ u.val ⊕ₛ c (pos p) (pos q) ⊕ₛ c (pos p) (pos r)) := rfl
theorem zr {p q : (M).Hom b d} (u : (M).Hom2 p q) (r : (M).Hom a b) :
    ((M).whiskerR₁ u r).val = (u.val ⊕ₛ false ⊕ₛ c (pos p) (pos r) ⊕ₛ c (pos q) (pos r)) := rfl
theorem ze {p q : (M).Hom a b} (e : p = q) : ((M).eqToHom₂ e).val = false :=
  wordCore_eqToHom₂ w id e
theorem zpl (x : (M).Obj) {q r : (M).Hom a b} (u : (M).Hom2 q r) :
    ((M).whiskerL2 x u).val = u.val := reidxTwo_val _ _ _
theorem zpr {q r : (M).Hom a b} (u : (M).Hom2 q r) (x : (M).Obj) :
    ((M).whiskerR2 u x).val = u.val := reidxTwo_val _ _ _
theorem zm (p : (M).Hom b d) (q : (M).Hom a b) :
    pos ((M).comp₁ p q) = plus (pos p) (pos q) := pos_comp _ _
theorem zwl (x : (M).Obj) (q : (M).Hom a b) :
    pos ((M).whiskerL x q) = sh (List.length x) (pos q) :=
  pos_wordWhiskerL w id x q
theorem zwr (q : (M).Hom a b) (x : (M).Obj) :
    pos ((M).whiskerR q x) = pos q := pos_wordWhiskerR w id q x
theorem zt (x y : A.Obj) : pos (ten w x y) = Label.nil := rfl
theorem zb (x y : A.Obj) : (braiding w x y).hom.val = false := rfl
end Rules



#print axioms moveL_sign
#print axioms moveR_sign
#print axioms swap_sign
end TriDHTT.CransPowers.Coherent.Equiv
