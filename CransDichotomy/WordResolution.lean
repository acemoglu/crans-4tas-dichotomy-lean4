import CransDichotomy.Period

/-!
# Sharp block signs for free words

Solve the two comparison equations simultaneously, for arbitrary normalized
scalar data. Only this scalar part of strictification is addressed here.
-/
namespace TriDHTT.CransPowers.Coherent.Word
open Bridge Check Reduction.Resolution Label
set_option autoImplicit false
local infixr:60 " ⊕ₛ " => Bool.xor
private theorem twice (x y : Bool) : (x ⊕ₛ x ⊕ₛ y) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

local macro "bits" : tactic => `(tactic|
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, twice, Bool.xor_self,
    Bool.xor_false, Bool.false_xor, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true])


variable {X : Type}

abbrev join (a b : List X) := a ++ b
structure Data (X : Type) extends SquareData (List X) join where
  first : ∀ a b c d, (h a b d ⊕ₛ h (a++b) c d) = (h b c d ⊕ₛ h a (b++c) d)
  second : ∀ a b c d, (j a b c ⊕ₛ j a (b++c) d) = (j a c d ⊕ₛ j a b (c++d))
  hl : ∀ a b, h [] a b = false
  hr : ∀ a b, h a [] b = false
  jl : ∀ a b, j a [] b = false
  jr : ∀ a b, j a b [] = false

def read {A : BraidedGrayMonoid} (f : X → A.Obj) : List X → A.Obj
  | [] => A.unit
  | x::xs => A.tensor (f x) (read f xs)

theorem read_append {A : BraidedGrayMonoid} (f : X → A.Obj) (a b : List X) :
    read (A:=A) f (a++b) = A.tensor (read (A:=A) f a) (read (A:=A) f b) := by
  induction a with
  | nil => exact (A.G.id_comp₁ _).symm
  | cons x xs ih =>
    simp only [List.cons_append,read,ih]
    exact (A.G.assoc₁ _ _ _).symm

section
variable {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F) (f : X → A.Obj)
local notation "V" => read (A:=A) f
local notation "S" => squareData w

def pull : Data X where
  r a b := (S).r (V a) (V b)
  h a b c := (S).h (V a) (V b) (V c)
  j a b c := (S).j (V a) (V b) (V c)
  left a b c := by unfold join; rw [read_append]; exact (S).left _ _ _
  right a b c := by unfold join; rw [read_append]; exact (S).right _ _ _
  mixed a b c d := by unfold join; rw [read_append,read_append]; exact (S).mixed _ _ _ _
  first a b c d := by rw [read_append,read_append]; exact (w.blocks (V a) (V b) (V c) (V d)).1
  second a b c d := by rw [read_append,read_append]; exact (w.blocks (V a) (V b) (V c) (V d)).2.1
  hl a b := (w.splitUnit (V a) (V b)).1
  hr a b := (w.splitUnit (V a) (V b)).2.1
  jl a b := (w.splitUnit (V a) (V b)).2.2.2.2.1
  jr a b := (w.splitUnit (V a) (V b)).2.2.2.2.2
end

abbrev Matrix (X : Type) := X → X → Bool
variable (p : Matrix X)

def atom (b : Bool) := if b then dot 0 else Label.nil
def row (x : X) : List X → Label
  | [] => Label.nil
  | y::ys => plus (atom (p x y)) (sh 1 (row x ys))
def tiles : List X → List X → Label
  | [],_ => Label.nil
  | x::xs,v => plus (row p x v) (sh 1 (tiles xs v))

private theorem shift (n m : Nat) (z : Label) : sh n (sh m z) = sh m (sh n z) := by
  rw [← shadd,Nat.add_comm,shadd]

private theorem row_append (x : X) (a b : List X) :
    row p x (a++b) = plus (row p x a) (sh a.length (row p x b)) := by
  induction a with
  | nil => simp [row]
  | cons y ys ih =>
    rw [List.cons_append,row,ih,row,shp,List.length_cons,Nat.add_comm,shadd,Label.assoc]

theorem leftTiles (a b c : List X) :
    tiles p (a++b) c = plus (tiles p a c) (sh a.length (tiles p b c)) := by
  induction a with
  | nil => simp [tiles]
  | cons x xs ih =>
    rw [List.cons_append,tiles,ih,tiles,shp,List.length_cons,Nat.add_comm,shadd,Label.assoc]

theorem rightTiles (a b c : List X) :
    tiles p a (b++c) = plus (sh b.length (tiles p a c)) (tiles p a b) := by
  induction a with
  | nil => simp [tiles]
  | cons x xs ih =>
    rw [tiles,ih,row_append,tiles,tiles,shp,shp,shift 1 b.length]
    apply Label.ext
    intro f
    simp only [plus,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]


@[simp] theorem empty (a : List X) : tiles p a [] = Label.nil := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [tiles,row,ih]

private theorem congrX {a b c d : Bool} (u : a = c) (v : b = d) :
    (a ⊕ₛ b) = (c ⊕ₛ d) := by rw [u,v]

theorem bound (a b : List X) : Below (tiles p a b) (a.length+b.length) := by
  have line (x : X) (v : List X) : Below (row p x v) v.length := by
    induction v with
    | nil => intro f g e; rfl
    | cons y ys ih =>
      intro f g e
      simp only [List.length_cons] at e
      rw [row]
      simp only [plus,sh]
      apply congrX
      · cases h : p x y
        · rfl
        · exact e 0 (by omega)
      · exact ih _ _ (fun i hi => e (1+i) (by omega))
  induction a with
  | nil => intro f g e; rfl
  | cons x xs ih =>
    intro f g e
    simp only [List.length_cons] at e
    rw [tiles]
    simp only [plus,sh]
    apply congrX
    · exact line x b _ _ (fun i hi => e i (by omega))
    · exact ih _ _ (fun i hi => e (1+i) (by omega))

def fst (a b z : List X) := Label.c (tiles p a z) (sh a.length (tiles p b z))
def snd (a b z : List X) := Label.c (sh b.length (tiles p a z)) (tiles p a b)

/-- The shifted labels account for the cross term, even with different colors. -/
def canonical : Data X where
  r a b := wt (tiles p a b)
  h := fst p
  j := snd p
  left a b c := by unfold join; rw [leftTiles,wtp,wts]
  right a b c := by unfold join; rw [rightTiles,wtp,wts,Bool.xor_comm]
  hl a b := rfl
  hr a b := by simp [fst,tiles]
  jl a b := by simp [snd]
  jr a b := by simp [snd]
  first a b d e := by
    unfold fst
    rw [leftTiles,leftTiles,shp,cl,cr,List.length_append,shadd,cs]
    bits
  second a b d e := by
    unfold snd
    rw [rightTiles,rightTiles,shp,List.length_append,shadd,cl,cr,cs]
    bits
  mixed a b d e := by
    obtain ⟨u,v⟩ := apart (bound p a d) (tiles p b e)
    unfold fst snd join
    rw [rightTiles,rightTiles,leftTiles,leftTiles,shp,shp,
      ← shadd a.length d.length,← shadd d.length a.length,Nat.add_comm d.length a.length]
    simp only [cl,cr,u,v]
    simp only [shadd,cs]
    rw [← shadd a.length d.length,Nat.add_comm a.length d.length,shadd d.length a.length,cs d.length]
    bits

variable (s : Data X)
def entry (x y : X) := s.r [x] [y]
theorem recover (a b : List X) : (canonical (entry s)).r a b = s.r a b := by
  let t := canonical (entry s)
  have l (u : Data X) (x : X) (xs z : List X) :
      u.r (x::xs) z = (u.r [x] z ⊕ₛ u.r xs z) := u.left [x] xs z
  have r (u : Data X) (x : X) (y : X) (ys : List X) :
      u.r [x] (y::ys) = (u.r [x] [y] ⊕ₛ u.r [x] ys) := u.right [x] [y] ys
  have single (x : X) (v : List X) : t.r [x] v = s.r [x] v := by
    induction v with
    | nil =>
      have z := s.right [x] [] []
      rw [Bool.xor_self] at z
      exact z.symm
    | cons y ys ih =>
      rw [r t,r s,ih]
      have eq : t.r [x] [y] = entry s x y := by
        change wt (tiles (entry s) [x] [y]) = _
        simp only [tiles,row,shnil,rz,atom]
        cases entry s x y <;> rfl
      rw [eq]; rfl
  change t.r a b = _
  induction a with
  | nil =>
    have z := s.left [] [] b
    rw [Bool.xor_self] at z
    exact z.symm
  | cons x xs ih => rw [l t,l s,ih,single]



def H (a b c : List X) := s.h a b c ⊕ₛ (canonical (entry s)).h a b c
def J (a b c : List X) := s.j a b c ⊕ₛ (canonical (entry s)).j a b c

private theorem isolate {a b c d : Bool} (e : (a ⊕ₛ b) = (c ⊕ₛ d)) :
    d = (a ⊕ₛ b ⊕ₛ c) := by
  rw [← Bool.xor_assoc,e]
  bits

theorem assocH (a b c z : List X) :
    H s a (b++c) z = (H s a b z ⊕ₛ H s (a++b) c z ⊕ₛ H s b c z) := by
  unfold H
  rw [isolate (s.first a b c z),isolate ((canonical (entry s)).first a b c z)]
  bits

theorem assocJ (a b c z : List X) :
    J s a b (c++z) = (J s a b c ⊕ₛ J s a (b++c) z ⊕ₛ J s a c z) := by
  unfold J
  rw [isolate (s.second a b c z),isolate ((canonical (entry s)).second a b c z)]
  bits

theorem balance (a b c d : List X) : H s a b (c++d) =
    (J s (a++b) c d ⊕ₛ H s a b c ⊕ₛ H s a b d ⊕ₛ J s a c d ⊕ₛ J s b c d) := by
  have iso (u : Data X) : u.h a b (c++d) = (u.j (a++b) c d ⊕ₛ u.h a b c ⊕ₛ
      u.h a b d ⊕ₛ (u.r a c && u.r b d) ⊕ₛ u.j a c d ⊕ₛ u.j b c d) := by
    have e := u.mixed a b c d
    unfold join at e
    rw [Bool.xor_comm (u.h a b (c++d))] at e
    rw [isolate e.symm]
    bits
  unfold H J
  rw [iso s,iso (canonical (entry s)),recover,recover]
  bits

def lineSign (x : X) : List X → Bool
  | [] => false
  | y::ys => lineSign x ys ⊕ₛ J s [x] [y] ys

def beta : List X → List X → Bool
  | [],_ => false
  | x::xs,y => lineSign s x y ⊕ₛ beta xs y ⊕ₛ H s [x] xs y

theorem line_append (x : X) (a b : List X) :
    lineSign s x (a++b) = (lineSign s x a ⊕ₛ lineSign s x b ⊕ₛ J s [x] a b) := by
  induction a with
  | nil => simp [lineSign,J,s.jl,(canonical (entry s)).jl]
  | cons y ys ih =>
    rw [List.cons_append,lineSign,ih,lineSign.eq_2 s x y ys,assocJ]
    simp only [List.singleton_append]
    bits

theorem beta_first (a b c : List X) :
    beta s (a++b) c = (beta s a c ⊕ₛ beta s b c ⊕ₛ H s a b c) := by
  induction a with
  | nil => simp [beta,H,s.hl,(canonical (entry s)).hl]
  | cons x xs ih =>
    rw [List.cons_append,beta,ih,beta.eq_2 s c x xs,assocH]
    simp only [List.singleton_append]
    bits

theorem beta_second (a b c : List X) :
    beta s a (b++c) = (beta s a b ⊕ₛ beta s a c ⊕ₛ J s a b c) := by
  induction a with
  | nil =>
    have z := balance s [] [] b c
    simp only [List.nil_append,H,s.hl,(canonical (entry s)).hl,Bool.xor_self,
      Bool.xor_false] at z
    simpa only [beta,Bool.false_xor] using z
  | cons x xs ih =>
    rw [beta,line_append,ih,balance,beta.eq_2 s b x xs,beta.eq_2 s c x xs]
    simp only [List.singleton_append]
    bits



structure Solution (b : List X → List X → Bool) : Prop where
  single : ∀ x y, b [x] [y] = false
  left : ∀ a c d, b (a++c) d = (b a d ⊕ₛ b c d ⊕ₛ H s a c d)
  right : ∀ a c d, b a (c++d) = (b a c ⊕ₛ b a d ⊕ₛ J s a c d)

theorem solves : Solution s (beta s) where
  single x y := by
    simp [beta,lineSign,H,J,s.hr,s.jr,(canonical (entry s)).hr,(canonical (entry s)).jr]
  left := beta_first s
  right := beta_second s

theorem unique {b : List X → List X → Bool} (w : Solution s b) : b = beta s := by
  have along (x : X) (a : List X) : b [x] a = lineSign s x a := by
    induction a with
    | nil =>
      have t := w.right [x] [] []
      simp only [List.nil_append,J,s.jl,(canonical (entry s)).jl,Bool.xor_self,Bool.xor_false] at t
      exact t
    | cons y ys ih =>
      exact (w.right [x] [y] ys).trans (by rw [w.single,ih,Bool.false_xor]; rfl)
  funext a c
  induction a with
  | nil =>
    have t := w.left [] [] c
    simp only [List.nil_append,H,s.hl,(canonical (entry s)).hl,Bool.xor_self,Bool.xor_false] at t
    exact t
  | cons x xs ih =>
    exact (w.left [x] xs c).trans (by rw [along,ih]; rfl)

/-- Constructive existence and uniqueness after fixing the values on letters. -/
theorem word_resolution {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F)
    (f : X → A.Obj) :
    ∃ b, Solution (pull w f) b ∧ ∀ b', Solution (pull w f) b' → b' = b :=
  ⟨beta (pull w f),solves _,fun _ h => unique _ h⟩

/-- The freely generated example allows two independent odd colors. -/
theorem two_colors :
    let t := canonical (fun i j : Bool => i == j)
    t.r [true] [true] = true ∧ t.r [false] [false] = true ∧
    t.r [true] [false] = false ∧ t.r [false] [true] = false ∧
    t.j [true] [true] [true] = true ∧ Solution t (beta t) :=
  ⟨rfl,rfl,rfl,rfl,rfl,solves _⟩

/-- A nonzero correction is forced on an actual target, even on three letters. -/
theorem four_forced :
    let w := targetLaws 2 (by decide) rfl
    let x := generator 2 (by decide)
    let t := pull w (fun _ : Unit => x)
    t.r [()] [()] = true ∧ Solution t (beta t) ∧
    (∀ b, Solution t b → b [()] [(),()] = true) := by
  refine ⟨?_,solves _,fun b e => ?_⟩
  · rfl
  · rw [unique _ e]
    rfl

#print axioms canonical
#print axioms recover
#print axioms balance
#print axioms solves
#print axioms unique
#print axioms word_resolution
#print axioms two_colors
#print axioms four_forced
end TriDHTT.CransPowers.Coherent.Word

