import CransDichotomy.MarkedCells
/-!
# Homwise rigid quotient with horizontal composition

A concrete instance of the rigid quotient mechanism of Mimram, Theorem 2.16.
The equivalence relation uses actual two-way links. The hom predicate
requires realization at every pair of representatives. No global
selection of representatives, and no fullness of the readout, is used.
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

def rel (F : Read A) (x y : A.Obj) : Setoid (Path A x y) :=
  ⟨Same F, functor⟩ where
  functor : Equivalence (Same F (x:=x) (y:=y)) :=
    ⟨Same.refl F,fun h => Same.symm h,fun h k => Same.trans h k⟩

abbrev Q (F : Read A) (x y : A.Obj) := Quotient (rel F x y)
def proj (F : Read A) (f : Path A x y) : Q F x y := Quotient.mk _ f
theorem sound {a b : Path A x y} (e : Same F a b) : proj F a = proj F b := Quotient.sound e
theorem exactQ {a b : Path A x y} (e : proj F a = proj F b) : Same F a b := Quotient.exact e

def pos (p : Q F x y) : Label := Quotient.lift Path.pos (by
  intro a b e
  obtain ⟨u⟩ := (show Same F a b from e).1
  exact u.pos) p

def compose (g : Q F y z) (f : Q F x y) : Q F x z :=
  Quotient.lift₂ (fun a b => proj F (mul F a b))
    (fun _ _ _ _ v u => sound (Same.horiz v u)) g f

theorem pos_comp (g : Q F y z) (f : Q F x y) :
    pos (compose g f) = plus (pos g) (pos f) := by
  induction g using Quotient.inductionOn
  induction f using Quotient.inductionOn
  rfl

def Realized (p q : Q F x y) (s : Bool) : Prop :=
  ∀ a b : Path A x y, proj F a = p → proj F b = q → ∃ u : Cell a b, norm F a b u = s

abbrev Two (p q : Q F x y) := { s : Bool // Realized p q s }

def push (F : Read A) (a b : Path A x y) (u : Cell a b) : Two (proj F a) (proj F b) :=
  ⟨norm F a b u,by
    intro i j e d
    obtain ⟨l⟩ := (exactQ e).1
    obtain ⟨r⟩ := (exactQ d).2
    refine ⟨A.vcomp r.cell (A.vcomp u l.cell),?_⟩
    rw [norm_v F i b j,norm_v F i a b,l.zero,r.zero,Bool.xor_false,Bool.false_xor]⟩

theorem faithful (w : Laws A F) (a b : Path A x y) {u v : Cell a b}
    (e : push F a b u = push F a b v) : u = v := norm_inj w a b (congrArg Subtype.val e)

theorem full (F : Read A) (a b : Path A x y) (v : Two (proj F a) (proj F b)) :
    ∃ u : Cell a b, push F a b u = v := by
  obtain ⟨u,e⟩ := v.property a b rfl rfl
  exact ⟨u,Subtype.ext e⟩

theorem covered (p : Q F x y) : ∃ a, proj F a = p := by
  induction p using Quotient.inductionOn with | _ a => exact ⟨a,rfl⟩

def ident (p : Q F x y) : Two p p := ⟨false,by
  intro a b e d
  obtain ⟨u⟩ := (exactQ (e.trans d.symm)).1
  exact ⟨u.cell,u.zero⟩⟩

def vert {p q r : Q F x y} (v : Two q r) (u : Two p q) : Two p r :=
  ⟨v.val ⊕ₛ u.val,by
    intro a b e d
    obtain ⟨i,t⟩ := covered q
    obtain ⟨l,hl⟩ := u.property a i e t
    obtain ⟨r,hr⟩ := v.property i b t d
    exact ⟨A.vcomp r l,by rw [norm_v F a i b,hl,hr]⟩⟩

def horiz {p q : Q F x y} {r s : Q F y z} (v : Two r s) (u : Two p q) :
    Two (compose r p) (compose s q) :=
  ⟨v.val ⊕ₛ u.val ⊕ₛ c (pos r) (pos p) ⊕ₛ c (pos s) (pos q),by
    obtain ⟨a,rfl⟩ := covered p
    obtain ⟨b,rfl⟩ := covered q
    obtain ⟨d,rfl⟩ := covered r
    obtain ⟨e,rfl⟩ := covered s
    obtain ⟨l,hl⟩ := u.property a b rfl rfl
    obtain ⟨k,hk⟩ := v.property d e rfl rfl
    rw [← hl,← hk]
    change Realized _ _ (_ ⊕ₛ _ ⊕ₛ c d.pos a.pos ⊕ₛ c e.pos b.pos)
    rw [← norm_h]
    exact (push F (mul F d a) (mul F e b) (A.hcomp k l)).property⟩

theorem push_v (F : Read A) (a b d : Path A x y) (v : Cell b d) (u : Cell a b) :
    push F a d (A.vcomp v u) = vert (push F b d v) (push F a b u) :=
  Subtype.ext (norm_v F a b d v u)

theorem push_h (F : Read A) (d e : Path A y z) (a b : Path A x y) (v : Cell d e) (u : Cell a b) :
    push F (mul F d a) (mul F e b) (A.hcomp v u) = horiz (push F d e v) (push F a b u) :=
  Subtype.ext (norm_h F d e a b v u)


def one (F : Read A) (x : A.Obj) := proj F (unit A x)
theorem one_l (w : Laws A F) (a : Q F x y) : compose (one F y) a = a := by
  obtain ⟨f,rfl⟩ := covered a
  exact congrArg (proj F) (mul_left w f)
theorem one_r (w : Laws A F) (a : Q F x y) : compose a (one F x) = a := by
  obtain ⟨f,rfl⟩ := covered a
  exact congrArg (proj F) (mul_right w f)
theorem assocQ (a : Q F z t) (b : Q F y z) (d : Q F x y) :
    compose (compose a b) d = compose a (compose b d) := by
  obtain ⟨i,rfl⟩ := covered a
  obtain ⟨j,rfl⟩ := covered b
  obtain ⟨k,rfl⟩ := covered d
  exact congrArg (proj F) (mul_assoc F i j k)

def core (w : Laws A F) : Strict2CatCore where
  Obj := A.Obj
  Hom := Q F
  Hom2 := Two
  id₁ := one F
  comp₁ := compose
  id_comp₁ := one_l w
  comp₁_id := one_r w
  assoc₁ := assocQ
  id₂ := ident
  vcomp := vert
  id_vcomp _ := Subtype.ext (Bool.false_xor _)
  vcomp_id _ := Subtype.ext (Bool.xor_false _)
  vcomp_assoc _ _ _ := Subtype.ext (Bool.xor_assoc _ _ _)
  hcomp := horiz
  hcomp_id _ _ := by apply Subtype.ext; simp [horiz,ident]
  interchange := by
    intros
    apply Subtype.ext
    simp only [vert,horiz]
    bits

theorem eqPhase (w : Laws A F) {a b : Q F x y} (e : a = b) :
    ((core w).eqToHom₂ e).val = false := by cases e; rfl
theorem pos_one (F : Read A) (x : A.Obj) : pos (one F x) = Label.nil := rfl

private theorem coherence0 (w : Laws A F) {a b : Q F x y} (u : Two a b) :
    (vert ((core w).eqToHom₂ (one_l w b)) (horiz (ident (one F y)) u)).val =
      (vert u ((core w).eqToHom₂ (one_l w a))).val := by
    simp only [vert,horiz,ident,pos_one,cz,eqPhase,Bool.xor_false,Bool.false_xor]

private theorem coherence1 (w : Laws A F) {a b : Q F x y} (u : Two a b) :
    (vert ((core w).eqToHom₂ (one_r w b)) (horiz u (ident (one F x)))).val =
      (vert u ((core w).eqToHom₂ (one_r w a))).val := by
    simp only [vert,horiz,ident,pos_one,zc,eqPhase,Bool.xor_false,Bool.false_xor]

private theorem coherence2 (w : Laws A F) {a b : Q F z t} {d e : Q F y z} {i j : Q F x y}
    (u : Two a b) (v : Two d e) (r : Two i j) :
    (vert ((core w).eqToHom₂ (assocQ b e j)) (horiz (horiz u v) r)).val =
      (vert (horiz u (horiz v r)) ((core w).eqToHom₂ (assocQ a d i))).val := by
    simp only [vert,horiz,eqPhase,pos_comp,cl,cr]
    bits

def quotient (w : Laws A F) : Strict2Cat where
  toStrict2CatCore := core w
  id_hcomp u := Subtype.ext (coherence0 w u)
  hcomp_id_right u := Subtype.ext (coherence1 w u)
  hcomp_assoc u v r := Subtype.ext (coherence2 w u v r)

theorem contracts (w : Laws A F) {a b : Path A x y} (u : Link F a b) (v : Link F b a) :
    push F a b u.cell = (quotient w).eqToHom₂ (sound (show Same F a b from ⟨⟨u⟩,⟨v⟩⟩)) :=
  Subtype.ext (u.zero.trans (eqPhase w _).symm)

theorem local_equivalence (w : Laws A F) (x y : A.Obj) :
    (∀ p : Q F x y, ∃ a, proj F a = p) ∧
    (∀ a b : Path A x y, ∀ v : Two (proj F a) (proj F b),
      ∃ u : Cell a b, push F a b u = v ∧ ∀ u', push F a b u' = v → u' = u) := by
  refine ⟨covered,fun a b v => ?_⟩
  obtain ⟨u,e⟩ := full F a b v
  exact ⟨u,e,fun _ d => faithful w a b (d.trans e.symm)⟩

#print axioms push_h
#print axioms push_v
#print axioms quotient
#print axioms contracts
#print axioms local_equivalence
end TriDHTT.CransPowers.Coherent.Mark

