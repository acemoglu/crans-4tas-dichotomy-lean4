import CransDichotomy.WordBiequivalence
/-! # Transport and sign-zero comparisons for the singleton embedding -/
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

def plain (p : Q F x y) : Prop := ∃ e : x = y, p = proj F (Mark.cast A e)
def tracks (p : Q F x y) (a : A.Hom z t) : Prop :=
  ∃ (e : z = x) (h : t = y), p = reidxQ e h (inc F a)

theorem plain_one (F : Read A) (x : A.Obj) : plain (one F x) := ⟨rfl,rfl⟩
theorem plain_pos {p : Q F x y} (h : plain p) : pos p = Label.nil := by
  obtain ⟨_,rfl⟩ := h
  rfl

include w in
theorem plain_comp {p : Q F y z} {q : Q F x y} (a : plain p) (b : plain q) :
    plain (compose p q) := by
  obtain ⟨rfl,rfl⟩ := a
  obtain ⟨rfl,rfl⟩ := b
  exact ⟨rfl,one_l w (one F x)⟩

theorem plain_change {p : Q F x y} (e : x = z) (d : y = t) (h : plain p) :
    plain (reidxQ e d p) := by cases e; cases d; exact h

theorem plain_left {p : Q F x y} (a : A.Obj) (n : Nat) (h : plain p) :
    plain (left w a n p) := by
  obtain ⟨rfl,rfl⟩ := h
  refine ⟨rfl,congrArg (proj F) (show front a n (Mark.unit A x) = Mark.unit A _ from ?_)⟩
  exact path_ext (A.G.whiskerL₂_id a x) (shnil _) rfl

theorem plain_right {p : Q F x y} (a : A.Obj) (h : plain p) :
    plain (right w p a) := by
  obtain ⟨rfl,rfl⟩ := h
  refine ⟨rfl,congrArg (proj F) (show back (Mark.unit A x) a = Mark.unit A _ from ?_)⟩
  exact path_ext (A.G.whiskerR₂_id x a) rfl rfl

theorem track_change {p : Q F x y} {a : A.Hom i l} (e : x = z) (d : y = t) (h : tracks p a) :
    tracks (reidxQ e d p) a := by cases e; cases d; exact h

include w in
theorem pre {p : Q F y z} {q : Q F x y} {a : A.Hom i l} (h : tracks p a) (k : plain q) :
    tracks (compose p q) a := by
  obtain ⟨rfl,rfl⟩ := k
  change tracks (compose p (one F _)) a
  rw [one_r w]; exact h

include w in
theorem post {p : Q F y z} {q : Q F x y} {a : A.Hom i l} (h : plain p) (k : tracks q a) :
    tracks (compose p q) a := by
  obtain ⟨rfl,rfl⟩ := h
  change tracks (compose (one F _) q) a
  rw [one_l w]; exact k

theorem tracks_left {p : Q F x y} {u : A.Hom i l} (e : z = t) (n : Nat) (h : tracks p u) :
    tracks (left w z n p) (A.whiskerL t u) := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  cases e
  exact ⟨rfl,rfl,congrArg (proj F) (show front z n (raw (A:=A) u) = raw (A:=A) _ from
    path_ext rfl (shnil n) rfl)⟩

theorem tracks_right {p : Q F x y} {u : A.Hom i l} (e : z = t) (h : tracks p u) :
    tracks (right w p z) (A.whiskerR u t) := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  cases e
  exact ⟨rfl,rfl,rfl⟩

theorem tracks_eq {p q : Q F x y} {a : A.Hom z t} (h : tracks p a) (k : tracks q a) : p = q := by
  obtain ⟨e,d,rfl⟩ := h
  obtain ⟨_,_,rfl⟩ := k
  rfl

theorem plain_eq {p q : Q F x y} (h : plain p) (k : plain q) : p = q := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := k
  rfl

theorem eval_j (x : A.Obj) : V (j x) = x :=
  (congrArg (V) (embed_obj w x)).trans (single_eval _)

theorem tracks_j (a : A.Hom x y) : tracks ((J).mapHom a) a := by
  change tracks ((erase w (J)).mapHom a) a
  rw [forget_embed]
  exact ⟨rfl,rfl,rfl⟩

theorem jpos (a : A.Hom x y) : pos ((J).mapHom a) = Label.nil := by
  obtain ⟨_,_,e⟩ := tracks_j w a
  rw [e,pos_reidxQ]; rfl

theorem jdeg (a : A.Hom x y) : deg ((J).mapHom a) = F.mapHom a := by
  obtain ⟨_,_,e⟩ := tracks_j w a
  rw [e,deg_reidxQ]; rfl

theorem jval {a b : A.Hom x y} (u : A.Hom2 a b) :
    ((J).mapHom2 u).val = (F.mapHom2 u).1 := by
  change ((erase w (J)).mapHom2 u).val = _
  rw [forget_embed]
  exact lift_val F u

theorem jcmp (a : A.Hom y z) (b : A.Hom x y) :
    ((J).mapCompHom a b).val = (F.mapCompHom a b).1 := by
  change ((erase w (J)).mapCompHom a b).val = _
  rw [forget_embed]
  exact cmp_val F a b

theorem jid (x : A.Obj) : ((J).mapIdHom x).val = false := by
  change ((erase w (J)).mapIdHom x).val = _
  rw [forget_embed]; rfl


theorem wires (a b : A.Obj) : V ((M).tensor (j a) (j b)) = V (j (A.tensor a b)) :=
  (Word.read_append (A:=A) id (j a) (j b)).trans (by rw [eval_j,eval_j,eval_j])

def ten (a b : A.Obj) : (M).Hom ((M).tensor (j a) (j b)) (j (A.tensor a b)) :=
  proj F (Mark.cast A (wires w a b))
def tenInv (a b : A.Obj) : (M).Hom (j (A.tensor a b)) ((M).tensor (j a) (j b)) :=
  proj F (Mark.cast A (wires w a b).symm)
def uni : (M).Hom (M).unit (j A.unit) :=
  proj F (Mark.cast A (eval_j w A.unit).symm)
def uniInv : (M).Hom (j A.unit) (M).unit :=
  proj F (Mark.cast A (eval_j w A.unit))

def clean {a b : (M).Obj} (u : (M).Hom a b) : Prop := plain (F:=F) u
theorem clean_id (a : (M).Obj) : clean w ((M).id₁ a) := plain_one F _
theorem clean_cast {a b : (M).Obj} (e : a = b) : clean w ((M).eqToHom₁ e) := by
  cases e; exact clean_id w _
theorem clean_ten (a b : A.Obj) : clean w (ten w a b) := ⟨_,rfl⟩
theorem clean_tenInv (a b : A.Obj) : clean w (tenInv w a b) := ⟨_,rfl⟩
theorem clean_uni : clean w (uni w) := ⟨_,rfl⟩
theorem clean_uniInv : clean w (uniInv w) := ⟨_,rfl⟩
theorem clean_mul {a b d : (M).Obj} {v : (M).Hom b d} {u : (M).Hom a b}
    (g : clean w v) (f : clean w u) : clean w ((M).comp₁ v u) := plain_comp w g f
theorem clean_l {a b : (M).Obj} {u : (M).Hom a b} (d : (M).Obj)
    (f : clean w u) : clean w ((M).whiskerL d u) :=
  plain_change (Word.read_append (A:=A) id d a).symm (Word.read_append (A:=A) id d b).symm
    (plain_left w (V d) (List.length d) f)
theorem clean_r {a b : (M).Obj} {u : (M).Hom a b} (d : (M).Obj)
    (f : clean w u) : clean w ((M).whiskerR u d) :=
  plain_change (Word.read_append (A:=A) id a d).symm (Word.read_append (A:=A) id b d).symm
    (plain_right w (V d) f)

def cleanIso {a b : (M).Obj} {u v : (M).Hom a b} (h : clean w u) (k : clean w v) :
    (M).homBicat.Iso2 u v := eqIso (K:=W) (plain_eq h k)

theorem pad_l (a : A.Obj) (u : A.Hom x y) :
    (M).comp₁ (ten w a y) ((M).whiskerL (j a) ((J).mapHom u)) =
    (M).comp₁ ((J).mapHom (A.whiskerL a u)) (ten w a x) := by
  apply tracks_eq _ (pre w (tracks_j w _) (clean_ten w a x))
  apply post w (clean_ten w a y)
  exact track_change (Word.read_append (A:=A) id (j a) (j x)).symm
    (Word.read_append (A:=A) id (j a) (j y)).symm
    (tracks_left w (eval_j w a) (List.length (j a)) (tracks_j w u))

theorem pad_r (u : A.Hom x y) (a : A.Obj) :
    (M).comp₁ (ten w y a) ((M).whiskerR ((J).mapHom u) (j a)) =
    (M).comp₁ ((J).mapHom (A.whiskerR u a)) (ten w x a) := by
  apply tracks_eq _ (pre w (tracks_j w _) (clean_ten w x a))
  apply post w (clean_ten w y a)
  exact track_change (Word.read_append (A:=A) id (j x) (j a)).symm
    (Word.read_append (A:=A) id (j y) (j a)).symm
    (tracks_right w (eval_j w a) (tracks_j w u))



def marked (p : Q F x y) (u : A.Hom z t) : Prop :=
  ∃ q : Q F x y, tracks q u ∧ Realized p q false ∧ Realized q p false

theorem re_mark {p : Q F x y} {u : A.Hom i l} (e : x = z) (h : y = t) (m : marked p u) :
    marked (reidxQ e h p) u := by cases e; cases h; exact m

include w in
theorem post_mark {p : Q F y z} {q : Q F x y} {u : A.Hom i l} (h : plain p) (k : marked q u) :
    marked (compose p q) u := by
  obtain ⟨rfl,rfl⟩ := h
  change marked (compose (one F _) q) u
  rw [one_l w]; exact k

theorem cross_mark (x y : A.Obj) : marked (proj F (cross w id (j x) (j y))) (A.R x y) := by
  let g := cross w id (j x) (j y)
  have z : g.phase = false := by
    change Word.beta (Word.pull w id) (j x) (j y) = false
    erw [embed_obj,embed_obj]
    exact (Word.solves _).single _ _
  have tr : tracks (inc F g.run) (A.R x y) := by
    change tracks (inc F (A.R (V (j x)) (V (j y)))) _
    erw [eval_j,eval_j]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨inc F g.run,tr,?_,?_⟩
  · have e := Pair.invZero (P:=base w) (compare w g) ((compare_phase w g).trans z)
    exact e ▸ (show Realized (proj F g) (inc F g.run) ((base w).val (compare w g).inv) from
      (compare w g).inv.property)
  · have e := (compare_phase w g).trans z
    exact e ▸ (show Realized (inc F g.run) (proj F g) (compare w g).hom.val from
      (compare w g).hom.property)

theorem compareR (x y : A.Obj) :
    let p := (M).comp₁ (ten w y x) ((M).R (j x) (j y))
    let q := (M).comp₁ ((J).mapHom (A.R x y)) (ten w x y)
    Realized p q false ∧ Realized q p false := by
  have m := post_mark w (clean_ten w y x) (re_mark
    (Word.read_append (A:=A) id (j x) (j y)).symm
    (Word.read_append (A:=A) id (j y) (j x)).symm (cross_mark w x y))
  obtain ⟨q,t,h⟩ := m
  rw [tracks_eq t (pre w (tracks_j w (A.R x y)) (clean_ten w x y))] at h
  exact h

def braiding (x y : A.Obj) : (M).homBicat.Iso2
    ((M).comp₁ (ten w y x) ((M).R (j x) (j y)))
    ((M).comp₁ ((J).mapHom (A.R x y)) (ten w x y)) :=
  ⟨⟨false,(compareR w x y).1⟩,⟨false,(compareR w x y).2⟩,Subtype.ext rfl,Subtype.ext rfl⟩

def padL (a : A.Obj) (u : A.Hom x y) := eqIso (K:=W) (pad_l w a u)
def padR (u : A.Hom x y) (a : A.Obj) := eqIso (K:=W) (pad_r w u a)

theorem padL_zero (a : A.Obj) (u : A.Hom x y) : (padL w a u).hom.val = false :=
  eqIso_zero (words w) _
theorem padR_zero (u : A.Hom x y) (a : A.Obj) : (padR w u a).hom.val = false :=
  eqIso_zero (words w) _
#print axioms braiding
#print axioms padL
#print axioms padR
end TriDHTT.CransPowers.Coherent.Equiv

