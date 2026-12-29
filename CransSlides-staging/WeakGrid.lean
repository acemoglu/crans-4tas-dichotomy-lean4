import WeakCritical
namespace TriDHTT.CransPowers.Adjoint.Wire.Packed
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {x y z i j k : A.Obj}

theorem both {a b c d : SetC A} (h : a = b) (k : c = d) : V a c = V b d := by rw [h,k]

theorem row_image (g : A.Hom y z) (f : A.Hom x y) (v : A.Hom i j) :
    pack (A := A) (Coherent.Grid.rows A.G (A.inter g v) (A.inter f v)) =
      V (H (pack (A.inter g v)) (I (A.whiskerR f i)))
        (H (I (A.whiskerR g j)) (pack (A.inter f v))) := by
  unfold Coherent.Grid.rows
  refine (vl _ _).trans ((pv _ _).trans ?_)
  refine both (ph _ _) ((vl _ _).trans ((vr _ _).trans (ph _ _)))

theorem col_image (u : A.Hom x y) (g : A.Hom j k) (f : A.Hom i j) :
    pack (A := A) (Coherent.Grid.cols A.G (A.inter u g) (A.inter u f)) =
      V (H (I (A.whiskerL y g)) (pack (A.inter u f)))
        (H (pack (A.inter u g)) (I (A.whiskerL x f))) := by
  unfold Coherent.Grid.cols
  refine (vl _ _).trans ((pv _ _).trans ?_)
  exact both (ph _ _) ((vl _ _).trans ((vr _ _).trans (ph _ _)))

theorem removeTile {p q r u : A.Hom x y} (s : A.Hom2 q r) (t : A.Hom2 p q)
    (a : p = u) (b : q = u) (h : A.vcomp (A.eqToHom₂ b) t = A.eqToHom₂ a) :
    pack (A := A) (A.vcomp s t) = pack s := by
  subst u; subst p
  have e : t = A.id₂ q := (A.hom2Cat.id_vcomp t).symm.trans h
  rw [e]; exact vr s rfl

theorem row_cancel (g : A.Hom y x) (f : A.Hom x y) (v : A.Hom i j)
    (t : A.Hom2 (A.id₁ x) (A.comp₁ g f)) :
    V (V (H (pack (A.inter g v)) (I (A.whiskerR f i)))
      (H (I (A.whiskerR g j)) (pack (A.inter f v))))
      (H (right j (pack t)) (I (A.whiskerL x v))) =
    H (I (A.whiskerL x v)) (right i (pack t)) := by
  have n := congrArg (pack (A := A)) (Coherent.Grid.natural A.G t (A.id₂ v)
    (.tile (A.id₁ x) v) (.row (.tile g v) (.tile f v)))
  refine ((pv _ _).trans (both (row_image g f v) ?_)).symm.trans (n.symm.trans ?_)
  · unfold Coherent.Grid.source
    rw [A.G.whiskerL₃_id]
    exact (ph _ _).trans (congrArg (fun w => H w _) (rpack t j))
  refine (removeTile _ _ _ _ (A.G.inter_id_left x v)).trans ?_
  unfold Coherent.Grid.target
  rw [A.G.whiskerL₃_id]
  exact (ph _ _).trans (congrArg (H _) (rpack t i))

theorem col_cancel (u : A.Hom x y) (g : A.Hom j i) (f : A.Hom i j)
    (t : A.Hom2 (A.id₁ i) (A.comp₁ g f)) :
    H (L y (pack t)) (I (A.whiskerR u i)) =
    V (V (H (I (A.whiskerL y g)) (pack (A.inter u f)))
      (H (pack (A.inter u g)) (I (A.whiskerL x f))))
      (H (I (A.whiskerR u i)) (L x (pack t))) := by
  have n := congrArg (pack (A := A)) (Coherent.Grid.natural A.G (A.id₂ u) t
    (.tile u (A.id₁ i)) (.col (.tile u g) (.tile u f)))
  refine ((removeTile _ _ _ _ (A.G.inter_id_right u i)).trans ?_).symm.trans
    (n.trans ((pv _ _).trans (both (col_image u g f) ?_)))
  · unfold Coherent.Grid.target
    rw [A.G.whiskerR₃_id]
    exact (ph _ _).trans (congrArg (fun w => H w _) (pl y t))
  · unfold Coherent.Grid.source
    rw [A.G.whiskerR₃_id]
    exact (ph _ _).trans (congrArg (H _) (pl x t))

theorem col_transport (u : A.Hom x y) {k : A.Obj} (g : A.Hom j k) (f : A.Hom i j)
    (e : k = i) (t : A.Hom2 (A.id₁ i) (reidxA A rfl e (A.comp₁ g f))) :
    H (L y (pack t)) (I (A.whiskerR u i)) =
    V (V (H (I (A.whiskerL y g)) (pack (A.inter u f)))
      (H (pack (A.inter u g)) (I (A.whiskerL x f))))
      (H (I (A.whiskerR u i)) (L x (pack t))) := by
  subst k
  exact col_cancel u g f t

theorem cutOuter (A : Braided) (l : List A.Obj) (d : Option A.Obj)
    {a b : Step} (h : Opp a b) (c : Step) :
    put d (see (edge A l (.cut h [c]))) =
      H (put d (U A b.1 b.2 (swapAt c.1 l))) (put d (S A c.1 c.2 l)) := by
  rw [cut_over]
  cases d with
  | none => rfl
  | some x => exact (congrArg (L x) (ph _ _).symm).trans (lh _ _ _)

theorem cutInner (A : Braided) (l : List A.Obj) (d : Option A.Obj)
    (a : Step) {b c : Step} (h : Opp b c) :
    put d (see (edge A l (.under a (.cut h [])))) =
      H (put d (S A a.1 a.2 l)) (put d (U A c.1 c.2 l)) := by
  rw [cut_under]
  cases d with
  | none => rfl
  | some x => exact (congrArg (L x) (ph _ _).symm).trans (lh _ _ _)

/-- The cube with a general inner face. Specialising that face to the
interchanger gives Coherent.Grid.cube. Here it includes all suffix transports. -/
theorem cube_image {m : A.Obj} (u : A.Hom x y) (a : A.Hom j k) (b : A.Hom i j)
    (c : A.Hom m k) (d : A.Hom i m) (t : A.Hom2 (A.comp₁ a b) (A.comp₁ c d)) :
    V (H (L y (pack t)) (I (A.whiskerR u i)))
      (V (H (I (A.whiskerL y a)) (pack (A.inter u b)))
         (H (pack (A.inter u a)) (I (A.whiskerL x b)))) =
    V (V (H (I (A.whiskerL y c)) (pack (A.inter u d)))
         (H (pack (A.inter u c)) (I (A.whiskerL x d))))
      (H (I (A.whiskerR u k)) (L x (pack t))) := by
  have n := congrArg (pack (A := A)) (Coherent.Grid.natural A.G (A.id₂ u) t
    (.col (.tile u a) (.tile u b)) (.col (.tile u c) (.tile u d)))
  have left : pack (A := A) (Coherent.Grid.target A.G (A.id₂ u) t) =
      H (L y (pack t)) (I (A.whiskerR u i)) := by
    unfold Coherent.Grid.target
    rw [A.G.whiskerR₃_id]
    exact (ph _ _).trans (congrArg (fun w => H w _) (pl y t))
  have right : pack (A := A) (Coherent.Grid.source A.G (A.id₂ u) t) =
      H (I (A.whiskerR u k)) (L x (pack t)) := by
    unfold Coherent.Grid.source
    rw [A.G.whiskerR₃_id]
    exact (ph _ _).trans (congrArg (H _) (pl x t))
  exact ((pv _ _).trans (both left (col_image u a b))).symm.trans
    (n.trans ((pv _ _).trans (both (col_image u c d) right)))

theorem cube_transport {m k' : A.Obj} (u : A.Hom x y) (a : A.Hom j k) (b : A.Hom i j)
    (c : A.Hom m k') (d : A.Hom i m) (e : k = k')
    (t : A.Hom2 (reidxA A rfl e (A.comp₁ a b)) (A.comp₁ c d)) :
    V (H (L y (pack t)) (I (A.whiskerR u i)))
      (V (H (I (A.whiskerL y a)) (pack (A.inter u b)))
         (H (pack (A.inter u a)) (I (A.whiskerL x b)))) =
    V (V (H (I (A.whiskerL y c)) (pack (A.inter u d)))
         (H (pack (A.inter u c)) (I (A.whiskerL x d))))
      (H (I (A.whiskerR u k')) (L x (pack t))) := by
  subst k'
  exact cube_image u a b c d t

#print axioms row_cancel
#print axioms col_transport
#print axioms cube_transport

end TriDHTT.CransPowers.Adjoint.Wire.Packed

namespace TriDHTT.CransPowers.Adjoint.Wire.Packed
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable (A : Braided) (l : List A.Obj)
theorem opp (i : Nat) (s : Bool) : Opp (i,s) (i,!s) :=
  ⟨rfl, by change s ≠ !s; cases s <;> decide⟩

def front {a b c : Step} (h : Opp a b) (k : Far b c) (d : Far a c) : Prop :=
    edge A l (.cut h (c :: [])) =
    ((edge A l (.under a (.swap k []))).seq (edge A l (.swap d (b :: [])))).seq
      (edge A l (.under c (.cut h [])))

abbrev frontAt {i j : Nat} (h : i+2 ≤ j) (s t : Bool) :=
  front A l (a := (j,s)) (b := (j,!s)) (c := (i,t)) (opp j s) (h) (h)

theorem frontShift {i j : Nat} (h : i+2 ≤ j) (s t : Bool) (x : A.Obj) (ih : frontAt A l h s t) :
    frontAt A (x :: l) (Nat.succ_le_succ h) s t := by
  unfold frontAt front at ih ⊢
  have z := from_eq A l (some x) ih
  apply recover
  simp only [pvS] at z ⊢
  erw [outer,inner,cutOuter,cutInner] at z ⊢
  simp only [put,swUp,C_shift,S_cons,U_cons] at z ⊢
  exact z

def rear {a b c : Step} (h : Far a b) (k : Opp b c) (d : Far a c) : Prop :=
    ((edge A l (.swap h (c :: []))).seq (edge A l (.under b (.swap d [])))).seq
      (edge A l (.cut k (a :: []))) = edge A l (.under a (.cut k []))

abbrev rearAt {i j : Nat} (h : i+2 ≤ j) (s t : Bool) :=
  rear A l (a := (j,s)) (b := (i,t)) (c := (i,!t)) (h) (opp i t) (h)

theorem rearShift {i j : Nat} (h : i+2 ≤ j) (s t : Bool) (x : A.Obj) (ih : rearAt A l h s t) :
    rearAt A (x :: l) (Nat.succ_le_succ h) s t := by
  unfold rearAt rear at ih ⊢
  have z := from_eq A l (some x) ih
  apply recover
  simp only [pvS] at z ⊢
  erw [outer,inner,cutOuter,cutInner] at z ⊢
  simp only [put,swUp,C_shift,S_cons,U_cons] at z ⊢
  exact z

def triple {a b c : Step} (h : Far a b) (k : Far b c) (d : Far a c) : Prop :=
    ((edge A l (.swap h (c :: []))).seq (edge A l (.under b (.swap d [])))).seq
      (edge A l (.swap k (a :: []))) =
    ((edge A l (.under a (.swap k []))).seq (edge A l (.swap d (b :: [])))).seq
      (edge A l (.under c (.swap h [])))

abbrev tripleAt {i j k : Nat} (h : i+2 ≤ j) (g : j+2 ≤ k) (s t r : Bool) :=
  triple A l (a := (k,s)) (b := (j,t)) (c := (i,r)) (g) (h) (Nat.le_trans h (Nat.le_trans (Nat.le_add_right j 2) g))

theorem tripleShift {i j k : Nat} (h : i+2 ≤ j) (g : j+2 ≤ k) (s t r : Bool) (x : A.Obj) (ih : tripleAt A l h g s t r) :
    tripleAt A (x :: l) (Nat.succ_le_succ h) (Nat.succ_le_succ g) s t r := by
  unfold tripleAt triple at ih ⊢
  have z := from_eq A l (some x) ih
  apply recover
  simp only [pvS] at z ⊢
  erw [outer,inner,outer,inner,outer,inner] at z ⊢
  simp only [put,swUp,C_shift,S_cons] at z ⊢
  exact z

end TriDHTT.CransPowers.Adjoint.Wire.Packed


namespace TriDHTT.CransPowers.Adjoint.Wire.Packed
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable (A : Braided) (l : List A.Obj)
theorem sw0 (x y : A.Obj) (l : List A.Obj) : swapAt 0 (x::y::l) = y::x::l := rfl

theorem frontZero (j : Nat) (s t : Bool) (x y : A.Obj) :
    frontAt A (x :: y :: l) (i := 0) (j := j+2) (Nat.le_add_left 2 j) s t := by
  unfold frontAt front
  apply recover
  simp only [pvS]
  erw [outer,inner,cutOuter,cutInner]
  simp only [put,swTwo,sw0,C_zero,S_zero,S_two,U_two]

  cases s <;> exact col_transport _ _ _ _ (expandStep A j _ l).hom

theorem rearZero (j : Nat) (s t : Bool) (x y : A.Obj) :
    rearAt A (x :: y :: l) (i := 0) (j := j+2) (Nat.le_add_left 2 j) s t := by
  unfold rearAt rear
  apply recover
  simp only [pvS]
  erw [outer,inner,cutOuter,cutInner]
  simp only [put,swTwo,sw0,C_zero,S_zero,S_two,U_zero]

  cases t
  · exact row_cancel _ _ (evalStep A j s l) (unitAt A true x y).hom
  · exact row_cancel _ _ (evalStep A j s l) (unitAt A false x y).hom

theorem tripleZero {j k : Nat} (g : j+2 ≤ k) (s t r : Bool) (x y : A.Obj) :
    tripleAt A (x :: y :: l) (i := 0) (j := j+2) (k := k+2) (Nat.le_add_left 2 j) (Nat.succ_le_succ (Nat.succ_le_succ g)) s t r := by
  unfold tripleAt triple
  apply recover
  rw [Link.assoc]
  simp only [pvS]
  erw [outer,inner,outer,inner,outer,inner]
  simp only [put,swTwo,sw0,C_pair,C_zero,S_zero,S_two]

  exact cube_transport (braid A r x y)
    (evalStep A j t (swapAt k l)) (evalStep A k s l)
    (evalStep A k s (swapAt j l)) (evalStep A j t l)
    (congrArg (foldObj A) (swapAt_comm ((comm_iff j k).mpr (.inl g)) l))
    (evalStep_comm_lt A g t s l).hom

#print axioms frontZero
#print axioms rearZero
#print axioms tripleZero

end TriDHTT.CransPowers.Adjoint.Wire.Packed


namespace TriDHTT.CransPowers.Adjoint.Wire.Packed
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable (A : Braided)
theorem swNil (i : Nat) : swapAt (α := A.Obj) i [] = [] := by cases i <;> rfl
theorem swOne (i : Nat) (x : A.Obj) : swapAt i [x] = [x] := by cases i <;> rfl
theorem hunit {A : Braided} (x : A.Obj) :
    H (I (A.id₁ x)) (I (A.id₁ x)) = I (A.id₁ x) := pre_id _
theorem vunit {A : Braided} (x : A.Obj) :
    V (I (A.id₁ x)) (I (A.id₁ x)) = I (A.id₁ x) :=
  (pv _ _).symm.trans (congrArg (pack (A := A)) (A.hom2Cat.id_vcomp _))

theorem frontNil {i j : Nat} (h : i+2 ≤ j) (s t : Bool) :
    frontAt A [] h s t := by
  unfold frontAt front
  apply recover
  simp only [pvS]
  erw [outer,inner,cutOuter,cutInner]
  simp only [put,swNil,S_nil,C_nil,U_nil,hunit,vunit]

theorem frontOne {i j : Nat} (h : i+2 ≤ j) (s t : Bool) (x : A.Obj) :
    frontAt A [x] h s t := by
  unfold frontAt front
  apply recover
  simp only [pvS]
  erw [outer,inner,cutOuter,cutInner]
  simp only [put,swOne,S_single,C_single,U_one,hunit,vunit]

theorem rearNil {i j : Nat} (h : i+2 ≤ j) (s t : Bool) :
    rearAt A [] h s t := by
  unfold rearAt rear
  apply recover
  simp only [pvS]
  erw [outer,inner,cutOuter,cutInner]
  simp only [put,swNil,S_nil,C_nil,U_nil,hunit,vunit]

theorem rearOne {i j : Nat} (h : i+2 ≤ j) (s t : Bool) (x : A.Obj) :
    rearAt A [x] h s t := by
  unfold rearAt rear
  apply recover
  simp only [pvS]
  erw [outer,inner,cutOuter,cutInner]
  simp only [put,swOne,S_single,C_single,U_one,hunit,vunit]

theorem tripleNil {i j k : Nat} (h : i+2 ≤ j) (g : j+2 ≤ k) (s t r : Bool) :
    tripleAt A [] h g s t r := by
  unfold tripleAt triple
  apply recover
  simp only [pvS]
  erw [outer,inner,outer,inner,outer,inner]
  simp only [put,swNil,S_nil,C_nil,hunit,vunit]

theorem tripleOne {i j k : Nat} (h : i+2 ≤ j) (g : j+2 ≤ k) (s t r : Bool) (x : A.Obj) :
    tripleAt A [x] h g s t r := by
  unfold tripleAt triple
  apply recover
  simp only [pvS]
  erw [outer,inner,outer,inner,outer,inner]
  simp only [put,swOne,S_single,C_single,hunit,vunit]

end TriDHTT.CransPowers.Adjoint.Wire.Packed


namespace TriDHTT.CransPowers.Adjoint.Wire.Packed
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable (A : Braided)

theorem frontAll (l : List A.Obj) {i j : Nat} (h : i+2 ≤ j) (s t : Bool) :
    frontAt A l h s t := by
  induction i generalizing j l with
  | zero =>
    obtain _|_|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)).elim
    obtain _|⟨x,_|⟨y,l⟩⟩ := l
    · exact frontNil A h s t
    · exact frontOne A h s t x
    · exact frontZero A l j s t x y
  | succ i ih =>
    obtain _|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    cases l with
    | nil => exact frontNil A h s t
    | cons x l =>
      exact frontShift A l (Nat.le_of_succ_le_succ h) s t x
        (ih l (Nat.le_of_succ_le_succ h))

theorem rearAll (l : List A.Obj) {i j : Nat} (h : i+2 ≤ j) (s t : Bool) :
    rearAt A l h s t := by
  induction i generalizing j l with
  | zero =>
    obtain _|_|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)).elim
    obtain _|⟨x,_|⟨y,l⟩⟩ := l
    · exact rearNil A h s t
    · exact rearOne A h s t x
    · exact rearZero A l j s t x y
  | succ i ih =>
    obtain _|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    cases l with
    | nil => exact rearNil A h s t
    | cons x l =>
      exact rearShift A l (Nat.le_of_succ_le_succ h) s t x
        (ih l (Nat.le_of_succ_le_succ h))

theorem tripleAll (l : List A.Obj) {i j k : Nat} (h : i+2 ≤ j) (g : j+2 ≤ k) (s t r : Bool) :
    tripleAt A l h g s t r := by
  induction i generalizing j k l with
  | zero =>
    obtain _|_|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)).elim
    obtain _|_|k := k
    · exact (Nat.not_succ_le_zero _ g).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ g)).elim
    obtain _|⟨x,_|⟨y,l⟩⟩ := l
    · exact tripleNil A h g s t r
    · exact tripleOne A h g s t r x
    · exact tripleZero A l (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ g)) s t r x y
  | succ i ih =>
    obtain _|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    obtain _|k := k
    · exact (Nat.not_succ_le_zero _ g).elim
    cases l with
    | nil => exact tripleNil A h g s t r
    | cons x l =>
      exact tripleShift A l (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ g) s t r x
        (ih l (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ g))

#print axioms frontAll
#print axioms rearAll
#print axioms tripleAll

end TriDHTT.CransPowers.Adjoint.Wire.Packed



/-! Coherence of the actual signed adjacent-step evaluator for arbitrary
Braided. There is no scalar parameter in these statements. -/
namespace TriDHTT.CransPowers.Adjoint.Wire.Packed
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable (A : Braided) (l : List A.Obj) {a b c : Step}
theorem first_pair (h : Opp a b) (k : Far b c) (d : Far a c) : front A l h k d := by
  rcases a with ⟨j,s⟩
  rcases b with ⟨m,r⟩
  rcases c with ⟨i,t⟩
  obtain ⟨(e : j = m),(n : s ≠ r)⟩ := h
  subst m
  have z : r = !s := by cases r <;> cases s <;> first | rfl | contradiction
  subst r
  exact frontAll A l (i := i) (j := j) k s t

theorem second_pair (h : Far a b) (k : Opp b c) (d : Far a c) : rear A l h k d := by
  rcases a with ⟨j,s⟩
  rcases b with ⟨i,t⟩
  rcases c with ⟨m,r⟩
  obtain ⟨(e : i = m),(n : t ≠ r)⟩ := k
  subst m
  have z : r = !t := by cases r <;> cases t <;> first | rfl | contradiction
  subst r
  exact rearAll A l (i := i) (j := j) h s t

theorem third_pair (h : Far a b) (k : Far b c) (d : Far a c) : triple A l h k d :=
  tripleAll A l (i := c.1) (j := b.1) (k := a.1) k h a.2 b.2 c.2

theorem critical : Critical A l where
  cut_swap {a b c} h k d t := by
    let p : Coherent.Diamond.Path [a,b,c] [c] := .next (.cut h _) (.stop _)
    let q : Coherent.Diamond.Path [a,b,c] [c] := .next (.under a (.swap k []))
      (.next (.swap d _) (.next (.under c (.cut h [])) (.stop _)))
    have r := suffix A l t p q (by
      simpa only [front,p,q,path,Link.right,Link.assoc] using first_pair A (base A l t) h k d)
    simpa only [p,q,Coherent.Diamond.Path.pad,Edge.pad,List.nil_append,List.cons_append,
      path,Link.right,Link.assoc] using r
  swap_cut {a b c} h k d t := by
    let p : Coherent.Diamond.Path [a,b,c] [a] := .next (.swap h _) (.next (.under b (.swap d []))
      (.next (.cut k _) (.stop _)))
    let q : Coherent.Diamond.Path [a,b,c] [a] := .next (.under a (.cut k [])) (.stop _)
    have r := suffix A l t p q (by
      simpa only [rear,p,q,path,Link.right,Link.assoc] using second_pair A (base A l t) h k d)
    simpa only [p,q,Coherent.Diamond.Path.pad,Edge.pad,List.nil_append,List.cons_append,
      path,Link.right,Link.assoc] using r
  cube {a b c} h k d t := by
    let p : Coherent.Diamond.Path [a,b,c] [c,b,a] := .next (.swap h _) (.next (.under b (.swap d []))
      (.next (.swap k _) (.stop _)))
    let q : Coherent.Diamond.Path [a,b,c] [c,b,a] := .next (.under a (.swap k []))
      (.next (.swap d _) (.next (.under c (.swap h [])) (.stop _)))
    have r := suffix A l t p q (by
      simpa only [triple,p,q,path,Link.right,Link.assoc] using third_pair A (base A l t) h k d)
    simpa only [p,q,Coherent.Diamond.Path.pad,Edge.pad,List.nil_append,List.cons_append,
      path,Link.right,Link.assoc] using r

theorem all_paths : CoherentPaths A l := sufficient A l (critical A l)

theorem all_routes {u v : W} (p q : Route u v) : p.cell A l = q.cell A l :=
  Route.unique A l (all_paths A l) p q

theorem agreement {u v : W} (e : Edge u v) : edge A l e = canon A l (nf_edge e) :=
  (agrees_iff A l).mpr (all_paths A l) e

theorem all_three : Three A l := (three_iff A).mp (all_paths A) l

theorem zigzags {u v : W} {x : (action A l).D u} {y z : (action A l).D v}
    (p : (action A l).Walk x y) (q : (action A l).Walk x z) : y = z :=
  zigzag A l (critical A l) p q

#print axioms first_pair
#print axioms second_pair
#print axioms third_pair
#print axioms critical
#print axioms all_paths
#print axioms all_routes
#print axioms agreement
#print axioms all_three
#print axioms zigzags

end TriDHTT.CransPowers.Adjoint.Wire.Packed
