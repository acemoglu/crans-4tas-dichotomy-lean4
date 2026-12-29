import GridSteps
namespace TriDHTT.CransPowers.Coherent.Wire.Packed
open Bridge FreeBraid Diamond
set_option autoImplicit false

variable {A : BraidedGrayMonoid}
def put (d : Option A.Obj) (p : SetC A) : SetC A :=
  match d with
  | none => p
  | some x => L x p

variable (d : Option A.Obj) {o : A.Obj} {p q r : Bundle A o}
theorem pvS (a : Link p q) (b : Link q r) :
    put d (see (a.seq b)) = V (put d (see a)) (put d (see b)) := by
  cases d with
  | none => exact see_seq _ _
  | some a => exact L_seq a _ _

theorem phS (F : Op A) (a : Link p q) :
    put d (see (F.map a)) = H (put d (I (F.app p.1))) (put d (see a)) := by
  cases d with
  | none => exact see_map _ _
  | some a => exact L_map a _ _

theorem phT {i : List A.Obj} {p q : Bundle A (foldObj A i)} (a : Link p q)
    (u : A.Hom o (foldObj A i)) :
    put d (see (applyTo a u)) = H (put d (see a)) (put d (I u)) := by
  cases d with
  | none => exact see_pre _ _
  | some a => exact L_pre a _ _

theorem phU {x y : A.Obj} {f g : A.Hom x y} (u : A.Hom2 f g) :
    H (put d (pack u)) (put d (I (A.id₁ x))) = put d (pack u) := by
  cases d with
  | none => exact pre_id u
  | some a =>
    exact (lh a u (A.id₂ _)).symm.trans (congrArg (L a) (hr u rfl))

variable (A : BraidedGrayMonoid) (l : List A.Obj) (d : Option A.Obj)
theorem S_one (b : Step) : I (evalWord A [b] l) = S A b.1 b.2 l :=
  congrArg (I (A := A)) (A.hom2Cat.comp₁_id _)

theorem cross_pad {a b : Step} (h : Far a b) (w : W) :
    put d (see (edge A l (.swap h w))) =
    H (put d (C A (i := b.1) (j := a.1) h b.2 a.2 (applyWord w l)))
      (put d (I (evalWord A w l))) := by
  rw [edge]
  dsimp only [cross, Slide.rev, Slide.seq, group, replace]
  erw [pure_l (Link.Pure.rev (Link.pure_eq _)), pure_r _ (Link.pure_eq _),
      phT, see_cast, C_back A h]

theorem outer {a b : Step} (h : Far a b) (c : Step) :
    put d (see (edge A l (.swap h [c]))) =
    H (put d (C A (i := b.1) (j := a.1) h b.2 a.2 (swapAt c.1 l))) (put d (S A c.1 c.2 l)) := by
  rw [cross_pad,S_one]; rfl

theorem inner (a : Step) {b c : Step} (h : Far b c) :
    put d (see (edge A l (.under a (.swap h [])))) =
      H (put d (S A a.1 a.2 (swapAt b.1 (swapAt c.1 l))))
        (put d (C A (i := c.1) (j := b.1) h c.2 b.2 l)) := by
  erw [edge,phS,cross_pad]
  exact congrArg (H _) (phU d (evalStep_comm_lt A (a := c.1) (b := b.1) h c.2 b.2 l).hom)

theorem from_eq {p q : Bundle A (foldObj A l)} {u v : Link p q} (h : u = v) :
    put d (see u) = put d (see v) := congrArg (fun t => put d (see t)) h
theorem recover {p q : Bundle A (foldObj A l)} {u v : Link p q}
    (h : put none (see u) = put none (see v)) : u = v := faithful h

theorem trim {a b : Step} (h : Opp a b) (c : Step) :
    see (edge A l (.cut h [c])) = S A c.1 c.2 l :=
  (see_pure (pure_erase A h (word A l [c]))).trans (S_one _ _ _)

theorem trimU (a : Step) {b c : Step} (h : Opp b c) :
    see (edge A l (.under a (.cut h []))) = S A a.1 a.2 l :=
  (see_pure ((pure_erase A h (word A l [])).map (Op.letter A a))).trans (S_one _ _ _)

theorem strip {p : Bundle A (foldObj A l)} {a b c : Step} (h : Opp a b)
    (z : Link p (word A l [a,b,c])) :
    see (z.seq (edge A l (.cut h [c]))) = see z :=
  pure_r z (pure_erase A h (word A l [c]))

theorem stripU {p : Bundle A (foldObj A l)} {a b c : Step} (h : Opp b c)
    (z : Link p (word A l [a,b,c])) :
    see (z.seq (edge A l (.under a (.cut h [])))) = see z :=
  pure_r z ((pure_erase A h (word A l [])).map (Op.letter A a))

theorem C_shift {i j : Nat} (h : i+1+2 ≤ j+1) (s t : Bool) (x : A.Obj) (l : List A.Obj) :
    C A (i := i+1) (j := j+1) h s t (x::l) =
    L x (C A (i := i) (j := j) (Nat.le_of_succ_le_succ h) s t l) :=
  C_cons _ _ _ _ _ _

theorem C_pair {i j : Nat} (h : i+2+2 ≤ j+2) (s t : Bool) (x y : A.Obj) (l : List A.Obj) :
    C A (i := i+2) (j := j+2) h s t (x::y::l) =
    L (A.tensor x y) (C A (i := i) (j := j)
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) s t l) :=
  C_two _ _ _ _ _ _ _
#print axioms cross_pad
#print axioms inner

end TriDHTT.CransPowers.Coherent.Wire.Packed

