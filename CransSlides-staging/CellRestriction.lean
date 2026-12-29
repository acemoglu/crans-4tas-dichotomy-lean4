import CellCritical

/-! Restriction to an arbitrary predicate on positions, stable under
inversion and interchange. Inputs and steps retain their original types. -/
namespace TriDHTT.CransPowers.Coherent.Wire
open Bridge FreeBraid Diamond
set_option autoImplicit false
variable (A : BraidedGrayMonoid) (l : List A.Obj) (P : Nat → Prop)
def Good : W → Prop
  | [] => True
  | a :: t => P a.1 ∧ Good t

variable {u v w : W}
theorem preserve (e : Edge u v) (h : Good P u) : Good P v := by
  induction e with
  | cut => exact h.2.2
  | swap => exact ⟨h.2.1,h.1,h.2.2⟩
  | under _ _ ih => exact ⟨h.1,ih h.2⟩

abbrev sub : Diamond.Action where
  D w := {_x : (action A l).D w // Good P w}
  act e x := ⟨(action A l).act e x.1,preserve P e x.2⟩

theorem sub_run (p : Diamond.Path u v) (x : (sub A l P).D u) :
    ((sub A l P).run p x).1 = (action A l).run p x.1 := by
  induction p with
  | stop => rfl
  | next e p ih => exact ih _

theorem sub_inj : (sub A l P).Faithful := by
  intro u v e x y h
  exact Subtype.ext ((action A l).injective (reverse A l) e (congrArg Subtype.val h))

structure Restricted : Prop where
  cut_swap : ∀ {a b c : Step} (h : Opp a b) (k : Far b c) (d : Far a c) (t : W),
    P b.1 → P c.1 →
    edge A l (.cut h (c :: t)) =
    ((edge A l (.under a (.swap k t))).seq (edge A l (.swap d (b :: t)))).seq
      (edge A l (.under c (.cut h t)))
  swap_cut : ∀ {a b c : Step} (h : Far a b) (k : Opp b c) (d : Far a c) (t : W),
    P a.1 → P b.1 →
    ((edge A l (.swap h (c :: t))).seq (edge A l (.under b (.swap d t)))).seq
      (edge A l (.cut k (a :: t))) = edge A l (.under a (.cut k t))
  cube : ∀ {a b c : Step} (h : Far a b) (k : Far b c) (d : Far a c) (t : W),
    P a.1 → P b.1 → P c.1 →
    ((edge A l (.swap h (c :: t))).seq (edge A l (.under b (.swap d t)))).seq
      (edge A l (.swap k (a :: t))) =
    ((edge A l (.under a (.swap k t))).seq (edge A l (.swap d (b :: t)))).seq
      (edge A l (.under c (.swap h t)))

theorem sub_tiles (H : Restricted A l P) : (sub A l P).Tiles where
  context a {_ _} p q h x := by
    apply Subtype.ext
    rw [sub_run,sub_run]
    apply context A l
    intro y
    have e := congrArg Subtype.val (h ⟨y,x.2.2⟩)
    exact (sub_run A l P p ⟨y,x.2.2⟩).symm.trans (e.trans (sub_run A l P q ⟨y,x.2.2⟩))
  cut_tail {_ _} h {_ _} e x := by
    apply Subtype.ext
    dsimp only [sub,action]
    rw [push_seq,push_seq,cut_tail]
  swap_tail {_ _} h {_ _} e x := by
    apply Subtype.ext
    dsimp only [sub,action]
    rw [push_seq,push_seq,swap_tail]
  overlap h k t x := by
    apply Subtype.ext
    dsimp only [sub,action]
    rw [overlap A l h k]
  cut_swap h k d t x := by
    apply Subtype.ext
    dsimp only [sub,action]
    rw [push_seq,push_seq,H.cut_swap h k d t x.2.2.1 x.2.2.2.1,Link.assoc]
  swap_cut h k d t x := by
    apply Subtype.ext
    dsimp only [sub,action]
    rw [push_seq,push_seq,← Link.assoc,H.swap_cut h k d t x.2.1 x.2.2.1]
  cube h k d t x := by
    apply Subtype.ext
    dsimp only [sub,action]
    rw [push_seq,push_seq,push_seq,push_seq,← Link.assoc,← Link.assoc,
        H.cube h k d t x.2.1 x.2.2.1 x.2.2.2.1]

theorem restricted (H : Restricted A l P) (h : Good P u) (p q : Diamond.Path u v) :
    path A l p = path A l q := by
  apply detect
  intro x
  let y : (sub A l P).D u := ⟨x,h⟩
  have t := (sub A l P).coherent (sub_tiles A l P H) (sub_inj A l P)
    ((sub A l P).walk_run p y) ((sub A l P).walk_run q y)
  exact (sub_run A l P p y).symm.trans ((congrArg Subtype.val t).trans (sub_run A l P q y))

#print axioms restricted
end TriDHTT.CransPowers.Coherent.Wire
