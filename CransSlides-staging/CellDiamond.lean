import CransDichotomy.FreeBraidRAAG

/-! Coherence for contextual far commutation and inverse cancellation.
The Boolean in a Step chooses the generator or its inverse. No degree is assigned. -/
namespace TriDHTT.CransPowers.Coherent.Diamond
open FreeBraid
set_option autoImplicit false
abbrev W := List Step
def Opp (a b : Step) := a.1 = b.1 ∧ a.2 ≠ b.2
def Far (a b : Step) := b.1 + 2 ≤ a.1

inductive Edge : W → W → Type
  | cut {a b : Step} (h : Opp a b) (t : W) : Edge (a :: b :: t) t
  | swap {a b : Step} (h : Far a b) (t : W) : Edge (a :: b :: t) (b :: a :: t)
  | under (a : Step) {u v : W} (e : Edge u v) : Edge (a :: u) (a :: v)

inductive Path : W → W → Type
  | stop (w : W) : Path w w
  | next {u v w : W} (e : Edge u v) (p : Path v w) : Path u w

variable {u v w z : W}
def Path.lift (a : Step) {u v : W} : Path u v → Path (a :: u) (a :: v)
  | .stop _ => .stop _
  | .next e p => .next (.under a e) (p.lift a)

def Path.thenP {u v w : W} (p : Path u v) (q : Path v w) : Path u w :=
  match p with
  | .stop _ => q
  | .next e r => .next e (r.thenP q)

def insertPath (a : Step) : (t : W) → Path (a :: t) (ins a t)
  | [] => .stop _
  | b :: t => by
    simp only [ins]
    split
    · rename_i h
      exact .next (.cut h t) (.stop _)
    · split
      · rename_i h
        rw [comm_iff] at h
        have k : Far a b := by unfold Far; omega
        exact .next (.swap k t) ((insertPath a t).lift b)
      · exact .stop _

def normalize : (w : W) → Path w (nf w)
  | [] => .stop _
  | a :: t => ((normalize t).lift a).thenP (insertPath a (nf t))

def cost : W → Nat
  | [] => 0
  | a :: t => cost t + (a.1+1)*(t.length+1)

theorem decrease (e : Edge u v) : cost v < cost u ∧ v.length ≤ u.length := by
  induction e with
  | @cut a b h t =>
    have h₁ : 0 < (b.1+1)*(t.length+1) := Nat.mul_pos (by omega) (by omega)
    simp only [cost, List.length_cons]
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h₁) (Nat.le_add_right _ _),
      Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)⟩
  | @swap a b h t =>
    unfold Far at h
    refine ⟨?_,Nat.le_refl _⟩
    simp only [cost, List.length_cons, Nat.mul_succ _ (t.length + 1), ← Nat.add_assoc]
    rw [Nat.add_right_comm (cost t)]
    exact Nat.succ_lt_succ (Nat.add_lt_add_left (Nat.lt_of_succ_lt h) _)
  | @under a x y f ih =>
    have h := Nat.mul_le_mul_left (a.1+1) (Nat.add_le_add_right ih.2 1)
    simp only [cost, List.length_cons]
    exact ⟨Nat.add_lt_add_of_lt_of_le ih.1 h, Nat.succ_le_succ ih.2⟩

theorem blocked (e : Edge u v) (h : IsNF u) : False := by
  induction e with
  | cut k => exact h.1 k
  | @swap a b k =>
    unfold Far at k
    exact h.2.1 ⟨(comm_iff _ _).mpr (.inr k), by omega⟩
  | under _ _ ih => exact ih (isNF_tail h)

structure Action where
  D : W → Type
  act : ∀ {u v}, Edge u v → D u → D v

namespace Action
variable (M : Action)
def run {u v : W} : Path u v → M.D u → M.D v
  | .stop _, x => x
  | .next e p, x => run p (M.act e x)

theorem run_then (p : Path u v) (q : Path v w) (x : M.D u) :
    M.run (p.thenP q) x = M.run q (M.run p x) := by
  induction p with
  | stop => rfl
  | next _ _ ih => exact ih _ _

def Join (e : Edge u v) (f : Edge u w) : Prop :=
  ∃ (t : W) (p : Path v t) (q : Path w t), ∀ x,
    M.run p (M.act e x) = M.run q (M.act f x)

theorem same (e : Edge u v) : M.Join e e := ⟨v,.stop _,.stop _,fun _ => rfl⟩
theorem flip {e : Edge u v} {f : Edge u w} (h : M.Join e f) : M.Join f e := by
  obtain ⟨t,p,q,k⟩ := h
  exact ⟨t,q,p,fun x => (k x).symm⟩

/-- Four overlaps, two disjoint squares and compatibility with left contexts. -/
structure Tiles : Prop where
  context : ∀ (a : Step) {i j : W} (p q : Path i j),
    (∀ x, M.run p x = M.run q x) → ∀ x, M.run (p.lift a) x = M.run (q.lift a) x
  cut_tail : ∀ {a b : Step} (h : Opp a b) {i j : W} (e : Edge i j) x,
    M.act e (M.act (.cut h i) x) =
    M.act (.cut h j) (M.act (.under a (.under b e)) x)
  swap_tail : ∀ {a b : Step} (h : Far a b) {i j : W} (e : Edge i j) x,
    M.act (.under b (.under a e)) (M.act (.swap h i) x) =
    M.act (.swap h j) (M.act (.under a (.under b e)) x)
  overlap : ∀ {a b : Step} (h : Opp a b) (k : Opp b a) (t : W) x,
    M.act (.cut h (a :: t)) x = M.act (.under a (.cut k t)) x
  cut_swap : ∀ {a b c : Step} (h : Opp a b) (k : Far b c) (l : Far a c) (t : W) x,
    M.act (.cut h (c :: t)) x =
    M.act (.under c (.cut h t)) (M.act (.swap l (b :: t)) (M.act (.under a (.swap k t)) x))
  swap_cut : ∀ {a b c : Step} (h : Far a b) (k : Opp b c) (l : Far a c) (t : W) x,
    M.act (.cut k (a :: t)) (M.act (.under b (.swap l t)) (M.act (.swap h (c :: t)) x)) =
    M.act (.under a (.cut k t)) x
  cube : ∀ {a b c : Step} (h : Far a b) (k : Far b c) (l : Far a c) (t : W) x,
    M.act (.swap k (a :: t)) (M.act (.under b (.swap l t)) (M.act (.swap h (c :: t)) x)) =
    M.act (.under c (.swap h t)) (M.act (.swap l (b :: t)) (M.act (.under a (.swap k t)) x))

variable (L : M.Tiles)
include L

theorem cut_under {a b : Step} (h : Opp a b) (e : Edge (b :: u) v) :
    M.Join (.cut h u) (.under a e) := by
  cases e with
  | @cut _ c k t =>
    have eq : a = c := by
      apply Prod.ext (h.1.trans k.1)
      have h₁ := h.2
      have h₂ := k.2
      cases ha : a.2 <;> cases hb : b.2 <;> cases hc : c.2 <;> simp_all
    subst c
    exact ⟨_,.stop _,.stop _,L.overlap h k _⟩
  | @swap _ c k t =>
    have l : Far a c := by unfold Far; rw [h.1]; exact k
    exact ⟨_,.stop _,.next (.swap l _) (.next (.under c (.cut h t)) (.stop _)),L.cut_swap h k l t⟩
  | under _ f =>
    exact ⟨_,.next f (.stop _),.next (.cut h _) (.stop _),L.cut_tail h f⟩

theorem swap_under {a b : Step} (h : Far a b) (e : Edge (b :: u) v) :
    M.Join (.swap h u) (.under a e) := by
  cases e with
  | @cut _ c k t =>
    have l : Far a c := by unfold Far; rw [← k.1]; exact h
    exact ⟨_,.next (.under b (.swap l _)) (.next (.cut k _) (.stop _)),.stop _,L.swap_cut h k l _⟩
  | @swap _ c k t =>
    have l : Far a c := by unfold Far at *; omega
    exact ⟨_,.next (.under b (.swap l t)) (.next (.swap k _) (.stop _)),
      .next (.swap l _) (.next (.under c (.swap h t)) (.stop _)), L.cube h k l t⟩
  | under _ f =>
    exact ⟨_,.next (.under b (.under a f)) (.stop _),.next (.swap h _) (.stop _),L.swap_tail h f⟩

omit L in
theorem opposite {a b : Step} (h : Opp a b) (k : Far a b) : False := by
  unfold Far at k
  rw [h.1] at k
  exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_succ _) k)

theorem diamond (e : Edge u v) (f : Edge u w) : M.Join e f := by
  induction e generalizing w with
  | cut h t =>
    cases f with
    | cut => exact M.same _
    | swap k => exact (opposite h k).elim
    | under _ e => exact M.cut_under L h e
  | swap h t =>
    cases f with
    | cut k => exact (opposite k h).elim
    | swap => exact M.same _
    | under _ e => exact M.swap_under L h e
  | under a e ih =>
    cases f with
    | cut k => exact M.flip (M.cut_under L k e)
    | swap k => exact M.flip (M.swap_under L k e)
    | under _ f =>
      obtain ⟨t,p,q,H⟩ := ih f
      exact ⟨_,p.lift a,q.lift a,L.context a (.next e p) (.next f q) H⟩

omit L in
def finish (u : W) (x : M.D u) : (t : W) × M.D t := ⟨nf u, M.run (normalize u) x⟩

omit L in
theorem along {n : Nat}
    (ih : ∀ i, cost i < n → ∀ {j} (e : Edge i j) x, M.finish i x = M.finish j (M.act e x))
    (p : Path u v) (h : cost u < n) (x : M.D u) :
    M.finish u x = M.finish v (M.run p x) := by
  induction p with
  | stop => rfl
  | next e _ r => exact (ih _ h e x).trans (r (Nat.lt_trans (decrease e).1 h) _)

omit L in
theorem normal_end (h : IsNF u) (p : Path u v) (x : M.D u) :
    (⟨v,M.run p x⟩ : (t : W) × M.D t) = ⟨u,x⟩ := by
  cases p with
  | stop => rfl
  | next e => exact (blocked e h).elim

omit L in
theorem fixed (h : IsNF u) (x : M.D u) : M.finish u x = ⟨u,x⟩ :=
  M.normal_end h (normalize u) x

theorem invariant (i : W) : ∀ {j} (e : Edge i j) x, M.finish i x = M.finish j (M.act e x) := by
  induction i using (measure cost).wf.induction with
  | h i ih =>
    intro j e x
    suffices h : ∀ {k} (p : Path i k), IsNF k →
        (⟨k,M.run p x⟩ : (t : W) × M.D t) = M.finish j (M.act e x) from
      h (normalize i) (nf_isNF i)
    intro k p h
    cases p with
    | stop => exact (blocked e h).elim
    | next f r =>
      obtain ⟨_,a,b,eq⟩ := M.diamond L f e
      have P := M.along (n := cost i) ih r (decrease f).1 (M.act f x)
      have Q := M.along (n := cost i) ih a (decrease f).1 (M.act f x)
      have R := M.along (n := cost i) ih b (decrease e).1 (M.act e x)
      rw [eq x] at Q
      exact (M.fixed h _).symm.trans (P.symm.trans (Q.trans R.symm))

theorem constant (p : Path u v) (x : M.D u) : M.finish u x = M.finish v (M.run p x) :=
  M.along (n := cost u + 1) (fun i _ => M.invariant L i) p (Nat.lt_succ_self _) x

theorem to_normal (p q : Path u v) (h : IsNF v) (x : M.D u) : M.run p x = M.run q x := by
  have H := (M.constant L p x).symm.trans (M.constant L q x)
  rw [M.fixed h, M.fixed h] at H
  exact eq_of_heq (Sigma.mk.inj H).2

omit L in
def Faithful : Prop := ∀ {i j} (e : Edge i j) {x y}, M.act e x = M.act e y → x = y

omit L in
theorem run_inj (inj : M.Faithful) (p : Path u v) {x y} (h : M.run p x = M.run p y) : x = y := by
  induction p with
  | stop => exact h
  | next e _ ih => exact inj e (ih h)

/-- Zigzags remember actual states, including inverse traversals. -/
inductive Walk : ∀ {i j : W}, M.D i → M.D j → Prop
  | refl {i} (x : M.D i) : Walk x x
  | step {i j} (e : Edge i j) (x : M.D i) : Walk x (M.act e x)
  | symm {i j} {x : M.D i} {y : M.D j} : Walk x y → Walk y x
  | trans {i j k} {x : M.D i} {y : M.D j} {z : M.D k} : Walk x y → Walk y z → Walk x z

theorem walk_const {x : M.D u} {y : M.D v} (p : M.Walk x y) : M.finish u x = M.finish v y := by
  induction p with
  | refl => rfl
  | step e x => exact M.invariant L _ e x
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k

theorem coherent (inj : M.Faithful) {x : M.D u} {y z : M.D v}
    (p : M.Walk x y) (q : M.Walk x z) : y = z := by
  have h := (M.walk_const L p).symm.trans (M.walk_const L q)
  exact M.run_inj inj (normalize v) (eq_of_heq (Sigma.mk.inj h).2)

end Action
#print axioms blocked
#print axioms normalize
#print axioms decrease
#print axioms Action.same
#print axioms Action.flip
#print axioms Action.cut_under
#print axioms Action.swap_under
#print axioms Action.diamond
#print axioms Action.to_normal
#print axioms Action.coherent
end TriDHTT.CransPowers.Coherent.Diamond

