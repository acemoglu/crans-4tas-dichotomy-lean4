import CellEval
namespace TriDHTT.CransPowers.Coherent.Wire
open Bridge FreeBraid Diamond
set_option autoImplicit false
namespace Link
variable {A : BraidedGrayMonoid} {o : A.Obj} {p q r : Bundle A o}
inductive Pure : ∀ {p q : Bundle A o}, Link p q → Prop
  | id (p : Bundle A o) : Pure (one p)

theorem Pure.unique {u v : Link p q} (h : Pure u) (k : Pure v) : u = v := by
  cases h; cases k; rfl

theorem Pure.seq {u : Link p q} {v : Link q r} (h : Pure u) (k : Pure v) :
    Pure (u.seq v) := by
  cases h; cases k; rw [left]; exact .id _
theorem Pure.rev {u : Link p q} (h : Pure u) : Pure u.rev := by
  cases h; exact .id _
theorem Pure.map {u : Link p q} (h : Pure u) (F : Op A) : Pure (F.map u) := by
  cases h; rw [Op.map_one]; exact .id _
theorem pure_eq {i : List A.Obj} {f g : A.Hom o (foldObj A i)} (h : f = g) :
    Pure (Link.mk (i := i) (isoA_eq A h)) := by
  cases h; exact .id _
theorem pure_cast {i j : List A.Obj} {f : A.Hom o (foldObj A i)} {g : A.Hom o (foldObj A j)}
    (h : i = j) (z : reidxA A rfl (congrArg (foldObj A) h) f = g) :
    Pure (Link.cast (f := f) h (isoA_eq A z)) := by
  cases h; exact pure_eq z
theorem Pure.pre {i : List A.Obj} {p q : Bundle A (foldObj A i)}
    {u : Link p q} (h : Pure u) (f : A.Hom o (foldObj A i)) : Pure (applyTo u f) := by
  cases h with
  | id =>
    have e : applyTo (one p) f = one (A := A) (o := o) ⟨p.1,A.comp₁ p.2 f⟩ := by
      cases p; apply congrArg Link.mk; exact Link.ext (A.hom2Cat.hcomp_id _ _)
    rw [e]; exact .id _
end Link

variable (A : BraidedGrayMonoid) (l : List A.Obj)

theorem pure_erase {a b : Step} (h : Opp a b) {o : A.Obj} (p : Bundle A o) :
    Link.Pure ((erase A o h).cell p) := by
  have he : a = invStep b := by
    refine Prod.ext h.1 ?_
    change a.2 = !b.2
    have k := h.2
    cases ha : a.2 <;> cases hb : b.2 <;> simp_all
  subst a
  dsimp only [erase, Slide.seq,Slide.rev,group,replace,dropUnit]
  refine Link.Pure.seq ?_ ?_
  · refine Link.Pure.rev ?_; exact Link.pure_eq _
  refine Link.Pure.seq ?_ ?_
  · refine Link.Pure.pre ?_ _
    exact Link.pure_cast _ _
  · exact Link.pure_eq _

theorem overlap {a b : Step} (h : Opp a b) (k : Opp b a) (t : W) :
    edge A l (.cut h (a :: t)) = edge A l (.under a (.cut k t)) :=
  (pure_erase A h (word A l (a :: t))).unique
    ((pure_erase A k (word A l t)).map (Op.letter A a))

/-- The three outstanding equations for the actual evaluator, with no
quantification over paths or over auxiliary readouts. -/
structure Critical : Prop where
  cut_swap : ∀ {a b c : Step} (h : Opp a b) (k : Far b c) (d : Far a c) (t : W),
    edge A l (.cut h (c :: t)) =
    ((edge A l (.under a (.swap k t))).seq (edge A l (.swap d (b :: t)))).seq
      (edge A l (.under c (.cut h t)))
  swap_cut : ∀ {a b c : Step} (h : Far a b) (k : Opp b c) (d : Far a c) (t : W),
    ((edge A l (.swap h (c :: t))).seq (edge A l (.under b (.swap d t)))).seq
      (edge A l (.cut k (a :: t))) = edge A l (.under a (.cut k t))
  cube : ∀ {a b c : Step} (h : Far a b) (k : Far b c) (d : Far a c) (t : W),
    ((edge A l (.swap h (c :: t))).seq (edge A l (.under b (.swap d t)))).seq
      (edge A l (.swap k (a :: t))) =
    ((edge A l (.under a (.swap k t))).seq (edge A l (.swap d (b :: t)))).seq
      (edge A l (.under c (.swap h t)))

theorem tiles (H : Critical A l) : (action A l).Tiles where
  context a {_ _} p q h x := context A l a p q h x
  cut_tail {_ _} h {_ _} e x := by
    dsimp only [action]
    rw [push_seq,push_seq,cut_tail]
  swap_tail {_ _} h {_ _} e x := by
    dsimp only [action]
    rw [push_seq,push_seq,swap_tail]
  overlap h k t x := by
    dsimp only [action]
    rw [overlap A l h k]
  cut_swap h k d t x := by
    dsimp only [action]
    rw [push_seq,push_seq,H.cut_swap h k d,Link.assoc]
  swap_cut h k d t x := by
    dsimp only [action]
    rw [push_seq,push_seq,← Link.assoc,H.swap_cut h k d]
  cube h k d t x := by
    dsimp only [action]
    rw [push_seq,push_seq,push_seq,push_seq,← Link.assoc,← Link.assoc,H.cube h k d]

def CoherentPaths : Prop :=
  ∀ {u v : W} (p q : Diamond.Path u v), path A l p = path A l q

theorem sufficient (H : Critical A l) : CoherentPaths A l := by
  intro _ _ p q
  apply detect
  intro x
  exact (action A l).coherent (tiles A l H) ((action A l).injective (reverse A l))
    ((action A l).walk_run p x) ((action A l).walk_run q x)

theorem necessary (h : CoherentPaths A l) : Critical A l where
  cut_swap h₁ k d t := by
    have r := h (.next (.cut h₁ (_ :: t)) (.stop _))
      (.next (.under _ (.swap k t)) (.next (.swap d _) (.next (.under _ (.cut h₁ t)) (.stop _))))
    simpa only [path,Link.right,Link.assoc] using r
  swap_cut h₁ k d t := by
    have r := h (.next (.swap h₁ (_ :: t)) (.next (.under _ (.swap d t)) (.next (.cut k _) (.stop _))))
      (.next (.under _ (.cut k t)) (.stop _))
    simpa only [path,Link.right,Link.assoc] using r
  cube h₁ k d t := by
    have r := h (.next (.swap h₁ (_ :: t)) (.next (.under _ (.swap d t)) (.next (.swap k _) (.stop _))))
      (.next (.under _ (.swap k t)) (.next (.swap d _) (.next (.under _ (.swap h₁ t)) (.stop _))))
    simpa only [path,Link.right,Link.assoc] using r

theorem critical_iff : CoherentPaths A l ↔ Critical A l :=
  ⟨necessary A l,sufficient A l⟩

theorem zigzag (h : Critical A l) {u v : W}
    {x : (action A l).D u} {y z : (action A l).D v}
    (p : (action A l).Walk x y) (q : (action A l).Walk x z) : y = z :=
  (action A l).coherent (tiles A l h) ((action A l).injective (reverse A l)) p q

#print axioms pure_erase
#print axioms overlap
#print axioms critical_iff
#print axioms zigzag
end TriDHTT.CransPowers.Coherent.Wire
