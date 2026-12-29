import MixPrefix
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

namespace TensorRight
open Wire Diamond
variable {x y z : A.Obj} {f g : A.Hom x y} (a : List A.Obj)
def R (P : SetC A) : SetC A := fun b =>
  ∃ (x y : A.Obj) (u v : A.Hom x y) (t : A.Hom2 u v),
     P (.of t) ∧ b = .of (A.whiskerR2 t (foldObj A a))

theorem pr (t : A.Hom2 f g) : pack (A.whiskerR2 t (foldObj A a)) = R a (pack t) := by
  funext b; apply propext; constructor
  · intro e; exact ⟨_,_,_,_,_,rfl,e⟩
  · rintro ⟨_,_,_,_,_,m,n⟩
    unfold pack at m
    cases m; exact n
theorem ri (f : A.Hom x y) : R a (I f) = I (A.whiskerR f (foldObj A a)) := by
  rw [I,← pr]
  exact congrArg (pack (A := A)) (A.G.whiskerR₃_id _ _)

theorem mid (b : A.Obj) (t : A.Hom2 f g) :
    L b (R a (pack t)) = R a (L b (pack t)) := by
  rw [← pr,← pl,← pl,← pr]
  have k := congrArg (pack (A := A)) (A.G.whisker_mid₃ b t (foldObj A a))
  exact (hr _ _).symm.trans ((vr _ _).symm.trans
    (k.symm.trans ((vl _ _).trans (hl _ _))))

theorem wi {i j : A.Obj} (f : A.Hom x y) (u : A.Hom i j) :
    pack (A.inter f (A.whiskerR u (foldObj A a))) = R a (pack (A.inter f u)) := by
  rw [← pr]
  have k := congrArg (pack (A := A)) (A.G.inter_whiskerR f u (foldObj A a))
  exact (hr _ _).symm.trans ((vr _ _).symm.trans
    (k.symm.trans ((vl _ _).trans (hl _ _))))

theorem reInter {i j m n : A.Obj} (f : A.Hom x y) (e : i = m) (d : j = n) (u : A.Hom i j) :
    pack (A.inter f (reidxA A e d u)) = pack (A.inter f u) := by cases e; cases d; rfl

theorem rh {p q : A.Hom y z} (u : A.Hom2 p q) (v : A.Hom2 f g) :
    R a (H (pack u) (pack v)) = H (R a (pack u)) (R a (pack v)) := by
  rw [← ph,← pr,← pr,← pr]
  exact Side.right.sh a u v

theorem seq {o : A.Obj} {p q r : Bundle A o} (u : Link p q) (v : Link q r) :
    R a (see (u.seq v)) = V (R a (see u)) (R a (see v)) := by
  cases u with
  | mk u => cases v with
    | mk v =>
      change R a (pack (A.vcomp u.inv v.inv)) = V (R a (pack u.inv)) (R a (pack v.inv))
      rw [← pr,← pr,← pr]
      exact (congrArg (pack (A := A)) (A.G.whiskerR₃_vcomp _ _ _)).trans (pv _ _)

theorem prefixMap {o : A.Obj} {p q : Bundle A o} (F : Op A) (u : Link p q) :
    R a (see (F.map u)) = H (R a (I (F.app p.1))) (R a (see u)) := by
  rw [see_map]
  cases u; exact rh _ _ _

variable (A) (l : List A.Obj) {i j : Nat}
theorem extendS (i : Nat) (s : Bool) (h : i + 1 < l.length) :
    S A i s (l ++ a) = R a (S A i s l) := by
  unfold S
  rw [evalStep_append_right A i s l a h,reI,ri]

theorem extendC (h : i+2 ≤ j) (s t : Bool) (k : j + 1 < l.length) :
    C A h s t (l ++ a) = R a (C A h s t l) := by
  induction i generalizing j l with
  | zero =>
    obtain _|_|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)).elim
    obtain _|⟨x,_|⟨y,l⟩⟩ := l
    · exact (Nat.not_succ_le_zero _ k).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ k)).elim
    have q : j + 1 < l.length := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ k)
    rw [List.cons_append,List.cons_append,C_zero,C_zero,evalStep_append_right A j _ l a q,
      reInter,wi]
  | succ i ih =>
    obtain _|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    obtain _|⟨x,l⟩ := l
    · exact (Nat.not_succ_le_zero _ k).elim
    rw [List.cons_append,C_cons A (Nat.le_of_succ_le_succ h),
      C_cons A (Nat.le_of_succ_le_succ h),ih _ _ (Nat.lt_of_succ_lt_succ k)]
    exact mid _ _ _


variable {u v : W}
theorem extendWord (h : Below (l.length - 1) u) :
    I (evalWord A u (l ++ a)) = R a (I (evalWord A u l)) := by
  induction u with
  | nil =>
    change I (A.id₁ (foldObj A (l ++ a))) = R a (I (A.id₁ (foldObj A l)))
    rw [ri,foldObj_append]
    exact congrArg (I (A := A)) (A.G.whiskerR₂_id _ _).symm
  | cons b u ih =>
    have k : Below (l.length - 1) u := fun g m => h g (List.mem_cons_of_mem _ m)
    have m : b.1 + 1 < (applyWord u l).length := by
      rw [applyWord_length]
      have := h b (List.mem_cons_self ..)
      omega
    change I (A.comp₁ (evalStep A b.1 b.2 (applyWord u (l ++ a))) (evalWord A u (l ++ a))) =
      R a (I (A.comp₁ (evalStep A b.1 b.2 (applyWord u l)) (evalWord A u l)))
    have d := extendS A a _ _ b.2 m
    unfold S at d
    rw [← hh,← hh,ih k,applyWord_right _ _ _ k,d]
    exact (rh _ _ _).symm

theorem extendStep (e : Edge u v) (h : Below (l.length - 1) u) :
    see (edge A (l ++ a) e) = R a (see (edge A l e)) := by
  induction e with
  | @cut b c k t =>
    refine (see_pure (pure_erase A k (word A (l ++ a) t))).trans ?_
    refine Eq.trans ?_ (congrArg (R a) (see_pure (pure_erase A k (word A l t))).symm)
    exact extendWord A a l (u := t) (fun g m => h g (by simp [m]))
  | @swap b c k t =>
    have d : Below (l.length - 1) t := fun g m => h g (by simp [m])
    have m : b.1 + 1 < (applyWord t l).length := by
      rw [applyWord_length]
      have := h b (List.mem_cons_self ..)
      omega
    refine (cross_pad A (l ++ a) none k t).trans ?_
    refine Eq.trans ?_ (congrArg (R a) (cross_pad A l none k t)).symm
    dsimp only [put]
    rw [extendWord A a l d,applyWord_right _ _ _ d,extendC A a _ k _ _ m]
    exact (rh _ _ _).symm
  | @under b u v e ih =>
    have d : Below (l.length - 1) u := fun g m => h g (List.mem_cons_of_mem _ m)
    have m : b.1 + 1 < (applyWord u l).length := by
      rw [applyWord_length]
      have := h b (List.mem_cons_self ..)
      omega
    erw [edge,edge,see_map,prefixMap,ih d]
    change H (S A b.1 b.2 (applyWord u (l ++ a))) _ = _
    rw [applyWord_right _ _ _ d,extendS A a _ _ _ m]; rfl

theorem guarded (n : Nat) (t : W) : Below n t ↔ Good (· < n) t := by
  induction t with
  | nil => exact ⟨fun _ => trivial,fun _ g m => nomatch m⟩
  | cons b t ih =>
    simp only [Below,List.mem_cons,forall_eq_or_imp,Good] at *
    exact and_congr_right fun _ => ih

theorem extendPath (p : Diamond.Path u v) (h : Below (l.length - 1) u) :
    see (path A (l ++ a) p) = R a (see (path A l p)) := by
  induction p with
  | stop => exact extendWord A a l h
  | next e p ih =>
    have k := (guarded _ _).mpr (preserve _ e ((guarded _ _).mp h))
    erw [path,path,see_seq,seq,extendStep A a l e h,ih k]

theorem rightBasis : Side.right.basis a := by
  intro x y z b c
  obtain ⟨p,h⟩ := braid_witness A b c
  obtain ⟨q,k⟩ := braid_witness A (b.whiskerR a) (c.whiskerR a)
  have d : Below (x.length - 1) (b.word ++ c.word) := by
    have m : y.length = x.length := by rw [← c.target,applyWord_length]
    intro t r
    rcases List.mem_append.mp r with r|r
    · rw [← m]; exact b.valid t r
    · exact c.valid t r
  refine k.trans ((congrArg see (all_paths A (x ++ a) q p)).trans ?_)
  exact (extendPath A a x p d).trans ((congrArg (R a) h.symm).trans (pr _ _).symm)

#print axioms extendC
#print axioms extendPath
#print axioms rightBasis



end TensorRight

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

