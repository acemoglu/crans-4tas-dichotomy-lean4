import MixAction
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

namespace TensorLeft
open Wire Diamond
variable (A) (a l : List A.Obj) {i j : Nat} {u v : W}

theorem unit {x y : A.Obj} {f g : A.Hom x y} (t : A.Hom2 f g) :
    L A.unit (pack t) = pack t := by
  have k := congrArg (pack (A := A)) (A.G.id_whiskerL₃ t)
  exact (pl _ _).symm.trans ((hl _ _).symm.trans ((vl _ _).symm.trans
    (k.trans ((vr _ _).trans (hr _ _)))))

theorem riseS (i : Nat) (s : Bool) :
    S A (a.length+i) s (a ++ l) = L (foldObj A a) (S A i s l) := by
  induction a with
  | nil => rw [List.length_nil,Nat.zero_add]; exact (unit A _).symm
  | cons x a ih =>
    rw [List.length_cons,Nat.succ_add,List.cons_append,S_cons,ih]
    exact ll _ _ _

theorem far (n : Nat) {i j : Nat} (h : i+2 ≤ j) : (n+i)+2 ≤ n+j :=
  (Nat.add_assoc n i 2).symm ▸ Nat.add_le_add_left h n

theorem idx {n m : Nat} (d : n = i) (e : m = j) (h : n+2 ≤ m) (k : i+2 ≤ j) (s t : Bool) :
    C A h s t l = C A k s t l := by cases d; cases e; rfl

theorem riseC (h : i+2 ≤ j) (s t : Bool) :
    C A (far a.length h) s t (a ++ l) = L (foldObj A a) (C A h s t l) := by
  induction a with
  | nil =>
    refine (idx A l (Nat.zero_add i) (Nat.zero_add j) _ h s t).trans ?_
    exact (unit A _).symm
  | cons x a ih =>
    refine (idx A (x :: (a ++ l)) (Nat.succ_add a.length i) (Nat.succ_add a.length j) _
      (Nat.succ_le_succ (far a.length h)) s t).trans ?_
    rw [C_cons A (far a.length h),ih]
    exact ll _ _ _

def riseEdge (n : Nat) {u v : W} : Edge u v → Edge (shiftWord n u) (shiftWord n v)
  | @Edge.cut a b h t => .cut (a := shiftStep n a) (b := shiftStep n b) ⟨congrArg (n+·) h.1,h.2⟩ (shiftWord n t)
  | @Edge.swap a b h t => .swap (a := shiftStep n a) (b := shiftStep n b) (far n h) (shiftWord n t)
  | .under g e => .under (shiftStep n g) (riseEdge n e)

def rise (n : Nat) {u v : W} : Diamond.Path u v → Diamond.Path (shiftWord n u) (shiftWord n v)
  | .stop u => .stop (shiftWord n u)
  | .next e p => .next (riseEdge n e) (rise n p)

theorem riseWord (u : W) :
    I (evalWord A (shiftWord a.length u) (a ++ l)) =
    L (foldObj A a) (I (evalWord A u l)) := by
  induction u with
  | nil =>
    change I (A.id₁ (foldObj A (a ++ l))) = L _ (I (A.id₁ (foldObj A l)))
    rw [L_I,foldObj_append]
    exact congrArg (I (A := A)) (A.G.whiskerL₂_id _ _).symm
  | cons g u ih =>
    change I (A.comp₁ (evalStep A (a.length + g.1) g.2 (applyWord (shiftWord a.length u) (a ++ l)))
      (evalWord A (shiftWord a.length u) (a ++ l))) =
      L _ (I (A.comp₁ (evalStep A g.1 g.2 (applyWord u l)) (evalWord A u l)))
    rw [← hh,← hh,ih,applyWord_shift]
    have w := riseS A a (applyWord u l) g.1 g.2
    unfold S at w
    rw [w]
    exact ((congrArg (L _) (ph _ _).symm).trans (lh _ _ _)).symm


theorem riseSwap {b c : Step} (h : Far b c) (u : W) :
    see (edge A (a ++ l) (riseEdge a.length (.swap h u))) =
    L (foldObj A a) (see (edge A l (.swap h u))) := by
  refine (cross_pad A (a ++ l) none (a := shiftStep a.length b) (b := shiftStep a.length c)
    (far a.length h) (shiftWord a.length u)).trans ?_
  refine Eq.trans ?_ (cross_pad A l (some (foldObj A a)) h u).symm
  change H (C A (far a.length h) c.2 b.2 (applyWord (shiftWord a.length u) (a ++ l)))
    (I (evalWord A (shiftWord a.length u) (a ++ l))) = _
  rw [riseWord,applyWord_shift,riseC]; rfl

theorem riseStep (e : Edge u v) :
    see (edge A (a ++ l) (riseEdge a.length e)) = L (foldObj A a) (see (edge A l e)) := by
  induction e with
  | swap h t => exact riseSwap A a l h t
  | @cut b c h t =>
    have k : Opp (shiftStep a.length b) (shiftStep a.length c) := ⟨congrArg (a.length+·) h.1,h.2⟩
    exact (see_pure (pure_erase A k (word A (a ++ l) (shiftWord a.length t)))).trans
      ((riseWord A a l t).trans (congrArg (L _) (see_pure (pure_erase A h (word A l t))).symm))
  | @under b u v e ih =>
    erw [riseEdge,edge,edge,see_map,L_map,ih]
    change H (S A (a.length+b.1) b.2 (applyWord (shiftWord a.length u) (a ++ l))) _ = _
    rw [applyWord_shift,riseS]; rfl

theorem risePath (p : Diamond.Path u v) :
    see (path A (a ++ l) (rise a.length p)) = L (foldObj A a) (see (path A l p)) := by
  induction p with
  | stop u => exact riseWord A a l u
  | next e p ih =>
    erw [rise,path,path,see_seq,L_seq,riseStep,ih]

theorem leftBasis : Side.left.basis a := by
  intro x y z b c
  obtain ⟨p,h⟩ := braid_witness A b c
  obtain ⟨q,k⟩ := braid_witness A (b.whiskerL a) (c.whiskerL a)
  refine k.trans ?_
  refine (compare_paths A (a ++ x) (shiftWord_append a.length b.word c.word).symm
    (appNF_shift a.length b.word c.word) q (rise a.length p)).trans ?_
  exact (risePath A a x p).trans ((congrArg (L _) h.symm).trans (pl _ _).symm)

#print axioms risePath
#print axioms leftBasis


end TensorLeft

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

