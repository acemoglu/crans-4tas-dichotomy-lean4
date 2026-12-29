import CellDiamond
namespace TriDHTT.CransPowers.Coherent.Diamond
open FreeBraid
set_option autoImplicit false
variable {u v w : W}

def Edge.pad {u v : W} (e : Edge u v) (w : W) : Edge (u ++ w) (v ++ w) :=
  match e with
  | .cut h t => .cut h (t ++ w)
  | .swap h t => .swap h (t ++ w)
  | .under a d => .under a (d.pad w)

def Path.pad {u v : W} (p : Path u v) (w : W) : Path (u ++ w) (v ++ w) :=
  match p with
  | .stop _ => .stop _
  | .next e q => .next (e.pad w) (q.pad w)

def Path.pre (p : Path u v) : (w : W) → Path (w ++ u) (w ++ v)
  | [] => p
  | a :: t => (p.pre t).lift a

namespace Action
variable (M : Action)
structure Reverse where
  back : ∀ {u v} (_ : Edge u v), M.D v → M.D u
  left : ∀ {u v} (e : Edge u v) x, back e (M.act e x) = x
  right : ∀ {u v} (e : Edge u v) x, M.act e (back e x) = x

variable (R : M.Reverse)
include R in
theorem injective : M.Faithful := by
  intro _ _ e x y h
  exact (R.left e x).symm.trans ((congrArg (R.back e) h).trans (R.left e y))

def undo (R : M.Reverse) {u v : W} (p : Path u v) : M.D v → M.D u :=
  match p with
  | .stop _ => id
  | .next e q => fun x => R.back e (undo R q x)

theorem walk_run (p : Path u v) (x : M.D u) : M.Walk x (M.run p x) := by
  induction p with
  | stop => exact .refl _
  | next e _ ih => exact .trans (.step e _) (ih _)

theorem walk_undo (p : Path u v) (x : M.D v) : M.Walk x (M.undo R p x) := by
  induction p with
  | stop => exact .refl _
  | next e q ih =>
    refine .trans (ih x) (.symm ?_)
    have h := Walk.step (M := M) e (R.back e (M.undo R q x))
    rw [R.right] at h
    exact h

def transfer (R : M.Reverse) (h : nf u = nf v) (x : M.D u) : M.D v :=
  M.undo R (normalize v) (h ▸ M.run (normalize u) x)

theorem walk_cast (h : u = v) (x : M.D u) : M.Walk x (h ▸ x : M.D v) := by
  cases h; exact .refl _

theorem walk_transfer (h : nf u = nf v) (x : M.D u) :
    M.Walk x (M.transfer R h x) :=
  .trans (M.walk_run (normalize u) x) (.trans (M.walk_cast h _) (M.walk_undo R (normalize v) _))

variable (L : M.Tiles)
include L R

theorem classify (h : nf u = nf v) (x : M.D u) (y : M.D v) :
    M.Walk x y ↔ y = M.transfer R h x := by
  constructor
  · exact fun p => M.coherent L (M.injective R) p (M.walk_transfer R h x)
  · intro e; rw [e]; exact M.walk_transfer R h x

theorem compose (h : nf u = nf v) (k : nf v = nf w) (x : M.D u) :
    M.transfer R k (M.transfer R h x) = M.transfer R (h.trans k) x :=
  (M.classify R L _ _ _).mp (.trans (M.walk_transfer R h x) (M.walk_transfer R k _))

theorem roundtrip (h : nf u = nf v) (x : M.D u) :
    M.transfer R h.symm (M.transfer R h x) = x :=
  M.coherent L (M.injective R) (.trans (M.walk_transfer R h x) (M.walk_transfer R h.symm _)) (.refl _)

theorem bijective (h : nf u = nf v) :
    (∀ x, M.transfer R h.symm (M.transfer R h x) = x) ∧
    (∀ y, M.transfer R h (M.transfer R h.symm y) = y) :=
  ⟨M.roundtrip R L h, M.roundtrip R L h.symm⟩

theorem mixed (a b c d : Nat)
    (x : M.D (tileR a c ++ shiftWord (a+c) (tileR b d)))
    (y : M.D (shiftWord (c+a) (tileR b d) ++ tileR a c)) :
    M.Walk x y ↔ y = M.transfer R (tileR_mixed_nf a b c d) x :=
  M.classify R L _ _ _

theorem second (a b c : Nat) (x : M.D (tileR a (b+c)))
    (y : M.D (shiftWord b (tileR a c) ++ tileR a b)) :
    M.Walk x y ↔ y = M.transfer R (tileR_second_nf a b c) x :=
  M.classify R L _ _ _

omit R in
theorem factor (p : Path u v) (x : M.D u) :
    M.finish u x = M.finish v (M.run p x) := M.constant L p x

omit R in
/-- Contract the first pair or the second pair, then the entire word.
The common codomain is the dependent sum over normal words. -/
theorem associativity (u v w : W) (x : M.D ((u ++ v) ++ w)) :
    M.finish (nf (u ++ v) ++ w) (M.run ((normalize (u ++ v)).pad w) x) =
    M.finish (u ++ nf (v ++ w))
      (M.run ((normalize (v ++ w)).pre u) ((List.append_assoc u v w) ▸ x)) := by
  rw [← M.constant L, ← M.constant L]
  exact M.walk_const L (M.walk_cast (List.append_assoc u v w) x)

end Action
#print axioms Action.classify
#print axioms Action.compose
#print axioms Action.bijective
#print axioms Action.mixed
#print axioms Action.second
#print axioms Action.associativity
end TriDHTT.CransPowers.Coherent.Diamond
