import CellComparison
import CellRestriction

/-! A typed calculus of changes of representative, with explicit inverse paths.
The cells are in the given Gray category. -/
namespace TriDHTT.CransPowers.Coherent.Wire
open Bridge FreeBraid Diamond
set_option autoImplicit false

inductive Route : W → W → Type
  | id (u : W) : Route u u
  | step {u v : W} (e : Edge u v) : Route u v
  | rev {u v : W} (p : Route u v) : Route v u
  | seq {u v w : W} (p : Route u v) (q : Route v w) : Route u w

namespace Route
variable {u v w : W}
def pos {u v : W} (p : Diamond.Path u v) : Route u v :=
  match p with
  | .stop _ => .id _
  | .next e q => .seq (.step e) (pos q)
def cast (h : u = v) : Route u v := h ▸ .id u
def via (h : nf u = nf v) : Route u v :=
  .seq (pos (normalize u)) (.seq (cast h) (.rev (pos (normalize v))))

def under (a : Step) {u v : W} (p : Route u v) : Route (a :: u) (a :: v) :=
  match p with
  | .id _ => .id _
  | .step e => .step (.under a e)
  | .rev r => .rev (under a r)
  | .seq s t => .seq (under a s) (under a t)
def pre (p : Route u v) : (w : W) → Route (w ++ u) (w ++ v)
  | [] => p
  | a :: t => (p.pre t).under a
def pad {u v : W} (p : Route u v) (t : W) : Route (u ++ t) (v ++ t) :=
  match p with
  | .id _ => .id _
  | .step e => .step (e.pad t)
  | .rev r => .rev (pad r t)
  | .seq p q => .seq (pad p t) (pad q t)

theorem same (p : Route u v) : nf u = nf v := by
  induction p with
  | id => rfl
  | step e => exact nf_edge e
  | rev _ ih => exact ih.symm
  | seq _ _ ih jh => exact ih.trans jh

variable (A : BraidedGrayMonoid) (l : List A.Obj)
def cell {u v : W} (p : Route u v) : Link (word A l u) (word A l v) :=
  match p with
  | .id _ => .one _
  | .step e => edge A l e
  | .rev r => (cell r).rev
  | .seq p q => (cell p).seq (cell q)

theorem pos_cell (p : Diamond.Path u v) : (pos p).cell A l = path A l p := by
  induction p with
  | stop => rfl
  | next e p ih => rw [pos,cell,ih]; rfl

theorem cast_cell (h : u = v) : (cast h).cell A l = Link.eq (congrArg (word A l) h) := by
  cases h; rfl

theorem via_cell (h : nf u = nf v) : (via h).cell A l = canon A l h := by
  simp only [via,cell,pos_cell,cast_cell,canon]

theorem canon_rev (h : nf u = nf v) :
    (canon A l h).rev = canon A l h.symm := by
  have k : (canon A l h).seq (canon A l h.symm) = Link.one _ :=
    (canon_trans A l h h.symm).trans (canon_refl A l _)
  have d := congrArg (fun x => (canon A l h).rev.seq x) k
  rw [← Link.assoc,Link.back,Link.left,Link.right] at d
  exact d.symm

theorem collapse (H : CoherentPaths A l) (p : Route u v) : p.cell A l = canon A l p.same := by
  induction p with
  | id => exact (canon_refl A l _).symm
  | step e => exact (agrees_iff A l).mpr H e
  | rev p ih => rw [cell,ih,canon_rev]
  | seq p q ih jh => rw [cell,ih,jh,canon_trans]

theorem unique (H : CoherentPaths A l) (p q : Route u v) : p.cell A l = q.cell A l := by
  rw [collapse A l H p,collapse A l H q]

theorem route_iff : (∀ l, Three A l) ↔
    (∀ l, ∀ {u v : W} (p q : Route u v), p.cell A l = q.cell A l) := by
  rw [← three_iff]
  refine ⟨fun h i {_ _} p q => unique A i (h i) p q,?_⟩
  intro h i u v p q
  rw [← pos_cell,← pos_cell,h i (pos p) (pos q)]

theorem under_cell (a : Step) (p : Route u v) :
    (p.under a).cell A l = (Op.letter A a).map (p.cell A l) := by
  induction p with
  | id i => exact ((Op.letter A a).map_one (word A l i)).symm
  | step e => rfl
  | seq p q ih jh => rw [under,cell,ih,jh,cell,Op.map_seq]; rfl
  | rev p ih =>
    rw [under,cell,ih,cell]
    have k : ∀ {i j : Bundle A (foldObj A l)} (x : Link i j),
        ((Op.letter A a).map x).rev = (Op.letter A a).map x.rev := by
      intros i j x; cases x; rfl
    exact k _

theorem pad_cell (p : Route u v) (t : W) :
    Follows (tailArrow A l t) (p.cell A (base A l t)) ((p.pad t).cell A l) := by
  induction p with
  | id u =>
    obtain ⟨i,h⟩ := pad_alignment A l t u
    exact Follows.pure (.id _) (.id _) h
  | step e => exact edge_pad A l t e
  | seq p q ih jh => exact ih.seq jh
  | rev p ih =>
    have k : ∀ {d o : A.Obj} {f : A.Hom o d} {i j : Bundle A d} {I J : Bundle A o}
        {x : Link i j} {y : Link I J}, Follows f x y → Follows f x.rev y.rev := by
      rintro d o f i j I J x y ⟨a,b,ha,hb,e⟩
      cases ha; cases hb
      rw [Link.right,Link.left] at e
      subst y
      refine ⟨_,_,.id _,.id _,?_⟩
      rw [Link.left,Link.right]
      cases x; rfl
    exact k ih

theorem canonical_left (H : CoherentPaths A l) (a : Step) (h : nf u = nf v) :
    canon A l ((via h).under a).same = (Op.letter A a).map (canon A l h) := by
  rw [← collapse A l H,under_cell,via_cell]

theorem canonical_right (H : CoherentPaths A l) (t : W) (h : nf u = nf v) :
    Follows (tailArrow A l t) (canon A (base A l t) h) (canon A l ((via h).pad t).same) := by
  rw [← via_cell,← collapse A l H]
  exact pad_cell A l (via h) t

theorem exchange (H : CoherentPaths A l) {x y : W} (p : Route u v) (q : Route x y) :
    ((p.pad x).cell A l).seq ((q.pre v).cell A l) =
      ((q.pre u).cell A l).seq ((p.pad y).cell A l) :=
  unique A l H (.seq (p.pad x) (q.pre v)) (.seq (q.pre u) (p.pad y))

#print axioms route_iff
#print axioms under_cell
#print axioms pad_cell
#print axioms canonical_left
#print axioms canonical_right
#print axioms exchange
end Route
end TriDHTT.CransPowers.Coherent.Wire
