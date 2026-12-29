import CellRoute
namespace TriDHTT.CransPowers.Coherent.Wire.Route
open Bridge FreeBraid Diamond
set_option autoImplicit false
variable (A : BraidedGrayMonoid) (l : List A.Obj) {u v w x y : W}

theorem pre_cons (q : Route x y) (a : Step) (u : W) :
    (q.pre (a :: u)).cell A l = (Op.letter A a).map ((q.pre u).cell A l) :=
  under_cell A l _ _

theorem edge_exchange (p : Edge u v) (q : Route x y) :
    (edge A l (p.pad x)).seq ((q.pre v).cell A l) =
      ((q.pre u).cell A l).seq (edge A l (p.pad y)) := by
  induction p with
  | cut h t =>
    rw [pre_cons, pre_cons]
    exact ((erase A _ h).nat ((q.pre t).cell A l)).symm
  | swap h t =>
    rw [pre_cons, pre_cons, pre_cons, pre_cons]
    exact ((cross A _ h).nat ((q.pre t).cell A l)).symm
  | under a e ih =>
    rw [pre_cons,pre_cons]
    have k := congrArg (Op.letter A a).map ih
    rw [Op.map_seq, Op.map_seq] at k
    exact k

theorem invert_square {o : A.Obj} {a b c d : Bundle A o}
    (f : Link a b) (g : Link c d) (r : Link a c) (s : Link b d)
    (h : f.seq s = r.seq g) : f.rev.seq r = s.seq g.rev := by
  have z := congrArg (fun t => (f.rev.seq t).seq g.rev) h
  rw [← Link.assoc _ f, Link.back, Link.left, Link.assoc, Link.assoc,
    Link.cancel,Link.right] at z
  exact z.symm

/-- Exchange of arbitrary disjoint routes, without any critical-pair assumption. -/
theorem unconditional_exchange (p : Route u v) (q : Route x y) :
    ((p.pad x).cell A l).seq ((q.pre v).cell A l) =
      ((q.pre u).cell A l).seq ((p.pad y).cell A l) := by
  induction p with
  | id => rw [pad,pad,cell,cell,Link.left,Link.right]
  | step e => exact edge_exchange A l e q
  | rev p ih => exact invert_square A _ _ _ _ ih
  | seq p r ih jh =>
    rw [pad,pad,cell,cell,Link.assoc,jh,← Link.assoc,ih,Link.assoc]

#print axioms edge_exchange
#print axioms unconditional_exchange
end TriDHTT.CransPowers.Coherent.Wire.Route
