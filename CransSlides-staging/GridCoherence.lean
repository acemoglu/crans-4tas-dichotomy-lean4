import GridInduction
import CellExchange

/-! Coherence of the actual signed adjacent-step evaluator for arbitrary
BraidedGrayMonoid. There is no scalar parameter in these statements. -/
namespace TriDHTT.CransPowers.Coherent.Wire.Packed
open Bridge FreeBraid Diamond
set_option autoImplicit false

variable (A : BraidedGrayMonoid) (l : List A.Obj) {a b c : Step}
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
    let p : Diamond.Path [a,b,c] [c] := .next (.cut h _) (.stop _)
    let q : Diamond.Path [a,b,c] [c] := .next (.under a (.swap k []))
      (.next (.swap d _) (.next (.under c (.cut h [])) (.stop _)))
    have r := suffix A l t p q (by
      simpa only [front,p,q,path,Link.right,Link.assoc] using first_pair A (base A l t) h k d)
    simpa only [p,q,Diamond.Path.pad,Edge.pad,List.nil_append,List.cons_append,
      path,Link.right,Link.assoc] using r
  swap_cut {a b c} h k d t := by
    let p : Diamond.Path [a,b,c] [a] := .next (.swap h _) (.next (.under b (.swap d []))
      (.next (.cut k _) (.stop _)))
    let q : Diamond.Path [a,b,c] [a] := .next (.under a (.cut k [])) (.stop _)
    have r := suffix A l t p q (by
      simpa only [rear,p,q,path,Link.right,Link.assoc] using second_pair A (base A l t) h k d)
    simpa only [p,q,Diamond.Path.pad,Edge.pad,List.nil_append,List.cons_append,
      path,Link.right,Link.assoc] using r
  cube {a b c} h k d t := by
    let p : Diamond.Path [a,b,c] [c,b,a] := .next (.swap h _) (.next (.under b (.swap d []))
      (.next (.swap k _) (.stop _)))
    let q : Diamond.Path [a,b,c] [c,b,a] := .next (.under a (.swap k []))
      (.next (.swap d _) (.next (.under c (.swap h [])) (.stop _)))
    have r := suffix A l t p q (by
      simpa only [triple,p,q,path,Link.right,Link.assoc] using third_pair A (base A l t) h k d)
    simpa only [p,q,Diamond.Path.pad,Edge.pad,List.nil_append,List.cons_append,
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

end TriDHTT.CransPowers.Coherent.Wire.Packed

