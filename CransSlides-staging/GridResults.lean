import GridAssociativity
namespace TriDHTT.CransPowers.Coherent.Wire.Packed
open Bridge FreeBraid Diamond
set_option autoImplicit false

variable (A : BraidedGrayMonoid) (l : List A.Obj)
theorem cut_swap : ∀ {a b c : Step} (h : Opp a b) (k : Far b c) (d : Far a c) (t : W),
    edge A l (.cut h (c :: t)) =
    ((edge A l (.under a (.swap k t))).seq (edge A l (.swap d (b :: t)))).seq
      (edge A l (.under c (.cut h t))) :=
  (critical A l).cut_swap

theorem swap_cut : ∀ {a b c : Step} (h : Far a b) (k : Opp b c) (d : Far a c) (t : W),
    ((edge A l (.swap h (c :: t))).seq (edge A l (.under b (.swap d t)))).seq
      (edge A l (.cut k (a :: t))) = edge A l (.under a (.cut k t)) :=
  (critical A l).swap_cut

theorem cube : ∀ {a b c : Step} (h : Far a b) (k : Far b c) (d : Far a c) (t : W),
    ((edge A l (.swap h (c :: t))).seq (edge A l (.under b (.swap d t)))).seq
      (edge A l (.swap k (a :: t))) =
    ((edge A l (.under a (.swap k t))).seq (edge A l (.swap d (b :: t)))).seq
      (edge A l (.under c (.swap h t))) :=
  (critical A l).cube

theorem route_classification (u v : W) :
    (∃ p : Route u v, ∀ q : Route u v, p.cell A l = q.cell A l) ↔ nf u = nf v :=
  ⟨fun ⟨p,_⟩ => p.same, fun h => ⟨Route.via h,all_routes A l _⟩⟩

#print axioms cut_swap
#print axioms swap_cut
#print axioms cube
#print axioms route_classification

end TriDHTT.CransPowers.Coherent.Wire.Packed

