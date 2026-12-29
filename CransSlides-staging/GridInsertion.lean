import GridCoherence
namespace TriDHTT.CransPowers.Coherent.Wire.Packed
open Bridge FreeBraid Diamond
set_option autoImplicit false

variable (A : BraidedGrayMonoid)
theorem compose {x y : A.Obj} {f g h : A.Hom x y} (u : IsoA A f g) (v : IsoA A g h) :
    pack (isoA_trans A u v).hom = V (pack v.hom) (pack u.hom) := pv _ _
theorem liftL {x y z : A.Obj} (f : A.Hom y z) {u v : A.Hom x y} (e : IsoA A u v) :
    pack (isoA_whiskerL₁ A f e).hom = H (I f) (pack e.hom) := ph _ _
theorem liftR {x y z : A.Obj} {u v : A.Hom y z} (e : IsoA A u v) (f : A.Hom x y) :
    pack (isoA_whiskerR₁ A e f).hom = H (pack e.hom) (I f) := ph _ _
theorem fwd {a b : Nat} (k : a+2 ≤ b) (s t : Bool) (l : List A.Obj) :
    pack (evalStep_comm A ((comm_iff a b).mpr (.inl k)) s t l).hom = C A k s t l := by
  unfold evalStep_comm; rw [dite_eq_left k]; rfl

variable (l : List A.Obj)
theorem insert_witness (g : Step) (w : W) :
    ∃ p : Diamond.Path (g :: w) (ins g w),
      pack (evalWord_ins A g w l).hom = see (path A l p) := by
  induction w with
  | nil =>
    refine ⟨.stop _,?_⟩
    rw [evalWord_ins,identity,reI]
    rfl
  | cons b w ih =>
    rw [evalWord_ins]
    split
    · rename_i hc
      erw [identity,reI]
      rw [show ins g (b::w) = w from by rw [ins,ite_eq_left hc]]
      refine ⟨.next (.cut hc _) (.stop _),?_⟩
      rw [path,path,Link.right]
      exact (see_pure (pure_erase A hc (word A l w))).symm
    · rename_i hc
      split
      · rename_i hm
        have k : b.1 + 2 ≤ g.1 := by
          have z := (comm_iff _ _).mp hm.1
          omega
        obtain ⟨p,hp⟩ := ih
        erw [eql,compose,eql,eqr,reP,liftL,liftR,fwd A k,hp]
        rw [show ins g (b::w) = b :: ins g w from by rw [ins,ite_eq_right hc,ite_eq_left hm]]
        refine ⟨.next (.swap k w) (p.lift b),?_⟩
        erw [path,path_lift,see_seq,see_map]
        exact congrArg (fun r => V r _) (cross_pad A l none (a := g) (b := b) k w).symm
      · rename_i hm
        erw [identity,reI]
        rw [show ins g (b::w) = g::b::w from by rw [ins,ite_eq_right hc,ite_eq_right hm]]
        exact ⟨.stop _,rfl⟩

theorem append_witness (u w : W) :
    ∃ p : Diamond.Path (u ++ w) (appNF u w),
      pack (evalWord_appNF A u w l).hom = see (path A l p) := by
  induction u with
  | nil =>
    refine ⟨.stop _,?_⟩
    erw [evalWord_appNF,identity,reI]
    rfl
  | cons g u ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := insert_witness A l g (appNF u w)
    refine ⟨(p.lift g).thenP q,?_⟩
    erw [evalWord_appNF,eql,compose,eql,eqr,liftL,reP,hq,hp]
    erw [path_then,path_lift,see_seq,see_map]
    change V (H (S A g.1 g.2 (applyWord u (applyWord w l))) _) _ =
      V (H (S A g.1 g.2 (applyWord (u ++ w) l)) _) _
    rw [applyWord_append]; rfl

theorem insert_exact (g : Step) (w : W) (p : Diamond.Path (g :: w) (ins g w)) :
    pack (evalWord_ins A g w l).hom = see (path A l p) := by
  obtain ⟨q,h⟩ := insert_witness A l g w
  exact h.trans (congrArg see (all_paths A l q p))

theorem append_exact (u w : W) (p : Diamond.Path (u ++ w) (appNF u w)) :
    pack (evalWord_appNF A u w l).hom = see (path A l p) := by
  obtain ⟨q,h⟩ := append_witness A l u w
  exact h.trans (congrArg see (all_paths A l q p))

theorem braid_witness {x y z : List A.Obj} (g : Braid y z) (f : Braid x y) :
    ∃ p : Diamond.Path (g.word ++ f.word) (g.comp f).word,
      pack (evalB_comp A g f).hom = see (path A x p) := by
  cases f with | mk u n b e =>
  cases g with | mk v m c d =>
  cases e; cases d
  obtain ⟨p,h⟩ := append_witness A x v u
  refine ⟨p,?_⟩
  unfold evalB_comp
  dsimp only
  erw [eql]
  exact h

theorem braid_exact {x y z : List A.Obj} (g : Braid y z) (f : Braid x y)
    (p : Route (g.word ++ f.word) (g.comp f).word) :
    pack (evalB_comp A g f).hom = see (p.cell A x) := by
  obtain ⟨q,h⟩ := braid_witness A g f
  rw [Route.unique _ _ (all_paths A x) p (Route.pos q), Route.pos_cell]
  exact h

#print axioms insert_exact
#print axioms append_exact
#print axioms braid_exact

end TriDHTT.CransPowers.Coherent.Wire.Packed

