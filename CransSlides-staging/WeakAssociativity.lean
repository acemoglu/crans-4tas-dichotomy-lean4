import WeakGrid
namespace TriDHTT.CransPowers.Adjoint.Wire.Packed
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable (A : Braided)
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
theorem insertCup_image {w x y z : A.Obj} (e : z = x) (g : A.Hom y z) (f : A.Hom x y)
    (u : IsoA A (A.id₁ x) (reidxA A rfl e (A.comp₁ g f))) (p : A.Hom w x) :
    pack (insertCup A e g f u p).hom = H (pack u.hom) (I p) := by
  subst z
  unfold insertCup
  erw [eql,eqr,liftR]

theorem insert_witness (g : Step) (w : W) :
    ∃ p : Coherent.Diamond.Path (g :: w) (ins g w),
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
      erw [eql,insertCup_image]
      rw [show ins g (b::w) = w from by rw [ins,ite_eq_left hc]]
      refine ⟨.next (.cut hc _) (.stop _),?_⟩
      rw [path,path,Link.right]
      have he : g = invStep b := by
        refine Prod.ext hc.1 ?_
        change g.2 = !b.2
        cases hg : g.2 <;> cases hb : b.2 <;> simp_all
      subst g
      exact (cut_image A l hc w).symm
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
    ∃ p : Coherent.Diamond.Path (u ++ w) (appNF u w),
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

theorem insert_exact (g : Step) (w : W) (p : Coherent.Diamond.Path (g :: w) (ins g w)) :
    pack (evalWord_ins A g w l).hom = see (path A l p) := by
  obtain ⟨q,h⟩ := insert_witness A l g w
  exact h.trans (congrArg see (all_paths A l q p))

theorem append_exact (u w : W) (p : Coherent.Diamond.Path (u ++ w) (appNF u w)) :
    pack (evalWord_appNF A u w l).hom = see (path A l p) := by
  obtain ⟨q,h⟩ := append_witness A l u w
  exact h.trans (congrArg see (all_paths A l q p))

theorem braid_witness {x y z : List A.Obj} (g : Braid y z) (f : Braid x y) :
    ∃ p : Coherent.Diamond.Path (g.word ++ f.word) (g.comp f).word,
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

end TriDHTT.CransPowers.Adjoint.Wire.Packed


namespace TriDHTT.CransPowers.Adjoint.Wire.Packed
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}
theorem see_follows {o d : A.Obj} {p q : Bundle A d} {P Q : Bundle A o}
    {f : A.Hom o d} {u : Link p q} {v : Link P Q} (h : Follows f u v) :
    see v = H (see u) (I f) := by
  obtain ⟨i,j,a,b,e⟩ := h
  cases a; cases b
  rw [Link.left,Link.right] at e
  subst v
  cases u
  exact ph _ _

theorem H_left {o : A.Obj} {p q : Bundle A o} (e : Link p q) :
    H (I (A.id₁ (foldObj A p.1))) (see e) = see e := by
  cases e with
  | mk e => exact (ph _ _).symm.trans (hl rfl e.inv)

theorem H_assoc {o y z : A.Obj} {p q : Bundle A o} (e : Link p q)
    (f : A.Hom (foldObj A p.1) y) (g : A.Hom y z) :
    H (I g) (H (I f) (see e)) = H (I (A.comp₁ g f)) (see e) := by
  cases e with
  | mk e =>
    have k := congrArg (pack (A := A)) (A.hom2Cat.hcomp_assoc (A.id₂ g) (A.id₂ f) e.inv)
    have t := (vr _ _).symm.trans (k.symm.trans (vl _ _))
    change H (I g) (H (I f) (pack (A := A) e.inv)) = H (I _) (pack e.inv)
    erw [I,I,← ph,← ph,t]
    erw [I,← ph]
    exact congrArg (fun s => pack (A.hcomp s e.inv)) (A.hom2Cat.hcomp_id g f)

variable (A : Braided) (l : List A.Obj) {u v : W}
theorem see_prefix (p : Coherent.Diamond.Path u v) (t : W) :
    see (path A l (p.pre t)) = H (I (evalWord A t (applyWord u l))) (see (path A l p)) := by
  induction t with
  | nil => exact (H_left (path A l p)).symm
  | cons a t ih =>
    erw [Coherent.Diamond.Path.pre,path_lift,see_map,ih]
    change H (S A a.1 a.2 (applyWord (t ++ u) l)) _ = _
    rw [applyWord_append]
    exact H_assoc (path A l p) (evalWord A t (applyWord u l))
      (evalStep A a.1 a.2 (applyWord t (applyWord u l)))

theorem see_suffix (p : Coherent.Diamond.Path u v) (t : W) :
    see (path A l (p.pad t)) = H (see (path A (applyWord t l) p)) (I (evalWord A t l)) :=
  see_follows (path_pad A l t p)

theorem compare_paths {u' v' : W} (s : u = u') (t : v = v')
    (p : Coherent.Diamond.Path u v) (q : Coherent.Diamond.Path u' v') : see (path A l p) = see (path A l q) := by
  subst u'; subst v'
  exact congrArg see (all_paths A l p q)

theorem val_braid {x y : List A.Obj} (b : Braid x y) :
    I (evalB A b) = I (evalWord A b.word x) := by
  rw [evalB_eq_reidxA,reI]

theorem see_prefix_braid {x y z t : List A.Obj} (a : Braid z t) (b : Braid y z) (c : Braid x y)
    (p : Coherent.Diamond.Path (b.word ++ c.word) (b.comp c).word) :
    see (path A x (p.pre a.word)) = H (I (evalB A a)) (pack (evalB_comp A b c).hom) := by
  rw [see_prefix, val_braid,applyWord_append,c.target,b.target,
    braid_exact A b c (Route.pos p),Route.pos_cell]

theorem see_suffix_braid {x y z t : List A.Obj} (a : Braid z t) (b : Braid y z) (c : Braid x y)
    (p : Coherent.Diamond.Path (a.word ++ b.word) (a.comp b).word) :
    see (path A x (p.pad c.word)) = H (pack (evalB_comp A a b).hom) (I (evalB A c)) := by
  rw [see_suffix,val_braid,braid_exact A a b (Route.pos p),Route.pos_cell]
  exact congrArg (fun i => H (see (path A i p)) (I (evalWord A c.word x))) c.target

variable {w x y z : List A.Obj}
theorem assoc_image (a : Braid y z) (b : Braid x y) (c : Braid w x) :
    V (H (pack (evalB_comp A a b).hom) (I (evalB A c))) (pack (evalB_comp A (a.comp b) c).hom) =
    V (H (I (evalB A a)) (pack (evalB_comp A b c).hom)) (pack (evalB_comp A a (b.comp c)).hom) := by
  obtain ⟨p,_⟩ := braid_witness A a b
  obtain ⟨q,hq⟩ := braid_witness A (a.comp b) c
  obtain ⟨r,_⟩ := braid_witness A b c
  obtain ⟨s,hs⟩ := braid_witness A a (b.comp c)
  have k := compare_paths A w (List.append_assoc a.word b.word c.word)
    (congrArg Braid.word (Braid.assoc a b c)) ((p.pad c.word).thenP q) ((r.pre a.word).thenP s)
  rw [path_then,path_then,see_seq,see_seq,see_suffix_braid A a b c,
    see_prefix_braid A a b c,← hq,← hs] at k
  exact k

/-- Associativity of the original evaluator's comparison, expressed
directly as an equality of 2-cells of the given Gray monoid. -/
theorem evalB_comp_assoc (a : Braid y z) (b : Braid x y) (c : Braid w x) :
    A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ (evalB A a) (evalB A b) (evalB A c)))
      (A.vcomp (A.whiskerR₁ (evalB_comp A a b).hom (evalB A c)) (evalB_comp A (a.comp b) c).hom) =
    A.vcomp (A.whiskerL₁ (evalB A a) (evalB_comp A b c).hom)
      (A.vcomp (evalB_comp A a (b.comp c)).hom
        (A.eqToHom₂ (congrArg (evalB A) (Braid.assoc a b c)))) := by
  apply inj
  refine (vl _ _).trans ((pv _ _).trans ?_)
  refine (both (ph _ _) rfl).trans ((assoc_image A a b c).trans ?_)
  exact (both (ph _ _).symm (vr _ _).symm).trans (pv _ _).symm

theorem leftUnit (b : Braid x y) :
    (evalB_comp A (Braid.id y) b).hom =
    A.eqToHom₂ ((congrArg (evalB A) (Braid.id_comp b)).trans (A.hom2Cat.id_comp₁ (evalB A b)).symm) := by
  apply inj
  rw [braid_exact A (Braid.id y) b (.id b.word)]
  have e := congrArg (evalB A) (Braid.id_comp b)
  have d := e.trans (A.hom2Cat.id_comp₁ (evalB A b)).symm
  refine Eq.trans ?_ (identity d).symm
  rw [e,val_braid]
  rfl

theorem rightUnit (b : Braid x y) :
    (evalB_comp A b (Braid.id x)).hom =
    A.eqToHom₂ ((congrArg (evalB A) (Braid.comp_id b)).trans (A.hom2Cat.comp₁_id (evalB A b)).symm) := by
  apply inj
  obtain ⟨p,h⟩ := braid_witness A b (Braid.id x)
  have k := compare_paths A x (List.append_nil b.word)
    (congrArg Braid.word (Braid.comp_id b)) p (.stop b.word)
  refine (h.trans k).trans ?_
  have e := congrArg (evalB A) (Braid.comp_id b)
  have d := e.trans (A.hom2Cat.comp₁_id (evalB A b)).symm
  refine Eq.trans ?_ (identity d).symm
  rw [e,val_braid]
  rfl

#print axioms evalB_comp_assoc
#print axioms leftUnit
#print axioms rightUnit

end TriDHTT.CransPowers.Adjoint.Wire.Packed


namespace TriDHTT.CransPowers.Adjoint.Wire.Packed
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable (A : Braided) (l : List A.Obj)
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

end TriDHTT.CransPowers.Adjoint.Wire.Packed
