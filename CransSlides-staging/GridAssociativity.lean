import GridInsertion
namespace TriDHTT.CransPowers.Coherent.Wire.Packed
open Bridge FreeBraid Diamond
set_option autoImplicit false

variable {A : BraidedGrayMonoid}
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

variable (A : BraidedGrayMonoid) (l : List A.Obj) {u v : W}
theorem see_prefix (p : Diamond.Path u v) (t : W) :
    see (path A l (p.pre t)) = H (I (evalWord A t (applyWord u l))) (see (path A l p)) := by
  induction t with
  | nil => exact (H_left (path A l p)).symm
  | cons a t ih =>
    erw [Diamond.Path.pre,path_lift,see_map,ih]
    change H (S A a.1 a.2 (applyWord (t ++ u) l)) _ = _
    rw [applyWord_append]
    exact H_assoc (path A l p) (evalWord A t (applyWord u l))
      (evalStep A a.1 a.2 (applyWord t (applyWord u l)))

theorem see_suffix (p : Diamond.Path u v) (t : W) :
    see (path A l (p.pad t)) = H (see (path A (applyWord t l) p)) (I (evalWord A t l)) :=
  see_follows (path_pad A l t p)

theorem compare_paths {u' v' : W} (s : u = u') (t : v = v')
    (p : Diamond.Path u v) (q : Diamond.Path u' v') : see (path A l p) = see (path A l q) := by
  subst u'; subst v'
  exact congrArg see (all_paths A l p q)

theorem val_braid {x y : List A.Obj} (b : Braid x y) :
    I (evalB A b) = I (evalWord A b.word x) := by
  rw [evalB_eq_reidxA,reI]

theorem see_prefix_braid {x y z t : List A.Obj} (a : Braid z t) (b : Braid y z) (c : Braid x y)
    (p : Diamond.Path (b.word ++ c.word) (b.comp c).word) :
    see (path A x (p.pre a.word)) = H (I (evalB A a)) (pack (evalB_comp A b c).hom) := by
  rw [see_prefix, val_braid,applyWord_append,c.target,b.target,
    braid_exact A b c (Route.pos p),Route.pos_cell]

theorem see_suffix_braid {x y z t : List A.Obj} (a : Braid z t) (b : Braid y z) (c : Braid x y)
    (p : Diamond.Path (a.word ++ b.word) (a.comp b).word) :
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

end TriDHTT.CransPowers.Coherent.Wire.Packed

