import MixGray
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

namespace Sharp
open Wire Diamond Cubical
variable {x y z w : List A.Obj} {i j k l : A.Obj}

theorem replaceLeft {m n : A.Obj} {u : A.Hom i j} {v : A.Hom m n}
    (e : I u = I v) (f : A.Hom k l) : pack (A.inter u f) = pack (A.inter v f) := by
  have s : I v (.of (A.id₂ u)) := e ▸ (show I u (.of (A.id₂ u)) from rfl)
  change Box.of (A.id₂ u) = Box.of (A.id₂ v) at s
  cases s; rfl

theorem replaceRight {m n : A.Obj} {u : A.Hom i j} {v : A.Hom m n}
    (g : A.Hom k l) (e : I u = I v) : pack (A.inter g u) = pack (A.inter g v) := by
  have s : I v (.of (A.id₂ u)) := e ▸ (show I u (.of (A.id₂ u)) from rfl)
  change Box.of (A.id₂ u) = Box.of (A.id₂ v) at s
  cases s; rfl

theorem leftTile (a : A.Obj) (g : A.Hom i j) (f : A.Hom k l) :
    pack (A.inter (A.whiskerL a g) f) = L a (pack (A.inter g f)) := by
  have d := congrArg (pack (A := A)) (A.G.inter_whiskerL a g f)
  exact (hl _ _).symm.trans ((vl _ _).symm.trans
    (d.trans ((vr _ _).trans ((hr _ _).trans (pl _ _)))))

theorem midTile (a : A.Obj) (g : A.Hom i j) (f : A.Hom k l) :
    pack (A.inter (A.whiskerR g a) f) = pack (A.inter g (A.whiskerL a f)) := by
  have d := congrArg (pack (A := A)) (A.G.inter_whiskerMid g a f)
  exact (hl _ _).symm.trans ((vl _ _).symm.trans (d.trans ((vr _ _).trans (hr _ _))))

variable (A)
theorem tile (x z : List A.Obj) (m n : Nat) (s t : Bool)
    (k : m + 2 ≤ x.length + n) (p : m + 1 < x.length) :
    pack (A.inter (evalStep A m s x) (evalStep A n t z)) =
    C A k s t (x ++ z) := by
  induction m generalizing x with
  | zero =>
    obtain _|⟨a,_|⟨b,x⟩⟩ := x
    · exact (Nat.not_succ_le_zero _ p).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ p)).elim
    refine (replaceLeft (S_zero A s a b x) _).trans ((midTile _ _ _).trans ?_)
    have d := (TensorLeft.riseS A x z n t).trans (L_I _ _)
    refine (replaceRight _ d.symm).trans ?_
    refine (C_zero A (x.length+n) s t a b (x ++ z)).symm.trans ?_
    exact TensorLeft.idx A _ rfl (by simp only [List.length_cons,Nat.succ_add]) _ _ s t
  | succ m ih =>
    obtain _|⟨a,x⟩ := x
    · exact (Nat.not_succ_le_zero _ p).elim
    have v : m+1 < x.length := Nat.lt_of_succ_lt_succ p
    have r : m+2 ≤ x.length+n := by omega
    refine (replaceLeft ((S_cons A m s a x).trans (L_I _ _)) _).trans ((leftTile _ _ _).trans ?_)
    rw [ih x r v]
    refine (C_cons A r s t a (x ++ z)).symm.trans ?_
    exact TensorLeft.idx A _ rfl (Nat.succ_add x.length n).symm _ _ s t

#print axioms tile

def atom (x : List A.Obj) (b : Step) (h : b.1 < x.length - 1) :
    Braid x (swapAt b.1 x) :=
  ⟨[b],trivial,by intro c m; rw [List.mem_singleton] at m; subst c; exact h,rfl⟩

theorem atomTile (x z : List A.Obj) (b c : Step) (h : b.1 < x.length - 1)
    (d : c.1 < z.length - 1) (k : Far (shiftStep x.length c) b) :
    pack (A.inter (evalB A (atom A x b h)) (evalB A (atom A z c d))) =
    see (edge A (x ++ z) (.swap k [])) := by
  refine (replaceLeft ((val_braid A _).trans (S_one A _ b)) _).trans ?_
  refine (replaceRight _ ((val_braid A _).trans (S_one A _ c))).trans ?_
  refine (tile A x z b.1 c.1 b.2 c.2 k (by omega)).trans ?_
  refine Eq.trans ?_ (cross_pad A (x ++ z) none k []).symm
  exact (pre_id (evalStep_comm_lt A (a := b.1) (b := x.length+c.1) k b.2 c.2 (x ++ z)).hom).symm

theorem compareEdge (g : Braid y w) (f : Braid x y) (g' : Braid z w) (f' : Braid x z)
    (e : Edge (g'.word ++ f'.word) (g.word ++ f.word)) :
    g.comp f = g'.comp f' ∧ pack (A := A) (evalB_comp A g' f').hom =
      V (see (edge A x e)) (pack (evalB_comp A g f).hom) := by
  obtain ⟨p,h⟩ := braid_witness A g f
  obtain ⟨q,k⟩ := braid_witness A g' f'
  have m : (g.comp f).word = (g'.comp f').word :=
    (appNF_idempotent (g.comp f).isNF).symm.trans
      ((nf_path p).symm.trans ((nf_edge e).symm.trans ((nf_path q).trans
        (appNF_idempotent (g'.comp f').isNF))))
  refine ⟨Braid.ext m, k.trans ?_⟩
  rw [h]
  exact (compare_paths A x rfl m.symm q (.next e p)).trans (see_seq _ _)

theorem atomEdge (x z : List A.Obj) (b c : Step) (h : b.1 < x.length - 1)
    (d : c.1 < z.length - 1) :
    let g := atom A x b h
    let f := atom A z c d
    (g.whiskerR (swapAt c.1 z)).comp (f.whiskerL x) =
      (f.whiskerL (swapAt b.1 x)).comp (g.whiskerR z) ∧
    pack (A := A) (tgt (.pure g) (.pure f)).hom =
      V (pack (A.inter (evalB A g) (evalB A f))) (pack (src (.pure g) (.pure f)).hom) := by
  intro g f
  have k : Far (shiftStep x.length c) b := by
    change b.1 + 2 ≤ x.length + c.1
    omega
  have E : Edge ((f.whiskerL (swapAt b.1 x)).word ++ (g.whiskerR z).word)
      ((g.whiskerR (swapAt c.1 z)).word ++ (f.whiskerL x).word) := by
    change Edge [shiftStep (swapAt b.1 x).length c,b] [b,shiftStep x.length c]
    rw [swapAt_length]
    exact .swap k []
  obtain ⟨eq,im⟩ := compareEdge A (g.whiskerR (swapAt c.1 z)) (f.whiskerL x)
    (f.whiskerL (swapAt b.1 x)) (g.whiskerR z) E
  have r : see (edge A (x ++ z) E) = see (edge A (x ++ z) (.swap k [])) := by
    have s := compare_paths A (x ++ z) (by
      change [shiftStep (swapAt b.1 x).length c,b] = [shiftStep x.length c,b]
      rw [swapAt_length]) rfl (.next E (.stop _)) (.next (.swap k []) (.stop _))
    erw [path,path,path,path,Link.right,Link.right] at s
    exact s
  rw [r,← atomTile A x z b c h d k] at im
  exact ⟨eq,im⟩

theorem atomSharp (x z : List A.Obj) (b c : Step) (h : b.1 < x.length - 1)
    (d : c.1 < z.length - 1) :
    let g : Hom1 A _ _ := .pure (atom A x b h)
    let f : Hom1 A _ _ := .pure (atom A z c d)
    (strict A).IsEqToHom₂ (freeInter g f) := by
  intro g f
  obtain ⟨e,hp⟩ := atomEdge A x z b c h d
  refine ⟨congrArg Hom1.pure e,?_⟩
  apply cancel (tgt g f)
  refine Eq.trans (baseSquare g f) ?_
  refine Eq.trans hp.symm ?_
  exact (eraseR _ (plainTransport _)).symm.trans (pv _ _)

#print axioms atomSharp

end Sharp

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

