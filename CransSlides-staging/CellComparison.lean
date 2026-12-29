import CellSuffix
namespace TriDHTT.CransPowers.Coherent.Wire
open Bridge FreeBraid Diamond
set_option autoImplicit false

namespace Link
variable {A : BraidedGrayMonoid} {o : A.Obj} {p q r : Bundle A o}

def eq (h : p = q) : Link p q := h ▸ one p
theorem eq_trans (h : p = q) (k : q = r) :
    (eq h).seq (eq k) = eq (h.trans k) := by
  cases h; cases k; exact left _

def atTarget {i : List A.Obj} (e : Link p q) (h : p.1 = i) (k : q.1 = i) :
    IsoA A (reidxA A rfl (congrArg (foldObj A) h) p.2)
      (reidxA A rfl (congrArg (foldObj A) k) q.2) := by
  cases e with
  | mk t => cases h; exact t

theorem atTarget_seq {i : List A.Obj} (e : Link p q) (f : Link q r)
    (h : p.1 = i) (k : q.1 = i) (l : r.1 = i) :
    isoA_trans A (e.atTarget h k) (f.atTarget k l) = (e.seq f).atTarget h l := by
  cases e; cases f; cases h; rfl

theorem atTarget_inj {i : List A.Obj} {e f : Link p q} (h : p.1 = i) (k : q.1 = i)
    (t : (e.atTarget h k).hom = (f.atTarget h k).hom) : e = f := by
  cases e; cases f; cases h; apply congrArg Link.mk; exact Link.ext t

theorem eq_pure (h : p = q) : (eq h).Pure := by cases h; exact .id _
end Link

variable (A : BraidedGrayMonoid) (l : List A.Obj) {u v w : W}
def canon (h : nf u = nf v) : Link (word A l u) (word A l v) :=
  (path A l (normalize u)).seq
    ((Link.eq (congrArg (word A l) h)).seq (path A l (normalize v)).rev)

theorem canon_refl (u : W) : canon A l (u := u) (v := u) rfl = Link.one _ := by
  unfold canon
  change Link.seq _ ((Link.one _).seq _) = _
  rw [Link.left,Link.cancel]

theorem canon_trans (h : nf u = nf v) (k : nf v = nf w) :
    (canon A l h).seq (canon A l k) = canon A l (h.trans k) := by
  unfold canon
  rw [Link.assoc,Link.assoc,← Link.assoc (path A l (normalize v)).rev,
    Link.back,Link.left,← Link.assoc (Link.eq _),Link.eq_trans]

def common (u : W) (i : List A.Obj) (h : applyWord u l = i) :
    A.Hom (foldObj A l) (foldObj A i) :=
  reidxA A rfl (congrArg (foldObj A) h) (evalWord A u l)

/-- An actual invertible cell between two evaluated words at a common target. -/
def comparison {i : List A.Obj} (h : nf u = nf v)
    (s : applyWord u l = i) (t : applyWord v l = i) :
    IsoA A (common A l u i s) (common A l v i t) :=
  (canon A l h).atTarget s t

theorem cocycle {i : List A.Obj} (h : nf u = nf v) (k : nf v = nf w)
    (s : applyWord u l = i) (t : applyWord v l = i) (r : applyWord w l = i) :
    A.vcomp (comparison A l k t r).hom (comparison A l h s t).hom =
      (comparison A l (h.trans k) s r).hom := by
  have e := Link.atTarget_seq (canon A l h) (canon A l k) s t r
  rw [canon_trans] at e
  exact congrArg Strict2Cat.Iso2.hom e

theorem targets (h : nf u = nf v) : applyWord u l = applyWord v l :=
  (applyWord_nf u l).symm.trans ((congrArg (fun t => applyWord t l) h).trans (applyWord_nf v l))

def mixed (a b c d : Nat) :=
  comparison A l (tileR_mixed_nf a b c d) (targets A l (tileR_mixed_nf a b c d)) rfl
def second (a b c : Nat) :=
  comparison A l (tileR_second_nf a b c) (targets A l (tileR_second_nf a b c)) rfl

theorem nf_edge (e : Edge u v) : nf u = nf v := by
  induction e with
  | @cut a b h t =>
    have he : a = invStep b := by
      refine Prod.ext h.1 ?_
      change a.2 = !b.2
      have := h.2
      cases ha : a.2 <;> cases hb : b.2 <;> simp_all
    subst a
    exact ins_inv b (nf_isNF t)
  | @swap a b h t => exact ins_comm ((comm_iff _ _).mpr (.inr h)) (nf_isNF t)
  | under a _ ih => exact congrArg (ins a) ih

theorem nf_path (p : Diamond.Path u v) : nf u = nf v := by
  induction p with
  | stop => rfl
  | next e _ ih => exact (nf_edge e).trans ih

theorem path_then (p : Diamond.Path u v) (q : Diamond.Path v w) :
    path A l (p.thenP q) = (path A l p).seq (path A l q) := by
  induction p with
  | stop => exact (Link.left _).symm
  | next e p ih =>
    rw [Diamond.Path.thenP,path,path,ih,Link.assoc]

theorem factor (H : CoherentPaths A l) (p : Diamond.Path u v) :
    path A l p = canon A l (nf_path p) := by
  let h := nf_path p
  have step : ∀ (t : W) (q : Diamond.Path u t) (k : nf u = t),
      path A l q = (path A l (normalize u)).seq (Link.eq (congrArg (word A l) k)) := by
    intro t q k
    subst t
    exact (H q _).trans (Link.right _).symm
  have e := step _ (p.thenP (normalize v)) h
  rw [path_then] at e
  have d := congrArg (fun z => z.seq (path A l (normalize v)).rev) e
  change ((path A l p).seq _).seq _ = _ at d
  rw [Link.assoc, Link.cancel, Link.right, Link.assoc] at d
  exact d

/-- Agreement with just the elementary edges is equivalent to coherence. -/
theorem agrees_iff :
    (∀ {u v} (e : Edge u v), edge A l e = canon A l (nf_edge e)) ↔ CoherentPaths A l := by
  constructor
  · intro h
    have eq : ∀ {u v} (p : Diamond.Path u v), path A l p = canon A l (nf_path p) := by
      intro u v p
      induction p with
      | stop => exact (canon_refl A l _).symm
      | next e p ih => rw [path,h e,ih,canon_trans]
    intro u v p q
    rw [eq p,eq q]
  · intro H u v e
    exact (Link.right _).symm.trans (factor A l H (.next e (.stop _)))

#print axioms comparison
#print axioms cocycle
#print axioms mixed
#print axioms second
#print axioms agrees_iff
end TriDHTT.CransPowers.Coherent.Wire
