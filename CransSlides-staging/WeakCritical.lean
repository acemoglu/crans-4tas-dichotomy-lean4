import WeakCuts
namespace TriDHTT.CransPowers.Adjoint.Wire
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false
open Packed
variable (A : Braided) (l : List A.Obj)
/-- The three outstanding equations for the actual evaluator, with no
quantification over paths or over auxiliary readouts. -/
structure Critical : Prop where
  cut_swap : ∀ {a b c : Step} (h : Opp a b) (k : Far b c) (d : Far a c) (t : W),
    edge A l (.cut h (c :: t)) =
    ((edge A l (.under a (.swap k t))).seq (edge A l (.swap d (b :: t)))).seq
      (edge A l (.under c (.cut h t)))
  swap_cut : ∀ {a b c : Step} (h : Far a b) (k : Opp b c) (d : Far a c) (t : W),
    ((edge A l (.swap h (c :: t))).seq (edge A l (.under b (.swap d t)))).seq
      (edge A l (.cut k (a :: t))) = edge A l (.under a (.cut k t))
  cube : ∀ {a b c : Step} (h : Far a b) (k : Far b c) (d : Far a c) (t : W),
    ((edge A l (.swap h (c :: t))).seq (edge A l (.under b (.swap d t)))).seq
      (edge A l (.swap k (a :: t))) =
    ((edge A l (.under a (.swap k t))).seq (edge A l (.swap d (b :: t)))).seq
      (edge A l (.under c (.swap h t)))

theorem tiles (H : Critical A l) : (action A l).Tiles where
  context a {_ _} p q h x := context A l a p q h x
  cut_tail {_ _} h {_ _} e x := by
    dsimp only [action]
    rw [push_seq,push_seq,cut_tail]
  swap_tail {_ _} h {_ _} e x := by
    dsimp only [action]
    rw [push_seq,push_seq,swap_tail]
  overlap h k t x := by
    dsimp only [action]
    rw [Packed.overlap A l h k]
  cut_swap h k d t x := by
    dsimp only [action]
    rw [push_seq,push_seq,H.cut_swap h k d,Link.assoc]
  swap_cut h k d t x := by
    dsimp only [action]
    rw [push_seq,push_seq,← Link.assoc,H.swap_cut h k d]
  cube h k d t x := by
    dsimp only [action]
    rw [push_seq,push_seq,push_seq,push_seq,← Link.assoc,← Link.assoc,H.cube h k d]

def CoherentPaths : Prop :=
  ∀ {u v : W} (p q : Coherent.Diamond.Path u v), path A l p = path A l q

theorem sufficient (H : Critical A l) : CoherentPaths A l := by
  intro _ _ p q
  apply detect
  intro x
  exact (action A l).coherent (tiles A l H) ((action A l).injective (reverse A l))
    ((action A l).walk_run p x) ((action A l).walk_run q x)

theorem necessary (h : CoherentPaths A l) : Critical A l where
  cut_swap h₁ k d t := by
    have r := h (.next (.cut h₁ (_ :: t)) (.stop _))
      (.next (.under _ (.swap k t)) (.next (.swap d _) (.next (.under _ (.cut h₁ t)) (.stop _))))
    simpa only [path,Link.right,Link.assoc] using r
  swap_cut h₁ k d t := by
    have r := h (.next (.swap h₁ (_ :: t)) (.next (.under _ (.swap d t)) (.next (.cut k _) (.stop _))))
      (.next (.under _ (.cut k t)) (.stop _))
    simpa only [path,Link.right,Link.assoc] using r
  cube h₁ k d t := by
    have r := h (.next (.swap h₁ (_ :: t)) (.next (.under _ (.swap d t)) (.next (.swap k _) (.stop _))))
      (.next (.under _ (.swap k t)) (.next (.swap d _) (.next (.under _ (.swap h₁ t)) (.stop _))))
    simpa only [path,Link.right,Link.assoc] using r

theorem critical_iff : CoherentPaths A l ↔ Critical A l :=
  ⟨necessary A l,sufficient A l⟩

theorem zigzag (h : Critical A l) {u v : W}
    {x : (action A l).D u} {y z : (action A l).D v}
    (p : (action A l).Walk x y) (q : (action A l).Walk x z) : y = z :=
  (action A l).coherent (tiles A l h) ((action A l).injective (reverse A l)) p q


#print axioms overlap
#print axioms critical_iff
#print axioms zigzag
end TriDHTT.CransPowers.Adjoint.Wire

/-! Removing the trailing word by naturality of precomposition. -/
namespace TriDHTT.CransPowers.Adjoint.Wire
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false
variable {A : Braided} {o d : A.Obj} (f : A.Hom o d)
  {p q r : Bundle A d} {P Q S : Bundle A o}

def padObj (p : Bundle A d) : Bundle A o := ⟨p.1,A.comp₁ p.2 f⟩
def padMap (e : Link p q) : Link (padObj f p) (padObj f q) := by
  cases e with
  | mk e => exact .mk (isoA_whiskerR₁ A e f)

theorem pad_pure {e : Link p q} (h : Link.Pure e) : Link.Pure (padMap f e) := by
  cases h
  have z : padMap f (Link.one p) = Link.one (padObj f p) := by
    cases p; apply congrArg Link.mk; exact Link.ext (A.hom2Cat.hcomp_id _ _)
  rw [z]; exact .id _

theorem pad_seq (u : Link p q) (v : Link q r) :
    padMap f (u.seq v) = (padMap f u).seq (padMap f v) := by
  cases u; cases v
  apply congrArg Link.mk
  exact Link.ext (A.hom2Cat.toStrict2CatCore.whiskerR_vcomp _ _ _)

def Follows (u : Link p q) (v : Link P Q) : Prop :=
  ∃ (i : Link (padObj f p) P) (j : Link (padObj f q) Q),
    i.Pure ∧ j.Pure ∧ (padMap f u).seq j = i.seq v

variable {f} {u : Link p q} {v : Link P Q}
theorem Follows.unique {w : Link P Q} (h : Follows f u v) (k : Follows f u w) : v = w := by
  obtain ⟨i,j,hi,hj,e⟩ := h
  obtain ⟨a,b,ha,hb,t⟩ := k
  rw [ha.unique hi,hb.unique hj,e] at t
  cases hi; simpa only [Link.left] using t

theorem Follows.seq {u' : Link q r} {v' : Link Q S} (h : Follows f u v)
    (k : Follows f u' v') : Follows f (u.seq u') (v.seq v') := by
  obtain ⟨i,j,hi,hj,e⟩ := h
  obtain ⟨a,b,ha,hb,t⟩ := k
  rw [ha.unique hj] at t
  refine ⟨i,b,hi,hb,?_⟩
  rw [pad_seq,Link.assoc,t,← Link.assoc,e,Link.assoc]

theorem Follows.pure (hu : u.Pure) (hv : v.Pure) {i : Link (padObj f p) P} (hi : i.Pure) :
    Follows f u v := by
  cases hu; cases hv
  exact ⟨i,i,hi,hi,((pad_pure f (.id _)).seq hi).unique (hi.seq (.id _))⟩

def outAssoc (F : Op A) (f : A.Hom o d) (p : Bundle A d) :
    Link (padObj f (F.obj p)) (F.obj (padObj f p)) :=
  .mk (isoA_eq A (A.hom2Cat.assoc₁ _ _ _))

theorem under_square (F : Op A) (f : A.Hom o d) (u : Link p q) :
    (padMap f (F.map u)).seq (outAssoc F f q) =
      (outAssoc F f p).seq (F.map (padMap f u)) := by
  cases u with
  | @mk i _ _ z =>
    apply congrArg Link.mk
    exact Link.ext (A.hom2Cat.hcomp_assoc (A.id₂ (F.app i)) z.hom (A.id₂ f))

theorem Follows.map (h : Follows f u v) (F : Op A) : Follows f (F.map u) (F.map v) := by
  obtain ⟨i,j,hi,hj,e⟩ := h
  cases hi; cases hj
  rw [Link.left,Link.right] at e
  subst v
  exact ⟨outAssoc F f p, outAssoc F f q, Link.pure_eq _, Link.pure_eq _, under_square _ _ _⟩

def inAssoc {i : List A.Obj} (p : Bundle A (foldObj A i)) (g : A.Hom d (foldObj A i))
    (f : A.Hom o d) : Link (padObj f (padObj g p)) (padObj (A.comp₁ g f) p) :=
  .mk (isoA_eq A (A.hom2Cat.assoc₁ _ _ _))

theorem in_square {i : List A.Obj} {p q : Bundle A (foldObj A i)}
    (e : Link p q) (g : A.Hom d (foldObj A i)) (f : A.Hom o d) :
    (padMap f (padMap g e)).seq (inAssoc q g f) = (inAssoc p g f).seq (padMap (A.comp₁ g f) e) := by
  cases e with
  | mk z =>
    apply congrArg Link.mk
    apply Link.ext
    have t := A.hom2Cat.hcomp_assoc z.hom (A.id₂ g) (A.id₂ f)
    rw [A.hom2Cat.hcomp_id] at t
    exact t

theorem pre_square {i : List A.Obj} {p q : Bundle A (foldObj A i)}
    (e : Link p q) (g : A.Hom d (foldObj A i)) (f : A.Hom o d) :
    Follows f (applyTo e g) (applyTo e (A.comp₁ g f)) := by
  cases e with
  | mk z =>
    refine ⟨inAssoc _ g f,inAssoc _ g f,Link.pure_eq _,Link.pure_eq _,?_⟩
    apply congrArg Link.mk
    apply Link.ext
    have t := A.hom2Cat.hcomp_assoc z.hom (A.id₂ g) (A.id₂ f)
    rw [A.hom2Cat.hcomp_id] at t
    exact t

theorem Follows.pureRight {u' : Link q r} {v' : Link Q S} (h : Follows f u v)
    (hu : u'.Pure) (hv : v'.Pure) : Follows f (u.seq u') (v.seq v') := by
  cases hu; cases hv; rw [Link.right,Link.right]; exact h

theorem Follows.pureLeft {u' : Link r p} {v' : Link S P} (h : Follows f u v)
    (hu : u'.Pure) (hv : v'.Pure) : Follows f (u'.seq u) (v'.seq v) := by
  cases hu; cases hv; rw [Link.left,Link.left]; exact h

theorem cross_square {a b : Step} (h : Far a b) {i : Link (padObj f p) P} (hi : i.Pure) :
    Follows f ((cross A d h).cell p) ((cross A o h).cell P) := by
  cases hi
  dsimp only [cross,Slide.seq,Slide.rev,replace,group,padObj]
  refine Follows.pureLeft ?_ (Link.Pure.rev (Link.pure_eq _)) (Link.Pure.rev (Link.pure_eq _))
  refine Follows.pureRight ?_ (Link.pure_eq _) (Link.pure_eq _)
  exact pre_square _ _ _

theorem erase_square {a b : Step} (h : Opp a b) {i : Link (padObj f p) P} (hi : i.Pure) :
    Follows f ((erase A d h).cell p) ((erase A o h).cell P) := by
  cases hi
  dsimp only [erase,Slide.seq,Slide.rev,replace,group,dropUnit,padObj]
  refine Follows.pureLeft ?_ (Link.Pure.rev (Link.pure_eq _)) (Link.Pure.rev (Link.pure_eq _))
  refine Follows.pureRight ?_ (Link.pure_eq _) (Link.pure_eq _)
  exact pre_square _ _ _

def align (F : Op A) {f : A.Hom o d} {p : Bundle A d} {P : Bundle A o}
    (i : Link (padObj f p) P) : Link (padObj f (F.obj p)) (F.obj P) :=
  (outAssoc F f p).seq (F.map i)

theorem align_pure (F : Op A) {i : Link (padObj f p) P} (h : i.Pure) :
    (align F i).Pure := Link.Pure.seq (Link.pure_eq _) (h.map F)

variable (A : Braided) (l : List A.Obj) (t : W)
abbrev base := applyWord t l
abbrev tailArrow := evalWord A t l

theorem pad_alignment (w : W) :
    ∃ i : Link (padObj (tailArrow A l t) (word A (base A l t) w)) (word A l (w ++ t)), i.Pure := by
  induction w with
  | nil =>
    exact ⟨.mk (isoA_eq A (A.hom2Cat.id_comp₁ _)),Link.pure_eq _⟩
  | cons a w ih =>
    obtain ⟨i,h⟩ := ih
    exact ⟨align (Op.letter A a) i,align_pure _ h⟩

variable {m n : W}
theorem edge_pad (e : Edge m n) :
    Follows (tailArrow A l t) (edge A (base A l t) e) (edge A l (e.pad t)) := by
  induction e with
  | @cut a b h r =>
    obtain ⟨i,k⟩ := pad_alignment A l t r
    exact erase_square h k
  | swap h r =>
    obtain ⟨i,k⟩ := pad_alignment A l t r
    exact cross_square h k
  | under a _ ih => exact ih.map (Op.letter A a)

theorem path_pad (p : Coherent.Diamond.Path m n) :
    Follows (tailArrow A l t) (path A (base A l t) p) (path A l (p.pad t)) := by
  induction p with
  | stop w =>
    obtain ⟨i,k⟩ := pad_alignment A l t w
    exact Follows.pure (.id _) (.id _) k
  | next e _ ih => exact (edge_pad A l t e).seq ih

theorem suffix (p q : Coherent.Diamond.Path m n) (h : path A (base A l t) p = path A (base A l t) q) :
    path A l (p.pad t) = path A l (q.pad t) := by
  have k := path_pad A l t p
  rw [h] at k
  exact k.unique (path_pad A l t q)

/-- Only parallel reductions starting at words of length exactly three. -/
def Three : Prop := ∀ {m n : W}, m.length = 3 →
  ∀ p q : Coherent.Diamond.Path m n, path A l p = path A l q

theorem from_three (test : ∀ t : W, Three A (applyWord t l)) : Critical A l where
  cut_swap {a b c} h k d t := by
    let p : Coherent.Diamond.Path [a,b,c] [c] := .next (.cut h _) (.stop _)
    let q : Coherent.Diamond.Path [a,b,c] [c] := .next (.under a (.swap k []))
      (.next (.swap d _) (.next (.under c (.cut h [])) (.stop _)))
    have r := suffix A l t p q (test t rfl p q)
    simpa only [p,q,Coherent.Diamond.Path.pad,Edge.pad,List.nil_append,List.cons_append,
      path,Link.right,Link.assoc] using r
  swap_cut {a b c} h k d t := by
    let p : Coherent.Diamond.Path [a,b,c] [a] := .next (.swap h _) (.next (.under b (.swap d []))
      (.next (.cut k _) (.stop _)))
    let q : Coherent.Diamond.Path [a,b,c] [a] := .next (.under a (.cut k [])) (.stop _)
    have r := suffix A l t p q (test t rfl p q)
    simpa only [p,q,Coherent.Diamond.Path.pad,Edge.pad,List.nil_append,List.cons_append,
      path,Link.right,Link.assoc] using r
  cube {a b c} h k d t := by
    let p : Coherent.Diamond.Path [a,b,c] [c,b,a] := .next (.swap h _) (.next (.under b (.swap d []))
      (.next (.swap k _) (.stop _)))
    let q : Coherent.Diamond.Path [a,b,c] [c,b,a] := .next (.under a (.swap k []))
      (.next (.swap d _) (.next (.under c (.swap h [])) (.stop _)))
    have r := suffix A l t p q (test t rfl p q)
    simpa only [p,q,Coherent.Diamond.Path.pad,Edge.pad,List.nil_append,List.cons_append,
      path,Link.right,Link.assoc] using r

theorem three_iff :
    (∀ l, CoherentPaths A l) ↔ (∀ l, Three A l) := by
  constructor
  · exact fun h l {_ _} _ p q => h l p q
  · exact fun h l => sufficient _ _ (from_three _ _ (fun _ => h _))

theorem three_zigzag (h : ∀ l, Three A l) {u v : W}
    {x : (action A l).D u} {y z : (action A l).D v}
    (p : (action A l).Walk x y) (q : (action A l).Walk x z) : y = z :=
  zigzag A l (from_three A l (fun _ => h _)) p q

#print axioms edge_pad
#print axioms path_pad
#print axioms suffix
#print axioms from_three
#print axioms three_iff
#print axioms three_zigzag
end TriDHTT.CransPowers.Adjoint.Wire
namespace TriDHTT.CransPowers.Adjoint.Wire
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

namespace Link
variable {A : Braided} {o : A.Obj} {p q r : Bundle A o}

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

variable (A : Braided) (l : List A.Obj) {u v w : W}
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

theorem nf_path (p : Coherent.Diamond.Path u v) : nf u = nf v := by
  induction p with
  | stop => rfl
  | next e _ ih => exact (nf_edge e).trans ih

theorem path_then (p : Coherent.Diamond.Path u v) (q : Coherent.Diamond.Path v w) :
    path A l (p.thenP q) = (path A l p).seq (path A l q) := by
  induction p with
  | stop => exact (Link.left _).symm
  | next e p ih =>
    rw [Coherent.Diamond.Path.thenP,path,path,ih,Link.assoc]

theorem factor (H : CoherentPaths A l) (p : Coherent.Diamond.Path u v) :
    path A l p = canon A l (nf_path p) := by
  let h := nf_path p
  have step : ∀ (t : W) (q : Coherent.Diamond.Path u t) (k : nf u = t),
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
    have eq : ∀ {u v} (p : Coherent.Diamond.Path u v), path A l p = canon A l (nf_path p) := by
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
end TriDHTT.CransPowers.Adjoint.Wire


/-! Restriction to an arbitrary predicate on positions, stable under
inversion and interchange. Inputs and steps retain their original types. -/
namespace TriDHTT.CransPowers.Adjoint.Wire
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false
variable (A : Braided) (l : List A.Obj) (P : Nat → Prop)
def Good : W → Prop
  | [] => True
  | a :: t => P a.1 ∧ Good t

variable {u v w : W}
theorem preserve (e : Edge u v) (h : Good P u) : Good P v := by
  induction e with
  | cut => exact h.2.2
  | swap => exact ⟨h.2.1,h.1,h.2.2⟩
  | under _ _ ih => exact ⟨h.1,ih h.2⟩

abbrev sub : Coherent.Diamond.Action where
  D w := {_x : (action A l).D w // Good P w}
  act e x := ⟨(action A l).act e x.1,preserve P e x.2⟩

theorem sub_run (p : Coherent.Diamond.Path u v) (x : (sub A l P).D u) :
    ((sub A l P).run p x).1 = (action A l).run p x.1 := by
  induction p with
  | stop => rfl
  | next e p ih => exact ih _

theorem sub_inj : (sub A l P).Faithful := by
  intro u v e x y h
  exact Subtype.ext ((action A l).injective (reverse A l) e (congrArg Subtype.val h))

structure Restricted : Prop where
  cut_swap : ∀ {a b c : Step} (h : Opp a b) (k : Far b c) (d : Far a c) (t : W),
    P b.1 → P c.1 →
    edge A l (.cut h (c :: t)) =
    ((edge A l (.under a (.swap k t))).seq (edge A l (.swap d (b :: t)))).seq
      (edge A l (.under c (.cut h t)))
  swap_cut : ∀ {a b c : Step} (h : Far a b) (k : Opp b c) (d : Far a c) (t : W),
    P a.1 → P b.1 →
    ((edge A l (.swap h (c :: t))).seq (edge A l (.under b (.swap d t)))).seq
      (edge A l (.cut k (a :: t))) = edge A l (.under a (.cut k t))
  cube : ∀ {a b c : Step} (h : Far a b) (k : Far b c) (d : Far a c) (t : W),
    P a.1 → P b.1 → P c.1 →
    ((edge A l (.swap h (c :: t))).seq (edge A l (.under b (.swap d t)))).seq
      (edge A l (.swap k (a :: t))) =
    ((edge A l (.under a (.swap k t))).seq (edge A l (.swap d (b :: t)))).seq
      (edge A l (.under c (.swap h t)))

theorem sub_tiles (H : Restricted A l P) : (sub A l P).Tiles where
  context a {_ _} p q h x := by
    apply Subtype.ext
    rw [sub_run,sub_run]
    apply context A l
    intro y
    have e := congrArg Subtype.val (h ⟨y,x.2.2⟩)
    exact (sub_run A l P p ⟨y,x.2.2⟩).symm.trans (e.trans (sub_run A l P q ⟨y,x.2.2⟩))
  cut_tail {_ _} h {_ _} e x := by
    apply Subtype.ext
    dsimp only [sub,action]
    rw [push_seq,push_seq,cut_tail]
  swap_tail {_ _} h {_ _} e x := by
    apply Subtype.ext
    dsimp only [sub,action]
    rw [push_seq,push_seq,swap_tail]
  overlap h k t x := by
    apply Subtype.ext
    dsimp only [sub,action]
    rw [Packed.overlap A l h k]
  cut_swap h k d t x := by
    apply Subtype.ext
    dsimp only [sub,action]
    rw [push_seq,push_seq,H.cut_swap h k d t x.2.2.1 x.2.2.2.1,Link.assoc]
  swap_cut h k d t x := by
    apply Subtype.ext
    dsimp only [sub,action]
    rw [push_seq,push_seq,← Link.assoc,H.swap_cut h k d t x.2.1 x.2.2.1]
  cube h k d t x := by
    apply Subtype.ext
    dsimp only [sub,action]
    rw [push_seq,push_seq,push_seq,push_seq,← Link.assoc,← Link.assoc,
        H.cube h k d t x.2.1 x.2.2.1 x.2.2.2.1]

theorem restricted (H : Restricted A l P) (h : Good P u) (p q : Coherent.Diamond.Path u v) :
    path A l p = path A l q := by
  apply detect
  intro x
  let y : (sub A l P).D u := ⟨x,h⟩
  have t := (sub A l P).coherent (sub_tiles A l P H) (sub_inj A l P)
    ((sub A l P).walk_run p y) ((sub A l P).walk_run q y)
  exact (sub_run A l P p y).symm.trans ((congrArg Subtype.val t).trans (sub_run A l P q y))

#print axioms restricted
end TriDHTT.CransPowers.Adjoint.Wire


/-! A typed calculus of changes of representative, with explicit inverse paths.
The cells are in the given Gray category. -/
namespace TriDHTT.CransPowers.Adjoint.Wire
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

inductive Route : W → W → Type
  | id (u : W) : Route u u
  | step {u v : W} (e : Edge u v) : Route u v
  | rev {u v : W} (p : Route u v) : Route v u
  | seq {u v w : W} (p : Route u v) (q : Route v w) : Route u w

namespace Route
variable {u v w : W}
def pos {u v : W} (p : Coherent.Diamond.Path u v) : Route u v :=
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

variable (A : Braided) (l : List A.Obj)
def cell {u v : W} (p : Route u v) : Link (word A l u) (word A l v) :=
  match p with
  | .id _ => .one _
  | .step e => edge A l e
  | .rev r => (cell r).rev
  | .seq p q => (cell p).seq (cell q)

theorem pos_cell (p : Coherent.Diamond.Path u v) : (pos p).cell A l = path A l p := by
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
end TriDHTT.CransPowers.Adjoint.Wire

namespace TriDHTT.CransPowers.Adjoint.Wire.Route
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false
variable (A : Braided) (l : List A.Obj) {u v w x y : W}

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
end TriDHTT.CransPowers.Adjoint.Wire.Route
