import CellCritical

/-! Removing the trailing word by naturality of precomposition. -/
namespace TriDHTT.CransPowers.Coherent.Wire
open Bridge FreeBraid Diamond
set_option autoImplicit false
variable {A : BraidedGrayMonoid} {o d : A.Obj} (f : A.Hom o d)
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

def align (F : Op A) {f : A.Hom o d} {p : Bundle A d} {P : Bundle A o}
    (i : Link (padObj f p) P) : Link (padObj f (F.obj p)) (F.obj P) :=
  (outAssoc F f p).seq (F.map i)

theorem align_pure (F : Op A) {i : Link (padObj f p) P} (h : i.Pure) :
    (align F i).Pure := Link.Pure.seq (Link.pure_eq _) (h.map F)

variable (A : BraidedGrayMonoid) (l : List A.Obj) (t : W)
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
    obtain ⟨i,k⟩ := pad_alignment A l t (a :: b :: r)
    exact Follows.pure (pure_erase A h (word A (base A l t) r)) (pure_erase A h (word A l (r ++ t))) k
  | swap h r =>
    obtain ⟨i,k⟩ := pad_alignment A l t r
    exact cross_square h k
  | under a _ ih => exact ih.map (Op.letter A a)

theorem path_pad (p : Diamond.Path m n) :
    Follows (tailArrow A l t) (path A (base A l t) p) (path A l (p.pad t)) := by
  induction p with
  | stop w =>
    obtain ⟨i,k⟩ := pad_alignment A l t w
    exact Follows.pure (.id _) (.id _) k
  | next e _ ih => exact (edge_pad A l t e).seq ih

theorem suffix (p q : Diamond.Path m n) (h : path A (base A l t) p = path A (base A l t) q) :
    path A l (p.pad t) = path A l (q.pad t) := by
  have k := path_pad A l t p
  rw [h] at k
  exact k.unique (path_pad A l t q)

/-- Only parallel reductions starting at words of length exactly three. -/
def Three : Prop := ∀ {m n : W}, m.length = 3 →
  ∀ p q : Diamond.Path m n, path A l p = path A l q

theorem from_three (test : ∀ t : W, Three A (applyWord t l)) : Critical A l where
  cut_swap {a b c} h k d t := by
    let p : Diamond.Path [a,b,c] [c] := .next (.cut h _) (.stop _)
    let q : Diamond.Path [a,b,c] [c] := .next (.under a (.swap k []))
      (.next (.swap d _) (.next (.under c (.cut h [])) (.stop _)))
    have r := suffix A l t p q (test t rfl p q)
    simpa only [p,q,Diamond.Path.pad,Edge.pad,List.nil_append,List.cons_append,
      path,Link.right,Link.assoc] using r
  swap_cut {a b c} h k d t := by
    let p : Diamond.Path [a,b,c] [a] := .next (.swap h _) (.next (.under b (.swap d []))
      (.next (.cut k _) (.stop _)))
    let q : Diamond.Path [a,b,c] [a] := .next (.under a (.cut k [])) (.stop _)
    have r := suffix A l t p q (test t rfl p q)
    simpa only [p,q,Diamond.Path.pad,Edge.pad,List.nil_append,List.cons_append,
      path,Link.right,Link.assoc] using r
  cube {a b c} h k d t := by
    let p : Diamond.Path [a,b,c] [c,b,a] := .next (.swap h _) (.next (.under b (.swap d []))
      (.next (.swap k _) (.stop _)))
    let q : Diamond.Path [a,b,c] [c,b,a] := .next (.under a (.swap k []))
      (.next (.swap d _) (.next (.under c (.swap h [])) (.stop _)))
    have r := suffix A l t p q (test t rfl p q)
    simpa only [p,q,Diamond.Path.pad,Edge.pad,List.nil_append,List.cons_append,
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
end TriDHTT.CransPowers.Coherent.Wire
