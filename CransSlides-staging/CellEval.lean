import CellPaths
import CransDichotomy.FreeBraidEval

/-! Actual isomorphisms between evaluated words. The packed target keeps
endpoint transports out of the combinatorial part of the argument. -/
namespace TriDHTT.CransPowers.Coherent.Wire
open Bridge FreeBraid Diamond
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {o : A.Obj}
abbrev Bundle (A : BraidedGrayMonoid) (o : A.Obj) :=
  (i : List A.Obj) × A.Hom o (foldObj A i)

inductive Link {A : BraidedGrayMonoid} {o : A.Obj} : Bundle A o → Bundle A o → Type
  | mk {i : List A.Obj} {f g : A.Hom o (foldObj A i)}
      (t : IsoA A f g) : Link ⟨i,f⟩ ⟨i,g⟩

namespace Link
variable {p q r s : Bundle A o}
def one (p : Bundle A o) : Link p p := .mk (isoA_id A p.2)
def seq (u : Link p q) (v : Link q r) : Link p r := by
  cases u with
  | mk u => cases v with
    | mk v => exact .mk (isoA_trans A u v)
def rev (u : Link p q) : Link q p := by
  cases u with
  | mk u => exact .mk (isoA_symm A u)

theorem ext {x y : A.Obj} {f g : A.Hom x y} {u v : IsoA A f g} (h : u.hom = v.hom) :
    u = v := by
  have hi : u.inv = v.inv := by
    calc
      _ = A.hom2Cat.vcomp u.inv (A.hom2Cat.vcomp v.hom v.inv) := by
        rw [v.hom_inv,A.hom2Cat.vcomp_id]
      _ = v.inv := by rw [← h,← A.hom2Cat.vcomp_assoc,u.inv_hom,A.hom2Cat.id_vcomp]
  cases u; cases v; congr

theorem assoc (u : Link p q) (v : Link q r) (w : Link r s) :
    (u.seq v).seq w = u.seq (v.seq w) := by
  cases u; cases v; cases w
  apply congrArg Link.mk
  exact ext (A.hom2Cat.vcomp_assoc _ _ _).symm

theorem left (u : Link p q) : (one p).seq u = u := by
  cases u; apply congrArg Link.mk; exact ext (A.hom2Cat.vcomp_id _)
theorem right (u : Link p q) : u.seq (one q) = u := by
  cases u; apply congrArg Link.mk; exact ext (A.hom2Cat.id_vcomp _)
theorem cancel (u : Link p q) : u.seq u.rev = one p := by
  cases u with
  | mk v => apply congrArg Link.mk; exact ext v.inv_hom
theorem back (u : Link p q) : u.rev.seq u = one q := by
  cases u with
  | mk v => apply congrArg Link.mk; exact ext v.hom_inv

def cast {i j : List A.Obj} {f : A.Hom o (foldObj A i)} {g : A.Hom o (foldObj A j)}
    (h : i = j) (z : IsoA A (reidxA A rfl (congrArg (foldObj A) h) f) g) :
    Link (A := A) (o := o) ⟨i,f⟩ ⟨j,g⟩ := by
  cases h; exact .mk z
end Link

structure Op (A : BraidedGrayMonoid) where
  out : List A.Obj → List A.Obj
  app : ∀ i, A.Hom (foldObj A i) (foldObj A (out i))

namespace Op
def obj (F : Op A) (p : Bundle A o) : Bundle A o :=
  ⟨F.out p.1,A.comp₁ (F.app p.1) p.2⟩
def map (F : Op A) {p q : Bundle A o} (u : Link p q) : Link (F.obj p) (F.obj q) := by
  cases u with
  | @mk i _ _ u => exact .mk (isoA_whiskerL₁ A (F.app i) u)
theorem map_one (F : Op A) (p : Bundle A o) : F.map (Link.one p) = Link.one (F.obj p) := by
  cases p
  apply congrArg Link.mk; exact Link.ext (A.hom2Cat.hcomp_id _ _)
theorem map_seq (F : Op A) {p q r : Bundle A o} (u : Link p q) (v : Link q r) :
    F.map (u.seq v) = (F.map u).seq (F.map v) := by
  cases u; cases v
  apply congrArg Link.mk
  exact Link.ext (A.hom2Cat.toStrict2CatCore.whiskerL_vcomp _ _ _)

def letter (A : BraidedGrayMonoid) (a : Step) : Op A :=
  ⟨swapAt a.1,evalStep A a.1 a.2⟩
def unit (A : BraidedGrayMonoid) : Op A := ⟨id,fun i => A.id₁ (foldObj A i)⟩
def pair (F H : Op A) : Op A :=
  ⟨fun i => F.out (H.out i), fun i => A.comp₁ (F.app (H.out i)) (H.app i)⟩
end Op

structure Context (A : BraidedGrayMonoid) (o : A.Obj) where
  obj : Bundle A o → Bundle A o
  map : ∀ {p q : Bundle A o}, Link p q → Link (obj p) (obj q)
def Op.ctx (F : Op A) (o : A.Obj) : Context A o := ⟨F.obj,F.map⟩
def nested (F H : Op A) (o : A.Obj) : Context A o :=
  ⟨fun p => F.obj (H.obj p),fun t => F.map (H.map t)⟩
def plain (A : BraidedGrayMonoid) (o : A.Obj) : Context A o := ⟨id,fun t => t⟩

structure Slide (F H : Context A o) where
  cell : ∀ p, Link (F.obj p) (H.obj p)
  nat : ∀ {p q : Bundle A o} (z : Link p q),
    (F.map z).seq (cell q) = (cell p).seq (H.map z)

def Slide.seq {F H J : Context A o} (u : Slide F H) (v : Slide H J) : Slide F J where
  cell p := (u.cell p).seq (v.cell p)
  nat z := by
    rw [← Link.assoc, u.nat, Link.assoc, v.nat, ← Link.assoc]

def Slide.rev {F H : Context A o} (u : Slide F H) : Slide H F where
  cell p := (u.cell p).rev
  nat {p q} z := by
    have h := congrArg (fun t => ((u.cell p).rev.seq t).seq (u.cell q).rev) (u.nat z)
    rw [← Link.assoc _ (u.cell p),Link.back,Link.left,Link.assoc,Link.assoc,Link.cancel,Link.right] at h
    exact h.symm

def group (F H : Op A) (o : A.Obj) : Slide ((F.pair H).ctx o) (nested F H o) where
  cell p := .mk (isoA_eq A (A.hom2Cat.assoc₁ _ _ _))
  nat z := by
    cases z with
    | @mk i f g t =>
      apply congrArg Link.mk
      apply Link.ext
      have e := A.hom2Cat.hcomp_assoc (A.id₂ (F.app (H.out i))) (A.id₂ (H.app i)) t.hom
      rw [A.hom2Cat.hcomp_id] at e
      exact e

def dropUnit (A : BraidedGrayMonoid) (o : A.Obj) :
    Slide ((Op.unit A).ctx o) (plain A o) where
  cell p := .mk (isoA_eq A (A.hom2Cat.id_comp₁ _))
  nat z := by
    cases z with
    | mk t => apply congrArg Link.mk; exact Link.ext (A.hom2Cat.id_hcomp t.hom)

def applyTo {i : List A.Obj} {p q : Bundle A (foldObj A i)} (d : Link p q)
    (f : A.Hom o (foldObj A i)) :
    Link (A := A) (o := o) ⟨p.1,A.comp₁ p.2 f⟩ ⟨q.1,A.comp₁ q.2 f⟩ := by
  cases d with
  | mk d => exact .mk (isoA_whiskerR₁ A d f)

theorem apply_nat {i : List A.Obj} {p q : Bundle A (foldObj A i)}
    (d : Link p q) {f g : A.Hom o (foldObj A i)} (t : IsoA A f g) :
    (Link.mk (i := p.1) (isoA_whiskerL₁ A p.2 t)).seq (applyTo d g) =
    (applyTo d f).seq (.mk (i := q.1) (isoA_whiskerL₁ A q.2 t)) := by
  cases d with
  | mk d =>
    apply congrArg Link.mk
    have e := A.hom2Cat.toStrict2CatCore.whisker_exchange d.hom t.hom
    exact Link.ext (e.1.trans e.2.symm)

def replace (F H : Op A) (o : A.Obj)
    (d : ∀ i, Link (A := A) (o := foldObj A i) ⟨F.out i,F.app i⟩ ⟨H.out i,H.app i⟩) :
    Slide (F.ctx o) (H.ctx o) where
  cell p := applyTo (d p.1) p.2
  nat z := by
    cases z with
    | @mk i _ _ t => exact apply_nat (d i) t

open Op
def erase (A : BraidedGrayMonoid) (o : A.Obj) {a b : Step} (h : Opp a b) :
    Slide (nested (letter A a) (letter A b) o) (plain A o) := by
  refine (group _ _ _).rev.seq ((replace _ (unit A) _ ?_).seq (dropUnit A o))
  intro i
  have he : a = invStep b := by
    refine Prod.ext h.1 ?_
    change a.2 = !b.2
    have k := h.2
    cases ha : a.2 <;> cases hb : b.2 <;> simp_all
  subst a
  exact Link.cast (swapAt_involutive b.1 i) (isoA_eq A (evalStep_inv_eq A b.1 b.2 i))

def cross (A : BraidedGrayMonoid) (o : A.Obj) {a b : Step} (h : Far a b) :
    Slide (nested (letter A a) (letter A b) o) (nested (letter A b) (letter A a) o) := by
  refine (group _ _ _).rev.seq ((replace _ _ _ ?_).seq (group _ _ _))
  intro i
  have k := (comm_iff a.1 b.1).mpr (.inr h)
  exact Link.cast (swapAt_comm k i) (evalStep_comm A k a.2 b.2 i)

variable (A : BraidedGrayMonoid) (l : List A.Obj)
abbrev word (w : W) : Bundle A (foldObj A l) := ⟨applyWord w l,evalWord A w l⟩

def edge {u v : W} (e : Edge u v) : Link (word A l u) (word A l v) :=
  match e with
  | .cut h t => (erase A _ h).cell (word A l t)
  | .swap h t => (cross A _ h).cell (word A l t)
  | .under a e => (letter A a).map (edge e)

def path {u v : W} (p : Diamond.Path u v) : Link (word A l u) (word A l v) :=
  match p with
  | .stop _ => Link.one _
  | .next e q => (edge A l e).seq (path q)

variable {u v w : W}
theorem path_lift (a : Step) (p : Diamond.Path u v) :
    path A l (p.lift a) = (letter A a).map (path A l p) := by
  induction p with
  | stop t => exact ((letter A a).map_one (word A l t)).symm
  | next e p ih =>
    rw [Diamond.Path.lift,path,path,Op.map_seq,ih]
    rfl

abbrev State (p : Bundle A (foldObj A l)) :=
  (r : Bundle A (foldObj A l)) × Link r p

def push {p q : Bundle A (foldObj A l)} (e : Link p q) (x : State A l p) :
    State A l q := ⟨x.1,x.2.seq e⟩

abbrev action : Diamond.Action where
  D w := State A l (word A l w)
  act e := push A l (edge A l e)

theorem push_seq {p q r : Bundle A (foldObj A l)} (e : Link p q) (f : Link q r)
    (x : State A l p) :
    push A l f (push A l e x) = push A l (e.seq f) x := by
  unfold push
  simp only [Link.assoc]

def reverse : (action A l).Reverse where
  back e := push A l (edge A l e).rev
  left e x := by
    change push A l _ (push A l _ x) = x
    rw [push_seq,Link.cancel]
    exact congrArg (Sigma.mk x.1) (Link.right x.2)
  right e x := by
    change push A l _ (push A l _ x) = x
    rw [push_seq,Link.back]
    exact congrArg (Sigma.mk x.1) (Link.right x.2)

theorem run_path (p : Diamond.Path u v) (x : (action A l).D u) :
    (action A l).run p x = push A l (path A l p) x := by
  induction p with
  | stop => exact congrArg (Sigma.mk x.1) (Link.right x.2).symm
  | next e p ih =>
    rw [Diamond.Action.run,ih,path]
    exact push_seq A l _ _ x

theorem detect {p q : Diamond.Path u v} (h : ∀ x, (action A l).run p x = (action A l).run q x) :
    path A l p = path A l q := by
  have e := h ⟨_, Link.one _⟩
  rw [run_path,run_path] at e
  simpa only [push, Link.left] using eq_of_heq (Sigma.mk.inj e).2

theorem context (a : Step) (p q : Diamond.Path u v)
    (h : ∀ x, (action A l).run p x = (action A l).run q x) (x : (action A l).D (a :: u)) :
    (action A l).run (p.lift a) x = (action A l).run (q.lift a) x := by
  rw [run_path,run_path,path_lift,path_lift,detect A l h]

theorem cut_tail {a b : Step} (h : Opp a b) (e : Edge u v) :
    (edge A l (.cut h u)).seq (edge A l e) =
    (edge A l (.under a (.under b e))).seq (edge A l (.cut h v)) :=
  ((erase A _ h).nat (edge A l e)).symm

theorem swap_tail {a b : Step} (h : Far a b) (e : Edge u v) :
    (edge A l (.swap h u)).seq (edge A l (.under b (.under a e))) =
    (edge A l (.under a (.under b e))).seq (edge A l (.swap h v)) :=
  ((cross A _ h).nat (edge A l e)).symm

#print axioms reverse
#print axioms context
#print axioms cut_tail
#print axioms swap_tail
end TriDHTT.CransPowers.Coherent.Wire
