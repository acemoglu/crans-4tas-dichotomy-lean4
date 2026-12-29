import WeakBraiding

/-! Actual isomorphisms between evaluated words. The packed target keeps
endpoint transports out of the combinatorial part of the argument. -/
namespace TriDHTT.CransPowers.Adjoint.Wire
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {o : A.Obj}
abbrev Bundle (A : Braided) (o : A.Obj) :=
  (i : List A.Obj) × A.Hom o (foldObj A i)

inductive Link {A : Braided} {o : A.Obj} : Bundle A o → Bundle A o → Type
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

structure Op (A : Braided) where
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

def letter (A : Braided) (a : Step) : Op A :=
  ⟨swapAt a.1,evalStep A a.1 a.2⟩
def unit (A : Braided) : Op A := ⟨id,fun i => A.id₁ (foldObj A i)⟩
def pair (F H : Op A) : Op A :=
  ⟨fun i => F.out (H.out i), fun i => A.comp₁ (F.app (H.out i)) (H.app i)⟩
end Op

structure Context (A : Braided) (o : A.Obj) where
  obj : Bundle A o → Bundle A o
  map : ∀ {p q : Bundle A o}, Link p q → Link (obj p) (obj q)
def Op.ctx (F : Op A) (o : A.Obj) : Context A o := ⟨F.obj,F.map⟩
def nested (F H : Op A) (o : A.Obj) : Context A o :=
  ⟨fun p => F.obj (H.obj p),fun t => F.map (H.map t)⟩
def plain (A : Braided) (o : A.Obj) : Context A o := ⟨id,fun t => t⟩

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

def dropUnit (A : Braided) (o : A.Obj) :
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
def erase (A : Braided) (o : A.Obj) {a b : Step} (h : Opp a b) :
    Slide (nested (letter A a) (letter A b) o) (plain A o) := by
  refine (group _ _ _).rev.seq ((replace _ (unit A) _ ?_).seq (dropUnit A o))
  intro i
  have he : a = invStep b := by
    refine Prod.ext h.1 ?_
    change a.2 = !b.2
    have k := h.2
    cases ha : a.2 <;> cases hb : b.2 <;> simp_all
  subst a
  exact Link.cast (swapAt_involutive b.1 i) (isoA_symm A (expandStep A b.1 b.2 i))

def cross (A : Braided) (o : A.Obj) {a b : Step} (h : Far a b) :
    Slide (nested (letter A a) (letter A b) o) (nested (letter A b) (letter A a) o) := by
  refine (group _ _ _).rev.seq ((replace _ _ _ ?_).seq (group _ _ _))
  intro i
  have k := (comm_iff a.1 b.1).mpr (.inr h)
  exact Link.cast (swapAt_comm k i) (evalStep_comm A k a.2 b.2 i)

variable (A : Braided) (l : List A.Obj)
abbrev word (w : W) : Bundle A (foldObj A l) := ⟨applyWord w l,evalWord A w l⟩

def edge {u v : W} (e : Edge u v) : Link (word A l u) (word A l v) :=
  match e with
  | .cut h t => (erase A _ h).cell (word A l t)
  | .swap h t => (cross A _ h).cell (word A l t)
  | .under a e => (letter A a).map (edge e)

def path {u v : W} (p : Coherent.Diamond.Path u v) : Link (word A l u) (word A l v) :=
  match p with
  | .stop _ => Link.one _
  | .next e q => (edge A l e).seq (path q)

variable {u v w : W}
theorem path_lift (a : Step) (p : Coherent.Diamond.Path u v) :
    path A l (p.lift a) = (letter A a).map (path A l p) := by
  induction p with
  | stop t => exact ((letter A a).map_one (word A l t)).symm
  | next e p ih =>
    rw [Coherent.Diamond.Path.lift,path,path,Op.map_seq,ih]
    rfl

abbrev State (p : Bundle A (foldObj A l)) :=
  (r : Bundle A (foldObj A l)) × Link r p

def push {p q : Bundle A (foldObj A l)} (e : Link p q) (x : State A l p) :
    State A l q := ⟨x.1,x.2.seq e⟩

abbrev action : Coherent.Diamond.Action where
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

theorem run_path (p : Coherent.Diamond.Path u v) (x : (action A l).D u) :
    (action A l).run p x = push A l (path A l p) x := by
  induction p with
  | stop => exact congrArg (Sigma.mk x.1) (Link.right x.2).symm
  | next e p ih =>
    rw [Coherent.Diamond.Action.run,ih,path]
    exact push_seq A l _ _ x

theorem detect {p q : Coherent.Diamond.Path u v} (h : ∀ x, (action A l).run p x = (action A l).run q x) :
    path A l p = path A l q := by
  have e := h ⟨_, Link.one _⟩
  rw [run_path,run_path] at e
  simpa only [push, Link.left] using eq_of_heq (Sigma.mk.inj e).2

theorem context (a : Step) (p q : Coherent.Diamond.Path u v)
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
end TriDHTT.CransPowers.Adjoint.Wire
namespace TriDHTT.CransPowers.Adjoint.Wire
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false
namespace Link
variable {A : Braided} {o : A.Obj} {p q r : Bundle A o}
inductive Pure : ∀ {p q : Bundle A o}, Link p q → Prop
  | id (p : Bundle A o) : Pure (one p)

theorem Pure.unique {u v : Link p q} (h : Pure u) (k : Pure v) : u = v := by
  cases h; cases k; rfl

theorem Pure.seq {u : Link p q} {v : Link q r} (h : Pure u) (k : Pure v) :
    Pure (u.seq v) := by
  cases h; cases k; rw [left]; exact .id _
theorem Pure.rev {u : Link p q} (h : Pure u) : Pure u.rev := by
  cases h; exact .id _
theorem Pure.map {u : Link p q} (h : Pure u) (F : Op A) : Pure (F.map u) := by
  cases h; rw [Op.map_one]; exact .id _
theorem pure_eq {i : List A.Obj} {f g : A.Hom o (foldObj A i)} (h : f = g) :
    Pure (Link.mk (i := i) (isoA_eq A h)) := by
  cases h; exact .id _
theorem pure_cast {i j : List A.Obj} {f : A.Hom o (foldObj A i)} {g : A.Hom o (foldObj A j)}
    (h : i = j) (z : reidxA A rfl (congrArg (foldObj A) h) f = g) :
    Pure (Link.cast (f := f) h (isoA_eq A z)) := by
  cases h; exact pure_eq z
theorem Pure.pre {i : List A.Obj} {p q : Bundle A (foldObj A i)}
    {u : Link p q} (h : Pure u) (f : A.Hom o (foldObj A i)) : Pure (applyTo u f) := by
  cases h with
  | id =>
    have e : applyTo (one p) f = one (A := A) (o := o) ⟨p.1,A.comp₁ p.2 f⟩ := by
      cases p; apply congrArg Link.mk; exact Link.ext (A.hom2Cat.hcomp_id _ _)
    rw [e]; exact .id _
end Link


end TriDHTT.CransPowers.Adjoint.Wire

/-! Singletons in the type of all boundary-labelled 3-cells.
Convolution permits rewriting a subdiagram without changing dependent types.
No quotient is used. -/
namespace TriDHTT.CransPowers.Adjoint.Wire.Packed
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

inductive Box (A : Braided) : Type
  | of {x y : A.Obj} {f g : A.Hom x y} (t : A.Hom2 f g)

abbrev SetC (A : Braided) := Box A → Prop
variable {A : Braided}
def V (P Q : SetC A) : SetC A := fun z =>
  ∃ (x y : A.Obj) (f g h : A.Hom x y) (p : A.Hom2 g h) (q : A.Hom2 f g),
    P (.of p) ∧ Q (.of q) ∧ z = .of (A.vcomp p q)
def H (P Q : SetC A) : SetC A := fun z =>
  ∃ (x y w : A.Obj) (g h : A.Hom y w) (f k : A.Hom x y) (p : A.Hom2 g h) (q : A.Hom2 f k),
    P (.of p) ∧ Q (.of q) ∧ z = .of (A.hcomp p q)
def L (a : A.Obj) (P : SetC A) : SetC A := fun z =>
  ∃ (x y : A.Obj) (f g : A.Hom x y) (p : A.Hom2 f g),
    P (.of p) ∧ z = .of (A.whiskerL2 a p)

variable {x y z : A.Obj} {f g h : A.Hom x y}
def pack (t : A.Hom2 f g) : SetC A := fun z => z = .of t

theorem inj {u v : A.Hom2 f g} (e : pack u = pack v) : u = v := by
  have k : pack v (.of u) := e ▸ (show pack u (.of u) from rfl)
  change Box.of u = Box.of v at k
  cases k; rfl

theorem pv (u : A.Hom2 g h) (v : A.Hom2 f g) :
    pack (A.vcomp u v) = V (pack u) (pack v) := by
  funext b; apply propext; constructor
  · intro t; exact ⟨_,_,_,_,_,u,v,rfl,rfl,t⟩
  · rintro ⟨_,_,_,_,_,_,_,m,n,t⟩
    unfold pack at m n
    cases m; cases n; exact t

theorem ph {i j : A.Hom y z} (u : A.Hom2 i j) (v : A.Hom2 f g) :
    pack (A.hcomp u v) = H (pack u) (pack v) := by
  funext b; apply propext; constructor
  · intro t; exact ⟨_,_,_,_,_,_,_,u,v,rfl,rfl,t⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,m,n,t⟩
    unfold pack at m n
    cases m; cases n; exact t

theorem pl (a : A.Obj) (u : A.Hom2 f g) :
    pack (A.whiskerL2 a u) = L a (pack u) := by
  funext b; apply propext; constructor
  · intro t; exact ⟨_,_,_,_,u,rfl,t⟩
  · rintro ⟨_,_,_,_,_,m,t⟩
    unfold pack at m; cases m; exact t

theorem vl (e : g = h) (t : A.Hom2 f g) :
    pack (A.vcomp (A.eqToHom₂ e) t) = pack t := by
  cases e; exact congrArg (pack (A := A)) (A.hom2Cat.id_vcomp t)

theorem vr (t : A.Hom2 g h) (e : f = g) :
    pack (A.vcomp t (A.eqToHom₂ e)) = pack t := by
  cases e; exact congrArg (pack (A := A)) (A.hom2Cat.vcomp_id t)

theorem hl (e : y = z) (t : A.Hom2 f g) :
    pack (A.whiskerL₁ (A.eqToHom₁ e) t) = pack t := by
  cases e
  have k := congrArg (pack (A := A)) (A.hom2Cat.id_hcomp t)
  exact (vl _ _).symm.trans (k.trans (vr _ _))

theorem hr {z : A.Obj} (t : A.Hom2 f g) (e : z = x) :
    pack (A.whiskerR₁ t (A.eqToHom₁ e)) = pack t := by
  cases e
  have k := congrArg (pack (A := A)) (A.hom2Cat.hcomp_id_right t)
  exact (vl _ _).symm.trans (k.trans (vr _ _))

theorem lv (a : A.Obj) (u : A.Hom2 g h) (v : A.Hom2 f g) :
    L a (pack (A.vcomp u v)) = V (L a (pack u)) (L a (pack v)) := by
  rw [← pl,← pl,← pl,← pv]
  exact congrArg (pack (A := A)) (A.G.whiskerL₃_vcomp a u v)

theorem lh (a : A.Obj) {i j : A.Hom y z} (u : A.Hom2 i j) (v : A.Hom2 f g) :
    L a (pack (A.hcomp u v)) = H (L a (pack u)) (L a (pack v)) := by
  rw [← pl,← pl,← pl,← ph]
  have k := congrArg (pack (A := A)) (A.G.whiskerL₃_hcomp a u v)
  exact (vl _ _).symm.trans (k.trans (vr _ _))

theorem ll (a b : A.Obj) (t : A.Hom2 f g) :
    L a (L b (pack t)) = L (A.tensor a b) (pack t) := by
  rw [← pl,← pl,← pl]
  have k := congrArg (pack (A := A)) (A.G.comp_whiskerL₃ a b t)
  exact (hr _ _).symm.trans ((vr _ _).symm.trans
    (k.symm.trans ((vl _ _).trans (hl _ _))))

abbrev I (f : A.Hom x y) := pack (A.id₂ f)
theorem L_I (a : A.Obj) (f : A.Hom x y) : L a (I f) = I (A.whiskerL a f) := by
  rw [I,← pl]; exact congrArg (pack (A := A)) (A.G.whiskerL₃_id a f)
theorem reI {x' y' : A.Obj} (hx : x = x') (hy : y = y') (f : A.Hom x y) :
    I (reidxA A hx hy f) = I f := by cases hx; cases hy; rfl
theorem reP {x' y' : A.Obj} (hx : x = x') (hy : y = y') (e : IsoA A f g) :
    pack (isoA_reidx A hx hy e).hom = pack e.hom := by cases hx; cases hy; rfl

theorem eql (e : f = g) (u : IsoA A g h) :
    pack (isoA_trans A (isoA_eq A e) u).hom = pack u.hom := vr _ _
theorem eqr (u : IsoA A f g) (e : g = h) :
    pack (isoA_trans A u (isoA_eq A e)).hom = pack u.hom := vl _ _
theorem identity (e : f = g) : pack (isoA_eq A e).hom = I f := by cases e; rfl
theorem hh (u : A.Hom y z) (v : A.Hom x y) : H (I u) (I v) = I (A.comp₁ u v) := by
  exact (ph _ _).symm.trans (congrArg (pack (A := A)) (A.hom2Cat.hcomp_id u v))

theorem pre_id (u : A.Hom2 f g) : H (pack u) (I (A.id₁ x)) = pack u :=
  (ph _ _).symm.trans (hr u rfl)
theorem unit_l (a : A.Obj) (i : A.Hom x y) :
    pack (A.inter (A.id₁ a) i) = I (A.whiskerL a i) := by
  have k := congrArg (pack (A := A)) (A.G.inter_id_left a i)
  refine (vl _ _).symm.trans (k.trans ?_)
  have e := A.G.interSrc_id_left a i
  exact (identity e).trans (congrArg (I (A := A)) e)

theorem unit_r (i : A.Hom x y) (a : A.Obj) :
    pack (A.inter i (A.id₁ a)) = I (A.whiskerR i a) := by
  have k := congrArg (pack (A := A)) (A.G.inter_id_right i a)
  refine (vl _ _).symm.trans (k.trans ?_)
  have e := A.G.interSrc_id_right i a
  exact (identity e).trans (congrArg (I (A := A)) e)

variable {o : A.Obj} {p q r : Bundle A o}
-- Read the inverse direction so that increasing indices give forward Gray cells.
def see (e : Link p q) : SetC A := by
  cases e with
  | mk t => exact pack t.inv

theorem faithful {a b : Link p q} (e : see a = see b) : a = b := by
  cases a with
  | mk a => cases b with
    | mk b =>
      have he : a.inv = b.inv := inj e
      have h : isoA_symm A a = isoA_symm A b := Link.ext he
      exact congrArg Link.mk (congrArg (isoA_symm A) h)

theorem see_seq (a : Link p q) (b : Link q r) : see (a.seq b) = V (see a) (see b) := by
  cases a; cases b; exact pv _ _
theorem L_seq (d : A.Obj) (a : Link p q) (b : Link q r) :
    L d (see (a.seq b)) = V (L d (see a)) (L d (see b)) := by
  cases a; cases b; exact lv _ _ _
theorem see_pure {a : Link p q} (k : a.Pure) : see a = I q.2 := by
  cases k; cases p; rfl
theorem pure_r (a : Link p q) {b : Link q r} (k : b.Pure) :
    see (a.seq b) = see a := by cases k; rw [Link.right]
theorem pure_l {a : Link p q} (k : a.Pure) (b : Link q r) :
    see (a.seq b) = see b := by cases k; rw [Link.left]

theorem see_map (F : Op A) (a : Link p q) :
    see (F.map a) = H (I (F.app p.1)) (see a) := by
  cases a; exact ph _ _
theorem L_map (d : A.Obj) (F : Op A) (a : Link p q) :
    L d (see (F.map a)) = H (L d (I (F.app p.1))) (L d (see a)) := by
  cases a; exact lh _ _ _
theorem see_pre {i : List A.Obj} {p q : Bundle A (foldObj A i)} (a : Link p q)
    (u : A.Hom o (foldObj A i)) : see (applyTo a u) = H (see a) (I u) := by
  cases a; exact ph _ _
theorem L_pre (d : A.Obj) {i : List A.Obj} {p q : Bundle A (foldObj A i)} (a : Link p q)
    (u : A.Hom o (foldObj A i)) : L d (see (applyTo a u)) = H (L d (see a)) (L d (I u)) := by
  cases a; exact lh _ _ _
theorem see_cast {i j : List A.Obj} {f : A.Hom o (foldObj A i)} {g : A.Hom o (foldObj A j)}
    (h : i = j) (z : IsoA A (reidxA A rfl (congrArg (foldObj A) h) f) g) :
    see (Link.cast (f := f) h z) = pack z.inv := by cases h; rfl
#print axioms faithful
#print axioms ll

end TriDHTT.CransPowers.Adjoint.Wire.Packed


namespace TriDHTT.CransPowers.Adjoint.Wire.Packed
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable (A : Braided)
def S (i : Nat) (s : Bool) (l : List A.Obj) := I (evalStep A i s l)
def C {i j : Nat} (h : i+2 ≤ j) (s t : Bool) (l : List A.Obj) :
    SetC A := pack (evalStep_comm_lt A h s t l).hom

def braid (s : Bool) (x y : A.Obj) : A.Hom (A.tensor x y) (A.tensor y x) :=
  match s with
  | false => A.R x y
  | true => A.S y x

theorem S_nil (i : Nat) (s : Bool) : S A i s [] = I (A.id₁ A.unit) := by
  unfold S; erw [evalStep,reI]; rfl
theorem S_single (i : Nat) (s : Bool) (x : A.Obj) :
    S A i s [x] = I (A.id₁ (A.tensor x A.unit)) := by
  unfold S; erw [evalStep,reI]; rfl
theorem S_zero (s : Bool) (x y : A.Obj) (l : List A.Obj) :
    S A 0 s (x::y::l) = I (A.whiskerR (braid A s x y) (foldObj A l)) := by
  cases s <;> exact reI _ _ _
theorem S_cons (i : Nat) (s : Bool) (x : A.Obj) (l : List A.Obj) :
    S A (i+1) s (x::l) = L x (S A i s l) := by
  cases l with
  | nil =>
    rw [S_single,S_nil,L_I]
    exact congrArg (I (A := A)) (A.G.whiskerL₂_id _ _).symm
  | cons y l => exact (L_I _ _).symm
theorem S_two (i : Nat) (s : Bool) (x y : A.Obj) (l : List A.Obj) :
    S A (i+2) s (x::y::l) = I (A.whiskerL (A.tensor x y) (evalStep A i s l)) := by
  rw [S_cons,S_cons]
  exact (ll _ _ _).trans (L_I _ _)

variable {i j : Nat}
theorem C_cons_ne (h : i+2 ≤ j) (s t : Bool) (x y : A.Obj) (l : List A.Obj) :
    C A (i := i+1) (j := j+1) (Nat.succ_le_succ h) s t (x::y::l) =
      L x (C A h s t (y::l)) := by
  unfold C
  unfold evalStep_comm_lt
  dsimp only
  erw [eql,eqr,reP]
  exact pl _ _

theorem C_nil (h : i+2 ≤ j) (s t : Bool) : C A h s t [] = I (A.id₁ A.unit) := by
  obtain _|_|j := j
  · exact (Nat.not_succ_le_zero _ h).elim
  · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)).elim
  cases i <;> unfold C evalStep_comm_lt <;> dsimp only <;>
    exact congrArg (I (A := A)) (A.hom2Cat.id_comp₁ _)

theorem C_single (h : i+2 ≤ j) (s t : Bool) (x : A.Obj) :
    C A h s t [x] = I (A.id₁ (A.tensor x A.unit)) := by
  obtain _|_|j := j
  · exact (Nat.not_succ_le_zero _ h).elim
  · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)).elim
  cases i <;> unfold C evalStep_comm_lt <;> dsimp only <;>
    exact congrArg (I (A := A)) (A.hom2Cat.id_comp₁ _)

theorem C_cons (h : i+2 ≤ j) (s t : Bool) (x : A.Obj) (l : List A.Obj) :
    C A (i := i+1) (j := j+1) (Nat.succ_le_succ h) s t (x::l) =
      L x (C A h s t l) := by
  cases l with
  | nil =>
    rw [C_single,C_nil,L_I]
    exact congrArg (I (A := A)) (A.G.whiskerL₂_id _ _).symm
  | cons y l => exact C_cons_ne _ _ _ _ _ _ _
theorem C_two (h : i+2 ≤ j) (s t : Bool) (x y : A.Obj) (l : List A.Obj) :
    C A (i := i+2) (j := j+2) (Nat.succ_le_succ (Nat.succ_le_succ h)) s t (x::y::l) =
      L (A.tensor x y) (C A h s t l) := by
  rw [C_cons A (Nat.succ_le_succ h),C_cons A h]
  exact ll _ _ _

theorem C_zero (j : Nat) (s t : Bool) (x y : A.Obj) (l : List A.Obj) :
    C A (i := 0) (j := j+2) (Nat.le_add_left 2 j) s t (x::y::l) =
      pack (A.inter (braid A s x y) (evalStep A j t l)) := by
  cases l with
  | cons _ _ =>
    unfold C evalStep_comm_lt
    dsimp only
    erw [eql,eqr,reP]
    cases s <;> rfl
  | nil =>
    unfold C evalStep_comm_lt
    dsimp only
    erw [identity]
    erw [reI]
    change I (A.comp₁ (evalStep A 0 s [x,y]) (A.whiskerL x (A.id₁ (A.tensor y A.unit)))) = _
    erw [show A.whiskerL x (A.id₁ (A.tensor y A.unit)) = A.id₁ (foldObj A [x,y]) from A.G.whiskerL₂_id _ _]
    refine (congrArg (I (A := A)) (A.hom2Cat.comp₁_id (evalStep A 0 s [x,y]))).trans ?_
    cases j <;> exact (S_zero A s x y []).trans (unit_r _ _).symm

theorem C_back (h : i+2 ≤ j) (s t : Bool) (l : List A.Obj) :
    pack (evalStep_comm A ((comm_iff j i).mpr (.inr h)) t s l).inv = C A h s t l := by
  unfold evalStep_comm
  rw [dite_eq_right (show ¬ j + 2 ≤ i by omega)]
  change pack (A.vcomp _ (A.eqToHom₂ _)) = _
  erw [vr]
  have reInv : ∀ {x y x' y' : A.Obj} {f g : A.Hom x y} (hx : x = x') (hy : y = y')
      (e : IsoA A f g), pack (isoA_reidx A hx hy e).inv = pack e.inv := by
    intros; subst_vars; rfl
  erw [reInv]
  rfl

theorem swUp (i : Nat) (x : A.Obj) (l : List A.Obj) :
    swapAt (i+1) (x::l) = x :: swapAt i l := by
  cases l with
  | nil => cases i <;> rfl
  | cons => rfl
theorem swTwo (i : Nat) (x y : A.Obj) (l : List A.Obj) :
    swapAt (i+2) (x::y::l) = x :: y :: swapAt i l := by rw [swUp,swUp]

#print axioms C_cons
#print axioms C_zero
#print axioms C_back

end TriDHTT.CransPowers.Adjoint.Wire.Packed

namespace TriDHTT.CransPowers.Adjoint.Wire.Packed
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}
def put (d : Option A.Obj) (p : SetC A) : SetC A :=
  match d with
  | none => p
  | some x => L x p

variable (d : Option A.Obj) {o : A.Obj} {p q r : Bundle A o}
theorem pvS (a : Link p q) (b : Link q r) :
    put d (see (a.seq b)) = V (put d (see a)) (put d (see b)) := by
  cases d with
  | none => exact see_seq _ _
  | some a => exact L_seq a _ _

theorem phS (F : Op A) (a : Link p q) :
    put d (see (F.map a)) = H (put d (I (F.app p.1))) (put d (see a)) := by
  cases d with
  | none => exact see_map _ _
  | some a => exact L_map a _ _

theorem phT {i : List A.Obj} {p q : Bundle A (foldObj A i)} (a : Link p q)
    (u : A.Hom o (foldObj A i)) :
    put d (see (applyTo a u)) = H (put d (see a)) (put d (I u)) := by
  cases d with
  | none => exact see_pre _ _
  | some a => exact L_pre a _ _

theorem phU {x y : A.Obj} {f g : A.Hom x y} (u : A.Hom2 f g) :
    H (put d (pack u)) (put d (I (A.id₁ x))) = put d (pack u) := by
  cases d with
  | none => exact pre_id u
  | some a =>
    exact (lh a u (A.id₂ _)).symm.trans (congrArg (L a) (hr u rfl))

variable (A : Braided) (l : List A.Obj) (d : Option A.Obj)
theorem S_one (b : Step) : I (evalWord A [b] l) = S A b.1 b.2 l :=
  congrArg (I (A := A)) (A.hom2Cat.comp₁_id _)

theorem cross_pad {a b : Step} (h : Far a b) (w : W) :
    put d (see (edge A l (.swap h w))) =
    H (put d (C A (i := b.1) (j := a.1) h b.2 a.2 (applyWord w l)))
      (put d (I (evalWord A w l))) := by
  rw [edge]
  dsimp only [cross, Slide.rev, Slide.seq, group, replace]
  erw [pure_l (Link.Pure.rev (Link.pure_eq _)), pure_r _ (Link.pure_eq _),
      phT, see_cast, C_back A h]

theorem outer {a b : Step} (h : Far a b) (c : Step) :
    put d (see (edge A l (.swap h [c]))) =
    H (put d (C A (i := b.1) (j := a.1) h b.2 a.2 (swapAt c.1 l))) (put d (S A c.1 c.2 l)) := by
  rw [cross_pad,S_one]; rfl

theorem inner (a : Step) {b c : Step} (h : Far b c) :
    put d (see (edge A l (.under a (.swap h [])))) =
      H (put d (S A a.1 a.2 (swapAt b.1 (swapAt c.1 l))))
        (put d (C A (i := c.1) (j := b.1) h c.2 b.2 l)) := by
  erw [edge,phS,cross_pad]
  exact congrArg (H _) (phU d (evalStep_comm_lt A (a := c.1) (b := b.1) h c.2 b.2 l).hom)

theorem from_eq {p q : Bundle A (foldObj A l)} {u v : Link p q} (h : u = v) :
    put d (see u) = put d (see v) := congrArg (fun t => put d (see t)) h
theorem recover {p q : Bundle A (foldObj A l)} {u v : Link p q}
    (h : put none (see u) = put none (see v)) : u = v := faithful h

theorem C_shift {i j : Nat} (h : i+1+2 ≤ j+1) (s t : Bool) (x : A.Obj) (l : List A.Obj) :
    C A (i := i+1) (j := j+1) h s t (x::l) =
    L x (C A (i := i) (j := j) (Nat.le_of_succ_le_succ h) s t l) :=
  C_cons _ _ _ _ _ _

theorem C_pair {i j : Nat} (h : i+2+2 ≤ j+2) (s t : Bool) (x y : A.Obj) (l : List A.Obj) :
    C A (i := i+2) (j := j+2) h s t (x::y::l) =
    L (A.tensor x y) (C A (i := i) (j := j)
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) s t l) :=
  C_two _ _ _ _ _ _ _
#print axioms cross_pad
#print axioms inner

end TriDHTT.CransPowers.Adjoint.Wire.Packed
