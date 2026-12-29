import MixSection

/-! Reduction of compatibility with tensoring on either side to
compatibility on pairs of pure braids. -/
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

inductive Side where
  | left
  | right

namespace Side
variable (s : Side) (a : List A.Obj) {i j k : A.Obj} {x y z : List A.Obj}

def obj (i : A.Obj) : A.Obj := match s with
  | left => A.tensor (foldObj A a) i
  | right => A.tensor i (foldObj A a)
def arr (u : A.Hom i j) : A.Hom (s.obj a i) (s.obj a j) := by
  cases s
  · exact A.whiskerL (foldObj A a) u
  · exact A.whiskerR u (foldObj A a)
def cell {u v : A.Hom i j} (t : A.Hom2 u v) : A.Hom2 (s.arr a u) (s.arr a v) := by
  cases s
  · exact A.whiskerL2 (foldObj A a) t
  · exact A.whiskerR2 t (foldObj A a)
def word (x : List A.Obj) := match s with
  | left => a ++ x
  | right => x ++ a
def block (b : Braid x y) : Braid (s.word a x) (s.word a y) := by
  cases s
  · exact b.whiskerL a
  · exact b.whiskerR a
def arrow (p : Hom1 A x y) : Hom1 A (s.word a x) (s.word a y) := by
  cases s
  · exact whiskerL1 A a p
  · exact whiskerR1 A p a
def two {p q : Hom1 A x y} (u : A.Hom2 (eval A p) (eval A q)) :
    A.Hom2 (eval A (s.arrow a p)) (eval A (s.arrow a q)) := by
  cases s
  · exact freeWhiskerL2 a u
  · exact freeWhiskerR2 u a

theorem sid (f : A.Hom i j) : s.cell a (A.id₂ f) = A.id₂ (s.arr a f) := by
  cases s
  · exact A.G.whiskerL₃_id _ _
  · exact A.G.whiskerR₃_id _ _

theorem sv {u v w : A.Hom i j} (r : A.Hom2 v w) (t : A.Hom2 u v) :
    s.cell a (A.vcomp r t) = A.vcomp (s.cell a r) (s.cell a t) := by
  cases s
  · exact A.G.whiskerL₃_vcomp _ _ _
  · exact A.G.whiskerR₃_vcomp _ _ _

theorem sh {u v : A.Hom i j} {p q : A.Hom j k} (r : A.Hom2 p q) (t : A.Hom2 u v) :
    pack (s.cell a (A.hcomp r t)) = H (pack (s.cell a r)) (pack (s.cell a t)) := by
  cases s
  · have e := congrArg (pack (A := A)) (A.G.whiskerL₃_hcomp (foldObj A a) r t)
    exact (vl _ _).symm.trans (e.trans ((vr _ _).trans (ph _ _)))
  · have e := congrArg (pack (A := A)) (A.G.whiskerR₃_hcomp r t (foldObj A a))
    exact (vl _ _).symm.trans (e.trans ((vr _ _).trans (ph _ _)))

theorem comp (g : A.Hom j k) (f : A.Hom i j) :
    s.arr a (A.comp₁ g f) = A.comp₁ (s.arr a g) (s.arr a f) := by
  cases s
  · exact A.G.whiskerL₂_comp _ _ _
  · exact A.G.whiskerR₂_comp _ _ _

theorem endpt (x : List A.Obj) : s.obj a (foldObj A x) = foldObj A (s.word a x) := by
  cases s
  · exact (foldObj_append A a x).symm
  · exact (foldObj_append A x a).symm

theorem image (p : Hom1 A x y) :
    eval A (s.arrow a p) = reidxA A (s.endpt a x) (s.endpt a y) (s.arr a (eval A p)) := by
  cases s
  · exact eval_whiskerL A a p
  · exact eval_whiskerR A p a

theorem imageB (b : Braid x y) :
    evalB A (s.block a b) = reidxA A (s.endpt a x) (s.endpt a y) (s.arr a (evalB A b)) := by
  cases s
  · exact evalB_whiskerL A a b
  · exact evalB_whiskerR A b a

theorem imageTwo {p q : Hom1 A x y} (u : A.Hom2 (eval A p) (eval A q)) :
    pack (s.two a u) = pack (s.cell a u) := by
  cases s
  · exact (vl _ _).trans ((vr _ _).trans (shift_cell (foldObj_append A a x).symm
      (foldObj_append A a y).symm (A.whiskerL2 (foldObj A a) u)))
  · exact (vl _ _).trans ((vr _ _).trans (shift_cell (foldObj_append A x a).symm
      (foldObj_append A y a).symm (A.whiskerR2 u (foldObj A a))))


theorem two_id (p : Hom1 A x y) :
    s.two a (A.id₂ (eval A p)) = A.id₂ (eval A (s.arrow a p)) := by
  apply inj
  rw [imageTwo,sid,image]
  exact (reI _ _ _).symm

theorem two_vertical {p q r : Hom1 A x y}
    (v : A.Hom2 (eval A q) (eval A r)) (u : A.Hom2 (eval A p) (eval A q)) :
    s.two a (A.vcomp v u) = A.vcomp (s.two a v) (s.two a u) := by
  apply inj
  rw [imageTwo,sv,pv,pv,imageTwo,imageTwo]

theorem pure (b : Braid x y) : s.arrow a (.pure b) = .pure (s.block a b) := by cases s <;> rfl
theorem step {w : List A.Obj} (b : Braid y z) (u : A.Hom (foldObj A x) (foldObj A y))
    (r : Hom1 A w x) : s.arrow a (.step b u r) =
    .step (s.block a b) (reidxA A (s.endpt a x) (s.endpt a y) (s.arr a u)) (s.arrow a r) := by
  cases s <;> rfl

theorem compArrow (g : Hom1 A y z) (f : Hom1 A x y) :
    s.arrow a (comp1 A g f) = comp1 A (s.arrow a g) (s.arrow a f) := by
  cases s
  · exact whiskerL1_comp A a g f
  · exact whiskerR1_comp A g f a

theorem dropEq {u v w : A.Hom i j} (t : IsoA A u v) (e : v = w) :
    pack (s.cell a (isoA_trans A t (isoA_eq A e)).hom) = pack (s.cell a t.hom) := by
  cases e
  have q : (isoA_trans A t (isoA_eq A rfl)).hom = t.hom := A.hom2Cat.id_vcomp _
  rw [q]

def basis : Prop := ∀ {x y z : List A.Obj} (b : Braid y z) (c : Braid x y),
  pack (A := A) (evalB_comp A (s.block a b) (s.block a c)).hom =
    pack (s.cell a (evalB_comp A b c).hom)

theorem extension (e : s.basis a) (g : Hom1 A y z) (f : Hom1 A x y) :
    mu A (s.arrow a g) (s.arrow a f) = pack (s.cell a (eval_comp A g f).hom) := by
  induction g with
  | pure b =>
    cases f with
    | pure c =>
      rw [pure,pure]
      exact e b c
    | step c u r =>
      rw [pure,step,mu_ps,e,image,reidxA_comp,reI,eval_comp]
      erw [dropEq,sh,sid,comp s a u]
  | step b u r ih =>
    rw [step,mu_s,imageB,reI,reI,ih,eval_comp]
    erw [dropEq,sh,sh,sid,sid]

theorem reduction : s.basis a ↔ ∀ {x y z : List A.Obj} (g : Hom1 A y z) (f : Hom1 A x y),
    mu A (s.arrow a g) (s.arrow a f) = pack (s.cell a (eval_comp A g f).hom) := by
  refine ⟨fun e _ _ _ => s.extension a e, ?_⟩
  intro h x y z b c
  have t := h (.pure b) (.pure c)
  rw [pure,pure] at t
  exact t


def actIso {f g : A.Hom i j} (d : IsoA A f g) : IsoA A (s.arr a f) (s.arr a g) where
  hom := s.cell a d.hom
  inv := s.cell a d.inv
  inv_hom := (s.sv a d.inv d.hom).symm.trans
    ((congrArg (s.cell a) d.inv_hom).trans (s.sid a f))
  hom_inv := (s.sv a d.hom d.inv).symm.trans
    ((congrArg (s.cell a) d.hom_inv).trans (s.sid a g))

theorem two_horizontal (e : s.basis a) {g g' : Hom1 A y z} {f f' : Hom1 A x y}
    (v : A.Hom2 (eval A g) (eval A g')) (u : A.Hom2 (eval A f) (eval A f')) :
    A.vcomp ((core A).eqToHom₂ (s.compArrow a g' f')) (s.two a (freeHcomp v u)) =
      A.vcomp (freeHcomp (s.two a v) (s.two a u)) ((core A).eqToHom₂ (s.compArrow a g f)) := by
  have h := inverse (eval_comp A (s.arrow a g') (s.arrow a f'))
    (s.actIso a (eval_comp A g' f')) (s.extension a e g' f')
  apply inj
  refine (eraseL (plainTransport _) _).trans ((s.imageTwo a _).trans ?_)
  refine Eq.trans ?_ (eraseR _ (plainTransport _)).symm
  unfold freeHcomp
  rw [sv,sv,pv,pv,pv,pv,sh,ph,imageTwo,imageTwo]
  exact both h.symm (both rfl (s.extension a e g f).symm)

#print axioms two_id
#print axioms two_vertical
#print axioms reduction
#print axioms two_horizontal


end Side

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

