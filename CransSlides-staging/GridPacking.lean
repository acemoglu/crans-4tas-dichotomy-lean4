import CellComparison
import CellGrid

/-! Singletons in the type of all boundary-labelled 3-cells.
Convolution permits rewriting a subdiagram without changing dependent types.
No quotient is used. -/
namespace TriDHTT.CransPowers.Coherent.Wire.Packed
open Bridge FreeBraid Diamond
set_option autoImplicit false

inductive Box (A : BraidedGrayMonoid) : Type
  | of {x y : A.Obj} {f g : A.Hom x y} (t : A.Hom2 f g)

abbrev SetC (A : BraidedGrayMonoid) := Box A → Prop
variable {A : BraidedGrayMonoid}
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

end TriDHTT.CransPowers.Coherent.Wire.Packed

