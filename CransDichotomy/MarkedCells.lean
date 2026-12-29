import CransDichotomy.WordSlides
/-!
# A rigid system of actual cells for a faithful super readout

A marked arrow keeps its target arrow, a position label and a phase.
The comparison subgroupoid consists of zero normalized cells between
equally labelled arrows. Both horizontal and vertical closure are proved
using the given pseudofunctor, including its nontrivial compositor.
-/
namespace TriDHTT.CransPowers.Coherent.Mark
open Bridge Check Reduction.Resolution Label
set_option autoImplicit false
local infixr:60 " ⊕ₛ " => Bool.xor
private theorem twice (x y : Bool) : (x ⊕ₛ x ⊕ₛ y) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

local macro "bits" : tactic => `(tactic|
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, twice, Bool.xor_self,
    Bool.xor_false, Bool.false_xor, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true])


variable {A : BraidedGrayMonoid} {F : Read A}
variable {x y z t : A.Obj}

structure Path (A : BraidedGrayMonoid) (x y : A.Obj) where
  run : A.Hom x y
  pos : Label
  phase : Bool

def raw (u : A.Hom x y) : Path A x y := ⟨u,Label.nil,false⟩
def unit (A : BraidedGrayMonoid) (x : A.Obj) := raw (A:=A) (A.id₁ x)
def mul (F : Read A) (g : Path A y z) (f : Path A x y) : Path A x z :=
  ⟨A.comp₁ g.run f.run,plus g.pos f.pos,
    g.phase ⊕ₛ f.phase ⊕ₛ c g.pos f.pos ⊕ₛ (F.mapCompHom g.run f.run).1⟩

variable {f g h : Path A x y}
abbrev Cell (f g : Path A x y) := A.Hom2 f.run g.run
def norm (F : Read A) (f g : Path A x y) (u : Cell f g) : Bool :=
  (F.mapHom2 u).1 ⊕ₛ f.phase ⊕ₛ g.phase

theorem norm_id (F : Read A) (f : Path A x y) :
    norm F f f (A.id₂ f.run) = false := by
  have e : (F.mapHom2 (A.id₂ f.run)).1 = false := congrArg Subtype.val (F.map_id₂ f.run)
  unfold norm
  rw [e,Bool.xor_self]; rfl

theorem norm_v (F : Read A) (f g h : Path A x y) (v : Cell g h) (u : Cell f g) :
    norm F f h (A.vcomp v u) = (norm F g h v ⊕ₛ norm F f g u) := by
  have e : (F.mapHom2 (A.vcomp v u)).1 = ((F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1) :=
    congrArg Subtype.val (F.map_vcomp v u)
  unfold norm
  rw [e]
  bits

theorem norm_inj (w : Laws A F) (f g : Path A x y) {u v : Cell f g}
    (e : norm F f g u = norm F f g v) : u = v := by
  apply w.faithful
  unfold norm at e
  have k := congrArg (fun b => b ⊕ₛ (f.phase ⊕ₛ g.phase)) e
  simp only [Bool.xor_assoc,twice,Bool.xor_left_comm,Bool.xor_comm] at k
  exact k

theorem norm_h (F : Read A) (g g' : Path A y z) (f f' : Path A x y)
    (v : Cell g g') (u : Cell f f') :
    norm F (mul F g f) (mul F g' f') (A.hcomp v u) =
      (norm F g g' v ⊕ₛ norm F f f' u ⊕ₛ c g.pos f.pos ⊕ₛ c g'.pos f'.pos) := by
  have e : ((F.mapHom2 (A.hcomp v u)).1 ⊕ₛ (F.mapCompHom g.run f.run).1) =
      ((F.mapCompHom g'.run f'.run).1 ⊕ₛ (F.mapHom2 v).1 ⊕ₛ (F.mapHom2 u).1) :=
    congrArg Subtype.val (F.mapComp_natural v u)
  have iso {a b d : Bool} (eq : (a ⊕ₛ b) = d) : a = (d ⊕ₛ b) := by rw [← eq]; bits
  simp only [norm,mul,iso e]
  bits

/-- A comparison is an actual cell, not merely an equation of phases. -/
structure Link (F : Read A) (f g : Path A x y) where
  cell : Cell f g
  pos : f.pos = g.pos
  zero : norm F f g cell = false

namespace Link
theorem rigid (w : Laws A F) (u v : Link F f g) : u = v := by
  cases u; cases v
  congr 1
  apply norm_inj w f g
  exact Eq.trans (by assumption) (Eq.symm (by assumption))

def refl (F : Read A) (f : Path A x y) : Link F f f :=
  ⟨A.id₂ f.run,rfl,norm_id F f⟩

def vert (v : Link F g h) (u : Link F f g) : Link F f h where
  cell := A.vcomp v.cell u.cell
  pos := u.pos.trans v.pos
  zero := by rw [norm_v F f g h,v.zero,u.zero]; rfl

def horiz {a b : Path A y z} (v : Link F a b) (u : Link F f g) :
    Link F (mul F a f) (mul F b g) where
  cell := A.hcomp v.cell u.cell
  pos := congrArg₂' v.pos u.pos
  zero := by rw [norm_h,v.zero,u.zero,v.pos,u.pos,Bool.xor_self]; rfl
  where
    congrArg₂' {a b d e : Label} (i : a = b) (j : d = e) : plus a d = plus b e := by rw [i,j]

def reverse (u : Link F f g) (v : Cell g f) (e : A.vcomp v u.cell = A.id₂ f.run) :
    Link F g f where
  cell := v
  pos := u.pos.symm
  zero := by
    have a := norm_v F f g f v u.cell
    rw [e,norm_id,u.zero,Bool.xor_false] at a
    exact a.symm
end Link


theorem eqSign (F : Read A) {u v : A.Hom x y} (e : u = v) :
    (F.mapHom2 (A.eqToHom₂ e)).1 = false := by
  cases e
  exact congrArg Subtype.val (F.map_id₂ _)

theorem leftUnit (w : Laws A F) (u : A.Hom x y) :
    (F.mapCompHom (A.id₁ y) u).1 = false := by
  have e : ((F.mapHom2 (A.eqToHom₂ (A.hom2Cat.id_comp₁ u))).1 ⊕ₛ
      (F.mapCompHom (A.id₁ y) u).1 ⊕ₛ (F.mapIdHom y).1 ⊕ₛ false) =
      (SuperGray.homCore.eqToHom₂ (SuperGray.homCore.id_comp₁ (F.mapHom u))).1 :=
    congrArg Subtype.val (F.map_leftUnitor u)
  simpa only [eqSign,w.normal,SuperGray.homCore_eqToHom₂,Bool.xor_false,Bool.false_xor] using e

theorem rightUnit (w : Laws A F) (u : A.Hom x y) :
    (F.mapCompHom u (A.id₁ x)).1 = false := by
  have e : ((F.mapHom2 (A.eqToHom₂ (A.hom2Cat.comp₁_id u))).1 ⊕ₛ
      (F.mapCompHom u (A.id₁ x)).1 ⊕ₛ false ⊕ₛ (F.mapIdHom x).1) =
      (SuperGray.homCore.eqToHom₂ (SuperGray.homCore.comp₁_id (F.mapHom u))).1 :=
    congrArg Subtype.val (F.map_rightUnitor u)
  simpa only [eqSign,w.normal,SuperGray.homCore_eqToHom₂,Bool.xor_false,Bool.false_xor] using e

theorem assocSign (F : Read A) (a : A.Hom z t) (b : A.Hom y z) (d : A.Hom x y) :
    ((F.mapCompHom (A.comp₁ a b) d).1 ⊕ₛ (F.mapCompHom a b).1) =
      ((F.mapCompHom a (A.comp₁ b d)).1 ⊕ₛ (F.mapCompHom b d).1) := by
  have e : ((F.mapHom2 (A.eqToHom₂ (A.hom2Cat.assoc₁ a b d))).1 ⊕ₛ
      (F.mapCompHom (A.comp₁ a b) d).1 ⊕ₛ (F.mapCompHom a b).1 ⊕ₛ false) =
      ((F.mapCompHom a (A.comp₁ b d)).1 ⊕ₛ (false ⊕ₛ (F.mapCompHom b d).1) ⊕ₛ
      (SuperGray.homCore.eqToHom₂ (SuperGray.homCore.assoc₁
        (F.mapHom a) (F.mapHom b) (F.mapHom d))).1) :=
    congrArg Subtype.val (F.map_assoc a b d)
  simpa only [eqSign,SuperGray.homCore_eqToHom₂,Bool.xor_false,Bool.false_xor] using e

theorem path_ext {a b : Path A x y} (e : a.run = b.run) (l : a.pos = b.pos)
    (p : a.phase = b.phase) : a = b := by
  cases a; cases b; congr

theorem mul_left (w : Laws A F) (f : Path A x y) : mul F (unit A y) f = f := by
  apply path_ext (A.hom2Cat.id_comp₁ _) (lz _)
  simp [mul,unit,raw,leftUnit w]

theorem mul_right (w : Laws A F) (f : Path A x y) : mul F f (unit A x) = f := by
  apply path_ext (A.hom2Cat.comp₁_id _) (rz _)
  simp [mul,unit,raw,rightUnit w]

theorem mul_assoc (F : Read A) (a : Path A z t) (b : Path A y z) (d : Path A x y) :
    mul F (mul F a b) d = mul F a (mul F b d) := by
  apply path_ext (A.hom2Cat.assoc₁ _ _ _) (Label.assoc _ _ _)
  have e := assocSign F a.run b.run d.run
  have iso {a b c : Bool} (e : (a ⊕ₛ b) = c) : a = (c ⊕ₛ b) := by rw [← e]; bits
  simp only [mul,cl,cr,iso e]
  bits

def front (a : A.Obj) (n : Nat) (f : Path A x y) : Path A (A.tensor a x) (A.tensor a y) :=
  ⟨A.whiskerL a f.run,sh n f.pos,f.phase⟩
def back (f : Path A x y) (a : A.Obj) : Path A (A.tensor x a) (A.tensor y a) :=
  ⟨A.whiskerR f.run a,f.pos,f.phase⟩

def Link.frontCell (w : Laws A F) (a : A.Obj) (n : Nat) (u : Link F f g) :
    Link F (front a n f) (front a n g) where
  cell := A.whiskerL2 a u.cell
  pos := congrArg (sh n) u.pos
  zero := by simp only [norm,front,w.wl]; exact u.zero

def Link.backCell (w : Laws A F) (u : Link F f g) (a : A.Obj) :
    Link F (back f a) (back g a) where
  cell := A.whiskerR2 u.cell a
  pos := u.pos
  zero := by simp only [norm,back,w.wr]; exact u.zero



/-- The two directions are required. Faithfulness forces their composites to be identities. -/
def Same (F : Read A) (f g : Path A x y) : Prop := Nonempty (Link F f g) ∧ Nonempty (Link F g f)
namespace Same
theorem refl (F : Read A) (f : Path A x y) : Same F f f :=
  ⟨⟨.refl F f⟩,⟨.refl F f⟩⟩
theorem symm (e : Same F f g) : Same F g f := ⟨e.2,e.1⟩
theorem trans (a : Same F f g) (b : Same F g h) : Same F f h := by
  obtain ⟨⟨u⟩,⟨v⟩⟩ := a
  obtain ⟨⟨i⟩,⟨j⟩⟩ := b
  exact ⟨⟨i.vert u⟩,⟨v.vert j⟩⟩
theorem horiz {a b : Path A y z} (v : Same F a b) (u : Same F f g) :
    Same F (mul F a f) (mul F b g) := by
  obtain ⟨⟨i⟩,⟨j⟩⟩ := v
  obtain ⟨⟨k⟩,⟨l⟩⟩ := u
  exact ⟨⟨i.horiz k⟩,⟨j.horiz l⟩⟩
theorem ofIso (u : Link F f g) (v : Cell g f) (e : A.vcomp v u.cell = A.id₂ f.run) :
    Same F f g := ⟨⟨u⟩,⟨u.reverse v e⟩⟩
end Same

def asIso (w : Laws A F) (u : Link F f g) (v : Link F g f) :
    A.homBicat.Iso2 f.run g.run where
  hom := u.cell
  inv := v.cell
  inv_hom := congrArg Link.cell (Link.rigid w (v.vert u) (.refl F f))
  hom_inv := congrArg Link.cell (Link.rigid w (u.vert v) (.refl F g))

#print axioms Link.rigid
#print axioms Link.horiz
#print axioms mul_assoc
#print axioms asIso
end TriDHTT.CransPowers.Coherent.Mark

