import CransDichotomy.WordBridge
/-!
# Constructive descent back to the original bicategory

A split local cover has chosen arrows above quotient arrows and a decoder
only for signs already realized. Neither a pseudofunctor nor any coherence
diagram is requested of the splitting.
-/
namespace TriDHTT.CransPowers.Coherent.Reverse
open Bridge Check GeneralWord Mark Reduction.Resolution Label
set_option autoImplicit false
local infixr:60 " ⊕ₛ " => Bool.xor
private theorem twice (x y : Bool) : (x ⊕ₛ x ⊕ₛ y) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

local macro "bits" : tactic => `(tactic|
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, twice, Bool.xor_self,
    Bool.xor_false, Bool.false_xor, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true])


private theorem reduce0 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Bool) :
    (x0 ⊕ₛ (x1 ⊕ₛ x2 ⊕ₛ x3 ⊕ₛ x4) ⊕ₛ x5) ⊕ₛ x5 ⊕ₛ x6 ⊕ₛ x7 ⊕ₛ x3 ⊕ₛ x8 =
      (x0 ⊕ₛ x9 ⊕ₛ x10 ⊕ₛ x4 ⊕ₛ x11) ⊕ₛ x8 ⊕ₛ x11 ⊕ₛ (x9 ⊕ₛ x1 ⊕ₛ x6) ⊕ₛ x10 ⊕ₛ x2 ⊕ₛ x7 := by bits

private theorem reduce1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) :
    (x0 ⊕ₛ x1) ⊕ₛ (x1 ⊕ₛ x2 ⊕ₛ x3 ⊕ₛ (x4 ⊕ₛ x5) ⊕ₛ x6) ⊕ₛ ((x7 ⊕ₛ x8) ⊕ₛ x9) ⊕ₛ x6 ⊕ₛ (x2 ⊕ₛ x10 ⊕ₛ x11 ⊕ₛ x12 ⊕ₛ x9) ⊕ₛ false =
      (x0 ⊕ₛ x10 ⊕ₛ x13 ⊕ₛ (x12 ⊕ₛ x4) ⊕ₛ x14) ⊕ₛ (x7 ⊕ₛ x14 ⊕ₛ false ⊕ₛ x13 ⊕ₛ x11 ⊕ₛ x3 ⊕ₛ x5 ⊕ₛ x8) ⊕ₛ false := by bits

variable {A : BraidedGrayMonoid} {F : Read A}
variable {x y z t : A.Obj}


structure Split (A : BraidedGrayMonoid) (F : Read A) where
  arrow : ∀ {x y : A.Obj}, Q F x y → A.Hom x y
  up : ∀ {x y : A.Obj} (p : Q F x y), Two (inc F (arrow p)) p
  down : ∀ {x y : A.Obj} (p : Q F x y), Two p (inc F (arrow p))
  decode : ∀ {x y : A.Obj} (a b : A.Hom x y), Two (inc F a) (inc F b) → A.Hom2 a b
  reads : ∀ {x y : A.Obj} (a b : A.Hom x y) (v : Two (inc F a) (inc F b)),
    (F.mapHom2 (decode a b v)).1 = v.val

variable (s : Split A F)
def phase (p : Q F x y) := (s.up p).val
def map {p q : Q F x y} (u : Two p q) : A.Hom2 (s.arrow p) (s.arrow q) :=
  s.decode _ _ (vert (s.down q) (vert u (s.up p)))

def tensor (g : Q F y z) (f : Q F x y) :
    A.Hom2 (A.comp₁ (s.arrow g) (s.arrow f)) (s.arrow (compose g f)) :=
  s.decode _ _ (vert (s.down (compose g f))
    (vert (horiz (s.up g) (s.up f)) (cmpInv F (s.arrow g) (s.arrow f))))
def tensorInv (g : Q F y z) (f : Q F x y) :
    A.Hom2 (s.arrow (compose g f)) (A.comp₁ (s.arrow g) (s.arrow f)) :=
  s.decode _ _ (vert (cmp F (s.arrow g) (s.arrow f))
    (vert (horiz (s.down g) (s.down f)) (s.up (compose g f))))

def unitCell (x : A.Obj) : A.Hom2 (A.id₁ x) (s.arrow (one F x)) :=
  s.decode _ _ (s.down (one F x))
def unitInv (x : A.Obj) : A.Hom2 (s.arrow (one F x)) (A.id₁ x) :=
  s.decode _ _ (s.up (one F x))

private theorem v (F : Read A) {a b d : A.Hom x y} (u : A.Hom2 b d) (r : A.Hom2 a b) :
    (F.mapHom2 (A.vcomp u r)).1 = ((F.mapHom2 u).1 ⊕ₛ (F.mapHom2 r).1) :=
  congrArg Subtype.val (F.map_vcomp u r)
private theorem i (F : Read A) (a : A.Hom x y) : (F.mapHom2 (A.id₂ a)).1 = false :=
  congrArg Subtype.val (F.map_id₂ _)

private theorem h (F : Read A) {g g' : A.Hom y z} {f f' : A.Hom x y}
    (u : A.Hom2 g g') (r : A.Hom2 f f') :
    (F.mapHom2 (A.hcomp u r)).1 =
      ((F.mapCompHom g f).1 ⊕ₛ (F.mapCompHom g' f').1 ⊕ₛ (F.mapHom2 u).1 ⊕ₛ (F.mapHom2 r).1) := by
  have a : ((F.mapHom2 (A.hcomp u r)).1 ⊕ₛ (F.mapCompHom g f).1) =
      ((F.mapCompHom g' f').1 ⊕ₛ (F.mapHom2 u).1 ⊕ₛ (F.mapHom2 r).1) :=
    congrArg Subtype.val (F.mapComp_natural u r)
  rw [← a]
  bits

/-- In general the chosen inverse needs inverse comparison cells,
not merely a pair of cells with opposite boundaries. -/
def Compatible (s : Split A F) := ∀ {x y : A.Obj} (p : Q F x y), (s.down p).val = phase s p

variable (k : Compatible s)
include k
theorem down_val (p : Q F x y) : (s.down p).val = phase s p := k p
theorem map_val {p q : Q F x y} (u : Two p q) :
    (F.mapHom2 (map s u)).1 = (phase s q ⊕ₛ u.val ⊕ₛ phase s p) := by
  unfold map
  rw [s.reads]
  exact congrArg (fun b => b ⊕ₛ u.val ⊕ₛ phase s p) (k q)

def cost (g : Q F y z) (f : Q F x y) :=
  phase s (compose g f) ⊕ₛ phase s g ⊕ₛ phase s f ⊕ₛ c (pos g) (pos f) ⊕ₛ
    (F.mapCompHom (s.arrow g) (s.arrow f)).1

theorem tensor_val (g : Q F y z) (f : Q F x y) :
    (F.mapHom2 (tensor s g f)).1 = cost s g f := by
  unfold tensor
  rw [s.reads]
  simp only [vert,horiz,pos_inc,cz,down_val s k,cmpInv_val,phase,cost,Bool.false_xor,Bool.xor_assoc]

theorem tensorInv_val (g : Q F y z) (f : Q F x y) :
    (F.mapHom2 (tensorInv s g f)).1 = cost s g f := by
  unfold tensorInv
  rw [s.reads]
  simp only [vert,horiz,pos_inc,cz,down_val s k,cmp_val,cost]
  unfold phase
  bits


theorem unit_val (x : A.Obj) : (F.mapHom2 (unitCell s x)).1 = phase s (one F x) :=
  (s.reads _ _ _).trans (k _)

variable (w : Laws A F)
include w
private theorem map_eq {a b : Q F x y} (e : a = b) :
    (F.mapHom2 (map s ((core w).eqToHom₂ e))).1 = (phase s b ⊕ₛ phase s a) := by
  exact (map_val s k ((core w).eqToHom₂ e)).trans
    (by rw [eqPhase]; exact congrArg _ (Bool.false_xor _))

private theorem natural {a b : Q F y z} {d e : Q F x y}
    (u : Two a b) (r : Two d e) :
    A.vcomp (map s (horiz u r)) (tensor s a d) =
    A.vcomp (tensor s b e) (A.hcomp (map s u) (map s r)) := by
  apply w.faithful
  simp only [v F,h F,map_val s k,tensor_val s k,horiz,cost]
  exact reduce0 _ _ _ _ _ _ _ _ _ _ _ _

private theorem assoc (a : Q F z t) (b : Q F y z) (d : Q F x y) :
    A.vcomp (map s ((core w).eqToHom₂ (assocQ a b d)))
      (A.vcomp (tensor s (compose a b) d) (A.hcomp (tensor s a b) (A.id₂ (s.arrow d)))) =
    A.vcomp (tensor s a (compose b d))
      (A.vcomp (A.hcomp (A.id₂ (s.arrow a)) (tensor s b d))
        (A.eqToHom₂ (A.hom2Cat.assoc₁ (s.arrow a) (s.arrow b) (s.arrow d)))) := by
  apply w.faithful
  have e := assocSign F (s.arrow a) (s.arrow b) (s.arrow d)
  have iso {a b c : Bool} (t : (a ⊕ₛ b) = c) : a = (c ⊕ₛ b) := by rw [← t]; bits
  simp only [v F,h F,map_eq s k w,tensor_val s k,i F,eqSign,cost,pos_comp,cl,cr,iso e]
  exact reduce1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem left_id (u : Q F x y) :
    A.vcomp (map s ((core w).eqToHom₂ (one_l w u)))
      (A.vcomp (tensor s (one F y) u) (A.hcomp (unitCell s y) (A.id₂ (s.arrow u)))) =
    A.eqToHom₂ (A.hom2Cat.id_comp₁ (s.arrow u)) := by
  apply w.faithful
  simp only [v F,h F,map_eq s k w,tensor_val s k,unit_val s k,i F,eqSign,cost,
    pos_one,cz,leftUnit w]
  bits

private theorem right_id (u : Q F x y) :
    A.vcomp (map s ((core w).eqToHom₂ (one_r w u)))
      (A.vcomp (tensor s u (one F x)) (A.hcomp (A.id₂ (s.arrow u)) (unitCell s x))) =
    A.eqToHom₂ (A.hom2Cat.comp₁_id (s.arrow u)) := by
  apply w.faithful
  simp only [v F,h F,map_eq s k w,tensor_val s k,unit_val s k,i F,eqSign,cost,
    pos_one,zc,rightUnit w]
  bits



private theorem on_id (u : Q F x y) : map s (ident u) = A.id₂ (s.arrow u) := by
  apply w.faithful
  rw [map_val s k,i]
  simp [ident]

private theorem on_vert {a b d : Q F x y} (r : Two b d) (u : Two a b) :
    map s (vert r u) = A.vcomp (map s r) (map s u) := by
  apply w.faithful
  simp only [v F,map_val s k,vert]
  bits

omit k in
private theorem inverse {a b : A.Hom x y} (r : A.Hom2 b a) (u : A.Hom2 a b)
    (e : (F.mapHom2 r).1 = (F.mapHom2 u).1) : A.vcomp r u = A.id₂ a := by
  apply w.faithful
  rw [v,i,e,Bool.xor_self]

def descend (k : Compatible s) (w : Laws A F) :
    Pseudofunctor (Bicategory.ofStrict2Cat (quotient w)) A.homBicat where
  mapObj x := x
  mapHom := s.arrow
  mapHom2 := map s
  map_id₂ := on_id s k w
  map_vcomp := on_vert s k w
  mapCompHom := tensor s
  mapCompInv := tensorInv s
  mapComp_inv_hom g f := inverse w _ _ ((tensorInv_val s k g f).trans (tensor_val s k g f).symm)
  mapComp_hom_inv g f := inverse w _ _ ((tensor_val s k g f).trans (tensorInv_val s k g f).symm)
  mapComp_natural := natural s k w
  mapIdHom := unitCell s
  mapIdInv := unitInv s
  mapId_inv_hom x := inverse w _ _ ((s.reads _ _ (s.up (one F x))).trans (unit_val s k x).symm)
  mapId_hom_inv x := inverse w _ _ ((unit_val s k x).trans (s.reads _ _ (s.up (one F x))).symm)
  map_assoc := assoc s k w
  map_leftUnitor := left_id s k w
  map_rightUnitor := right_id s k w

omit w k in
theorem down_on_rep (p : Q F x y) : F.mapHom (s.arrow p) = deg p :=
  deg_eq (s.up p)



theorem fullyFaithful (p q : Q F x y) (u : A.Hom2 (s.arrow p) (s.arrow q)) :
    ∃ v : Two p q, (descend s k w).mapHom2 v = u ∧
      ∀ v', (descend s k w).mapHom2 v' = u → v' = v := by
  let v := vert (s.up q) (vert (liftCell F u) (s.down p))
  have e : map s v = u := by
    apply w.faithful
    simp only [map_val s k,v,vert,lift_val,down_val s k,phase]
    bits
  refine ⟨v,e,?_⟩
  intro v' h
  have eq : map s v' = map s v := h.trans e.symm
  have t := congrArg (fun r => (F.mapHom2 r).1) eq
  have t := (map_val s k v').symm.trans (t.trans (map_val s k v))
  exact Subtype.ext (by
    have h' := congrArg (fun z => phase s q ⊕ₛ z ⊕ₛ phase s p) t
    simp only [Bool.xor_assoc,twice,Bool.xor_self,Bool.xor_false] at h'
    exact h')

theorem essentiallySurjective (a : A.Hom x y) :
    Nonempty (A.homBicat.Iso2 ((descend s k w).mapHom (inc F a)) a) := by
  let p := inc F a
  let u := s.decode (s.arrow p) a (s.up p)
  let d := s.decode a (s.arrow p) (s.down p)
  have h : (F.mapHom2 d).1 = (F.mapHom2 u).1 :=
    (s.reads _ _ _).trans ((k p).trans (s.reads _ _ _).symm)
  exact ⟨⟨u,d,inverse w d u h,inverse w u d h.symm⟩⟩

omit w k
section Cyclic
variable (n : Nat) (hn : 0 < n)
local notation "M" => target n hn
local notation "P" => targetRead n hn

def cycArrow {a b : (M).Obj} (p : Q (P) a b) : (M).Hom a b :=
  ⟨deg p,by obtain ⟨f,rfl⟩ := covered p; exact f.run.2⟩

def cycCell {a b : (M).Obj} (p q : Q (P) a b) (e : deg p = deg q) : Two p q :=
  ⟨false,by
    intro i j h l
    have eq := (congrArg deg h).trans (e.trans (congrArg deg l).symm)
    refine ⟨⟨i.phase ⊕ₛ j.phase,eq⟩,?_⟩
    exact Bool.xor_self _⟩

def cycle : Split (M) (P) where
  arrow := cycArrow n hn
  up _ := cycCell n hn _ _ rfl
  down _ := cycCell n hn _ _ rfl
  decode _ _ u := ⟨u.val,deg_eq u⟩
  reads _ _ _ := rfl

theorem cycle_ok : Compatible (cycle n hn) := fun _ => rfl
end Cyclic



/-- Evaluation has the actual word model as source and A as target. -/
def fromWords (s : Split A F) (k : Compatible s) (w : Laws A F) :
    Pseudofunctor (WordBridge.model w).homBicat A.homBicat :=
  Pseudofunctor.comp (descend s k w) (WordBridge.evalWord w)

theorem fromWords_obj (s : Split A F) (k : Compatible s) (w : Laws A F) (a : List A.Obj) :
    (fromWords s k w).mapObj a = Word.read (A:=A) id a := rfl

theorem fromWords_local (s : Split A F) (k : Compatible s) (w : Laws A F) :
    WordBridge.Local (fromWords s k w) := by
  intro a b
  exact ⟨fun p q u => fullyFaithful s k w p q u,
    fun u => ⟨inc F u,essentiallySurjective s k w u⟩⟩

theorem cyclic_return (n : Nat) (hn : 0 < n) (even : n%2 = 0) :
    let w := targetLaws n hn even
    let G := fromWords (cycle n hn) (cycle_ok n hn) w
    WordBridge.Local G ∧
    (∀ x, G.mapObj ((WordBridge.singleton w).mapObj x) = x) ∧
    (∀ a, Nonempty (WordBridge.ObjectIso (WordBridge.model w).homBicat
      ((WordBridge.singleton w).mapObj (G.mapObj a)) a)) := by
  dsimp only
  refine ⟨fromWords_local _ _ _,?_,fun a => ⟨WordBridge.cover _ a⟩⟩
  intro x
  rw [WordBridge.singleton_obj]
  exact WordBridge.single_eval x

/-- A sufficient criterion independent of cyclicity. Arrow equality
is required only for parallel arrows with the same degree. A lift
of each sign is required only on endomorphisms of a single arrow. -/
structure Concrete (A : BraidedGrayMonoid) (F : Read A) where
  separate : ∀ {x y : A.Obj} {a b : A.Hom x y}, F.mapHom a = F.mapHom b → a = b
  loop : ∀ {x y : A.Obj} (a : A.Hom x y), Bool → A.Hom2 a a
  sign : ∀ {x y : A.Obj} (a : A.Hom x y) (b : Bool), (F.mapHom2 (loop a b)).1 = b

namespace Concrete
variable (c : Concrete A F)
def repr (p : Q F x y) : A.Hom x y :=
  Quotient.lift Path.run (by
    intro a b e
    obtain ⟨u⟩ := (show Same F a b from e).1
    exact c.separate (F.mapHom2 u.cell).2) p

def fill (a b : A.Hom x y) (e : F.mapHom a = F.mapHom b) (d : Bool) : A.Hom2 a b :=
  (c.separate e) ▸ c.loop a d

theorem fill_sign (a b : A.Hom x y) (e : F.mapHom a = F.mapHom b) (d : Bool) :
    (F.mapHom2 (c.fill a b e d)).1 = d := by
  have t := c.separate e
  cases t
  exact c.sign a d

def zero (p q : Q F x y) (e : deg p = deg q) : Two p q :=
  ⟨false,by
    intro i j a b
    have h := (congrArg deg a).trans (e.trans (congrArg deg b).symm)
    refine ⟨c.fill i.run j.run h (i.phase ⊕ₛ j.phase),?_⟩
    unfold norm
    erw [c.fill_sign i.run j.run h,Bool.xor_self]⟩

theorem same (p : Q F x y) : deg (inc F (c.repr p)) = deg p := by
  obtain ⟨_,rfl⟩ := covered p
  rfl

def split : Split A F where
  arrow := c.repr
  up p := c.zero _ _ (c.same p)
  down p := c.zero _ _ (c.same p).symm
  decode a b u := c.fill a b (deg_eq u) u.val
  reads a b u := c.fill_sign a b _ u.val

theorem compatible : Compatible c.split := fun _ => rfl

def back (w : Laws A F) : Pseudofunctor (WordBridge.model w).homBicat A.homBicat :=
  fromWords c.split c.compatible w

theorem back_local (w : Laws A F) : WordBridge.Local (c.back w) :=
  fromWords_local _ _ _

def exampleFour : Concrete (target 2 (by decide)) (targetRead 2 (by decide)) where
  separate := by intros; apply Subtype.ext; assumption
  loop _ d := ⟨d,rfl⟩
  sign _ _ := rfl

theorem four_return :
    let w := targetLaws 2 (by decide) rfl
    let a := generator 2 (by decide)
    let u := (target 2 (by decide)).R a a
    let i := WordBridge.singleton w
    let g := exampleFour.back w
    WordBridge.Local g ∧
    g.mapHom2 (i.mapHom2 (exampleFour.loop u true)) ≠
    g.mapHom2 (i.mapHom2 (exampleFour.loop u false)) := by
  dsimp only
  refine ⟨back_local _ _,?_⟩
  intro e
  have injective {B C : Bicategory} (J : Pseudofunctor B C) (h : WordBridge.Local J)
      {x y : B.Obj} {a b : B.Hom x y} {d l : B.Hom2 a b} (t : J.mapHom2 d = J.mapHom2 l) :
      d = l := by
    obtain ⟨_,_,un⟩ := (h x y).1 a b (J.mapHom2 l)
    exact (un d t).trans (un l rfl).symm
  have r := injective _ (WordBridge.singleton_local (targetLaws 2 (by decide) rfl))
    (injective _ (back_local exampleFour (targetLaws 2 (by decide) rfl)) e)
  exact Bool.false_ne_true (congrArg Subtype.val r).symm
end Concrete

#print axioms Concrete.split
#print axioms Concrete.back_local
#print axioms Concrete.four_return
#print axioms descend
#print axioms fullyFaithful
#print axioms essentiallySurjective
#print axioms fromWords
#print axioms fromWords_local
#print axioms cycle
#print axioms cyclic_return
end TriDHTT.CransPowers.Coherent.Reverse

