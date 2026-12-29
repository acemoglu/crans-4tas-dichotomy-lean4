import CransDichotomy.SignedAdjunction
namespace TriDHTT.CransPowers.Coherent.Equiv
open Bridge Check GeneralWord Mark Reduction.Resolution Label Reverse WordBridge
set_option autoImplicit false
local infixr:60 " ⊕ₛ " => Bool.xor
private theorem twice (x y : Bool) : (x ⊕ₛ x ⊕ₛ y) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

local macro "bits" : tactic => `(tactic|
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, twice, Bool.xor_self,
    Bool.xor_false, Bool.false_xor, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true])


variable {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F)
local notation "D" => Bicategory.ofStrict2Cat (quotient w)
local notation "V" => Word.read (A:=A) (id : A.Obj → A.Obj)
local notation "W" => wordStrict2Cat w (id : A.Obj → A.Obj)
local notation "B" => Bicategory.ofStrict2Cat (W)


def original : Chart A.homBicat where
  val a := (F.mapHom2 a).1
  mu g f := (F.mapCompHom g f).1
  inj := w.faithful
  i u := congrArg Subtype.val (F.map_id₂ u)
  v u v := congrArg Subtype.val (F.map_vcomp u v)
  h := by
    intro _ _ _ g g' f f' u v
    have e : ((F.mapHom2 (A.hcomp u v)).1 ⊕ₛ (F.mapCompHom g f).1) =
      ((F.mapCompHom g' f').1 ⊕ₛ (F.mapHom2 u).1 ⊕ₛ (F.mapHom2 v).1) :=
      congrArg Subtype.val (F.mapComp_natural u v)
    have j {a b d i l : Bool} (k : (a ⊕ₛ b) = (d ⊕ₛ i ⊕ₛ l)) :
        a = (i ⊕ₛ l ⊕ₛ b ⊕ₛ d) := by
      calc
        a = ((a ⊕ₛ b) ⊕ₛ b) := by bits
        _ = _ := by rw [k]; bits
    exact j e
  ml := leftUnit w
  mr := rightUnit w
  l _ := eqSign F _
  r _ := eqSign F _
  li _ := eqSign F _
  ri _ := eqSign F _
  a _ _ _ := eqSign F _
  ai _ _ _ := eqSign F _

def base : Chart (D) where
  val a := a.val
  mu g f := c (pos g) (pos f)
  inj := Subtype.ext
  i _ := rfl
  v _ _ := rfl
  h _ _ := rfl
  ml _ := cz _
  mr _ := zc _
  l _ := eqPhase w _
  r _ := eqPhase w _
  li _ := eqPhase w _
  ri _ := eqPhase w _
  a _ _ _ := eqPhase w _
  ai _ _ _ := eqPhase w _
def words : Chart (B) where
  val a := a.val
  mu g f := c (pos g) (pos f)
  inj := Subtype.ext
  i _ := rfl
  v _ _ := rfl
  h _ _ := rfl
  ml _ := cz _
  mr _ := zc _
  l _ := wordCore_eqToHom₂ w id _
  r _ := wordCore_eqToHom₂ w id _
  li _ := wordCore_eqToHom₂ w id _
  ri _ := wordCore_eqToHom₂ w id _
  a _ _ _ := wordCore_eqToHom₂ w id _
  ai _ _ _ := wordCore_eqToHom₂ w id _

variable {K : Bicategory}
private theorem tr_eq {x y : List A.Obj} {a b : Q F (V x) (V y)} (h : a = b) :
    (W).eqToHom₂ (f:=x) (g:=y) h = (quotient w).eqToHom₂ h := by
  cases h; rfl

def erase (J : Pseudofunctor K (B)) : Pseudofunctor K (D) where
  mapObj x := V (J.mapObj x)
  mapHom := J.mapHom
  mapHom2 := J.mapHom2
  map_id₂ := J.map_id₂
  map_vcomp := J.map_vcomp
  mapCompHom := J.mapCompHom
  mapCompInv := J.mapCompInv
  mapComp_inv_hom := J.mapComp_inv_hom
  mapComp_hom_inv := J.mapComp_hom_inv
  mapComp_natural := J.mapComp_natural
  mapIdHom := J.mapIdHom
  mapIdInv := J.mapIdInv
  mapId_inv_hom := J.mapId_inv_hom
  mapId_hom_inv := J.mapId_hom_inv
  map_assoc a b c := by
    have e := J.map_assoc a b c
    change _ = (B).vcomp _ ((B).vcomp _ ((W).eqToHom₂ _)) at e
    erw [tr_eq w] at e
    exact e
  map_leftUnitor u := by
    have e := J.map_leftUnitor u
    change _ = (W).eqToHom₂ _ at e
    erw [tr_eq w] at e
    exact e
  map_rightUnitor u := by
    have e := J.map_rightUnitor u
    change _ = (W).eqToHom₂ _ at e
    erw [tr_eq w] at e
    exact e

def chooseLift (I : Pseudofunctor K (D)) (j : K.Obj → List A.Obj)
    (e : I.mapObj = fun x => V (j x)) :
    { J : Pseudofunctor K (B) // J.mapObj = j ∧ erase w J = I } := by
  cases I with
  | mk objs arrows cells i v c ci a b n d di l r g h₁ h₂ =>
    change objs = _ at e
    subst objs
    let J : Pseudofunctor K (B) := {
      mapObj := j
      mapHom := @arrows
      mapHom2 := @cells
      map_id₂ := @i
      map_vcomp := @v
      mapCompHom := @c
      mapCompInv := @ci
      mapComp_inv_hom := @a
      mapComp_hom_inv := @b
      mapComp_natural := @n
      mapIdHom := d
      mapIdInv := di
      mapId_inv_hom := l
      mapId_hom_inv := r
      map_assoc := by
        intro x y z t m o p
        change _ = (B).vcomp _ ((B).vcomp _ ((W).eqToHom₂ _))
        erw [tr_eq w]
        exact g m o p
      map_leftUnitor := by
        intro x y m
        change _ = (W).eqToHom₂ _
        erw [tr_eq w]
        exact h₁ m
      map_rightUnitor := by
        intro x y m
        change _ = (W).eqToHom₂ _
        erw [tr_eq w]
        exact h₂ m
    }
    exact ⟨J,rfl,rfl⟩

def data := chooseLift w (inclusion w) (fun x => [x])
    (funext (fun x => (single_eval (A:=A) x).symm))
def embed := (data w).val
theorem forget_embed : erase w (embed w) = inclusion w := (data w).property.2
theorem embed_obj (x : A.Obj) : (embed w).mapObj x = [x] := congrFun (data w).property.1 x


def onWords (I : Pseudofunctor (D) K) : Pseudofunctor (B) K where
  mapObj x := I.mapObj (V x)
  mapHom p := I.mapHom p
  mapHom2 u := I.mapHom2 u
  map_id₂ p := I.map_id₂ p
  map_vcomp r u := I.map_vcomp r u
  mapCompHom a b := I.mapCompHom a b
  mapCompInv a b := I.mapCompInv a b
  mapComp_inv_hom a b := I.mapComp_inv_hom a b
  mapComp_hom_inv a b := I.mapComp_hom_inv a b
  mapComp_natural a b := I.mapComp_natural a b
  mapIdHom x := I.mapIdHom (V x)
  mapIdInv x := I.mapIdInv (V x)
  mapId_inv_hom x := I.mapId_inv_hom (V x)
  mapId_hom_inv x := I.mapId_hom_inv (V x)
  map_assoc := by
    intro _ _ _ _ a b c
    change K.vcomp (I.mapHom2 ((W).eqToHom₂ _)) _ = _
    erw [tr_eq w]
    exact I.map_assoc a b c
  map_leftUnitor := by
    intro _ _ u
    change K.vcomp (I.mapHom2 ((W).eqToHom₂ _)) _ = _
    erw [tr_eq w]
    exact I.map_leftUnitor u
  map_rightUnitor := by
    intro _ _ u
    change K.vcomp (I.mapHom2 ((W).eqToHom₂ _)) _ = _
    erw [tr_eq w]
    exact I.map_rightUnitor u

def reSquare {J H : Pseudofunctor K (B)} (u : Square (base w) (erase w J) (erase w H)) :
    Square (words w) J H where
  app := u.app
  flat x := {
    l := fun a => (u.flat x).l a
    r := fun a => (u.flat x).r a
    outerL := fun a b => (u.flat x).outerL a b
    outerR := fun a b => (u.flat x).outerR a b
    middle := fun a b => (u.flat x).middle a b }
  cell a := ⟨(u.cell a).hom,(u.cell a).inv,(u.cell a).inv_hom,(u.cell a).hom_inv⟩

def rePair {J H : Pseudofunctor K (B)} {d : Phase K}
    (u : Pair (base w) (erase w J) (erase w H) d) : Pair (words w) J H d where
  a := reSquare w u.a
  b := reSquare w u.b
  delta := ⟨u.delta.cells,u.delta.unit,u.delta.comp⟩
  sa := u.sa
  sb := u.sb
  eta x := ⟨(u.eta x).hom,(u.eta x).inv,(u.eta x).inv_hom,(u.eta x).hom_inv⟩
  eps x := ⟨(u.eps x).hom,(u.eps x).inv,(u.eps x).inv_hom,(u.eps x).hom_inv⟩
  zero := u.zero

def indexPair {J H : Pseudofunctor (D) (D)} {d : Phase (D)}
    (u : Pair (base w) J H d) : Pair (base w) (onWords w J) (onWords w H)
      (fun {_ _} a => d a) where
  a := ⟨fun x => u.a.app (V x),fun x => u.a.flat (V x),fun a => u.a.cell a⟩
  b := ⟨fun x => u.b.app (V x),fun x => u.b.flat (V x),fun a => u.b.cell a⟩
  delta := ⟨fun a => u.delta.cells a,fun x => u.delta.unit (V x),fun a b => u.delta.comp a b⟩
  sa a := u.sa a
  sb a := u.sb a
  eta x := u.eta (V x)
  eps x := u.eps (V x)
  zero x := u.zero (V x)

variable (s : Split A F) (k : Compatible s)
def evaluate := onWords w (Reverse.descend s k w)

theorem zig :
    Pseudofunctor.comp (evaluate w s k) (embed w) =
      Pseudofunctor.comp (Reverse.descend s k w) (inclusion w) := by
  exact congrArg (Pseudofunctor.comp (Reverse.descend s k w)) (forget_embed w)

theorem zag :
    erase w (Pseudofunctor.comp (embed w) (evaluate w s k)) =
      onWords w (Pseudofunctor.comp (inclusion w) (Reverse.descend s k w)) :=
  congrArg (fun j => onWords w (Pseudofunctor.comp j (Reverse.descend s k w))) (forget_embed w)



#print axioms zig
#print axioms zag
end TriDHTT.CransPowers.Coherent.Equiv

