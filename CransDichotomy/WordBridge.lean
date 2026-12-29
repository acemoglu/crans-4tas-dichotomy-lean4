import CransDichotomy.GeneralWordCrans4Tas
/-!
# Relating the actual word model to its input

The target of singleton is the hom bicategory of wordCrans4Tas itself.
The reverse evaluation lands in the quotient, not in the original target.
The local assertions below are in Prop and do not select representatives.
-/
namespace TriDHTT.CransPowers.Coherent.WordBridge
open Bridge Check Mark GeneralWord
set_option autoImplicit false

def Local {B C : Bicategory} (I : Pseudofunctor B C) : Prop :=
  ∀ x y : B.Obj,
    (∀ a b : B.Hom x y, ∀ v : C.Hom2 (I.mapHom a) (I.mapHom b),
      ∃ u : B.Hom2 a b, I.mapHom2 u = v ∧ ∀ u', I.mapHom2 u' = v → u' = u) ∧
    (∀ p : C.Hom (I.mapObj x) (I.mapObj y),
      ∃ a : B.Hom x y, Nonempty (C.Iso2 (I.mapHom a) p))

variable {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F)
local notation "D" => Bicategory.ofStrict2Cat (quotient w)
local notation "V" => Word.read (A:=A) (id : A.Obj → A.Obj)
local notation "W" => wordStrict2Cat w (id : A.Obj → A.Obj)
local notation "B" => Bicategory.ofStrict2Cat (W)

theorem single_eval (x : A.Obj) : V [x] = x := A.G.comp₁_id _

private theorem tr_eq {x y : List A.Obj} {a b : Q F (V x) (V y)} (h : a = b) :
    (W).eqToHom₂ (f:=x) (g:=y) h = (quotient w).eqToHom₂ h := by
  cases h; rfl

def evalWord : Pseudofunctor (B) (D) where
  mapObj := V
  mapHom p := p
  mapHom2 u := u
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapCompHom g f := ident (compose g f)
  mapCompInv g f := ident (compose g f)
  mapComp_inv_hom _ _ := Subtype.ext rfl
  mapComp_hom_inv _ _ := Subtype.ext rfl
  mapComp_natural u v := ((D).vcomp_id _).trans ((D).id_vcomp _).symm
  mapIdHom x := ident (one F (V x))
  mapIdInv x := ident (one F (V x))
  mapId_inv_hom _ := Subtype.ext rfl
  mapId_hom_inv _ := Subtype.ext rfl
  map_assoc := by
    intro x y z t a b c
    change (D).vcomp ((W).eqToHom₂ _) _ = _
    erw [tr_eq w,(D).hcomp_id,(D).hcomp_id,(D).id_vcomp,(D).vcomp_id,(D).id_vcomp,(D).id_vcomp]
    rfl
  map_leftUnitor := by
    intro x y u
    change (D).vcomp ((W).eqToHom₂ _) _ = _
    erw [tr_eq w,(D).hcomp_id,(D).id_vcomp,(D).vcomp_id]
    rfl
  map_rightUnitor := by
    intro x y u
    change (D).vcomp ((W).eqToHom₂ _) _ = _
    erw [tr_eq w,(D).hcomp_id,(D).id_vcomp,(D).vcomp_id]
    rfl


/-- A homwise lift along word evaluation. The object map is prescribed. -/
private def liftAux {K : Bicategory} (I : Pseudofunctor K (D)) (j : K.Obj → List A.Obj)
    (e : I.mapObj = fun x => V (j x)) (h : Local I) :
    { J : Pseudofunctor K (B) // J.mapObj = j ∧ Local J ∧
      ∀ {x y : K.Obj} {a b : K.Hom x y} (u : K.Hom2 a b), (J.mapHom2 u).val = (I.mapHom2 u).val } := by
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
    refine ⟨J,rfl,?_,fun _ => rfl⟩
    intro x y
    refine ⟨(h x y).1,?_⟩
    intro p
    obtain ⟨m,⟨u⟩⟩ := (h x y).2 p
    exact ⟨m,⟨⟨u.hom,u.inv,u.inv_hom,u.hom_inv⟩⟩⟩

def model := wordCrans4Tas w (id : A.Obj → A.Obj)

private def singleData :=
  liftAux w (inclusion w) (fun x => [x])
    (funext (fun x => (single_eval (A:=A) x).symm)) (inclusion_local w)

def singleton : Pseudofunctor A.homBicat (model w).homBicat := (singleData w).val

theorem singleton_obj (x : A.Obj) : (singleton w).mapObj x = [x] :=
  congrFun (singleData w).property.1 x
theorem singleton_local : Local (singleton w) := (singleData w).property.2.1
theorem singleton_sign {x y : A.Obj} {a b : A.Hom x y} (u : A.Hom2 a b) :
    ((singleton w).mapHom2 u).val = (F.mapHom2 u).1 :=
  ((singleData w).property.2.2 u).trans (lift_val F u)



/-- A strict isomorphism in the underlying category of objects and arrows. -/
structure ObjectIso (K : Bicategory) (x y : K.Obj) where
  to : K.Hom x y
  back : K.Hom y x
  left : K.comp₁ back to = K.id₁ x
  right : K.comp₁ to back = K.id₁ y

private def byEval {x y : A.Obj} (h : x = y) :
    ObjectIso (D) x y := by
  cases h
  exact ⟨one F x,one F x,one_l w (one F x),one_l w (one F x)⟩

def wordIso (a b : List A.Obj) (h : V a = V b) : ObjectIso (model w).homBicat a b :=
  let e := byEval w h
  ⟨e.to,e.back,e.left,e.right⟩

/-- Chosen essential surjectivity at objects. -/
def cover (a : List A.Obj) :
    ObjectIso (model w).homBicat ((singleton w).mapObj (V a)) a :=
  wordIso w _ a ((congrArg (V) (singleton_obj w (V a))).trans (single_eval _))

def tensorIso (x y : A.Obj) :
    ObjectIso (model w).homBicat
      ((model w).tensor ((singleton w).mapObj x) ((singleton w).mapObj y))
      ((singleton w).mapObj (A.tensor x y)) := by
  apply wordIso
  change V (List.append ((singleton w).mapObj x) ((singleton w).mapObj y)) =
    V ((singleton w).mapObj (A.tensor x y))
  erw [singleton_obj,singleton_obj,singleton_obj,Word.read_append,single_eval,single_eval,single_eval]

def unitIso : ObjectIso (model w).homBicat (model w).unit ((singleton w).mapObj A.unit) := by
  apply wordIso
  rw [singleton_obj,single_eval]
  rfl

theorem word_local_and_onto :
    ∃ J : Pseudofunctor A.homBicat (wordCrans4Tas w (id : A.Obj → A.Obj)).homBicat,
      (∀ x, J.mapObj x = [x]) ∧ Local J ∧
      (∀ a : List A.Obj, Nonempty (ObjectIso (model w).homBicat (J.mapObj (V a)) a)) ∧
      (∀ x y, Nonempty (ObjectIso (model w).homBicat
        ((model w).tensor (J.mapObj x) (J.mapObj y)) (J.mapObj (A.tensor x y)))) ∧
      Nonempty (ObjectIso (model w).homBicat (model w).unit (J.mapObj A.unit)) :=
  ⟨singleton w,singleton_obj w,singleton_local w,fun a => ⟨cover w a⟩,
    fun x y => ⟨tensorIso w x y⟩,⟨unitIso w⟩⟩

theorem eval_local : Local (evalWord w) := by
  intro x y
  constructor
  · exact fun _ _ u => ⟨u,rfl,fun _ h => h⟩
  · exact fun p => ⟨p,⟨⟨ident p,ident p,Subtype.ext rfl,Subtype.ext rfl⟩⟩⟩

/-- A necessary data-level consequence for any proposed reverse functor with
evaluation as its object map. This is stronger than mere existence of lifts. -/
def backArrows (J : Pseudofunctor (model w).homBicat A.homBicat)
    (obj : J.mapObj = (V)) {x y : A.Obj} (p : Q F x y) : A.Hom x y :=
  let a := reidxQ (single_eval (A:=A) x).symm (single_eval (A:=A) y).symm p
  let u := J.mapHom (a : (model w).Hom [x] [y])
  A.reindex ((congrFun obj [x]).trans (single_eval _)).symm
    ((congrFun obj [y]).trans (single_eval _)) u



section
private abbrev M := target 2 (by decide)
private abbrev R : Read M := targetRead 2 (by decide)
private abbrev ok : Laws M R := targetLaws 2 (by decide) rfl
private abbrev x := generator 2 (by decide)
private abbrev u := M.R x x
private abbrev neg : M.Hom2 u u := ⟨true,rfl⟩

theorem four_word :
    Local (singleton ok) ∧
    (singleton ok).mapObj x = [x] ∧
    (singleton ok).mapHom2 neg ≠ (singleton ok).mapHom2 (M.id₂ u) ∧
    Nonempty (ObjectIso (model ok).homBicat [x,x,x,x] []) ∧
    ([x,x,x,x] : List M.Obj) ≠ [] := by
  refine ⟨singleton_local ok,singleton_obj ok x,?_,⟨wordIso ok _ _ rfl⟩,by simp⟩
  intro e
  have g := (singleton_sign ok neg).symm.trans
    ((congrArg Subtype.val e).trans (singleton_sign ok (M.id₂ u)))
  exact Bool.false_ne_true g.symm
end

#print axioms evalWord
#print axioms eval_local
#print axioms singleton
#print axioms singleton_sign
#print axioms singleton_local
#print axioms cover
#print axioms tensorIso
#print axioms unitIso
#print axioms word_local_and_onto
#print axioms four_word
end TriDHTT.CransPowers.Coherent.WordBridge

