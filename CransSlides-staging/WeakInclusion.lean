import WeakEvaluation
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

theorem pair (a b : A.Obj) : foldObj A ([a] ++ [b]) = foldObj A [A.tensor a b] :=
  by rw [foldObj_append,sing,sing,sing]
abbrev tensor (a b : A.Obj) : Hom1 A ([a] ++ [b]) [A.tensor a b] := lift (A.eqToHom₁ (pair a b))
abbrev tensorInv (a b : A.Obj) : Hom1 A [A.tensor a b] ([a] ++ [b]) := lift (A.eqToHom₁ (pair a b).symm)
abbrev unit (A : Braided) : Hom1 A [] [A.unit] := lift (A.eqToHom₁ (sing A.unit).symm)
abbrev unitInv (A : Braided) : Hom1 A [A.unit] [] := lift (A.eqToHom₁ (sing A.unit))

theorem cutT {p q : Hom1 A x ([a] ++ [b])} (v : A.Hom2 (eval A p) (eval A q)) :
    pack (freeHcomp (A.id₂ (eval A (tensor a b))) v) = pack v :=
  cutL _ _ (value _) (cleanL _ _) (cleanL _ _) _
theorem cutS {p q : Hom1 A [A.tensor a b] x} (v : A.Hom2 (eval A p) (eval A q)) :
    pack (freeHcomp v (A.id₂ (eval A (tensor a b)))) = pack v :=
  cutR _ _ (value _) (cleanR _ _) (cleanR _ _) _

def Short (p : Hom1 A x y) := ∃ f, p = lift f
theorem shortL (x : List A.Obj) (f : A.Hom a b) : Short (whiskerL1 A x (j f)) := by
  unfold j lift
  rw [whiskerL1,braid_whiskerL_id,whiskerL1_id]
  exact ⟨_,rfl⟩
theorem shortR (f : A.Hom a b) (x : List A.Obj) : Short (whiskerR1 A (j f) x) := by
  unfold j lift
  rw [whiskerR1,braid_whiskerR_id,whiskerR1_id]
  exact ⟨_,rfl⟩
theorem quickL {p : Hom1 A y z} {q : Hom1 A x y} (h : Short p) : Clean p q := by
  obtain ⟨_,rfl⟩ := h
  exact cleanL _ _
theorem quickR {p : Hom1 A y z} {q : Hom1 A x y} (h : Short q) : Clean p q := by
  obtain ⟨_,rfl⟩ := h
  exact cleanR _ _

theorem cleanValue {p : Hom1 A y z} {q : Hom1 A x y} (h : Clean p q) :
    eval A (comp1 A p q) = A.comp₁ (eval A p) (eval A q) := by obtain ⟨e,_⟩ := h; exact e

theorem sameArrow {u v : A.Hom a b} (h : I u = I v) : u = v := by
  have k : I v (.of (A.id₂ u)) := h ▸ (show I u (.of _) from rfl)
  change Box.of (A := A) (A.id₂ u) = Box.of (A.id₂ v) at k
  cases k; rfl

theorem nameJ (f : A.Hom a b) : I (eval A (j f)) = I f := by rw [ej,reI]
theorem nameL (a : A.Obj) (v : A.Hom b c) :
    I (eval A (whiskerL1 A [a] (j v))) = I (A.whiskerL a v) := by
  rw [eval_whiskerL,reI,← L_I,nameJ,sing,L_I]
theorem nameR (u : A.Hom a b) (c : A.Obj) :
    I (eval A (whiskerR1 A (j u) [c])) = I (A.whiskerR u c) := by
  rw [eval_whiskerR,reI,ej]
  suffices ∀ {a' b' c' : A.Obj} (h : a = a') (k : b = b') (s : c' = c),
      I (A.whiskerR (reidxA A h k u) c') = I (A.whiskerR u c) from this _ _ (sing _)
  intro _ _ _ h k s; cases h; cases k; cases s; rfl

end Include

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

theorem over {f : A.Hom a b} (e : b = c) : I (A.comp₁ (A.eqToHom₁ e) f) = I f :=
  (hh _ _).symm.trans ((ph _ _).symm.trans (hl e _))
theorem under {f : A.Hom a b} (e : c = a) : I (A.comp₁ f (A.eqToHom₁ e)) = I f :=
  (hh _ _).symm.trans ((ph _ _).symm.trans (hr _ e))

theorem leftEq (a : A.Obj) (v : A.Hom b c) :
    eval A (comp1 A (tensor a c) (whiskerL1 A [a] (j v))) =
    eval A (comp1 A (j (A.whiskerL a v)) (tensor a b)) := by
  apply sameArrow
  rw [cleanValue (cleanL _ _),cleanValue (cleanR _ _)]
  rw [value,value,over,under,nameJ,nameL]
theorem rightEq (u : A.Hom a b) (c : A.Obj) :
    eval A (comp1 A (tensor b c) (whiskerR1 A (j u) [c])) =
    eval A (comp1 A (j (A.whiskerR u c)) (tensor a c)) := by
  apply sameArrow
  rw [cleanValue (cleanL _ _),cleanValue (cleanR _ _)]
  rw [value,value,over,under,nameJ,nameR]

abbrev l (a : A.Obj) (v : A.Hom b c) := iso (isoA_eq A (leftEq a v))
abbrev r (u : A.Hom a b) (c : A.Obj) := iso (isoA_eq A (rightEq u c))

theorem braidName (a b : A.Obj) :
    A.comp₁ (eval A (tensor b a)) (braid [a] [b]).dst =
    eval A (comp1 A (j (A.R a b)) (tensor a b)) := by
  apply sameArrow
  rw [cleanValue (cleanR _ _)]
  unfold tensor
  rw [value,value,over,under,nameJ,dest,sing,sing]

def bridge (a b : A.Obj) : IsoA A
    (eval A (comp1 A (tensor b a) (freeR A [a] [b])))
    (eval A (comp1 A (j (A.R a b)) (tensor a b))) :=
  isoA_trans A (isoA_eq A (cleanValue (cleanL _ _)))
    (isoA_trans A (isoA_whiskerL₁ A (eval A (tensor b a)) (evalR_iso [a] [b]))
      (isoA_eq A (braidName a b)))
abbrev cmp (a b : A.Obj) := iso (bridge a b)
theorem cmpImage (a b : A.Obj) :
    pack (A := A) (cmp a b).hom = face (braid [a] [b]) := by
  change pack (A := A) (bridge a b).hom = _
  unfold bridge tensor
  erw [eql,eqr,value]
  exact hl _ _

#print axioms cmp
#print axioms cmpImage

end Include

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

structure PathView (p : Hom1 A x y) where
  arr : A.Hom (foldObj A x) (foldObj A y)
  flat : PathArrow arr
  cell : IsoA A (eval A p) arr

def viewLift (e : foldObj A x = foldObj A y) :
    PathView (lift (A := A) (i := x) (j := y) (A.eqToHom₁ e)) :=
  ⟨_,pathEq _,isoA_eq A (value _)⟩
def viewId (x : List A.Obj) : PathView (id1 A x) := ⟨_,pathId _,isoA_id A _⟩
def viewCast (e : x = y) : PathView ((core A).eqToHom₁ e) := by
  cases e; exact viewId _
def viewComp {p : Hom1 A y z} {q : Hom1 A x y} (P : PathView p) (Q : PathView q) :
    PathView (comp1 A p q) :=
  ⟨_,pathComp P.flat Q.flat,isoA_trans A (eval_comp A p q) (pairIso P.cell Q.cell)⟩

theorem pathShift {a' b' : A.Obj} (h : a = a') (k : b = b') {p : A.Hom a b}
    (e : PathArrow p) : PathArrow (reidxA A h k p) := by cases h; cases k; exact e

def viewL (x : List A.Obj) {p : Hom1 A y z} (P : PathView p) : PathView (whiskerL1 A x p) :=
  ⟨_,pathShift _ _ (pathL _ P.flat),isoA_trans A (isoA_eq A (eval_whiskerL A x p))
    (isoA_reidx A _ _ (isoA_whiskerL2 A _ P.cell))⟩
def viewR {p : Hom1 A y z} (P : PathView p) (x : List A.Obj) : PathView (whiskerR1 A p x) :=
  ⟨_,pathShift _ _ (pathR P.flat _),isoA_trans A (isoA_eq A (eval_whiskerR A p x))
    (isoA_reidx A _ _ (isoA_whiskerR2 A P.cell _))⟩

def pathCmp {p q : Hom1 A x y} (P : PathView p) (Q : PathView q) : (B A).Iso2 p q :=
  iso (isoA_trans A P.cell (isoA_trans A (asIso (pathIso P.flat Q.flat)) (isoA_symm A Q.cell)))

#print axioms pathCmp

end Include

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

abbrev leftCell (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') :
    (braided A).homBicat.Iso2
      ((braided A).comp₁ (tensor x y') ((braided A).whiskerL ((J A).mapObj x) ((J A).mapHom v)))
      ((braided A).comp₁ ((J A).mapHom (A.whiskerL x v)) (tensor x y)) := l x v
abbrev rightCell {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj) :
    (braided A).homBicat.Iso2
      ((braided A).comp₁ (tensor x' y) ((braided A).whiskerR ((J A).mapHom u) ((J A).mapObj y)))
      ((braided A).comp₁ ((J A).mapHom (A.whiskerR u y)) (tensor x y)) := r u y
abbrev braidCmp (x y : A.Obj) :
    (braided A).homBicat.Iso2
      ((braided A).comp₁ (tensor y x) ((braided A).R ((J A).mapObj x) ((J A).mapObj y)))
      ((braided A).comp₁ ((J A).mapHom (A.R x y)) (tensor x y)) := cmp x y

theorem lFlat (a : A.Obj) (v : A.Hom b c) : Plain (A := A) (leftCell a v).hom := plainEq _
theorem rFlat (u : A.Hom a b) (c : A.Obj) : Plain (A := A) (rightCell u c).hom := plainEq _

theorem leftFlat {p q : Hom1 A x y} {u : A.Hom2 (eval A p) (eval A q)} (i : List A.Obj)
    (h : Plain u) : Plain (freeWhiskerL2 i u) := by
  obtain ⟨d,rfl⟩ := h
  refine plainAny (d := A.whiskerL (foldObj A i) (eval A p)) ((left _ _).trans ?_)
  exact (congrArg (L (foldObj A i)) (identity d)).trans (L_I _ _)
theorem rightFlat {p q : Hom1 A x y} {u : A.Hom2 (eval A p) (eval A q)} (i : List A.Obj)
    (h : Plain u) : Plain (freeWhiskerR2 u i) := by
  obtain ⟨d,rfl⟩ := h
  refine plainAny (d := A.whiskerR (eval A p) (foldObj A i)) ((imageR i _).trans ?_)
  suffices ∀ {f g : A.Hom (foldObj A x) (foldObj A y)} (e : f = g),
      pack (A.whiskerR2 (A.eqToHom₂ e) (foldObj A i)) = I (A.whiskerR f (foldObj A i)) from this d
  intro f g e; cases e; exact congrArg (pack (A := A)) (A.G.whiskerR₃_id _ _)

macro "incl_flat" : tactic =>
  `(tactic| (repeat' first
    | apply lFlat
    | apply rFlat
    | apply plainB
    | apply plainJ
    | apply plainId
    | apply jiPlain
    | apply jcPlain
    | apply plainEq
    | apply leftFlat
    | apply rightFlat
    | apply plainF
    | apply cleanL
    | apply cleanR
    | apply clean_idL
    | apply clean_idR
    | apply clean_end
    | apply clean_post
    | apply clean_pre
    | exact quickL (shortL _ _)
    | exact quickL (shortR _ _)
    | exact quickR (shortL _ _)
    | exact quickR (shortR _ _)
    | apply plainV))

theorem idL (x y : A.Obj) :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.eqToHom₂ (A.G.whiskerL₂_id x y))) (tensor x y))
      ((braided A).vcomp (leftCell x (A.id₁ y)).hom
        ((braided A).whiskerL₁ (tensor x y)
          ((braided A).vcomp ((braided A).whiskerL2 ((J A).mapObj x) ((J A).mapIdHom y))
            ((braided A).eqToHom₂ ((braided A).G.whiskerL₂_id ((J A).mapObj x) ((J A).mapObj y)).symm)))) =
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapIdHom (A.tensor x y)) (tensor x y))
      ((braided A).eqToHom₂ (((braided A).hom2Cat.comp₁_id _).trans ((braided A).hom2Cat.id_comp₁ _).symm)) := by
  apply Plain.eq (A := A) <;> incl_flat
#print axioms idL

theorem idR (x y : A.Obj) :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.eqToHom₂ (A.G.whiskerR₂_id x y))) (tensor x y))
      ((braided A).vcomp (rightCell (A.id₁ x) y).hom
        ((braided A).whiskerL₁ (tensor x y)
          ((braided A).vcomp ((braided A).whiskerR2 ((J A).mapIdHom x) ((J A).mapObj y))
            ((braided A).eqToHom₂ ((braided A).G.whiskerR₂_id ((J A).mapObj x) ((J A).mapObj y)).symm)))) =
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapIdHom (A.tensor x y)) (tensor x y))
      ((braided A).eqToHom₂ (((braided A).hom2Cat.comp₁_id _).trans ((braided A).hom2Cat.id_comp₁ _).symm)) := by
  apply Plain.eq (A := A) <;> incl_flat
#print axioms idR

theorem compL (x : A.Obj) {a b d : A.Obj} (g : A.Hom b d) (f : A.Hom a b) :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.eqToHom₂ (A.G.whiskerL₂_comp x g f))) (tensor x a))
      ((braided A).vcomp (leftCell x (A.comp₁ g f)).hom
        ((braided A).vcomp ((braided A).whiskerL₁ (tensor x d) ((braided A).whiskerL2 ((J A).mapObj x) ((J A).mapCompHom g f)))
          ((braided A).whiskerL₁ (tensor x d) ((braided A).eqToHom₂ ((braided A).G.whiskerL₂_comp ((J A).mapObj x) ((J A).mapHom g) ((J A).mapHom f)).symm)))) =
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.whiskerL x g) (A.whiskerL x f)) (tensor x a))
      ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
        ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.whiskerL x g)) (leftCell x f).hom)
          ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
            ((braided A).vcomp ((braided A).whiskerR₁ (leftCell x g).hom ((braided A).whiskerL ((J A).mapObj x) ((J A).mapHom f)))
              ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm))))) := by
  apply Plain.eq (A := A) <;> incl_flat
#print axioms compL

theorem compR_start {a b d : A.Obj} (g : A.Hom b d) (f : A.Hom a b) (x : A.Obj) :
    Plain (A := A) ((braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.eqToHom₂ (A.G.whiskerR₂_comp g f x))) (tensor a x))
      ((braided A).vcomp (rightCell (A.comp₁ g f) x).hom
        ((braided A).vcomp ((braided A).whiskerL₁ (tensor d x) ((braided A).whiskerR2 ((J A).mapCompHom g f) ((J A).mapObj x)))
          ((braided A).whiskerL₁ (tensor d x) ((braided A).eqToHom₂ ((braided A).G.whiskerR₂_comp ((J A).mapHom g) ((J A).mapHom f) ((J A).mapObj x)).symm))))) := by
  apply plainV <;> incl_flat

theorem compR {a b d : A.Obj} (g : A.Hom b d) (f : A.Hom a b) (x : A.Obj) :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.eqToHom₂ (A.G.whiskerR₂_comp g f x))) (tensor a x))
      ((braided A).vcomp (rightCell (A.comp₁ g f) x).hom
        ((braided A).vcomp ((braided A).whiskerL₁ (tensor d x) ((braided A).whiskerR2 ((J A).mapCompHom g f) ((J A).mapObj x)))
          ((braided A).whiskerL₁ (tensor d x) ((braided A).eqToHom₂ ((braided A).G.whiskerR₂_comp ((J A).mapHom g) ((J A).mapHom f) ((J A).mapObj x)).symm)))) =
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.whiskerR g x) (A.whiskerR f x)) (tensor a x))
      ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
        ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.whiskerR g x)) (rightCell f x).hom)
          ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
            ((braided A).vcomp ((braided A).whiskerR₁ (rightCell g x).hom ((braided A).whiskerR ((J A).mapHom f) ((J A).mapObj x)))
              ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm))))) := by
  apply Plain.eq (compR_start g f x)
  apply plainV <;> incl_flat
#print axioms compR

end Include

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

theorem jl {u v : A.Hom a b} (t : A.Hom2 u v) (c : A.Obj) :
    pack (freeWhiskerL2 [c] (j₂ t)) = pack (A.whiskerL2 c t) := by
  rw [left,image_j,sing,pl]
theorem jr {u v : A.Hom a b} (t : A.Hom2 u v) (c : A.Obj) :
    pack (freeWhiskerR2 (j₂ t) [c]) = pack (A.whiskerR2 t c) := by
  rw [Cubical.right,image_j,← TensorRight.pr,sing]
theorem cellsL (x : A.Obj) {y y' : A.Obj} {v₁ v₂ : A.Hom y y'} (α : A.Hom2 v₁ v₂) :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.whiskerL2 x α)) (tensor x y)) (leftCell x v₁).hom =
      (braided A).vcomp (leftCell x v₂).hom ((braided A).whiskerL₁ (tensor x y') ((braided A).whiskerL2 ((J A).mapObj x) ((J A).mapHom2 α))) := by
  apply inj (A := A)
  exact (eraseR _ (lFlat _ _)).trans ((cutS _).trans ((image_j _).trans
    ((jl α x).symm.trans ((cutT _).symm.trans (eraseL (lFlat x v₂) (freeHcomp (A.id₂ (eval A (tensor x y'))) (freeWhiskerL2 [x] (j₂ α)))).symm))))
theorem cellsR {x x' : A.Obj} {u₁ u₂ : A.Hom x x'} (β : A.Hom2 u₁ u₂) (y : A.Obj) :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.whiskerR2 β y)) (tensor x y)) (rightCell u₁ y).hom =
      (braided A).vcomp (rightCell u₂ y).hom ((braided A).whiskerL₁ (tensor x' y) ((braided A).whiskerR2 ((J A).mapHom2 β) ((J A).mapObj y))) := by
  apply inj (A := A)
  exact (eraseR _ (rFlat _ _)).trans ((cutS _).trans ((image_j _).trans
    ((jr β y).symm.trans ((cutT _).symm.trans (eraseL (rFlat u₂ y) (freeHcomp (A.id₂ (eval A (tensor x' y))) (freeWhiskerR2 (j₂ β) [y]))).symm))))

theorem readInter (u : A.Hom a b) (v : A.Hom c d) :
    pack (freeInter (j u) (j v)) = pack (A.inter u v) := by
  rw [inter]
  refine (eraseL (plainInv _ (quickL (shortL _ _))) _).trans ?_
  refine (eraseR _ (quickL (shortR _ _))).trans ((readCross _ _).trans ?_)
  rw [ej,ej]
  suffices ∀ {a' b' c' d' : A.Obj} (h : a = a') (k : b = b') (m : c = c') (n : d = d'),
      pack (A.inter (reidxA A h k u) (reidxA A m n v)) = pack (A.inter u v) from this _ _ _ _
  intro _ _ _ _ h k m n; cases h; cases k; cases m; cases n; rfl

#print axioms cellsL
#print axioms cellsR
#print axioms readInter

end Include

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

theorem pushJ {p q : Hom1 A x [a]} {u : A.Hom2 (eval A p) (eval A q)}
    (v : A.Hom a b) (h : Plain u) :
    Plain (freeHcomp (A.id₂ (eval A (j v))) u) :=
  plainF (cleanL _ _) (cleanL _ _) (plainId _) h

theorem pushShort {p q : Hom1 A y z} {u : A.Hom2 (eval A p) (eval A q)}
    {v : Hom1 A x y} (h : Plain u) (k : Short v) :
    Plain (freeHcomp u (A.id₂ (eval A v))) :=
  plainF (quickR k) (quickR k) h (plainId _)

theorem pushT {p q : Hom1 A [A.tensor a b] x} {u : A.Hom2 (eval A p) (eval A q)}
    (h : Plain u) : Plain (freeHcomp u (A.id₂ (eval A (tensor a b)))) :=
  plainF (cleanR _ _) (cleanR _ _) h (plainId _)

theorem swap {x x' y y' : A.Obj} (u : A.Hom x x') (v : A.Hom y y') :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.inter u v)) (tensor x y))
      ((braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.whiskerR u y') (A.whiskerL x v)) (tensor x y))
        ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
          ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.whiskerR u y')) (leftCell x v).hom)
            ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
              ((braided A).vcomp ((braided A).whiskerR₁ (rightCell u y').hom ((braided A).whiskerL ((J A).mapObj x) ((J A).mapHom v)))
                ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)))))) =
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.whiskerL x' v) (A.whiskerR u y)) (tensor x y))
      ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
        ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.whiskerL x' v)) (rightCell u y).hom)
          ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
            ((braided A).vcomp ((braided A).whiskerR₁ (leftCell x' v).hom ((braided A).whiskerR ((J A).mapHom u) ((J A).mapObj y)))
              ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
                ((braided A).whiskerL₁ (tensor x' y') ((braided A).inter ((J A).mapHom u) ((J A).mapHom v)))))))) := by
  apply inj (A := A)
  refine (eraseR _ (plainV (pushT (jcPlain _ _)) (plainV (plainB _)
    (plainV (pushJ _ (lFlat _ _)) (plainV (plainB _)
      (plainV (pushShort (rFlat _ _) (shortL _ _)) (plainB _))))))).trans ?_
  refine (cutS _).trans ((image_j _).trans ?_)
  refine Eq.trans ?_ (eraseL (pushT (jcPlain _ _)) _).symm
  refine Eq.trans ?_ (eraseL (plainB _) _).symm
  refine Eq.trans ?_ (eraseL (pushJ _ (rFlat _ _)) _).symm
  refine Eq.trans ?_ (eraseL (plainB _) _).symm
  refine Eq.trans ?_ (eraseL (pushShort (lFlat _ _) (shortR _ _)) _).symm
  refine Eq.trans ?_ (eraseL (plainB _) _).symm
  exact (readInter u v).symm.trans (cutT _).symm
#print axioms swap

end Include

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

theorem faceClean {q : Hom1 A y z} {p : Hom1 A x y}
    (Q : Chart q) (P : Chart p) (h : Clean q p) :
    face (join Q P) = H (face Q) (face P) :=
  (eraseR _ h).trans (ph _ _)

theorem front (a b : A.Obj) {p : Hom1 A x ([a] ++ [b])} (h : Short p) :
    pack (freeHcomp (braidCmp a b).hom (A.id₂ (eval A p))) =
    face (join (braid [a] [b]) (base p)) := by
  refine (clearH (quickR h) (quickR h) _ _).trans ?_
  rw [faceClean _ _ (quickR h)]
  exact congrArg (fun u => H u (I (eval A p))) (cmpImage a b)

theorem rear (a b : A.Obj) {p : Hom1 A ([b] ++ [a]) x} (h : Short p)
    (v : A.Hom (A.tensor b a) c) (k : I (eval A p) = I v) :
    pack (freeHcomp (A.id₂ (eval A (j v))) (braidCmp a b).hom) =
    face (join (base p) (braid [a] [b])) := by
  refine (clearH (cleanL _ _) (cleanL _ _) _ _).trans ?_
  rw [faceClean _ _ (quickL h)]
  change H (I (eval A (j v))) _ = H (I (eval A p)) _
  rw [k,nameJ]
  exact congrArg (H (I v)) (cmpImage _ _)

theorem single₁ (u : A.Hom a b) (c : A.Obj) :
    pack (A := A) (A.move₁ (eval A (j u)) (foldObj A [c])).hom =
      pack (A := A) (A.move₁ u c).hom := by
  rw [ej,sing c]
  suffices ∀ {x y : A.Obj} (p : a = x) (q : b = y),
      pack (A := A) (A.move₁ (reidxA A p q u) c).hom = pack (A := A) (A.move₁ u c).hom from this _ _
  intro _ _ p q; cases p; cases q; rfl
theorem single₂ (a : A.Obj) (v : A.Hom b c) :
    pack (A := A) (A.move₂ (foldObj A [a]) (eval A (j v))).hom =
      pack (A := A) (A.move₂ a v).hom := by
  rw [ej,sing]
  suffices ∀ {x y : A.Obj} (p : b = x) (q : c = y),
      pack (A := A) (A.move₂ a (reidxA A p q v)).hom = pack (A := A) (A.move₂ a v).hom from this _ _
  intro _ _ p q; cases p; cases q; rfl

end Include

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

theorem ends {p : Hom1 A y z} {q : Hom1 A x y} {t : Hom1 A w x}
    (h : Short q) : Clean (comp1 A p q) t := by
  obtain ⟨_,rfl⟩ := h
  exact clean_end _ _ _

theorem b_move₁ {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj) :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.move₁ u y).hom) (tensor x y))
      ((braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.R x' y) (A.whiskerR u y)) (tensor x y))
        ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
          ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.R x' y)) (rightCell u y).hom)
            ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
              ((braided A).vcomp ((braided A).whiskerR₁ (braidCmp x' y).hom ((braided A).whiskerR ((J A).mapHom u) ((J A).mapObj y)))
                ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)))))) =
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.whiskerL y u) (A.R x y)) (tensor x y))
      ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
        ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.whiskerL y u)) (braidCmp x y).hom)
          ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
            ((braided A).vcomp ((braided A).whiskerR₁ (leftCell y u).hom ((braided A).R ((J A).mapObj x) ((J A).mapObj y)))
              ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
                ((braided A).whiskerL₁ (tensor y x') ((braided A).move₁ ((J A).mapHom u) ((J A).mapObj y)).hom)))))) := by
  apply inj (A := A)
  refine (pv _ _).trans ?_
  refine (both ((cutS _).trans (image_j _)) ((eraseL (pushT (jcPlain _ _)) _).trans
    ((eraseL (plainB _) _).trans ((eraseL (pushJ _ (rFlat u y)) _).trans
      ((eraseL (plainB _) _).trans ((eraseR _ (plainB _)).trans
        (front x' y (shortR u [y])))))))).trans ?_
  refine Eq.trans ?_ (eraseL (pushT (jcPlain _ _)) _).symm
  refine Eq.trans ?_ (eraseL (plainB _) _).symm
  refine Eq.trans ?_ (pv _ _).symm
  refine Eq.trans ?_ (both (rear x y (shortL [y] u) (A.whiskerL y u) (nameL y u)) ((eraseL (plainB _) _).trans
    ((eraseL (plainF (ends (shortL [y] u)) (clean_end _ _ _) (lFlat y u) (plainId _)) _).trans
      ((eraseL (plainB _) _).trans (cutT _))))).symm
  have h := (step₁ (j u) [y]).square
  unfold Square at h
  rw [single₁ u y] at h
  exact h.symm

#print axioms b_move₁

theorem b_move₂ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y') :
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapHom2 (A.move₂ x v).hom) (tensor x y))
      ((braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.R x y') (A.whiskerL x v)) (tensor x y))
        ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
          ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.R x y')) (leftCell x v).hom)
            ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
              ((braided A).vcomp ((braided A).whiskerR₁ (braidCmp x y').hom ((braided A).whiskerL ((J A).mapObj x) ((J A).mapHom v)))
                ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)))))) =
    (braided A).vcomp ((braided A).whiskerR₁ ((J A).mapCompHom (A.whiskerR v x) (A.R x y)) (tensor x y))
      ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
        ((braided A).vcomp ((braided A).whiskerL₁ ((J A).mapHom (A.whiskerR v x)) (braidCmp x y).hom)
          ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _))
            ((braided A).vcomp ((braided A).whiskerR₁ (rightCell v x).hom ((braided A).R ((J A).mapObj x) ((J A).mapObj y)))
              ((braided A).vcomp ((braided A).eqToHom₂ ((braided A).hom2Cat.assoc₁ _ _ _).symm)
                ((braided A).whiskerL₁ (tensor y' x) ((braided A).move₂ ((J A).mapObj x) ((J A).mapHom v)).hom)))))) := by
  apply inj (A := A)
  refine (pv _ _).trans ?_
  refine (both ((cutS _).trans (image_j _)) ((eraseL (pushT (jcPlain _ _)) _).trans
    ((eraseL (plainB _) _).trans ((eraseL (pushJ _ (lFlat x v)) _).trans
      ((eraseL (plainB _) _).trans ((eraseR _ (plainB _)).trans
        (front x y' (shortL [x] v)))))))).trans ?_
  refine Eq.trans ?_ (eraseL (pushT (jcPlain _ _)) _).symm
  refine Eq.trans ?_ (eraseL (plainB _) _).symm
  refine Eq.trans ?_ (pv _ _).symm
  refine Eq.trans ?_ (both (rear x y (shortR v [x]) (A.whiskerR v x) (nameR v x)) ((eraseL (plainB _) _).trans
    ((eraseL (plainF (ends (shortR v [x])) (clean_end _ _ _) (rFlat v x) (plainId _)) _).trans
      ((eraseL (plainB _) _).trans (cutT _))))).symm
  have h := (step₂ (j v) [x]).square
  unfold Square at h
  rw [single₂ x v] at h
  exact h.symm

#print axioms b_move₂

end Include

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i k : List A.Obj}

namespace Include
variable {a b c d : A.Obj}

variable (A)

/-- The singleton inclusion carries its own tensor and braiding comparisons. -/
def inclusion : Comparison A (braided A) where
  homEquiv := underlyingBiequiv A
  t := tensor
  tInv := tensorInv
  tUnit _ _ := pathCmp (viewId _) (viewComp (viewLift _) (viewLift _))
  tCounit _ _ := pathCmp (viewComp (viewLift _) (viewLift _)) (viewId _)
  l x _ _ v := leftCell x v
  r := rightCell
  swap := swap
  cellsL := fun x {_ _ _ _} t => cellsL x t
  cellsR := cellsR
  idL := idL
  idR := idR
  compL := fun x {_ _ _} g f => compL x g f
  compR := compR
  e := unit A
  eInv := unitInv A
  eUnit := pathCmp (viewId _) (viewComp (viewLift _) (viewLift _))
  eCounit := pathCmp (viewComp (viewLift _) (viewLift _)) (viewId _)
  a _ _ _ := pathCmp (viewComp (viewLift _) (viewR (viewLift _) _))
    (viewComp (viewCast _) (viewComp (viewLift _) (viewComp (viewL _ (viewLift _)) (viewCast _))))
  lu _ := pathCmp (viewComp (viewLift _) (viewR (viewLift _) _)) (viewComp (viewCast _) (viewCast _))
  ru _ := pathCmp (viewComp (viewLift _) (viewL _ (viewLift _))) (viewComp (viewCast _) (viewCast _))
  b := braidCmp
  b_move₁ := b_move₁
  b_move₂ := fun x {_ _} v => b_move₂ x v

#print axioms inclusion

end Include

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
open Bridge FreeBraid Wire.Packed Cubical
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {w x y z i j k : List A.Obj}

/-- Both orientations of the repository's braided comparison, on the
same sharp object, with the same underlying two pseudofunctors. -/
structure TwoSided (D : Braided) (C : StandardCrans4Tas) where
  out : Comparison (weaken C.toBraidedGrayMonoid) D
  into : Comparison D (weaken C.toBraidedGrayMonoid)
  out_eq : out.F = into.inv
  into_eq : into.F = out.inv

def bothWays (A : Braided) : TwoSided A (sharp A) where
  out := evaluation A
  into := Include.inclusion A
  out_eq := rfl
  into_eq := rfl

def sharp_resolution (A : Braided) : Σ C : StandardCrans4Tas, TwoSided A C :=
  ⟨sharp A,bothWays A⟩

theorem two_sided_resolution (A : Braided) :
    ∃ C : StandardCrans4Tas, Nonempty (TwoSided A C) :=
  ⟨(sharp_resolution A).1, ⟨(sharp_resolution A).2⟩⟩


#print axioms sharp_resolution

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Slide
