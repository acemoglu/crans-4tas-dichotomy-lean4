import WeakFrames
namespace TriDHTT.CransPowers.Adjoint.Transport.Frames
open Replace
set_option autoImplicit false
variable {B C : Bicategory}

abbrev Bin (B : Bicategory) := Pseudofunctor (B.prod B) B
abbrev mul (T : Bin B) (a b : B.Obj) := T.mapObj (a,b)
abbrev act (T : Bin B) {a b c d : B.Obj} (p : B.Hom a b) (q : B.Hom c d) :=
  T.mapHom (a := (a,c)) (b := (b,d)) (p,q)

def parallel (K : Bin C) {x y z w : C.Obj} {p q : C.Hom x y} {u v : C.Hom z w}
    (h : C.Iso2 p q) (k : C.Iso2 u v) : C.Iso2 (act K p u) (act K q v) :=
  send K (x := (x,z)) (y := (y,w)) (f := (p,u)) (g := (q,v))
    ⟨(h.hom,k.hom),(h.inv,k.inv),Prod.ext h.inv_hom k.inv_hom,Prod.ext h.hom_inv k.hom_inv⟩

def together (K : Bin C) {x y z a b c : C.Obj}
    (g : C.Hom y z) (f : C.Hom x y) (u : C.Hom b c) (v : C.Hom a b) :
    C.Iso2 (C.comp₁ (act K g u) (act K f v)) (act K (C.comp₁ g f) (C.comp₁ u v)) :=
  comp K (x := (x,a)) (y := (y,b)) (z := (z,c)) (g,u) (f,v)

abbrev Compare (T : Bin B) (K : Bin C) (F : Pseudofunctor B C) :=
  PseudonaturalAdjointEquiv (K.comp (F.prod F)) (F.comp T)

variable {T : Bin B} {K : Bin C} {F : Pseudofunctor B C} (χ : Compare T K F)
    {a b c d : B.Obj} {x y z w : C.Obj}

abbrev joiner (a b : B.Obj) := χ.toFun.app (a,b)

def tensorNat (p : B.Hom a b) (q : B.Hom c d) :
    C.Iso2 (C.comp₁ (joiner χ b d) (act K (F.mapHom p) (F.mapHom q)))
      (C.comp₁ (F.mapHom (act T p q)) (joiner χ a c)) :=
  naturalIso χ.toFun (a := (a,c)) (b := (b,d)) (p,q)

def comparisonAt {i j : C.Obj} (u : C.Hom i (F.mapObj a)) (v : C.Hom j (F.mapObj c))
    (p : B.Hom a b) (q : B.Hom c d) :
    C.Iso2 (C.comp₁ (F.mapHom (act T p q)) (C.comp₁ (joiner χ a c) (act K u v)))
      (C.comp₁ (joiner χ b d) (act K (C.comp₁ (F.mapHom p) u) (C.comp₁ (F.mapHom q) v))) :=
  chain (flip (C.assoc _ _ _)) (chain (preI (flip (tensorNat χ p q)) _)
    (chain (C.assoc _ _ _) (postI _ (together K _ _ _ _))))

section Strict
variable {S : Strict2Cat}
variable {L : Bin (Bicategory.ofStrict2Cat S)} {P : Pseudofunctor B (Bicategory.ofStrict2Cat S)} (t : Compare T L P)
    {i j k l : (Bicategory.ofStrict2Cat S).Obj}

def fuse (a : Frame P i) (b : Frame P j) : Frame P (mul L i j) where
  obj := mul T a.obj b.obj
  arr := (Bicategory.ofStrict2Cat S).comp₁ (joiner t a.obj b.obj) (act L a.arr b.arr)
  adj := BicatAdjEquiv.s2Comp (S := S) (point t (a.obj,b.obj))
    (mapAdj L (pair a.adj b.adj))

def fork {a : Frame P i} {b : Frame P j} {c : Frame P k} {d : Frame P l}
    {p : B.Hom a.obj b.obj} {q : B.Hom c.obj d.obj}
    {u : (Bicategory.ofStrict2Cat S).Hom i j} {v : (Bicategory.ofStrict2Cat S).Hom k l}
    (h : Shows a b p u) (m : Shows c d q v) :
    Shows (fuse t a c) (fuse t b d) (act T p q) (act L u v) :=
  chain ((Bicategory.ofStrict2Cat S).assoc _ _ _) (chain (postI _ (chain (together L b.arr u d.arr v)
    (parallel L h m))) (flip (comparisonAt t a.arr c.arr p q)))

variable (E : Biequivalence B (Bicategory.ofStrict2Cat S)) (e : Compare T L E.toFun)
    (r : Crossing T)
abbrev transfer := conjugate (S := S) T L E e r

def upgrades (a : Frame E.toFun i) (b : Frame E.toFun j) :
    (Bicategory.ofStrict2Cat S).Iso2 ((Bicategory.ofStrict2Cat S).comp₁ (E.toFun.mapHom (act T (lift E a) (lift E b)))
      (fuse e (base E i) (base E j)).arr) (fuse e a b).arr :=
  chain (comparisonAt e _ _ _ _) (postI _ (parallel L (cover E a) (cover E b)))

abbrev cross {H : Bicategory} {Q : Bin H} (s : Crossing Q) (x y : H.Obj) := s.toFun.app (x,y)

def onBase (i j : (Bicategory.ofStrict2Cat S).Obj) :
    Shows (fuse e (base E i) (base E j)) (fuse e (base E j) (base E i))
      (cross r (E.invFun.mapObj i) (E.invFun.mapObj j)) (cross (transfer E e r) i j) := by
  let t := join (capAdj L E).symm (pre e (E.invFun.prod E.invFun))
  let a := point t (j,i)
  let h : (Bicategory.ofStrict2Cat S).Iso2 ((Bicategory.ofStrict2Cat S).comp₁ (t.toFun.app (j,i)) a.inv) ((Bicategory.ofStrict2Cat S).id₁ _) :=
    ⟨_,_,a.counit_inv_hom,a.counit_hom_inv⟩
  exact contract h ((Bicategory.ofStrict2Cat S).comp₁ (E.toFun.mapHom (cross r (E.invFun.mapObj i) (E.invFun.mapObj j)))
    (t.toFun.app (i,j)))

def onFrames (a : Frame E.toFun i) (b : Frame E.toFun j) :
    Shows (fuse e a b) (fuse e b a) (cross r a.obj b.obj) (cross (transfer E e r) i j) := by
  let s := act T (lift E a) (lift E b)
  let t := act T (lift E b) (lift E a)
  let p := cross r (base E i).obj (base E j).obj
  let q := cross r a.obj b.obj
  have n : B.Iso2 (B.comp₁ q s) (B.comp₁ t p) :=
    naturalIso r.toFun (a := ((base E i).obj,(base E j).obj))
      (b := (a.obj,b.obj)) (lift E a,lift E b)
  let v := chain (comp E.toFun t p) (chain (send E.toFun (flip n)) (flip (comp E.toFun q s)))
  exact chain (preI (flip (upgrades E e b a)) _) (chain ((Bicategory.ofStrict2Cat S).assoc _ _ _)
    (chain (postI _ (onBase E e r i j)) (chain (flip ((Bicategory.ofStrict2Cat S).assoc _ _ _))
      (chain (preI v _) (chain ((Bicategory.ofStrict2Cat S).assoc _ _ _) (postI _ (upgrades E e a b)))))))

#print axioms fork
#print axioms onBase
#print axioms onFrames
end Strict
end TriDHTT.CransPowers.Adjoint.Transport.Frames
