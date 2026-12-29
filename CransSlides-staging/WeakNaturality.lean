import WeakComposite

/-! Naturality in two simultaneous top cells for the composite tensor square. -/
namespace TriDHTT.CransPowers.Adjoint.Transport
open Bridge Frames Replace
set_option autoImplicit false
variable {B C : Bicategory} {x y z w : C.Obj}

def Across {f g p q : C.Hom x y} (i : C.Iso2 f g) (j : C.Iso2 p q)
    (a : C.Hom2 f p) (b : C.Hom2 g q) : Prop :=
  C.vcomp b i.hom = C.vcomp j.hom a

namespace Across
variable {f g h p q r : C.Hom x y} {i : C.Iso2 f g} {j : C.Iso2 p q}
    {a : C.Hom2 f p} {b : C.Hom2 g q}

theorem seq {k : C.Iso2 g h} {l : C.Iso2 q r} {c : C.Hom2 h r}
    (u : Across i j a b) (v : Across k l b c) :
    Across (chain i k) (chain j l) a c := by
  unfold Across at *
  dsimp only [chain]
  rw [← C.vcomp_assoc, v, C.vcomp_assoc, u, C.vcomp_assoc]

theorem turn (u : Across i j a b) : Across (flip i) (flip j) b a := by
  unfold Across at *
  dsimp only [flip]
  have e := congrArg (fun t => C.vcomp j.inv (C.vcomp t i.inv)) u
  rw [C.vcomp_assoc, i.hom_inv, C.vcomp_id, C.vcomp_assoc j.hom,
    ← C.vcomp_assoc j.inv, j.inv_hom, C.id_vcomp] at e
  exact e.symm

theorem flat (t : C.Hom2 f p) : Across (ident f) (ident p) t t :=
  (C.vcomp_id t).trans (C.id_vcomp t).symm

theorem side {m n s t : C.Hom w x} {k : C.Iso2 m n} {l : C.Iso2 s t}
    {c : C.Hom2 m s} {d : C.Hom2 n t} (u : Across i j a b) (v : Across k l c d) :
    Across (horizontal i k) (horizontal j l) (C.hcomp a c) (C.hcomp b d) := by
  unfold Across at *
  dsimp only [horizontal]
  rw [C.interchange,u,v,C.interchange]

theorem assoc {m n : C.Hom y z} {s t : C.Hom w x}
    (u : C.Hom2 m n) (v : C.Hom2 f g) (k : C.Hom2 s t) :
    Across (C.assoc m f s) (C.assoc n g t)
      (C.hcomp (C.hcomp u v) k) (C.hcomp u (C.hcomp v k)) :=
  C.assoc_natural u v k

theorem sent (F : Pseudofunctor C B) (u : Across i j a b) :
    Across (send F i) (send F j) (F.mapHom2 a) (F.mapHom2 b) := by
  unfold Across at *
  dsimp only [send]
  rw [← F.map_vcomp,u,F.map_vcomp]

theorem compositor (F : Pseudofunctor C B) {m n : C.Hom y z}
    (u : C.Hom2 m n) (v : C.Hom2 f g) :
    Across (comp F m f) (comp F n g)
      (B.hcomp (F.mapHom2 u) (F.mapHom2 v)) (F.mapHom2 (C.hcomp u v)) :=
  F.mapComp_natural u v

theorem extend {m n : C.Hom y z} (F : Pseudofunctor C B) (u : C.Hom2 m n)
    (v : C.Hom x y) :
    Across (comp F m v) (comp F n v)
      (B.hcomp (F.mapHom2 u) (B.id₂ (F.mapHom v))) (F.mapHom2 (C.hcomp u (C.id₂ v))) := by
  have h := compositor F u (C.id₂ v)
  rw [F.map_id₂] at h
  exact h
end Across

def Tracks {a b : C.Obj} {p : C.Hom x a} {q : C.Hom y b}
    {f g : C.Hom x y} {u v : C.Hom a b}
    (i : C.Iso2 (C.comp₁ q f) (C.comp₁ u p))
    (j : C.Iso2 (C.comp₁ q g) (C.comp₁ v p)) (s : C.Hom2 f g) (t : C.Hom2 u v) : Prop :=
  Across i j (C.hcomp (C.id₂ q) s) (C.hcomp t (C.id₂ p))

theorem tracksPaste {a b c : C.Obj} {p : C.Hom x a} {q : C.Hom y b} {r : C.Hom z c}
    {f f' : C.Hom x y} {g g' : C.Hom y z} {u u' : C.Hom a b} {v v' : C.Hom b c}
    {i : C.Iso2 (C.comp₁ r g) (C.comp₁ v q)}
    {j : C.Iso2 (C.comp₁ r g') (C.comp₁ v' q)}
    {k : C.Iso2 (C.comp₁ q f) (C.comp₁ u p)}
    {l : C.Iso2 (C.comp₁ q f') (C.comp₁ u' p)}
    {s : C.Hom2 g g'} {t : C.Hom2 v v'} {m : C.Hom2 f f'} {n : C.Hom2 u u'}
    (h : Tracks i j s t) (e : Tracks k l m n) :
    Tracks (paste i k) (paste j l) (C.hcomp s m) (C.hcomp t n) :=
  Across.seq (Across.assoc (C.id₂ r) s m).turn
    (Across.seq (Across.side h (Across.flat m))
      (Across.seq (Across.assoc t (C.id₂ q) m)
        (Across.seq (Across.side (Across.flat t) e) (Across.assoc t n (C.id₂ p)).turn)))


theorem tracksStack (F : Pseudofunctor B C) {d e a b : B.Obj} {l r : C.Obj}
    {p : B.Hom d a} {q : B.Hom e b} {u u' : B.Hom d e} {v v' : B.Hom a b}
    {s : C.Hom l (F.mapObj d)} {t : C.Hom r (F.mapObj e)} {w w' : C.Hom l r}
    {i : B.Iso2 (B.comp₁ q u) (B.comp₁ v p)}
    {k : B.Iso2 (B.comp₁ q u') (B.comp₁ v' p)}
    {j : C.Iso2 (C.comp₁ t w) (C.comp₁ (F.mapHom u) s)}
    {n : C.Iso2 (C.comp₁ t w') (C.comp₁ (F.mapHom u') s)}
    {α : B.Hom2 u u'} {β : B.Hom2 v v'} {γ : C.Hom2 w w'}
    (h : Tracks i k α β) (m : Tracks j n γ (F.mapHom2 α)) :
    Tracks (stack F i j) (stack F k n) γ (F.mapHom2 β) := by
  have g := Across.compositor F (B.id₂ q) α
  rw [F.map_id₂] at g
  have c := g.seq ((Across.sent F h).seq (Across.extend F β p).turn)
  have left := Across.assoc (C.id₂ (F.mapHom q)) (C.id₂ t) γ
  have right := Across.assoc (F.mapHom2 β) (C.id₂ (F.mapHom p)) (C.id₂ s)
  rw [C.hcomp_id] at left right
  exact left.seq ((Across.side (Across.flat _) m).seq
    ((Across.assoc _ _ _).turn.seq ((c.side (Across.flat _)).seq right)))

abbrev actCell (T : Bin B) {d e a b : B.Obj}
    {f g : B.Hom d e} {u v : B.Hom a b} (s : B.Hom2 f g) (t : B.Hom2 u v) :=
  T.mapHom2 (a := (d,a)) (b := (e,b)) (f := (f,u)) (g := (g,v)) (s,t)

theorem pairNatural {A D : Braided} (H : Comparison A D)
    {d e a b : A.Obj} {f g : A.Hom d e} {u v : A.Hom a b}
    (s : A.Hom2 f g) (t : A.Hom2 u v) :
    Tracks (pairSquare H f u) (pairSquare H g v)
      (actCell (tensor D.toGrayMonoid) (H.F.mapHom2 s) (H.F.mapHom2 t))
      (H.F.mapHom2 (actCell (tensor A.toGrayMonoid) s t)) := by
  have h : Tracks (H.r f b) (H.r g b)
      (D.whiskerR2 (H.F.mapHom2 s) (H.F.mapObj b))
      (H.F.mapHom2 (A.whiskerR2 s b)) := H.cellsR s b
  have k : Tracks (H.l d u) (H.l d v)
      (D.whiskerL2 (H.F.mapObj d) (H.F.mapHom2 t))
      (H.F.mapHom2 (A.whiskerL2 d t)) := H.cellsL d t
  exact Across.seq (tracksPaste h k)
    ((Across.compositor H.F (A.whiskerR2 s b) (A.whiskerL2 d t)).side (Across.flat _))


def Natural {T : Bin B} {r : Crossing T} {M : Braided} {F : Pseudofunctor B M.homBicat}
    (P : Components r M F) : Prop :=
  ∀ {d e a b : B.Obj} {f g : B.Hom d e} {u v : B.Hom a b}
    (s : B.Hom2 f g) (t : B.Hom2 u v),
    Tracks (P.square f u) (P.square g v)
      (actCell (tensor M.toGrayMonoid) (F.mapHom2 s) (F.mapHom2 t))
      (F.mapHom2 (actCell T s t))

theorem combineNatural {A D : Braided} {T : Bin B} {r : Crossing T}
    {F : Pseudofunctor B A.homBicat} (e : Compare T (tensor A.toGrayMonoid) F)
    (h : ∀ x y, A.homBicat.Iso2 (A.comp₁ (joiner e y x) (A.R (F.mapObj x) (F.mapObj y)))
      (A.comp₁ (F.mapHom (cross r x y)) (joiner e x y)))
    (H : Comparison A D) : Natural (combine (r := r) e h H) := by
  intro d z a b f g u v s t
  have c : Tracks (tensorNat e f u) (tensorNat e g v)
      (actCell (tensor A.toGrayMonoid) (F.mapHom2 s) (F.mapHom2 t))
      (F.mapHom2 (actCell T s t)) :=
    @e.toFun.nat_naturality (d,a) (z,b) (f,u) (g,v) (s,t)
  exact tracksStack H.F c (pairNatural H (F.mapHom2 s) (F.mapHom2 t))

theorem forwardNatural {T : GPSTricategory} {a : T.Obj} (u : WeakInput T a) :
    Natural (forwardComponents u) :=
  combineNatural (A := prepare u) (r := u.braid) (tensorComparison u) (gpsBraidingCell u)
    (weakResolution u).2.into

#print axioms tracksStack
#print axioms pairNatural
#print axioms forwardNatural
end TriDHTT.CransPowers.Adjoint.Transport

