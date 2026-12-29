import WeakMapAdj

/-! A pointwise isomorphism of the components of a pseudonatural
transformation transports its full naturality data, with an explicit
invertible modification. -/
namespace TriDHTT.CransPowers.Adjoint.Transport.Replace
set_option autoImplicit false
variable {B C : Bicategory} {x y z w : C.Obj}

def ident (f : C.Hom x y) : C.Iso2 f f :=
  ⟨_,_,C.id_vcomp (C.id₂ f),C.id_vcomp (C.id₂ f)⟩
def horizontal {g g' : C.Hom y z} {f f' : C.Hom x y}
    (i : C.Iso2 g g') (j : C.Iso2 f f') : C.Iso2 (C.comp₁ g f) (C.comp₁ g' f') where
  hom := C.hcomp i.hom j.hom
  inv := C.hcomp i.inv j.inv
  inv_hom := by rw [C.interchange,i.inv_hom,j.inv_hom,C.hcomp_id]
  hom_inv := by rw [C.interchange,i.hom_inv,j.hom_inv,C.hcomp_id]

variable {f g h f' g' h' : C.Hom x y}
def Comm (s : C.Iso2 f f') (t : C.Iso2 g g') (u : C.Hom2 f g) (v : C.Hom2 f' g') : Prop :=
  C.vcomp t.hom u = C.vcomp v s.hom

theorem stack {s : C.Iso2 f f'} {t : C.Iso2 g g'} {d : C.Iso2 h h'}
    {u : C.Hom2 f g} {v : C.Hom2 f' g'} {p : C.Hom2 g h} {q : C.Hom2 g' h'}
    (l : Comm t d p q) (r : Comm s t u v) : Comm s d (C.vcomp p u) (C.vcomp q v) := by
  unfold Comm at *
  rw [← C.vcomp_assoc,l,C.vcomp_assoc,r,C.vcomp_assoc]

theorem side {p q a b : C.Hom y z}
    {s : C.Iso2 p a} {t : C.Iso2 q b} {m : C.Iso2 f f'} {n : C.Iso2 g g'}
    {u : C.Hom2 p q} {v : C.Hom2 a b} {k : C.Hom2 f g} {l : C.Hom2 f' g'}
    (i : Comm s t u v) (j : Comm m n k l) :
    Comm (horizontal s m) (horizontal t n) (C.hcomp u k) (C.hcomp v l) := by
  unfold Comm at *
  dsimp only [horizontal]
  rw [C.interchange,i,j,C.interchange]

theorem fixed (u : C.Hom2 f g) : Comm (ident f) (ident g) u u :=
  (C.id_vcomp _).trans (C.vcomp_id _).symm
theorem fixedPair {a : C.Hom y z} {b : C.Hom x y} {d : C.Hom x z}
    (u : C.Hom2 (C.comp₁ a b) d) :
    Comm (horizontal (ident a) (ident b)) (ident d) u u := by
  unfold Comm
  dsimp only [horizontal,ident]
  rw [C.hcomp_id,C.id_vcomp,C.vcomp_id]
theorem stay (s : C.Iso2 f g) : Comm s s (C.id₂ f) (C.id₂ g) :=
  (C.vcomp_id _).trans (C.id_vcomp _).symm

theorem compare {s : C.Iso2 f f'} {t : C.Iso2 g g'}
    {u v : C.Hom2 f g} {p q : C.Hom2 f' g'}
    (l : Comm s t u p) (r : Comm s t v q) (h : u = v) : p = q := by
  subst v
  have e := congrArg (fun a => C.vcomp a s.inv) (l.symm.trans r)
  rw [C.vcomp_assoc,s.hom_inv,C.vcomp_id,C.vcomp_assoc,s.hom_inv,C.vcomp_id] at e
  exact e

theorem assoc {a a' : C.Hom z w} {b b' : C.Hom y z}
    (i : C.Iso2 a a') (j : C.Iso2 b b') (k : C.Iso2 f f') :
    Comm (horizontal (horizontal i j) k) (horizontal i (horizontal j k))
      (C.assocHom a b f) (C.assocHom a' b' f') :=
  C.assoc_natural i.hom j.hom k.hom
theorem unassoc {a a' : C.Hom z w} {b b' : C.Hom y z}
    (i : C.Iso2 a a') (j : C.Iso2 b b') (k : C.Iso2 f f') :
    Comm (horizontal i (horizontal j k)) (horizontal (horizontal i j) k)
      (C.assocInv a b f) (C.assocInv a' b' f') :=
  C.assocInv_natural i.hom j.hom k.hom

theorem unit (s : C.Iso2 f f') :
    Comm (horizontal s (ident (C.id₁ _))) (horizontal (ident (C.id₁ _)) s)
      (C.vcomp (C.leftUnitorInv f) (C.rightUnitorHom f))
      (C.vcomp (C.leftUnitorInv f') (C.rightUnitorHom f')) :=
  stack (t := s) (C.leftUnitorInv_natural s.hom) (C.rightUnitor_natural s.hom)

variable {F G : Pseudofunctor B C} (t : PseudonaturalTrans F G)
    (q : ∀ a, C.Hom (F.mapObj a) (G.mapObj a))
    (i : ∀ a, C.Iso2 (t.app a) (q a))

def cell {a b : B.Obj} (p : B.Hom a b) :
    C.Iso2 (C.comp₁ (q b) (F.mapHom p)) (C.comp₁ (G.mapHom p) (q a)) :=
  chain (flip (horizontal (i b) (ident (F.mapHom p))))
    (chain ⟨_,_,t.nat_inv_hom p,t.nat_hom_inv p⟩ (horizontal (ident (G.mapHom p)) (i a)))

theorem square {a b : B.Obj} (p : B.Hom a b) :
    Comm (horizontal (i b) (ident (F.mapHom p))) (horizontal (ident (G.mapHom p)) (i a))
      (t.natHom p) (cell t q i p).hom := by
  let j := horizontal (i b) (ident (F.mapHom p))
  change _ = C.vcomp (C.vcomp _ j.inv) j.hom
  rw [C.vcomp_assoc,j.inv_hom,C.vcomp_id]
  rfl

def replace : PseudonaturalTrans F G where
  app := q
  natHom p := (cell t q i p).hom
  natInv p := (cell t q i p).inv
  nat_inv_hom p := (cell t q i p).inv_hom
  nat_hom_inv p := (cell t q i p).hom_inv
  nat_naturality {a b p l} u :=
    compare (stack (side (fixed (G.mapHom2 u)) (stay (i a))) (square t q i p))
      (stack (square t q i l) (side (stay (i b)) (fixed (F.mapHom2 u)))) (t.nat_naturality u)
  nat_id a :=
    compare (stack (side (fixed (G.mapIdHom a)) (stay (i a))) (unit (i a)))
      (stack (square t q i _) (side (stay (i a)) (fixed (F.mapIdHom a)))) (t.nat_id a)
  nat_comp {a b c} g f :=
    compare (stack (square t q i _) (side (stay (i c)) (fixedPair (F.mapCompHom g f))))
      (stack (side (fixedPair (G.mapCompHom g f)) (stay (i a)))
        (stack (unassoc (ident _) (ident _) (i a))
          (stack (side (fixed (C.id₂ _)) (square t q i f))
            (stack (assoc (ident _) (i b) (ident _))
              (stack (side (square t q i g) (fixed (C.id₂ _)))
                (unassoc (i c) (ident _) (ident _))))))) (t.nat_comp g f)

def comparison : InvertibleModification t (replace t q i) where
  hom := ⟨fun a => (i a).hom,fun {_ _} p => square t q i p⟩
  inv := {
    app a := (i a).inv
    naturality := by
      intro a b p
      let l := horizontal (i b) (ident (F.mapHom p))
      let r := horizontal (ident (G.mapHom p)) (i a)
      change C.vcomp r.inv (C.vcomp (C.vcomp r.hom (t.natHom p)) l.inv) =
        C.vcomp (t.natHom p) l.inv
      rw [← C.vcomp_assoc,← C.vcomp_assoc,r.inv_hom,C.id_vcomp] }
  inv_hom a := (i a).inv_hom
  hom_inv a := (i a).hom_inv

#print axioms replace
#print axioms comparison
end TriDHTT.CransPowers.Adjoint.Transport.Replace
