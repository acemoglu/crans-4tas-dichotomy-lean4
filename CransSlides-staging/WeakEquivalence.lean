import WeakComposite

/-!
# Composition of biequivalences between weak bicategories

An equivalence 1-cell `p` is given by an inverse and two invertible 2-cells, without a
triangle identity. Whiskering with `p` is then full and faithful on 2-cells, so the counit
can be replaced by one that satisfies the triangle identity. This gives the composition of
adjoint equivalences, of pseudonatural adjoint equivalences, and of biequivalences. No
bicategory is assumed to be strict.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Compose
open Frames
set_option autoImplicit false

section Cells
variable {C : Bicategory} {x y z : C.Obj}

/-- An equivalence 1-cell. No triangle identity is asked. -/
structure Eqv (C : Bicategory) {x y : C.Obj} (p : C.Hom x y) where
  inv : C.Hom y x
  unit : C.Iso2 (C.id₁ x) (C.comp₁ inv p)
  counit : C.Iso2 (C.comp₁ p inv) (C.id₁ y)

namespace Eqv
variable {p : C.Hom x y}

/-- The inverse of an equivalence is an equivalence. -/
def back (e : Eqv C p) : Eqv C e.inv := ⟨p, flip e.counit, flip e.unit⟩

/-- Every adjoint equivalence is an equivalence. -/
def ofAdj (e : BicatAdjEquiv C p) : Eqv C p :=
  ⟨e.inv, ⟨_, _, e.unit_inv_hom, e.unit_hom_inv⟩, ⟨_, _, e.counit_inv_hom, e.counit_hom_inv⟩⟩

/-- Composition of equivalences. -/
def comp {q : C.Hom y z} (f : Eqv C q) (e : Eqv C p) : Eqv C (C.comp₁ q p) where
  inv := C.comp₁ e.inv f.inv
  unit := flip (shrink (flip e.unit) (flip f.unit))
  counit := shrink f.counit e.counit

end Eqv

theorem contractR_natural {p : C.Hom x y} {q : C.Hom y x}
    (i : C.Iso2 (C.comp₁ q p) (C.id₁ x)) {a b : C.Hom x z} (t : C.Hom2 a b) :
    C.vcomp t (contractR i a).hom =
      C.vcomp (contractR i b).hom (C.hcomp (C.hcomp t (C.id₂ q)) (C.id₂ p)) := by
  dsimp only [contractR, chain, postI, Replace.horizontal, Replace.ident, Bicategory.assoc,
    Bicategory.rightUnitor]
  rw [← C.vcomp_assoc, ← C.vcomp_assoc, C.rightUnitor_natural, C.vcomp_assoc, C.vcomp_assoc,
    C.vcomp_assoc, C.vcomp_assoc, ← C.assoc_natural, C.hcomp_id]
  refine congrArg (C.vcomp _) ?_
  rw [← C.vcomp_assoc, ← C.vcomp_assoc, C.interchange, C.interchange, C.vcomp_id, C.id_vcomp,
    C.id_vcomp, C.vcomp_id]

variable {p : C.Hom x y} (e : Eqv C p)
include e

/-- Whiskering with an equivalence is faithful. -/
theorem faithful {a b : C.Hom y z} {s t : C.Hom2 a b}
    (h : C.hcomp s (C.id₂ p) = C.hcomp t (C.id₂ p)) : s = t := by
  have k : ∀ r : C.Hom2 a b, r = C.vcomp (C.vcomp (contractR e.counit b).hom
      (C.hcomp (C.hcomp r (C.id₂ p)) (C.id₂ e.inv))) (contractR e.counit a).inv := by
    intro r
    rw [← contractR_natural, C.vcomp_assoc, (contractR e.counit a).hom_inv, C.vcomp_id]
  rw [k s, k t, h]

/-- Whiskering with an equivalence is full: the 2-cell before whiskering. -/
def cut {a b : C.Hom y z} (s : C.Hom2 (C.comp₁ a p) (C.comp₁ b p)) : C.Hom2 a b :=
  C.vcomp (C.vcomp (contractR e.counit b).hom (C.hcomp s (C.id₂ e.inv))) (contractR e.counit a).inv

theorem cut_spec {a b : C.Hom y z} (s : C.Hom2 (C.comp₁ a p) (C.comp₁ b p)) :
    C.hcomp (cut e s) (C.id₂ p) = s := by
  refine faithful e.back ?_
  have h := contractR_natural e.counit (cut e s)
  have k := congrArg (C.vcomp (contractR e.counit b).inv) h
  rw [← C.vcomp_assoc, ← C.vcomp_assoc, (contractR e.counit b).inv_hom, C.id_vcomp] at k
  refine k.symm.trans ?_
  unfold cut
  rw [C.vcomp_assoc, C.vcomp_assoc, C.vcomp_assoc, (contractR e.counit a).inv_hom, C.vcomp_id,
    ← C.vcomp_assoc, (contractR e.counit b).inv_hom, C.id_vcomp]

/-- The unit determines this 2-cell, and the triangle identity asks that it is the whiskered
counit. -/
def turn : C.Iso2 (C.comp₁ (C.comp₁ p e.inv) p) (C.comp₁ (C.id₁ y) p) :=
  chain (C.assoc p e.inv p) (chain (postI p (flip e.unit))
    (chain (C.rightUnitor p) (flip (C.leftUnitor p))))

/-- Every equivalence is an adjoint equivalence, with the same inverse and the same unit. -/
def adjointify : BicatAdjEquiv C p :=
  BicatAdjEquiv.mkOfTriL e.inv e.unit.hom e.unit.inv e.unit.inv_hom e.unit.hom_inv
    (cut e (turn e).hom) (cut e (turn e).inv)
    (faithful e (by
      rw [← C.id_vcomp (C.id₂ p), ← C.interchange, cut_spec, cut_spec, (turn e).inv_hom,
        C.id_vcomp, C.hcomp_id]))
    (faithful e (by
      rw [← C.id_vcomp (C.id₂ p), ← C.interchange, cut_spec, cut_spec, (turn e).hom_inv,
        C.id_vcomp, C.hcomp_id]))
    (by
      rw [cut_spec]
      dsimp only [turn, chain, flip, postI, Replace.horizontal, Replace.ident, Bicategory.assoc,
        Bicategory.rightUnitor, Bicategory.leftUnitor]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.leftUnitorHom p), C.leftUnitor_hom_inv, C.id_vcomp,
        ← C.vcomp_assoc (C.assocHom p e.inv p), C.assoc_hom_inv, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (C.id₂ p) e.unit.inv), C.interchange, C.id_vcomp,
        e.unit.inv_hom, C.hcomp_id, C.id_vcomp, C.rightUnitor_hom_inv])
omit e

/-- Composition of adjoint equivalences in a weak bicategory. -/
def adjComp {q : C.Hom y z} (f : BicatAdjEquiv C q) (e : BicatAdjEquiv C p) :
    BicatAdjEquiv C (C.comp₁ q p) :=
  adjointify ((Eqv.ofAdj f).comp (Eqv.ofAdj e))
end Cells

section Functors
variable {A B C D : Bicategory}

/-- Composition of pseudonatural adjoint equivalences, for a weak target. -/
def trans {F G H : Pseudofunctor B C} (s : PseudonaturalAdjointEquiv F G)
    (t : PseudonaturalAdjointEquiv G H) : PseudonaturalAdjointEquiv F H :=
  psNatAdjointEquivOfPointwise (t.toFun.vcomp s.toFun)
    (fun a => adjComp (point t a) (point s a))

/-! ### Rebracketing

The two ways to compose three pseudofunctors agree on objects, 1-cells and 2-cells by
definition. Their compositors and unitors agree by the following equations. -/
theorem assoc_mapId (F : Pseudofunctor C D) (G : Pseudofunctor B C) (H : Pseudofunctor A B)
    (a : A.Obj) : ((F.comp G).comp H).mapIdHom a = (F.comp (G.comp H)).mapIdHom a := by
  dsimp only [Pseudofunctor.comp]
  rw [F.map_vcomp, D.vcomp_assoc]

theorem assoc_mapComp (F : Pseudofunctor C D) (G : Pseudofunctor B C) (H : Pseudofunctor A B)
    {a b c : A.Obj} (g : A.Hom b c) (f : A.Hom a b) :
    ((F.comp G).comp H).mapCompHom g f = (F.comp (G.comp H)).mapCompHom g f := by
  dsimp only [Pseudofunctor.comp]
  rw [F.map_vcomp, D.vcomp_assoc]

variable (E : Biequivalence B C) (K : Biequivalence C D)

/-- The unit of `K` between the two copies of `E`. -/
def innerUnit : PseudonaturalTrans (E.invFun.comp E.toFun)
    ((E.invFun.comp K.invFun).comp (K.toFun.comp E.toFun)) where
  app a := E.invFun.mapHom (K.unit.toFun.app (E.toFun.mapObj a))
  natHom f := (post E.invFun (K.unit.toFun.whiskerR E.toFun)).natHom f
  natInv f := (post E.invFun (K.unit.toFun.whiskerR E.toFun)).natInv f
  nat_inv_hom f := (post E.invFun (K.unit.toFun.whiskerR E.toFun)).nat_inv_hom f
  nat_hom_inv f := (post E.invFun (K.unit.toFun.whiskerR E.toFun)).nat_hom_inv f
  nat_naturality u := (post E.invFun (K.unit.toFun.whiskerR E.toFun)).nat_naturality u
  nat_id a := by
    have h := (post E.invFun (K.unit.toFun.whiskerR E.toFun)).nat_id a
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id] at h ⊢
    simp only [E.invFun.map_vcomp, K.invFun.map_vcomp, C.vcomp_id, B.vcomp_assoc] at h ⊢
    exact h
  nat_comp g f := by
    have h := (post E.invFun (K.unit.toFun.whiskerR E.toFun)).nat_comp g f
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id] at h ⊢
    simp only [E.invFun.map_vcomp, K.invFun.map_vcomp, C.vcomp_id, B.vcomp_assoc] at h ⊢
    exact h

/-- The counit of `E` between the two copies of `K`. -/
def innerCounit : PseudonaturalTrans ((K.toFun.comp E.toFun).comp (E.invFun.comp K.invFun))
    (K.toFun.comp K.invFun) where
  app a := K.toFun.mapHom (E.counit.toFun.app (K.invFun.mapObj a))
  natHom f := (post K.toFun (E.counit.toFun.whiskerR K.invFun)).natHom f
  natInv f := (post K.toFun (E.counit.toFun.whiskerR K.invFun)).natInv f
  nat_inv_hom f := (post K.toFun (E.counit.toFun.whiskerR K.invFun)).nat_inv_hom f
  nat_hom_inv f := (post K.toFun (E.counit.toFun.whiskerR K.invFun)).nat_hom_inv f
  nat_naturality u := (post K.toFun (E.counit.toFun.whiskerR K.invFun)).nat_naturality u
  nat_id a := by
    have h := (post K.toFun (E.counit.toFun.whiskerR K.invFun)).nat_id a
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id] at h ⊢
    simp only [E.toFun.map_vcomp, K.toFun.map_vcomp, C.vcomp_id, D.vcomp_assoc] at h ⊢
    exact h
  nat_comp g f := by
    have h := (post K.toFun (E.counit.toFun.whiskerR K.invFun)).nat_comp g f
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id] at h ⊢
    simp only [E.toFun.map_vcomp, K.toFun.map_vcomp, C.vcomp_id, D.vcomp_assoc] at h ⊢
    exact h

/-- **Composition of biequivalences.** All three bicategories can be weak. -/
def biequivalence : Biequivalence B D where
  toFun := K.toFun.comp E.toFun
  invFun := E.invFun.comp K.invFun
  unit := psNatAdjointEquivOfPointwise ((innerUnit E K).vcomp E.unit.toFun)
    (fun a => adjComp (mapAdj E.invFun (point K.unit (E.toFun.mapObj a))) (point E.unit a))
  counit := psNatAdjointEquivOfPointwise (K.counit.toFun.vcomp (innerCounit E K))
    (fun a => adjComp (point K.counit a) (mapAdj K.toFun (point E.counit (K.invFun.mapObj a))))

end Functors

#print axioms adjointify
#print axioms trans
#print axioms biequivalence
end TriDHTT.CransPowers.Adjoint.Transport.Compose
