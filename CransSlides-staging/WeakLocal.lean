import WeakComparison

/-!
# Local equivalences for the composite from weak data

Construct preimages on all three levels. No triangle relating the two
chosen pseudonatural adjoint equivalences of a biequivalence is required.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport
open Bridge Frames
set_option autoImplicit false

variable {B C : Bicategory}

theorem map_readBack (E : Biequivalence B C) {x y : B.Obj} {f g : B.Hom x y}
    (p : C.Hom2 (E.toFun.mapHom f) (E.toFun.mapHom g)) :
    E.toFun.mapHom2 (readBack E p) = p := by
  have h : E.invFun.mapHom2 (E.toFun.mapHom2 (readBack E p)) = E.invFun.mapHom2 p :=
    map_retractHom2 E.unit (E.invFun.mapHom2 p)
  exact mapHom2_injective_of_counit E.counit (congrArg E.toFun.mapHom2 h)

section
variable (E : Biequivalence B C) {x y : B.Obj}

/-- Lift a general arrow into the image, with the source fixed by the counit. -/
def liftAt {z : C.Obj} (p : C.Hom z (E.toFun.mapObj y)) :
    Σ f : B.Hom (E.invFun.mapObj z) y,
      C.Iso2 (C.comp₁ (E.toFun.mapHom f) (E.counit.invFun.app z)) p := by
  let h := E.toFun.mapHom (E.unit.toFun.app y)
  let m := E.toFun.mapHom (E.unit.invFun.app y)
  let t := E.counit.toFun.app (E.toFun.mapObj y)
  let v := E.counit.invFun.app (E.toFun.mapObj y)
  let q := C.comp₁ t (C.comp₁ h p)
  let u : C.Iso2 (C.comp₁ v t) (C.id₁ _) :=
    flip ⟨_,_,E.counit.unit.inv_hom _,E.counit.unit.hom_inv _⟩
  let d : C.Iso2 (C.comp₁ m h) (C.id₁ _) := flip (eta E.toFun (point E.unit y))
  refine ⟨B.comp₁ (E.unit.invFun.app y) (E.invFun.mapHom q), ?_⟩
  exact chain (preI (flip (comp E.toFun _ _)) _)
    (chain (C.assoc _ _ _) (chain (postI m (flip (naturalIso E.counit.invFun q)))
      (chain (postI m (contract u (C.comp₁ h p))) (contract d p))))

def liftArrow (v : C.Hom (E.toFun.mapObj x) (E.toFun.mapObj y)) :
    Σ f : B.Hom x y, C.Iso2 (E.toFun.mapHom f) v := by
  let q := C.comp₁ v (E.toFun.mapHom (E.unit.invFun.app x))
  let l := liftAt E (C.comp₁ q (E.counit.invFun.app (E.toFun.mapObj x)))
  let i : C.Iso2 (E.toFun.mapHom l.1) q :=
    cancelR (point E.counit.symm (E.toFun.mapObj x)) l.2
  exact ⟨B.comp₁ l.1 (E.unit.toFun.app x), chain (flip (comp E.toFun _ _))
    (chain (preI i _) (contractR (flip (eta E.toFun (point E.unit x))) v))⟩
end

section
variable {D : Strict2Cat} (E : Biequivalence B C)
    (H : Biequivalence C (Bicategory.ofStrict2Cat D))

def liftObject (y : D.Obj) :
    BicatAdjEquiv (Bicategory.ofStrict2Cat D)
      (D.comp₁ (H.counit.toFun.app y)
        (H.toFun.mapHom (E.counit.toFun.app (H.invFun.mapObj y)))) :=
  BicatAdjEquiv.s2Comp (S := D) (point H.counit y)
    (mapAdj H.toFun (point E.counit _))
end


/-- Local full faithfulness and essential surjectivity, with a specified
object function selecting biessential preimages. -/
structure LocalData (F : Pseudofunctor B C) (back : C.Obj → B.Obj) where
  objects : ∀ y : C.Obj, Σ p : C.Hom (F.mapObj (back y)) y, BicatAdjEquiv C p
  arrows : ∀ {x y : B.Obj} (v : C.Hom (F.mapObj x) (F.mapObj y)),
    Σ f : B.Hom x y, C.Iso2 (F.mapHom f) v
  cells : ∀ {x y : B.Obj} {f g : B.Hom x y},
    C.Hom2 (F.mapHom f) (F.mapHom g) → B.Hom2 f g
  cells_map : ∀ {x y : B.Obj} {f g : B.Hom x y} (p : B.Hom2 f g),
    cells (F.mapHom2 p) = p
  map_cells : ∀ {x y : B.Obj} {f g : B.Hom x y} (q : C.Hom2 (F.mapHom f) (F.mapHom g)),
    F.mapHom2 (cells q) = q

def composeLocal {D : Strict2Cat} (E : Biequivalence B C)
    (H : Biequivalence C (Bicategory.ofStrict2Cat D)) :
    LocalData (H.toFun.comp E.toFun) (E.invFun.comp H.invFun).mapObj where
  objects y := ⟨_,liftObject E H y⟩
  arrows v :=
    let l := liftArrow H v
    let k := liftArrow E l.1
    ⟨k.1,chain (send H.toFun k.2) l.2⟩
  cells q := readBack E (readBack H q)
  cells_map p :=
    (congrArg (readBack E) (readBack_map H (E.toFun.mapHom2 p))).trans (readBack_map E p)
  map_cells q :=
    (congrArg H.toFun.mapHom2 (map_readBack E (readBack H q))).trans (map_readBack H q)

variable {T : GPSTricategory} {a : T.Obj} (u : WeakInput T a)

def forwardLocal : LocalData (forward u) (backward u).mapObj := by
  have h := composeLocal (D := (weakResolution u).1.hom2Cat)
    (underlying u) (weakResolution u).2.into.homEquiv
  unfold backward
  rw [(weakResolution u).2.out_eq]
  exact h

theorem map_decode {x y : (T.hom a a).Obj} {f g : (T.hom a a).Hom x y}
    (q : (weakResolution u).1.Hom2 ((forward u).mapHom f) ((forward u).mapHom g)) :
    (forward u).mapHom2 (decode u q) = q :=
  let l := forwardLocal u
  let p := l.cells (f := f) (g := g) q
  let e : (forward u).mapHom2 p = q := l.map_cells (f := f) (g := g) q
  let h : decode u q = p :=
    (congrArg (decode u (f := f) (g := g)) e.symm).trans (decode_map u p)
  (congrArg (forward u).mapHom2 h).trans e

#print axioms liftArrow
#print axioms composeLocal
#print axioms forwardLocal
#print axioms map_decode
end TriDHTT.CransPowers.Adjoint.Transport
