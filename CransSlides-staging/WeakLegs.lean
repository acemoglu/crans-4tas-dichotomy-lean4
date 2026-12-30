import WeakEquivalence
import WeakBraidMod

/-!
# Composition of tensor comparisons and of braiding modifications

A leg from `(B, T, r)` to `(C, S, s)` is a biequivalence `B ≃ C` with an adjoint equivalence
between the two tensors and an invertible modification between the two braidings. Legs into
strict targets compose. The source of the first leg can be weak in every direction.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Compose
open Frames BraidMod Replace
set_option autoImplicit false

section Tensor
variable {B C D : Bicategory} {T : Bin B} {S : Bin C} {U : Bin D}
variable {F : Pseudofunctor B C} {G : Pseudofunctor C D}

/-- The second tensor comparison on objects in the image of `F`. -/
def outer (ψ : PseudonaturalTrans (U.comp (G.prod G)) (G.comp S)) (F : Pseudofunctor B C) :
    PseudonaturalTrans (U.comp ((G.comp F).prod (G.comp F))) ((G.comp S).comp (F.prod F)) where
  app a := ψ.app (F.mapObj a.1, F.mapObj a.2)
  natHom f := (ψ.whiskerR (F.prod F)).natHom f
  natInv f := (ψ.whiskerR (F.prod F)).natInv f
  nat_inv_hom f := (ψ.whiskerR (F.prod F)).nat_inv_hom f
  nat_hom_inv f := (ψ.whiskerR (F.prod F)).nat_hom_inv f
  nat_naturality u := (ψ.whiskerR (F.prod F)).nat_naturality u
  nat_id a := by
    have h := (ψ.whiskerR (F.prod F)).nat_id a
    rw [assoc_mapId U (G.prod G) (F.prod F) a] at h
    exact h
  nat_comp g f := by
    have h := (ψ.whiskerR (F.prod F)).nat_comp g f
    rw [assoc_mapComp U (G.prod G) (F.prod F) g f] at h
    exact h

/-- The image under `G` of the first tensor comparison. -/
def inner (G : Pseudofunctor C D) (χ : PseudonaturalTrans (S.comp (F.prod F)) (F.comp T)) :
    PseudonaturalTrans ((G.comp S).comp (F.prod F)) ((G.comp F).comp T) where
  app a := G.mapHom (χ.app a)
  natHom f := (post G χ).natHom f
  natInv f := (post G χ).natInv f
  nat_inv_hom f := (post G χ).nat_inv_hom f
  nat_hom_inv f := (post G χ).nat_hom_inv f
  nat_naturality u := (post G χ).nat_naturality u
  nat_id a := by
    have h := (post G χ).nat_id a
    rw [← assoc_mapId G S (F.prod F) a, ← assoc_mapId G F T a] at h
    exact h
  nat_comp g f := by
    have h := (post G χ).nat_comp g f
    rw [← assoc_mapComp G S (F.prod F) g f, ← assoc_mapComp G F T g f] at h
    exact h

/-- **Composition of tensor comparisons.** At `(x, y)` the arrow is `G χ(x,y) ∘ ψ(F x, F y)`. -/
def compare (χ : Compare T S F) (ψ : Compare S U G) : Compare T U (G.comp F) :=
  psNatAdjointEquivOfPointwise ((inner G χ.toFun).vcomp (outer ψ.toFun F))
    (fun a => adjComp (mapAdj G (point χ a)) (point ψ (F.mapObj a.1, F.mapObj a.2)))

/-- Associativity of a pasting of five cells. -/
theorem rebracket {a b c : D.Obj} {f₁ f₂ f₃ f₅ : D.Hom a c} {g₁ g₂ g₃ g₄ : D.Hom b c}
    {h k : D.Hom a b} (m₅ : D.Hom2 (D.comp₁ g₄ k) f₅) (n₃ : D.Hom2 g₃ g₄) (n₂ : D.Hom2 g₂ g₃)
    (n₁ : D.Hom2 g₁ g₂) (e : D.Hom2 h k) (m₃ : D.Hom2 f₃ (D.comp₁ g₁ h)) (m₂ : D.Hom2 f₂ f₃)
    (m₁ : D.Hom2 f₁ f₂) :
    D.vcomp m₅ (D.vcomp (D.hcomp (D.vcomp (D.vcomp n₃ n₂) n₁) e) (D.vcomp m₃ (D.vcomp m₂ m₁))) =
      D.vcomp (D.vcomp (D.vcomp (D.vcomp m₅ (D.hcomp (D.vcomp (D.vcomp n₃ n₂) n₁) e)) m₃) m₂) m₁ := by
  simp only [D.vcomp_assoc]

/-- The tensor squares of the composite are the pastings `stack`. -/
theorem compare_natHom (χ : Compare T S F) (ψ : Compare S U G) {x x' y y' : B.Obj}
    (u : B.Hom x x') (v : B.Hom y y') :
    (compare χ ψ).toFun.natHom (a := (x, y)) (b := (x', y')) (u, v) =
      (stack G (tensorNat χ u v) (tensorNat ψ (F.mapHom u) (F.mapHom v))).hom :=
  rebracket _ _ _ _ _ _ _ _

end Tensor

section Modifications
variable {A B C D : Bicategory}

/-- An invertible modification from its components and the naturality of one direction. -/
def ofIso {F G : Pseudofunctor B C} {θ η : PseudonaturalTrans F G}
    (i : ∀ a, C.Iso2 (θ.app a) (η.app a))
    (h : ∀ {a b : B.Obj} (f : B.Hom a b),
      C.vcomp (C.hcomp (C.id₂ (G.mapHom f)) (i a).hom) (θ.natHom f) =
        C.vcomp (η.natHom f) (C.hcomp (i b).hom (C.id₂ (F.mapHom f)))) :
    InvertibleModification θ η where
  hom := ⟨fun a => (i a).hom, h⟩
  inv := {
    app := fun a => (i a).inv
    naturality := fun {a b} f => by
      have k := congrArg (fun t => C.vcomp (C.hcomp (C.id₂ (G.mapHom f)) (i a).inv)
        (C.vcomp t (C.hcomp (i b).inv (C.id₂ (F.mapHom f))))) (h f)
      simp only [C.vcomp_assoc] at k
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ (G.mapHom f)) (i a).inv), C.interchange, C.id_vcomp,
        (i a).inv_hom, C.hcomp_id, C.id_vcomp, C.interchange, C.id_vcomp, (i b).hom_inv,
        C.hcomp_id, C.vcomp_id] at k
      exact k.symm }
  inv_hom a := (i a).inv_hom
  hom_inv a := (i a).hom_inv

theorem reframe (K : Pseudofunctor B C) {x y z w u v : B.Obj}
    {t₁ : B.Hom y w} {t₂ : B.Hom z y} {f : B.Hom x z} {h : B.Hom v w} {s₁ : B.Hom u v}
    {s₂ : B.Hom x u} {n : B.Hom2 (B.comp₁ (B.comp₁ t₁ t₂) f) (B.comp₁ h (B.comp₁ s₁ s₂))}
    {p : C.Hom2 (C.comp₁ (K.mapHom (B.comp₁ t₁ t₂)) (K.mapHom f))
      (C.comp₁ (K.mapHom h) (K.mapHom (B.comp₁ s₁ s₂)))}
    {q : C.Hom2 (C.comp₁ (C.comp₁ (K.mapHom t₁) (K.mapHom t₂)) (K.mapHom f))
      (C.comp₁ (K.mapHom h) (C.comp₁ (K.mapHom s₁) (K.mapHom s₂)))}
    (l : Square K (K.mapCompHom _ _) (K.mapCompHom _ _) n p)
    (r : Square K
      (C.vcomp (K.mapCompHom _ _) (C.hcomp (K.mapCompHom t₁ t₂) (C.id₂ (K.mapHom f))))
      (C.vcomp (K.mapCompHom _ _) (C.hcomp (C.id₂ (K.mapHom h)) (K.mapCompHom s₁ s₂))) n q) :
    C.vcomp (C.hcomp (C.id₂ (K.mapHom h)) (K.mapCompInv s₁ s₂)) p =
      C.vcomp q (C.hcomp (K.mapCompInv t₁ t₂) (C.id₂ (K.mapHom f))) := by
  unfold Square at l r
  rw [← C.vcomp_assoc, l, C.vcomp_assoc, C.vcomp_assoc] at r
  have c := congrArg (fun t => C.vcomp (C.hcomp (C.id₂ (K.mapHom h)) (K.mapCompInv s₁ s₂))
    (C.vcomp (K.mapCompInv h (B.comp₁ s₁ s₂))
      (C.vcomp t (C.hcomp (K.mapCompInv t₁ t₂) (C.id₂ (K.mapHom f)))))) r
  simp only [C.vcomp_assoc] at c
  rw [← C.vcomp_assoc (K.mapCompInv h _), K.mapComp_inv_hom, C.id_vcomp,
    ← C.vcomp_assoc (K.mapCompInv h _), K.mapComp_inv_hom, C.id_vcomp,
    C.interchange, C.id_vcomp, K.mapComp_hom_inv, C.hcomp_id, C.vcomp_id,
    ← C.vcomp_assoc (C.hcomp _ _), C.interchange, C.id_vcomp, K.mapComp_inv_hom, C.hcomp_id,
    C.id_vcomp] at c
  exact c

/-- A pseudofunctor preserves the composition of pseudonatural transformations. -/
def postComp (K : Pseudofunctor B C) {F G H : Pseudofunctor A B}
    (θ : PseudonaturalTrans G H) (η : PseudonaturalTrans F G) :
    InvertibleModification (post K (θ.vcomp η)) ((post K θ).vcomp (post K η)) :=
  ofIso (fun a => flip (comp K (θ.app a) (η.app a))) (fun {a b} f =>
    reframe K (faceS K (θ.vcomp η) f)
      (vert (assocHom K (H.mapHom f) (θ.app a) (η.app a))
        (vert (horiz (faceS K θ f) (same K (η.app a)))
          (vert (assocInv K (θ.app b) (G.mapHom f) (η.app a))
            (vert (horiz (same K (θ.app b)) (faceS K η f))
              (assocHom K (θ.app b) (η.app b) (F.mapHom f)))))))

/-- Whiskering with a composite of pseudofunctors, on naturality cells. -/
theorem post_post (K : Pseudofunctor C D) (L : Pseudofunctor B C) {F G : Pseudofunctor A B}
    (t : PseudonaturalTrans F G) {a b : A.Obj} (f : A.Hom a b) :
    (post K (post L t)).natHom f = (post (K.comp L) t).natHom f := by
  dsimp only [post, face, chain, send, flip, comp, Pseudofunctor.comp]
  simp only [K.map_vcomp, D.vcomp_assoc]

end Modifications

/-- The braiding comparison of a functor with tensor comparison `χ`: an invertible
modification between the two ways to use the braidings `r` and `s`. -/
abbrev Braiding {B C : Bicategory} {T : Bin B} {S : Bin C} {F : Pseudofunctor B C}
    (r : Crossing T) (s : Crossing S) (χ : Compare T S F) : Type :=
  InvertibleModification ((swapped χ.toFun).vcomp (s.toFun.whiskerR (F.prod F)))
    ((post F r.toFun).vcomp χ.toFun)

section Braid
variable {B C : Bicategory} {K : Strict2Cat} {T : Bin B} {S : Bin C}
variable {U : Bin (Bicategory.ofStrict2Cat K)}
variable {F : Pseudofunctor B C} {G : Pseudofunctor C (Bicategory.ofStrict2Cat K)}
variable {r : Crossing T} {s : Crossing S} {t : Crossing U}
variable {χ : Compare T S F} {ψ : Compare S U G}

/-- The braiding of `S`, seen in the target, on objects in the image of `F`. -/
def middle (G : Pseudofunctor C (Bicategory.ofStrict2Cat K)) (F : Pseudofunctor B C)
    (s : Crossing S) : PseudonaturalTrans ((G.comp S).comp (F.prod F))
      (swap ((G.comp S).comp (F.prod F))) :=
  (post G s.toFun).whiskerR (F.prod F)

/-- The second braiding comparison on objects in the image of `F`. -/
def braidOuter (γ : Braiding s t ψ) (F : Pseudofunctor B C) : InvertibleModification
    ((swapped (outer ψ.toFun F)).vcomp (t.toFun.whiskerR ((G.comp F).prod (G.comp F))))
    ((middle G F s).vcomp (outer ψ.toFun F)) :=
  ofIso (fun a => ⟨γ.hom.app (F.mapObj a.1, F.mapObj a.2), γ.inv.app (F.mapObj a.1, F.mapObj a.2),
      γ.inv_hom (F.mapObj a.1, F.mapObj a.2), γ.hom_inv (F.mapObj a.1, F.mapObj a.2)⟩)
    (fun {a b} f => @γ.hom.naturality (F.mapObj a.1, F.mapObj a.2) (F.mapObj b.1, F.mapObj b.2)
      (F.mapHom f.1, F.mapHom f.2))

/-- The image of the first braiding comparison, before the change of brackets. -/
def braidImage (β : Braiding r s χ) (G : Pseudofunctor C (Bicategory.ofStrict2Cat K)) :
    InvertibleModification
      ((post G (swapped χ.toFun)).vcomp (post G (s.toFun.whiskerR (F.prod F))))
      ((post G (post F r.toFun)).vcomp (post G χ.toFun)) :=
  modVcomp (postComp G _ _) (modVcomp (modPost G β) (modSymm (postComp G _ _)))

/-- The image of the first braiding comparison. -/
def braidInner (β : Braiding r s χ) (G : Pseudofunctor C (Bicategory.ofStrict2Cat K)) :
    InvertibleModification ((swapped (inner G χ.toFun)).vcomp (middle G F s))
      ((post (G.comp F) r.toFun).vcomp (inner G χ.toFun)) :=
  ofIso (fun a => ⟨(braidImage β G).hom.app a, (braidImage β G).inv.app a,
      (braidImage β G).inv_hom a, (braidImage β G).hom_inv a⟩) (fun {a b} f => by
    have h := (braidImage β G).hom.naturality f
    dsimp only [PseudonaturalTrans.vcomp] at h ⊢
    rw [post_post G F r.toFun f] at h
    exact h)

/-- **Composition of braiding comparisons.** The composite is an invertible modification for
the composite tensor comparison. -/
def braiding (β : Braiding r s χ) (γ : Braiding s t ψ) : Braiding r t (compare χ ψ) :=
  let i := inner G χ.toFun
  let o := outer ψ.toFun F
  let q := middle G F s
  let m₁ := modAssoc (swapped i) (swapped o) (t.toFun.whiskerR ((G.comp F).prod (G.comp F)))
  let m₂ := modWhiskerLTrans (swapped i) (braidOuter γ F)
  let m₃ := modSymm (modAssoc (swapped i) q o)
  let m₄ := modWhiskerRTrans (braidInner β G) o
  let m₅ := modAssoc (post (G.comp F) r.toFun) i o
  modVcomp m₅ (modVcomp m₄ (modVcomp m₃ (modVcomp m₂ m₁)))

/-- The components of the composite are the pastings `stack`. -/
theorem braiding_app (β : Braiding r s χ) (γ : Braiding s t ψ) (x y : B.Obj) :
    (braiding β γ).hom.app (x, y) =
      (stack G (p := χ.toFun.app (x, y)) (q := χ.toFun.app (y, x))
        ⟨β.hom.app (x, y), β.inv.app (x, y), β.inv_hom (x, y), β.hom_inv (x, y)⟩
        ⟨γ.hom.app (F.mapObj x, F.mapObj y), γ.inv.app (F.mapObj x, F.mapObj y),
          γ.inv_hom (F.mapObj x, F.mapObj y), γ.hom_inv (F.mapObj x, F.mapObj y)⟩).hom := by
  refine Eq.trans ?_ (rebracket (D := Bicategory.ofStrict2Cat K) _ _ _ _ _ _ _ _)
  refine congrArg (K.vcomp _) (congrArg (fun m => K.vcomp (K.hcomp m _) _) ?_)
  exact (K.vcomp_assoc _ _ _).symm
end Braid

#print axioms compare
#print axioms compare_natHom
#print axioms postComp
#print axioms post_post
#print axioms braiding
#print axioms braiding_app
end TriDHTT.CransPowers.Adjoint.Transport.Compose
