import WeakFullAxioms
import WeakInclusion

/-!
# Full Monoidal Coherence (Pentagon & All Three Unit Triangles)

Proves the monoidal associator pentagon (`pentagon`) and all three monoidal unit triangles
(`tri_mid`, `tri_left`, `tri_right`) for **both**:
1. `Slide.evaluation A` (for ANY `A : Braided`, unconditionally), and
2. `Slide.Include.inclusion A` (for ANY `A : Braided`, unconditionally).

Zero `Read`, zero `Laws`, zero `faithful`, zero `Split`, no choice principles.
-/

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
open Bridge FreeBraid Wire.Packed Cubical Slide
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

section PackedHelpers
variable {A : Braided}

theorem V_I {x y : A.Obj} (f : A.Hom x y) : V (I f) (I f) = I f := by
  rw [I, ← pv]; exact congrArg (pack (A := A)) (A.hom2Cat.id_vcomp (A.id₂ f))

theorem pack_eqToHom₂ {x y : A.Obj} {f g : A.Hom x y} (e : f = g) :
    pack (A.eqToHom₂ e) = I f := by
  cases e; rfl

theorem I_eqToHom₁ {a b : A.Obj} (e : a = b) : I (A.eqToHom₁ e) = I (A.id₁ a) := by
  cases e; rfl

theorem I_path {a b : A.Obj} {f : A.Hom a b} (h : PathArrow f) :
    I f = I (A.id₁ a) := by
  obtain ⟨e, rfl⟩ := h; exact I_eqToHom₁ e

theorem pack_inter_id (a c : A.Obj) :
    pack (A.inter (A.id₁ a) (A.id₁ c)) = I (A.id₁ (A.tensor a c)) := by
  rw [unit_l]
  exact congrArg (I (A := A)) (A.G.whiskerL₂_id a c)

theorem pack_interInv_id (a c : A.Obj) :
    pack (A.G.interInv (A.id₁ a) (A.id₁ c)) = I (A.id₁ (A.tensor a c)) := by
  have hi : A.vcomp (A.G.interInv (A.id₁ a) (A.id₁ c)) (A.inter (A.id₁ a) (A.id₁ c)) =
      A.id₂ _ := A.G.inter_inv_comp (A.id₁ a) (A.id₁ c)
  have hsrc : A.G.interSrc (A.id₁ a) (A.id₁ c) = A.id₁ (A.tensor a c) := by
    change A.hom2Cat.comp₁ (A.G.whiskerR₂ (A.id₁ a) c) (A.G.whiskerL₂ a (A.id₁ c)) =
      A.hom2Cat.id₁ (A.tensor a c)
    rw [A.G.whiskerR₂_id, A.G.whiskerL₂_id]
    exact A.hom2Cat.id_comp₁ _
  have htgt : A.G.interTgt (A.id₁ a) (A.id₁ c) = A.id₁ (A.tensor a c) := by
    change A.hom2Cat.comp₁ (A.G.whiskerL₂ a (A.id₁ c)) (A.G.whiskerR₂ (A.id₁ a) c) =
      A.hom2Cat.id₁ (A.tensor a c)
    rw [A.G.whiskerR₂_id, A.G.whiskerL₂_id]
    exact A.hom2Cat.id_comp₁ _
  have hf' : A.inter (A.id₁ a) (A.id₁ c) = A.eqToHom₂ (hsrc.trans htgt.symm) := by
    apply inj
    rw [pack_inter_id, pack_eqToHom₂]
    exact (congrArg (I (A := A)) hsrc).symm
  have h1 : pack (A.vcomp (A.G.interInv (A.id₁ a) (A.id₁ c)) (A.inter (A.id₁ a) (A.id₁ c))) =
      pack (A.G.interInv (A.id₁ a) (A.id₁ c)) := by
    rw [hf']; exact vr _ _
  rw [hi] at h1
  rw [← h1]
  exact congrArg (I (A := A)) hsrc

theorem pack_pathIso_id {a b : A.Obj} {f g : A.Hom a b}
    (P : PathArrow f) (Q : PathArrow g) :
    pack (pathIso P Q).hom = I (A.id₁ a) := by
  obtain ⟨e₁, rfl⟩ := P; obtain ⟨e₂, rfl⟩ := Q
  cases e₁
  have h : (pathIso (pathEq rfl) (pathEq e₂)).hom = A.eqToHom₂ (by cases e₂; rfl) := rfl
  rw [h]; exact pack_eqToHom₂ _

theorem pack_inter_path {a b c d : A.Obj} {u : A.Hom a b} {v : A.Hom c d}
    (hu : PathArrow u) (hv : PathArrow v) :
    pack (A.inter u v) = I (A.id₁ (A.tensor a c)) := by
  obtain ⟨e₁, rfl⟩ := hu; obtain ⟨e₂, rfl⟩ := hv
  cases e₁; cases e₂
  exact pack_inter_id a c

theorem pack_interInv_path {a b c d : A.Obj} {u : A.Hom a b} {v : A.Hom c d}
    (hu : PathArrow u) (hv : PathArrow v) :
    pack (A.G.interInv u v) = I (A.id₁ (A.tensor a c)) := by
  obtain ⟨e₁, rfl⟩ := hu; obtain ⟨e₂, rfl⟩ := hv
  cases e₁; cases e₂
  exact pack_interInv_id a c

theorem H_I_id {a b : A.Obj} (h : a = b) :
    H (I (A.id₁ b)) (I (A.id₁ a)) = I (A.id₁ a) := by
  cases h; rw [hh]; exact congrArg (I (A := A)) (A.hom2Cat.id_comp₁ _)

theorem V_I_id {a b : A.Obj} (h : a = b) :
    V (I (A.id₁ b)) (I (A.id₁ a)) = I (A.id₁ a) := by
  cases h; exact V_I _

theorem L_I_id (a b : A.Obj) :
    L a (I (A.id₁ b)) = I (A.id₁ (A.tensor a b)) := by
  rw [L_I]; exact congrArg (I (A := A)) (A.G.whiskerL₂_id a b)

theorem R_I_id (a b : A.Obj) :
    Rop b (I (A.id₁ a)) = I (A.id₁ (A.tensor a b)) := by
  rw [R_I]; exact congrArg (I (A := A)) (A.G.whiskerR₂_id a b)

/-- A `SetC A` singleton equal to `I (A.id₁ a)` for some object equal to `a`. -/
def IsId (a : A.Obj) (S : SetC A) : Prop := S = I (A.id₁ a)

theorem IsId.eq {a b : A.Obj} {S₁ S₂ : SetC A}
    (h₁ : IsId a S₁) (h₂ : IsId b S₂) (hab : a = b) : S₁ = S₂ := by
  cases hab; exact h₁.trans h₂.symm

theorem IsId.ofV {a b : A.Obj} {S₁ S₂ : SetC A}
    (h₁ : IsId b S₁) (h₂ : IsId a S₂) (hab : a = b) : IsId a (V S₁ S₂) := by
  rw [IsId, h₁, h₂]; exact V_I_id hab

theorem IsId.ofH {a b : A.Obj} {S₁ S₂ : SetC A}
    (h₁ : IsId b S₁) (h₂ : IsId a S₂) (hab : a = b) : IsId a (H S₁ S₂) := by
  rw [IsId, h₁, h₂]; exact H_I_id hab

theorem IsId.ofL (a : A.Obj) {b : A.Obj} {S : SetC A}
    (h : IsId b S) : IsId (A.tensor a b) (L a S) := by
  rw [IsId, h]; exact L_I_id a b

theorem IsId.ofR (b : A.Obj) {a : A.Obj} {S : SetC A}
    (h : IsId a S) : IsId (A.tensor a b) (Rop b S) := by
  rw [IsId, h]; exact R_I_id a b

theorem IsId.ofI {a b : A.Obj} {f : A.Hom a b} (h : PathArrow f) :
    IsId a (I f) := I_path h

theorem IsId.ofPathIso {a b : A.Obj} {f g : A.Hom a b}
    (P : PathArrow f) (Q : PathArrow g) :
    IsId a (pack (pathIso P Q).hom) := pack_pathIso_id P Q

theorem IsId.ofInter {a b c d : A.Obj} {u : A.Hom a b} {v : A.Hom c d}
    (hu : PathArrow u) (hv : PathArrow v) :
    IsId (A.tensor a c) (pack (A.inter u v)) := pack_inter_path hu hv

theorem IsId.ofInterInv {a b c d : A.Obj} {u : A.Hom a b} {v : A.Hom c d}
    (hu : PathArrow u) (hv : PathArrow v) :
    IsId (A.tensor a c) (pack (A.G.interInv u v)) := pack_interInv_path hu hv

abbrev IdS (a : A.Obj) : SetC A := I (A.id₁ a)

theorem H_IdS (a : A.Obj) : H (IdS a) (IdS a) = IdS a := H_I_id rfl
theorem V_IdS (a : A.Obj) : V (IdS a) (IdS a) = IdS a := V_I_id rfl

theorem fold_app (A : Braided) (x y : List A.Obj) :
    foldObj A (x ++ y) = A.tensor (foldObj A x) (foldObj A y) :=
  foldObj_append A x y

end PackedHelpers

/-! ## Part 1: Monoidal Coherence for `Slide.evaluation A` -/

section EvaluationMonoidal
variable (A : Braided)

private theorem eval_obj (x : List A.Obj) :
    (underlyingBiequiv A).symm.toFun.mapObj x = foldObj A x := rfl
private theorem tens_assoc (a b c : A.Obj) :
    A.tensor (A.tensor a b) c = A.tensor a (A.tensor b c) := A.G.assoc₁ a b c
private theorem tens_idL (a : A.Obj) : A.tensor A.unit a = a := A.G.id_comp₁ a
private theorem tens_idR (a : A.Obj) : A.tensor a A.unit = a := A.G.comp₁_id a

private theorem ten_path (x y : List A.Obj) : PathArrow (ten (A := A) x y) := pathEq _

theorem eval_pentagon (w x y z : List A.Obj) :
    let E := evaluation A
    V (H (pack (E.a w x (y ++ z)).hom)
        (I (A.whiskerL (A.tensor (E.homEquiv.toFun.mapObj w) (E.homEquiv.toFun.mapObj x)) (E.t y z))))
      (V (H (I (E.t (w ++ x) (y ++ z))) (pack (A.G.interInv (E.t w x) (E.t y z))))
        (H (pack (E.a (w ++ x) y z).hom)
          (I (A.whiskerR (A.whiskerR (E.t w x) (E.homEquiv.toFun.mapObj y)) (E.homEquiv.toFun.mapObj z))))) =
    V (H (I (E.t w (x ++ (y ++ z)))) (L (E.homEquiv.toFun.mapObj w) (pack (E.a x y z).hom)))
      (V (H (pack (E.a w (x ++ y) z).hom)
          (I (A.whiskerR (A.whiskerL (E.homEquiv.toFun.mapObj w) (E.t x y)) (E.homEquiv.toFun.mapObj z))))
        (H (I (E.t ((w ++ x) ++ y) z)) (Rop (E.homEquiv.toFun.mapObj z) (pack (E.a w x y).hom)))) := by
  dsimp only [evaluation]
  erw [pack_pathIso_id, pack_pathIso_id, pack_pathIso_id, pack_pathIso_id, pack_pathIso_id,
    pack_interInv_path (ten_path A w x) (ten_path A y z),
    I_path (pathL _ (ten_path A y z)), I_path (ten_path A (w ++ x) (y ++ z)),
    I_path (pathR (pathR (ten_path A w x) _) _), I_path (ten_path A w (x ++ (y ++ z))),
    I_path (pathR (pathL _ (ten_path A x y)) _), I_path (ten_path A ((w ++ x) ++ y) z),
    L_I_id, R_I_id]
  simp only [eval_obj]
  change V (H (IdS _) (IdS _)) (V (H (IdS _) (IdS _)) (H (IdS _) (IdS _))) =
    V (H (IdS _) (IdS _)) (V (H (IdS _) (IdS _)) (H (IdS _) (IdS _)))
  simp only [fold_app, tens_assoc, H_IdS, V_IdS]

theorem eval_tri_mid (x y : List A.Obj) :
    let E := evaluation A
    H (I (E.t (x ++ []) y)) (Rop (E.homEquiv.toFun.mapObj y) (pack (E.ru x).hom)) =
    V (H (I (E.t x ([] ++ y))) (L (E.homEquiv.toFun.mapObj x) (pack (E.lu y).hom)))
      (H (pack (E.a x [] y).hom)
        (I (A.whiskerR (A.whiskerL (E.homEquiv.toFun.mapObj x) E.e) (E.homEquiv.toFun.mapObj y)))) := by
  dsimp only [evaluation]
  erw [pack_pathIso_id, pack_pathIso_id, pack_pathIso_id,
    I_path (ten_path A (x ++ []) y), I_path (ten_path A x ([] ++ y)),
    I_path (pathR (pathL _ (pathId _)) _), L_I_id, R_I_id]
  simp only [eval_obj]
  change H (IdS _) (IdS _) = V (H (IdS _) (IdS _)) (H (IdS _) (IdS _))
  simp only [fold_app, foldObj, tens_idL, tens_idR, H_IdS, V_IdS]

theorem eval_tri_left (x y : List A.Obj) :
    let E := evaluation A
    H (I (E.t ([] ++ x) y)) (Rop (E.homEquiv.toFun.mapObj y) (pack (E.lu x).hom)) =
    V (H (pack (E.lu (x ++ y)).hom) (I (A.whiskerL A.unit (E.t x y))))
      (V (H (I (E.t [] (x ++ y))) (pack (A.G.interInv E.e (E.t x y))))
        (H (pack (E.a [] x y).hom)
          (I (A.whiskerR (A.whiskerR E.e (E.homEquiv.toFun.mapObj x)) (E.homEquiv.toFun.mapObj y))))) := by
  dsimp only [evaluation]
  erw [pack_pathIso_id, pack_pathIso_id, pack_pathIso_id,
    pack_interInv_path (pathId _) (ten_path A x y),
    I_path (ten_path A ([] ++ x) y), I_path (pathL _ (ten_path A x y)),
    I_path (ten_path A [] (x ++ y)), I_path (pathR (pathR (pathId _) _) _), R_I_id]
  simp only [eval_obj]
  change H (IdS _) (IdS _) = V (H (IdS _) (IdS _)) (V (H (IdS _) (IdS _)) (H (IdS _) (IdS _)))
  simp only [fold_app, foldObj, tens_idL, H_IdS, V_IdS]

theorem eval_tri_right (x y : List A.Obj) :
    let E := evaluation A
    V (H (pack (E.ru (x ++ y)).hom) (I (A.whiskerR (E.t x y) A.unit)))
      (H (I (E.t (x ++ y) [])) (pack (A.inter (E.t x y) E.e))) =
    V (H (I (E.t x (y ++ []))) (L (E.homEquiv.toFun.mapObj x) (pack (E.ru y).hom)))
      (H (pack (E.a x y []).hom)
        (I (A.whiskerL (A.tensor (E.homEquiv.toFun.mapObj x) (E.homEquiv.toFun.mapObj y)) E.e))) := by
  dsimp only [evaluation]
  erw [pack_pathIso_id, pack_pathIso_id, pack_pathIso_id,
    pack_inter_path (ten_path A x y) (pathId _),
    I_path (pathR (ten_path A x y) _), I_path (ten_path A (x ++ y) []),
    I_path (ten_path A x (y ++ [])), I_path (pathL _ (pathId _)), L_I_id]
  simp only [eval_obj]
  change V (H (IdS _) (IdS _)) (H (IdS _) (IdS _)) = V (H (IdS _) (IdS _)) (H (IdS _) (IdS _))
  simp only [fold_app, foldObj, tens_idR, H_IdS, V_IdS]

end EvaluationMonoidal

/-! ## Part 2: Monoidal Coherence for `Slide.Include.inclusion A` -/

section InclusionMonoidal
variable {A : Braided}

/-- A `SetC (braided A)` singleton whose unique 2-cell has endpoints `p, q` and is `Plain` in `A`. -/
def IsPlainAt {x y : List A.Obj} (p q : (braided A).Hom x y) (S : SetC (braided A)) : Prop :=
  ∃ u : (braided A).Hom2 p q, S = pack (A := braided A) u ∧ Plain (A := A) u

theorem IsPlainAt.eq {x y : List A.Obj} {p q : (braided A).Hom x y}
    {S₁ S₂ : SetC (braided A)}
    (h₁ : IsPlainAt p q S₁) (h₂ : IsPlainAt p q S₂) : S₁ = S₂ := by
  obtain ⟨u, rfl, hu⟩ := h₁
  obtain ⟨v, rfl, hv⟩ := h₂
  exact congrArg (pack (A := braided A)) (Plain.eq (A := A) hu hv)

theorem IsPlainAt.ofI {x y : List A.Obj} (p : (braided A).Hom x y) :
    IsPlainAt p p (I (A := braided A) p) :=
  ⟨(braided A).id₂ p, rfl, plainId _⟩

theorem IsPlainAt.ofV {x y : List A.Obj} {p q r : (braided A).Hom x y}
    {S₁ S₂ : SetC (braided A)}
    (h₁ : IsPlainAt q r S₁) (h₂ : IsPlainAt p q S₂) :
    IsPlainAt p r (V (A := braided A) S₁ S₂) := by
  obtain ⟨u, rfl, hu⟩ := h₁
  obtain ⟨v, rfl, hv⟩ := h₂
  exact ⟨(braided A).vcomp u v, (pv (A := braided A) u v).symm, plainV hu hv⟩

theorem IsPlainAt.ofH {x y z : List A.Obj} {p₁ q₁ : (braided A).Hom y z}
    {p₂ q₂ : (braided A).Hom x y} {S₁ S₂ : SetC (braided A)}
    (h₁ : IsPlainAt p₁ q₁ S₁) (h₂ : IsPlainAt p₂ q₂ S₂)
    (hp : Clean p₁ p₂) (hq : Clean q₁ q₂) :
    IsPlainAt ((braided A).comp₁ p₁ p₂) ((braided A).comp₁ q₁ q₂)
      (H (A := braided A) S₁ S₂) := by
  obtain ⟨u, rfl, hu⟩ := h₁
  obtain ⟨v, rfl, hv⟩ := h₂
  exact ⟨(braided A).hcomp u v, (ph (A := braided A) u v).symm, plainF hp hq hu hv⟩

theorem IsPlainAt.ofL (i : List A.Obj) {x y : List A.Obj} {p q : (braided A).Hom x y}
    {S : SetC (braided A)} (h : IsPlainAt p q S) :
    IsPlainAt ((braided A).whiskerL i p) ((braided A).whiskerL i q)
      (L (A := braided A) i S) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨(braided A).whiskerL2 i u, (pl (A := braided A) i u).symm, Include.leftFlat i hu⟩

theorem IsPlainAt.ofR (i : List A.Obj) {x y : List A.Obj} {p q : (braided A).Hom x y}
    {S : SetC (braided A)} (h : IsPlainAt p q S) :
    IsPlainAt ((braided A).whiskerR p i) ((braided A).whiskerR q i)
      (Rop (A := braided A) i S) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨(braided A).whiskerR2 u i, (pr (A := braided A) u i).symm, Include.rightFlat i hu⟩

theorem IsPlainAt.ofPack {x y : List A.Obj} {p q : (braided A).Hom x y}
    (u : (braided A).Hom2 p q) (h : Plain (A := A) u) :
    IsPlainAt p q (pack (A := braided A) u) := ⟨u, rfl, h⟩

private theorem b_id_comp₁ {x y : List A.Obj} (f : (monoid A).Hom x y) :
    (monoid A).comp₁ ((monoid A).id₁ y) f = f := (braided A).hom2Cat.id_comp₁ f

private theorem b_comp₁_id {x y : List A.Obj} (f : (monoid A).Hom x y) :
    (monoid A).comp₁ f ((monoid A).id₁ x) = f := (braided A).hom2Cat.comp₁_id f

private theorem b_assoc₁ {w x y z : List A.Obj}
    (h : (monoid A).Hom y z) (g : (monoid A).Hom x y) (f : (monoid A).Hom w x) :
    (monoid A).comp₁ ((monoid A).comp₁ h g) f = (monoid A).comp₁ h ((monoid A).comp₁ g f) :=
  (braided A).hom2Cat.assoc₁ h g f

private theorem b_whiskerL_comp (a : List A.Obj) {x y z : List A.Obj}
    (g : (monoid A).Hom y z) (f : (monoid A).Hom x y) :
    (monoid A).whiskerL a ((monoid A).comp₁ g f) =
      (monoid A).comp₁ ((monoid A).whiskerL a g) ((monoid A).whiskerL a f) :=
  (braided A).G.whiskerL₂_comp a g f

private theorem b_whiskerR_comp {x y z : List A.Obj}
    (g : (monoid A).Hom y z) (f : (monoid A).Hom x y) (b : List A.Obj) :
    (monoid A).whiskerR ((monoid A).comp₁ g f) b =
      (monoid A).comp₁ ((monoid A).whiskerR g b) ((monoid A).whiskerR f b) :=
  (braided A).G.whiskerR₂_comp g f b

private theorem b_eq_id (x : List A.Obj) :
    (monoid A).eqToHom₁ (rfl : x = x) = (monoid A).id₁ x := rfl

private theorem b_eq_id_any {x : List A.Obj} (h : x = x) :
    (monoid A).eqToHom₁ h = (monoid A).id₁ x := rfl

theorem IsPlainAt.cast {x x' y y' : List A.Obj} (hx : x = x') (hy : y = y')
    {p q : (braided A).Hom x y} {p' q' : (braided A).Hom x' y'}
    {S : SetC (braided A)}
    (hp : (braided A).comp₁ ((braided A).eqToHom₁ hy)
      ((braided A).comp₁ p ((braided A).eqToHom₁ hx.symm)) = p')
    (hq : (braided A).comp₁ ((braided A).eqToHom₁ hy)
      ((braided A).comp₁ q ((braided A).eqToHom₁ hx.symm)) = q')
    (h : IsPlainAt p q S) : IsPlainAt p' q' S := by
  cases hx; cases hy
  change (braided A).comp₁ ((braided A).id₁ y) ((braided A).comp₁ p ((braided A).id₁ x)) = p' at hp
  change (braided A).comp₁ ((braided A).id₁ y) ((braided A).comp₁ q ((braided A).id₁ x)) = q' at hq
  rw [b_id_comp₁, b_comp₁_id] at hp hq
  cases hp; cases hq; exact h

theorem IsPlainAt.vcomp_cast {x y x' y' : List A.Obj}
    {p₁ q₁ : (braided A).Hom x' y'} {p₂ q₂ : (braided A).Hom x y}
    {S₁ S₂ : SetC (braided A)}
    (h₁ : IsPlainAt p₁ q₁ S₁) (h₂ : IsPlainAt p₂ q₂ S₂)
    (hx : x' = x) (hy : y' = y)
    (hmid : (braided A).comp₁ ((braided A).eqToHom₁ hy)
      ((braided A).comp₁ p₁ ((braided A).eqToHom₁ hx.symm)) = q₂) :
    IsPlainAt p₂
      ((braided A).comp₁ ((braided A).eqToHom₁ hy)
        ((braided A).comp₁ q₁ ((braided A).eqToHom₁ hx.symm)))
      (V (A := braided A) S₁ S₂) :=
  IsPlainAt.ofV (h₁.cast hx hy hmid rfl) h₂

theorem IsPlainAt.eq_cast {x y x' y' : List A.Obj}
    {p₁ q₁ : (braided A).Hom x y} {p₂ q₂ : (braided A).Hom x' y'}
    {S₁ S₂ : SetC (braided A)}
    (h₁ : IsPlainAt p₁ q₁ S₁) (h₂ : IsPlainAt p₂ q₂ S₂)
    (hx : x = x') (hy : y = y')
    (hp : (braided A).comp₁ ((braided A).eqToHom₁ hy)
      ((braided A).comp₁ p₁ ((braided A).eqToHom₁ hx.symm)) = p₂)
    (hq : (braided A).comp₁ ((braided A).eqToHom₁ hy)
      ((braided A).comp₁ q₁ ((braided A).eqToHom₁ hx.symm)) = q₂) :
    S₁ = S₂ :=
  IsPlainAt.eq (h₁.cast hx hy hp hq) h₂

private theorem plain_isoA_symm {a b : A.Obj} {f g : A.Hom a b} (e : IsoA A f g)
    (h : Plain (A := A) e.hom) : Plain (A := A) e.inv := by
  obtain ⟨d, hd⟩ := h
  cases d
  have hd' : e.hom = A.hom2Cat.id₂ f := hd
  have hi : A.hom2Cat.vcomp e.inv (A.hom2Cat.id₂ f) = A.hom2Cat.id₂ f := by
    have h0 := e.inv_hom
    rw [hd'] at h0
    exact h0
  rw [A.hom2Cat.vcomp_id] at hi
  exact ⟨rfl, hi⟩

private theorem plain_pairIso {a b c : A.Obj} {f₁ g₁ : A.Hom b c} {f₂ g₂ : A.Hom a b}
    (e₁ : IsoA A f₁ g₁) (e₂ : IsoA A f₂ g₂)
    (h₁ : Plain (A := A) e₁.hom) (h₂ : Plain (A := A) e₂.hom) :
    Plain (A := A) (pairIso e₁ e₂).hom := by
  obtain ⟨d₁, hd₁⟩ := h₁; obtain ⟨d₂, hd₂⟩ := h₂
  cases d₁; cases d₂
  have h1' : e₁.hom = A.hom2Cat.id₂ f₁ := hd₁
  have h2' : e₂.hom = A.hom2Cat.id₂ f₂ := hd₂
  change Plain (A := A) (A.hom2Cat.hcomp e₁.hom e₂.hom)
  rw [h1', h2', A.hom2Cat.hcomp_id]
  exact ⟨rfl, rfl⟩

private theorem plain_reidx {a a' b b' : A.Obj} (ha : a = a') (hb : b = b')
    {f g : A.Hom a b} (e : IsoA A f g) (h : Plain (A := A) e.hom) :
    Plain (A := A) (isoA_reidx A ha hb e).hom := by
  cases ha; cases hb; exact h

private theorem plain_whiskerL2 (x : A.Obj) {a b : A.Obj} {f g : A.Hom a b}
    (e : IsoA A f g) (h : Plain (A := A) e.hom) :
    Plain (A := A) (isoA_whiskerL2 A x e).hom := by
  obtain ⟨d, hd⟩ := h; cases d
  change Plain (A := A) (A.whiskerL2 x e.hom)
  rw [hd]; exact ⟨rfl, A.G.whiskerL₃_id x f⟩

private theorem plain_whiskerR2 {a b : A.Obj} {f g : A.Hom a b}
    (e : IsoA A f g) (x : A.Obj) (h : Plain (A := A) e.hom) :
    Plain (A := A) (isoA_whiskerR2 A e x).hom := by
  obtain ⟨d, hd⟩ := h; cases d
  change Plain (A := A) (A.whiskerR2 e.hom x)
  rw [hd]; exact ⟨rfl, A.G.whiskerR₃_id f x⟩

private theorem plain_pathCmp {x y : List A.Obj} {p q : Hom1 A x y}
    (P : Include.PathView (A := A) p) (Q : Include.PathView (A := A) q)
    (hP : Plain (A := A) P.cell.hom) (hQ : Plain (A := A) Q.cell.hom) :
    Plain (A := A) (Include.pathCmp P Q).hom := by
  unfold Include.pathCmp
  exact plainV (plainV (plain_isoA_symm Q.cell hQ) (plainEq _)) hP

private theorem plain_viewLift {x y : List A.Obj} (e : foldObj A x = foldObj A y) :
    Plain (A := A) (Include.viewLift (A := A) e).cell.hom := plainEq _

private theorem plain_viewCast {x y : List A.Obj} (e : x = y) :
    Plain (A := A) (Include.viewCast (A := A) e).cell.hom := by
  cases e; exact plainId _

private theorem plain_viewL (i : List A.Obj) {x y : List A.Obj} {p : Hom1 A x y}
    (P : Include.PathView (A := A) p) (hP : Plain (A := A) P.cell.hom) :
    Plain (A := A) (Include.viewL i P).cell.hom :=
  plainV (plain_reidx _ _ _ (plain_whiskerL2 _ P.cell hP)) (plainEq _)

private theorem plain_viewR {x y : List A.Obj} {p : Hom1 A x y}
    (P : Include.PathView (A := A) p) (i : List A.Obj) (hP : Plain (A := A) P.cell.hom) :
    Plain (A := A) (Include.viewR P i).cell.hom :=
  plainV (plain_reidx _ _ _ (plain_whiskerR2 P.cell _ hP)) (plainEq _)

private theorem plain_viewComp {x y z : List A.Obj} {p : Hom1 A y z} {q : Hom1 A x y}
    (P : Include.PathView (A := A) p) (Q : Include.PathView (A := A) q)
    (hc : Clean p q) (hP : Plain (A := A) P.cell.hom) (hQ : Plain (A := A) Q.cell.hom) :
    Plain (A := A) (Include.viewComp P Q).cell.hom :=
  plainV (plain_pairIso P.cell Q.cell hP hQ) hc

private theorem clean_eqL {x y z : List A.Obj} (e : y = z) (p : Hom1 A x y) :
    Clean ((monoid A).eqToHom₁ e) p := by
  cases e; exact clean_idL p

private theorem clean_eqR {x y z : List A.Obj} (p : Hom1 A y z) (e : x = y) :
    Clean p ((monoid A).eqToHom₁ e) := by
  cases e; exact clean_idR p

private theorem short_liftL (y : List A.Obj) {z w : List A.Obj}
    (v : A.Hom (foldObj A z) (foldObj A w)) :
    Include.Short (whiskerL1 A y (lift (A := A) v)) :=
  ⟨_, rfl⟩

private theorem short_liftR {x y : List A.Obj}
    (u : A.Hom (foldObj A x) (foldObj A y)) (w : List A.Obj) :
    Include.Short (whiskerR1 A (lift (A := A) u) w) :=
  ⟨_, rfl⟩

/-- Every `lift` of a `PathArrow` has `Plain` Gray interchanger with any other `lift` of a `PathArrow`. -/
private theorem plain_freeInter_lift {x y z w : List A.Obj}
    {u : A.Hom (foldObj A x) (foldObj A y)} {v : A.Hom (foldObj A z) (foldObj A w)}
    (hu : PathArrow u) (hv : PathArrow v) :
    Plain (A := A) (freeInter (lift (A := A) u) (lift (A := A) v)) := by
  rw [inter]
  unfold conj
  have hsrc : Plain (A := A) (src (lift (A := A) u) (lift (A := A) v)).hom :=
    Include.quickL (short_liftR u w)
  have htgt : Plain (A := A) (tgt (lift (A := A) u) (lift (A := A) v)).hom :=
    Include.quickL (short_liftL y v)
  have hcross : Plain (A := A) (cross (lift (A := A) u) (lift (A := A) v)) := by
    have h1 : PathArrow (eval A (lift (A := A) u)) := by rw [value]; exact hu
    have h2 : PathArrow (eval A (lift (A := A) v)) := by rw [value]; exact hv
    refine plainAny (d := A.id₁ (A.tensor (foldObj A x) (foldObj A z))) ?_
    rw [readCross]
    exact pack_inter_path h1 h2
  exact plainV (plain_isoA_symm _ htgt) (plainV hcross hsrc)

private theorem plain_freeInterInv_lift {x y z w : List A.Obj}
    {u : A.Hom (foldObj A x) (foldObj A y)} {v : A.Hom (foldObj A z) (foldObj A w)}
    (hu : PathArrow u) (hv : PathArrow v) :
    Plain (A := A) (freeInterInv (lift (A := A) u) (lift (A := A) v)) := by
  rw [interInv]
  unfold conj
  have hsrc : Plain (A := A) (src (lift (A := A) u) (lift (A := A) v)).hom :=
    Include.quickL (short_liftR u w)
  have htgt : Plain (A := A) (tgt (lift (A := A) u) (lift (A := A) v)).hom :=
    Include.quickL (short_liftL y v)
  have hcross : Plain (A := A) (uncross (lift (A := A) u) (lift (A := A) v)) := by
    have h1 : PathArrow (eval A (lift (A := A) u)) := by rw [value]; exact hu
    have h2 : PathArrow (eval A (lift (A := A) v)) := by rw [value]; exact hv
    refine plainAny (d := A.id₁ (A.tensor (foldObj A x) (foldObj A z))) ?_
    rw [readUncross]
    exact pack_interInv_path h1 h2
  exact plainV (plain_isoA_symm _ hsrc) (plainV hcross htgt)

theorem plain_incl_a (x y z : A.Obj) :
    Plain (A := A) ((Include.inclusion A).a x y z).hom := by
  dsimp only [Include.inclusion]
  refine plain_pathCmp _ _ ?_ ?_
  · exact plain_viewComp _ _ (cleanL _ _) (plain_viewLift _) (plain_viewR _ _ (plain_viewLift _))
  · exact plain_viewComp _ _ (clean_eqL _ _) (plain_viewCast _)
      (plain_viewComp _ _ (cleanL _ _) (plain_viewLift _)
        (plain_viewComp _ _ (clean_eqR _ _) (plain_viewL _ _ (plain_viewLift _)) (plain_viewCast _)))

private theorem plain_incl_lu (x : A.Obj) :
    Plain (A := A) ((Include.inclusion A).lu x).hom := by
  dsimp only [Include.inclusion]
  refine plain_pathCmp _ _ ?_ ?_
  · exact plain_viewComp _ _ (cleanL _ _) (plain_viewLift _) (plain_viewR _ _ (plain_viewLift _))
  · exact plain_viewComp _ _ (clean_eqL _ _) (plain_viewCast _) (plain_viewCast _)

private theorem plain_incl_ru (x : A.Obj) :
    Plain (A := A) ((Include.inclusion A).ru x).hom := by
  dsimp only [Include.inclusion]
  refine plain_pathCmp _ _ ?_ ?_
  · exact plain_viewComp _ _ (cleanL _ _) (plain_viewLift _) (plain_viewL _ _ (plain_viewLift _))
  · exact plain_viewComp _ _ (clean_eqL _ _) (plain_viewCast _) (plain_viewCast _)

private theorem clean_comp_short {w x y z : List A.Obj}
    {p : Hom1 A y z} {q : Hom1 A x y} {r : Hom1 A w x}
    (hq : Include.Short q) : Clean (comp1 A p q) r :=
  Include.ends hq

private theorem clean_comp_eqL {w x y z : List A.Obj}
    (e : y = z) {p : Hom1 A x y} (r : Hom1 A w x) (h : Clean p r) :
    Clean (comp1 A ((monoid A).eqToHom₁ e) p) r := by
  cases e
  have hi : comp1 A ((monoid A).eqToHom₁ (rfl : y = y)) p = p := (braided A).hom2Cat.id_comp₁ p
  rw [hi]; exact h

private theorem clean_comp_eqR {w x y z : List A.Obj}
    {p : Hom1 A y z} (e : x = y) (r : Hom1 A w x) (h : Clean p (e ▸ r)) :
    Clean (comp1 A p ((monoid A).eqToHom₁ e)) r := by
  cases e
  have hi : comp1 A p ((monoid A).eqToHom₁ (rfl : x = x)) = p := (braided A).hom2Cat.comp₁_id p
  rw [hi]; exact h

private theorem clean_comp_right_eqR {w x y z u : List A.Obj}
    {p : Hom1 A z u} {q : Hom1 A y z} (e : x = y) (r : Hom1 A w x)
    (h : Clean (comp1 A p q) (e ▸ r)) :
    Clean (comp1 A p (comp1 A q ((monoid A).eqToHom₁ e))) r := by
  cases e
  have hi : comp1 A q ((monoid A).eqToHom₁ (rfl : x = x)) = q := (braided A).hom2Cat.comp₁_id q
  rw [hi]; exact h

private theorem lift_eq_cast {u u' v v' : List A.Obj}
    (hu : u = u') (hv : v = v')
    (e : foldObj A u = foldObj A v) (e' : foldObj A u' = foldObj A v') :
    hu ▸ hv ▸ lift (A := A) (A.eqToHom₁ e) = lift (A := A) (A.eqToHom₁ e') := by
  cases hu; cases hv; rfl

private theorem braided_eqToHom₁_comp {x y z : List A.Obj} (h : y = z) (f : (braided A).Hom x y) :
    (braided A).comp₁ ((braided A).eqToHom₁ h) f = h ▸ f := by
  cases h; exact (braided A).hom2Cat.id_comp₁ f

private theorem braided_comp_eqToHom₁ {x y z : List A.Obj} (f : (braided A).Hom y z) (h : x = y) :
    (braided A).comp₁ f ((braided A).eqToHom₁ h) = h.symm ▸ f := by
  cases h; exact (braided A).hom2Cat.comp₁_id f

private theorem braided_whiskerL_eqToHom₁ (a : List A.Obj) {x y : List A.Obj} (h : x = y) :
    (braided A).whiskerL a ((braided A).eqToHom₁ h) =
      (braided A).eqToHom₁ (congrArg (a ++ ·) h) := by
  cases h; exact (braided A).G.whiskerL₂_id a x

private theorem braided_whiskerR_eqToHom₁ {x y : List A.Obj} (h : x = y) (b : List A.Obj) :
    (braided A).whiskerR ((braided A).eqToHom₁ h) b =
      (braided A).eqToHom₁ (congrArg (· ++ b) h) := by
  cases h; exact (braided A).G.whiskerR₂_id x b

private theorem braided_eqToHom₁_inv {x y : List A.Obj} (h : x = y) :
    (monoid A).comp₁ ((monoid A).eqToHom₁ h.symm) ((monoid A).eqToHom₁ h) =
      (monoid A).id₁ x := by
  cases h; exact b_id_comp₁ _

private theorem braided_whisker_mid {x y : List A.Obj} (a : List A.Obj)
    (f : (monoid A).Hom x y) (b : List A.Obj) :
    (monoid A).whiskerR ((monoid A).whiskerL a f) b =
      (monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_assoc a y b).symm)
        ((monoid A).comp₁ ((monoid A).whiskerL a ((monoid A).whiskerR f b))
          ((monoid A).eqToHom₁ (List.append_assoc a x b))) := by
  have hm := congrArg (fun g => (monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_assoc a y b).symm) g)
    ((braided A).G.whisker_mid₂ a f b)
  change (monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_assoc a y b).symm)
      ((monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_assoc a y b))
        ((monoid A).whiskerR ((monoid A).whiskerL a f) b)) = _ at hm
  rw [← b_assoc₁, braided_eqToHom₁_inv, b_id_comp₁] at hm
  exact hm

private theorem braided_comp_lift_eq {u u' v v' : List A.Obj}
    (hu : u = u') (hv : v = v')
    (e : foldObj A u = foldObj A v) (e' : foldObj A u' = foldObj A v') :
    (braided A).comp₁ ((braided A).eqToHom₁ hv)
      ((braided A).comp₁ (lift (A := A) (A.eqToHom₁ e)) ((braided A).eqToHom₁ hu.symm)) =
    lift (A := A) (A.eqToHom₁ e') := by
  cases hu; cases hv
  change (monoid A).comp₁ ((monoid A).id₁ v)
    ((monoid A).comp₁ (lift (A := A) (A.eqToHom₁ e)) ((monoid A).id₁ u)) = _
  rw [b_id_comp₁, b_comp₁_id]

theorem incl_tri_mid (x y : A.Obj) :
    let J := Include.inclusion A
    let B := braided A
    H (I (J.t (A.tensor x A.unit) y)) (Rop (J.homEquiv.toFun.mapObj y) (pack (J.ru x).hom)) =
    V (H (I (J.t x (A.tensor A.unit y))) (L (J.homEquiv.toFun.mapObj x) (pack (J.lu y).hom)))
      (H (pack (J.a x A.unit y).hom)
        (I (B.whiskerR (B.whiskerL (J.homEquiv.toFun.mapObj x) J.e) (J.homEquiv.toFun.mapObj y)))) := by
  have hL : IsPlainAt _ _ (H (I ((Include.inclusion A).t (A.tensor x A.unit) y))
      (Rop ((Include.inclusion A).homEquiv.toFun.mapObj y) (pack ((Include.inclusion A).ru x).hom))) :=
    IsPlainAt.ofH (IsPlainAt.ofI _) (IsPlainAt.ofR _ (IsPlainAt.ofPack _ (plain_incl_ru x)))
      (cleanL _ _) (cleanL _ _)
  have hR1 : IsPlainAt _ _ (H (I ((Include.inclusion A).t x (A.tensor A.unit y)))
      (L ((Include.inclusion A).homEquiv.toFun.mapObj x) (pack ((Include.inclusion A).lu y).hom))) :=
    IsPlainAt.ofH (IsPlainAt.ofI _) (IsPlainAt.ofL _ (IsPlainAt.ofPack _ (plain_incl_lu y)))
      (cleanL _ _) (cleanL _ _)
  have hR2 : IsPlainAt _ _ (H (pack ((Include.inclusion A).a x A.unit y).hom)
      (I ((braided A).whiskerR ((braided A).whiskerL ((Include.inclusion A).homEquiv.toFun.mapObj x)
        (Include.inclusion A).e) ((Include.inclusion A).homEquiv.toFun.mapObj y)))) :=
    IsPlainAt.ofH (IsPlainAt.ofPack _ (plain_incl_a x A.unit y)) (IsPlainAt.ofI _)
      (clean_comp_short (short_liftR _ _))
      (clean_comp_eqL _ _ (clean_comp_right_eqR _ _ (clean_comp_short (short_liftL _ _))))
  have hR1' : IsPlainAt
      ((braided A).comp₁
        ((braided A).comp₁ ((braided A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ x A.unit y).symm))
          ((braided A).comp₁ (Include.tensor x (A.tensor A.unit y))
            ((braided A).comp₁ ((braided A).whiskerL [x] (Include.tensor A.unit y))
              ((braided A).eqToHom₁ (List.append_assoc [x] [A.unit] [y])))))
        ((braided A).whiskerR ((braided A).whiskerL [x] (Include.unit A)) [y]))
      ((braided A).comp₁ (Include.tensor (A.tensor x A.unit) y)
        ((braided A).whiskerR
          ((braided A).comp₁ ((braided A).eqToHom₁ (congrArg (fun o => [o]) (A.G.comp₁_id x).symm))
            ((braided A).eqToHom₁ (List.append_nil [x]))) [y]))
      (H (I ((Include.inclusion A).t x (A.tensor A.unit y)))
        (L ((Include.inclusion A).homEquiv.toFun.mapObj x) (pack ((Include.inclusion A).lu y).hom))) := by
    refine hR1.cast rfl (congrArg (fun o => [o]) (A.G.assoc₁ x A.unit y).symm) ?_ ?_
    · change (monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ x A.unit y).symm))
          ((monoid A).comp₁
            ((monoid A).comp₁ (Include.tensor x (A.tensor A.unit y))
              ((monoid A).whiskerL [x] ((monoid A).comp₁ (Include.tensor A.unit y)
                ((monoid A).whiskerR (Include.unit A) [y]))))
            ((monoid A).id₁ _)) = _
      rw [b_comp₁_id, b_whiskerL_comp, braided_whisker_mid]
      simp only [b_assoc₁, b_eq_id, b_id_comp₁, b_comp₁_id]
    · change (monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ x A.unit y).symm))
          ((monoid A).comp₁
            ((monoid A).comp₁ (Include.tensor x (A.tensor A.unit y))
              ((monoid A).whiskerL [x]
                ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.id_comp₁ y).symm))
                  ((monoid A).id₁ _))))
            ((monoid A).id₁ _)) =
        (monoid A).comp₁ (Include.tensor (A.tensor x A.unit) y)
          ((monoid A).whiskerR
            ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.comp₁_id x).symm))
              ((monoid A).id₁ _)) [y])
      rw [b_comp₁_id, b_comp₁_id, b_comp₁_id,
        braided_whiskerL_eqToHom₁, braided_whiskerR_eqToHom₁]
      refine (braided_comp_lift_eq (congrArg ([x] ++ ·) (congrArg (fun o => [o]) (A.G.id_comp₁ y)))
        (congrArg (fun o => [o]) (A.G.assoc₁ x A.unit y).symm) _
        (by simp only [List.cons_append, List.nil_append, foldObj, tens_idR])).trans ?_
      exact (braided_comp_lift_eq (congrArg (· ++ [y]) (congrArg (fun o => [o]) (A.G.comp₁_id x)))
        rfl _ (by simp only [List.cons_append, List.nil_append, foldObj, tens_idR])).symm.trans
        (b_id_comp₁ _)
  have hL' : IsPlainAt
      ((braided A).comp₁
        ((braided A).comp₁ (Include.tensor (A.tensor x A.unit) y)
          ((braided A).whiskerR (Include.tensor x A.unit) [y]))
        ((braided A).whiskerR ((braided A).whiskerL [x] (Include.unit A)) [y]))
      ((braided A).comp₁ (Include.tensor (A.tensor x A.unit) y)
        ((braided A).whiskerR
          ((braided A).comp₁ ((braided A).eqToHom₁ (congrArg (fun o => [o]) (A.G.comp₁_id x).symm))
            ((braided A).eqToHom₁ (List.append_nil [x]))) [y]))
      (H (I ((Include.inclusion A).t (A.tensor x A.unit) y))
        (Rop ((Include.inclusion A).homEquiv.toFun.mapObj y) (pack ((Include.inclusion A).ru x).hom))) := by
    refine hL.cast rfl rfl ?_ ?_
    · change (monoid A).comp₁ ((monoid A).id₁ _)
          ((monoid A).comp₁
            ((monoid A).comp₁ (Include.tensor (A.tensor x A.unit) y)
              ((monoid A).whiskerR ((monoid A).comp₁ (Include.tensor x A.unit)
                ((monoid A).whiskerL [x] (Include.unit A))) [y]))
            ((monoid A).id₁ _)) = _
      rw [b_id_comp₁, b_comp₁_id, b_whiskerR_comp, b_assoc₁]
    · exact (b_id_comp₁ _).trans (b_comp₁_id _)
  exact IsPlainAt.eq hL' (IsPlainAt.ofV hR1' hR2)

private theorem b_comp_whiskerL {x y : List A.Obj} (a b : List A.Obj)
    (f : (monoid A).Hom x y) :
    (monoid A).whiskerL (a ++ b) f =
      (monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_assoc a b y).symm)
        ((monoid A).comp₁ ((monoid A).whiskerL a ((monoid A).whiskerL b f))
          ((monoid A).eqToHom₁ (List.append_assoc a b x))) := by
  have h : (monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_assoc a b y))
      ((monoid A).whiskerL (a ++ b) f) =
      (monoid A).comp₁ ((monoid A).whiskerL a ((monoid A).whiskerL b f))
        ((monoid A).eqToHom₁ (List.append_assoc a b x)) :=
    (braided A).G.comp_whiskerL₂ a b f
  have hm := congrArg (fun g => (monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_assoc a b y).symm) g) h
  change (monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_assoc a b y).symm)
      ((monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_assoc a b y))
        ((monoid A).whiskerL (a ++ b) f)) = _ at hm
  rw [← b_assoc₁, braided_eqToHom₁_inv, b_id_comp₁] at hm
  exact hm

private theorem b_whiskerR_comp_obj {x y : List A.Obj} (f : (monoid A).Hom x y)
    (a b : List A.Obj) :
    (monoid A).whiskerR ((monoid A).whiskerR f a) b =
      (monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_assoc y a b).symm)
        ((monoid A).comp₁ ((monoid A).whiskerR f (a ++ b))
          ((monoid A).eqToHom₁ (List.append_assoc x a b))) := by
  have h : (monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_assoc y a b))
      ((monoid A).whiskerR ((monoid A).whiskerR f a) b) =
      (monoid A).comp₁ ((monoid A).whiskerR f (a ++ b))
        ((monoid A).eqToHom₁ (List.append_assoc x a b)) :=
    (braided A).G.whiskerR_comp₂ f a b
  have hm := congrArg (fun g => (monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_assoc y a b).symm) g) h
  change (monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_assoc y a b).symm)
      ((monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_assoc y a b))
        ((monoid A).whiskerR ((monoid A).whiskerR f a) b)) = _ at hm
  rw [← b_assoc₁, braided_eqToHom₁_inv, b_id_comp₁] at hm
  exact hm

private theorem b_id_whiskerL {x y : List A.Obj} (f : (monoid A).Hom x y) :
    (monoid A).whiskerL [] f = f := by
  have h := (braided A).G.id_whiskerL₂ f
  change (monoid A).comp₁ ((monoid A).id₁ y) ((monoid A).whiskerL [] f) =
    (monoid A).comp₁ f ((monoid A).id₁ x) at h
  rw [b_id_comp₁, b_comp₁_id] at h
  exact h

private theorem b_whiskerR_id {x y : List A.Obj} (f : (monoid A).Hom x y) :
    (monoid A).whiskerR f [] =
      (monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_nil y).symm)
        ((monoid A).comp₁ f ((monoid A).eqToHom₁ (List.append_nil x))) := by
  have h : (monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_nil y))
      ((monoid A).whiskerR f []) =
      (monoid A).comp₁ f ((monoid A).eqToHom₁ (List.append_nil x)) :=
    (braided A).G.whiskerR_id₂ f
  have hm := congrArg (fun g => (monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_nil y).symm) g) h
  change (monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_nil y).symm)
      ((monoid A).comp₁ ((monoid A).eqToHom₁ (List.append_nil y))
        ((monoid A).whiskerR f [])) = _ at hm
  rw [← b_assoc₁, braided_eqToHom₁_inv, b_id_comp₁] at hm
  exact hm

private theorem b_eq_trans {x y z : List A.Obj} (p : x = y) (q : y = z) :
    (monoid A).comp₁ ((monoid A).eqToHom₁ q) ((monoid A).eqToHom₁ p) =
      (monoid A).eqToHom₁ (p.trans q) := by
  cases p; cases q; exact b_id_comp₁ _

theorem incl_tri_left (x y : A.Obj) :
    let J := Include.inclusion A
    let B := braided A
    H (A := B) (I (J.t (A.tensor A.unit x) y)) (Rop (J.homEquiv.toFun.mapObj y) (pack (J.lu x).hom)) =
    V (A := B) (H (pack (J.lu (A.tensor x y)).hom) (I (B.whiskerL B.unit (J.t x y))))
      (V (H (I (J.t A.unit (A.tensor x y))) (pack (B.G.interInv J.e (J.t x y))))
        (H (pack (J.a A.unit x y).hom)
          (I (B.whiskerR (B.whiskerR J.e (J.homEquiv.toFun.mapObj x)) (J.homEquiv.toFun.mapObj y))))) := by
  have hL : IsPlainAt _ _ (H (I ((Include.inclusion A).t (A.tensor A.unit x) y))
      (Rop ((Include.inclusion A).homEquiv.toFun.mapObj y) (pack (A := braided A) ((Include.inclusion A).lu x).hom))) :=
    IsPlainAt.ofH (IsPlainAt.ofI _) (IsPlainAt.ofR _ (IsPlainAt.ofPack _ (plain_incl_lu x)))
      (cleanL _ _) (cleanL _ _)
  have hR1 : IsPlainAt _ _ (H (pack (A := braided A) ((Include.inclusion A).lu (A.tensor x y)).hom)
      (I ((braided A).whiskerL (braided A).unit ((Include.inclusion A).t x y)))) :=
    IsPlainAt.ofH (IsPlainAt.ofPack _ (plain_incl_lu (A.tensor x y))) (IsPlainAt.ofI _)
      (clean_comp_short (short_liftR _ _)) (clean_comp_eqL _ _ (clean_eqL _ _))
  have hR2 : IsPlainAt _ _ (H (I ((Include.inclusion A).t A.unit (A.tensor x y)))
      (pack (A := braided A) ((braided A).G.interInv (Include.inclusion A).e ((Include.inclusion A).t x y)))) :=
    IsPlainAt.ofH (IsPlainAt.ofI _)
      (IsPlainAt.ofPack _ (plain_freeInterInv_lift (pathEq _) (pathEq _)))
      (cleanL _ _) (cleanL _ _)
  have hR3 : IsPlainAt _ _ (H (pack (A := braided A) ((Include.inclusion A).a A.unit x y).hom)
      (I ((braided A).whiskerR ((braided A).whiskerR (Include.inclusion A).e
        ((Include.inclusion A).homEquiv.toFun.mapObj x)) ((Include.inclusion A).homEquiv.toFun.mapObj y)))) :=
    IsPlainAt.ofH (IsPlainAt.ofPack _ (plain_incl_a A.unit x y)) (IsPlainAt.ofI _)
      (clean_comp_short (short_liftR _ _))
      (clean_comp_eqL _ _ (clean_comp_right_eqR _ _ (clean_comp_short (short_liftL _ _))))
  have hR23 := hR2.vcomp_cast hR3 rfl (congrArg (fun o => [o]) (A.G.assoc₁ A.unit x y).symm) (by
    change (monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ A.unit x y).symm))
        ((monoid A).comp₁ ((monoid A).comp₁ (Include.tensor A.unit (A.tensor x y))
          ((monoid A).comp₁ ((monoid A).whiskerL [A.unit] (Include.tensor x y))
            ((monoid A).whiskerR (Include.unit A) ([x] ++ [y])))) ((monoid A).id₁ _)) =
      (monoid A).comp₁
        ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ A.unit x y).symm))
          ((monoid A).comp₁ (Include.tensor A.unit (A.tensor x y))
            ((monoid A).comp₁ ((monoid A).whiskerL [A.unit] (Include.tensor x y))
              ((monoid A).eqToHom₁ (List.append_assoc [A.unit] [x] [y])))))
        ((monoid A).whiskerR ((monoid A).whiskerR (Include.unit A) [x]) [y])
    rw [b_comp₁_id, b_whiskerR_comp_obj]
    simp only [b_assoc₁, b_eq_id_any, b_id_comp₁, b_comp₁_id])
  have hR := hR1.vcomp_cast hR23 rfl (congrArg (fun o => [o]) (A.G.assoc₁ A.unit x y).symm) (by
    change (monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ A.unit x y).symm))
        ((monoid A).comp₁ ((monoid A).comp₁
          ((monoid A).comp₁ (Include.tensor A.unit (A.tensor x y))
            ((monoid A).whiskerR (Include.unit A) [A.tensor x y]))
          ((monoid A).whiskerL [] (Include.tensor x y))) ((monoid A).id₁ _)) =
      (monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ A.unit x y).symm))
        ((monoid A).comp₁ ((monoid A).comp₁ (Include.tensor A.unit (A.tensor x y))
          ((monoid A).comp₁ ((monoid A).whiskerR (Include.unit A) [A.tensor x y])
            ((monoid A).whiskerL [] (Include.tensor x y)))) ((monoid A).id₁ _))
    simp only [b_assoc₁])
  refine hL.eq_cast hR rfl rfl ?_ ?_
  · change (monoid A).comp₁ ((monoid A).id₁ _) ((monoid A).comp₁
        ((monoid A).comp₁ (Include.tensor (A.tensor A.unit x) y)
          ((monoid A).whiskerR ((monoid A).comp₁ (Include.tensor A.unit x)
            ((monoid A).whiskerR (Include.unit A) [x])) [y])) ((monoid A).id₁ _)) =
      (monoid A).comp₁
        ((monoid A).comp₁ (Include.tensor (A.tensor A.unit x) y)
          ((monoid A).whiskerR (Include.tensor A.unit x) [y]))
        ((monoid A).whiskerR ((monoid A).whiskerR (Include.unit A) [x]) [y])
    rw [b_id_comp₁, b_comp₁_id, b_whiskerR_comp, b_assoc₁]
  · change (monoid A).comp₁ ((monoid A).id₁ _) ((monoid A).comp₁
        ((monoid A).comp₁ (Include.tensor (A.tensor A.unit x) y)
          ((monoid A).whiskerR
            ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.id_comp₁ x).symm))
              ((monoid A).id₁ _)) [y])) ((monoid A).id₁ _)) =
      (monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ A.unit x y).symm))
        ((monoid A).comp₁ ((monoid A).comp₁
          ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.id_comp₁ (A.tensor x y)).symm))
            ((monoid A).id₁ _))
          ((monoid A).whiskerL [] (Include.tensor x y))) ((monoid A).id₁ _))
    rw [b_id_comp₁, b_comp₁_id, b_comp₁_id, b_comp₁_id, b_comp₁_id,
      b_id_whiskerL, braided_whiskerR_eqToHom₁, ← b_assoc₁, b_eq_trans]
    have h1 := braided_comp_lift_eq
      (congrArg (· ++ [y]) (congrArg (fun o => [o]) (A.G.id_comp₁ x))) rfl
      (Include.pair (A.tensor A.unit x) y)
      (by simp only [List.cons_append, List.nil_append, foldObj, tens_idR, tens_idL])
    have h2 := braided_comp_lift_eq rfl
      ((congrArg (fun o => [o]) (A.G.id_comp₁ (A.tensor x y)).symm).trans
        (congrArg (fun o => [o]) (A.G.assoc₁ A.unit x y).symm))
      (Include.pair x y)
      (by simp only [List.cons_append, List.nil_append, foldObj, tens_idR, tens_idL])
    rw [b_eq_id, b_id_comp₁] at h1
    rw [b_eq_id, b_comp₁_id] at h2
    exact h1.trans h2.symm

theorem incl_tri_right (x y : A.Obj) :
    let J := Include.inclusion A
    let B := braided A
    V (A := B) (H (pack (J.ru (A.tensor x y)).hom) (I (B.whiskerR (J.t x y) B.unit)))
      (H (I (J.t (A.tensor x y) A.unit)) (pack (B.inter (J.t x y) J.e))) =
    V (A := B) (H (I (J.t x (A.tensor y A.unit))) (L (J.homEquiv.toFun.mapObj x) (pack (J.ru y).hom)))
      (H (pack (J.a x y A.unit).hom)
        (I (B.whiskerL (B.tensor (J.homEquiv.toFun.mapObj x) (J.homEquiv.toFun.mapObj y)) J.e))) := by
  have hL1 : IsPlainAt _ _ (H (pack (A := braided A) ((Include.inclusion A).ru (A.tensor x y)).hom)
      (I ((braided A).whiskerR ((Include.inclusion A).t x y) (braided A).unit))) :=
    IsPlainAt.ofH (IsPlainAt.ofPack _ (plain_incl_ru (A.tensor x y))) (IsPlainAt.ofI _)
      (clean_comp_short (short_liftL _ _)) (clean_comp_eqL _ _ (clean_eqL _ _))
  have hL2 : IsPlainAt _ _ (H (I ((Include.inclusion A).t (A.tensor x y) A.unit))
      (pack (A := braided A) ((braided A).inter ((Include.inclusion A).t x y) (Include.inclusion A).e))) :=
    IsPlainAt.ofH (IsPlainAt.ofI _)
      (IsPlainAt.ofPack _ (plain_freeInter_lift (pathEq _) (pathEq _)))
      (cleanL _ _) (cleanL _ _)
  have hR1 : IsPlainAt _ _ (H (I ((Include.inclusion A).t x (A.tensor y A.unit)))
      (L ((Include.inclusion A).homEquiv.toFun.mapObj x) (pack (A := braided A) ((Include.inclusion A).ru y).hom))) :=
    IsPlainAt.ofH (IsPlainAt.ofI _) (IsPlainAt.ofL _ (IsPlainAt.ofPack _ (plain_incl_ru y)))
      (cleanL _ _) (cleanL _ _)
  have hR2 : IsPlainAt _ _ (H (pack (A := braided A) ((Include.inclusion A).a x y A.unit).hom)
      (I ((braided A).whiskerL ((braided A).tensor ((Include.inclusion A).homEquiv.toFun.mapObj x)
        ((Include.inclusion A).homEquiv.toFun.mapObj y)) (Include.inclusion A).e))) :=
    IsPlainAt.ofH (IsPlainAt.ofPack _ (plain_incl_a x y A.unit)) (IsPlainAt.ofI _)
      (clean_comp_short (short_liftR _ _))
      (clean_comp_eqL _ _ (clean_comp_right_eqR _ _ (clean_comp_short (short_liftL _ _))))
  have hL := hL1.vcomp_cast hL2 rfl rfl (by
    change (monoid A).comp₁ ((monoid A).id₁ _) ((monoid A).comp₁ ((monoid A).comp₁
        ((monoid A).comp₁ (Include.tensor (A.tensor x y) A.unit)
          ((monoid A).whiskerL [A.tensor x y] (Include.unit A)))
        ((monoid A).whiskerR (Include.tensor x y) [])) ((monoid A).id₁ _)) =
      (monoid A).comp₁ (Include.tensor (A.tensor x y) A.unit)
        ((monoid A).comp₁ ((monoid A).whiskerL [A.tensor x y] (Include.unit A))
          ((monoid A).whiskerR (Include.tensor x y) []))
    rw [b_id_comp₁, b_comp₁_id, b_assoc₁])
  have hR := hR1.vcomp_cast hR2 rfl (congrArg (fun o => [o]) (A.G.assoc₁ x y A.unit).symm) (by
    change (monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ x y A.unit).symm))
        ((monoid A).comp₁ ((monoid A).comp₁ (Include.tensor x (A.tensor y A.unit))
          ((monoid A).whiskerL [x] ((monoid A).comp₁ (Include.tensor y A.unit)
            ((monoid A).whiskerL [y] (Include.unit A))))) ((monoid A).id₁ _)) =
      (monoid A).comp₁
        ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ x y A.unit).symm))
          ((monoid A).comp₁ (Include.tensor x (A.tensor y A.unit))
            ((monoid A).comp₁ ((monoid A).whiskerL [x] (Include.tensor y A.unit))
              ((monoid A).eqToHom₁ (List.append_assoc [x] [y] [A.unit])))))
        ((monoid A).whiskerL ([x] ++ [y]) (Include.unit A))
    rw [b_comp₁_id, b_whiskerL_comp, b_comp_whiskerL]
    simp only [b_assoc₁, b_eq_id_any, b_id_comp₁, b_comp₁_id])
  refine hL.eq_cast hR rfl rfl ?_ ?_
  · change (monoid A).comp₁ ((monoid A).id₁ _) ((monoid A).comp₁
        ((monoid A).comp₁ (Include.tensor (A.tensor x y) A.unit)
          ((monoid A).comp₁ ((monoid A).whiskerR (Include.tensor x y) [A.unit])
            ((monoid A).whiskerL ([x] ++ [y]) (Include.unit A)))) ((monoid A).id₁ _)) =
      (monoid A).comp₁
        ((monoid A).comp₁ (Include.tensor (A.tensor x y) A.unit)
          ((monoid A).whiskerR (Include.tensor x y) [A.unit]))
        ((monoid A).whiskerL ([x] ++ [y]) (Include.unit A))
    rw [b_id_comp₁, b_comp₁_id, b_assoc₁]
  · change (monoid A).comp₁ ((monoid A).id₁ _) ((monoid A).comp₁
        ((monoid A).comp₁ ((monoid A).id₁ _) ((monoid A).comp₁
          ((monoid A).comp₁
            ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.comp₁_id (A.tensor x y)).symm))
              ((monoid A).eqToHom₁ (List.append_nil [A.tensor x y])))
            ((monoid A).whiskerR (Include.tensor x y) [])) ((monoid A).id₁ _))) ((monoid A).id₁ _)) =
      (monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ x y A.unit).symm))
        ((monoid A).comp₁ ((monoid A).comp₁ (Include.tensor x (A.tensor y A.unit))
          ((monoid A).whiskerL [x]
            ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.comp₁_id y).symm))
              ((monoid A).eqToHom₁ (List.append_nil [y]))))) ((monoid A).id₁ _))
    rw [b_whiskerR_id]
    simp only [b_eq_id_any, b_id_comp₁, b_comp₁_id]
    rw [braided_whiskerL_eqToHom₁]
    have h1 := braided_comp_lift_eq rfl
      (congrArg (fun o => [o]) (A.G.comp₁_id (A.tensor x y)).symm)
      (Include.pair x y)
      (by simp only [List.cons_append, List.nil_append, foldObj, tens_idR])
    have h2 := braided_comp_lift_eq
      (congrArg ([x] ++ ·) (congrArg (fun o => [o]) (A.G.comp₁_id y)))
      (congrArg (fun o => [o]) (A.G.assoc₁ x y A.unit).symm)
      (Include.pair x (A.tensor y A.unit))
      (by simp only [List.cons_append, List.nil_append, foldObj, tens_idR])
    rw [b_eq_id, b_comp₁_id] at h1
    exact h1.trans h2.symm

theorem incl_pentagon (w x y z : A.Obj) :
    let J := Include.inclusion A
    let B := braided A
    V (A := B) (H (pack (J.a w x (A.tensor y z)).hom)
        (I (B.whiskerL (B.tensor (J.homEquiv.toFun.mapObj w) (J.homEquiv.toFun.mapObj x)) (J.t y z))))
      (V (H (I (J.t (A.tensor w x) (A.tensor y z))) (pack (B.G.interInv (J.t w x) (J.t y z))))
        (H (pack (J.a (A.tensor w x) y z).hom)
          (I (B.whiskerR (B.whiskerR (J.t w x) (J.homEquiv.toFun.mapObj y)) (J.homEquiv.toFun.mapObj z))))) =
    V (A := B) (H (I (J.t w (A.tensor x (A.tensor y z)))) (L (J.homEquiv.toFun.mapObj w) (pack (J.a x y z).hom)))
      (V (H (pack (J.a w (A.tensor x y) z).hom)
          (I (B.whiskerR (B.whiskerL (J.homEquiv.toFun.mapObj w) (J.t x y)) (J.homEquiv.toFun.mapObj z))))
        (H (I (J.t (A.tensor (A.tensor w x) y) z)) (Rop (J.homEquiv.toFun.mapObj z) (pack (J.a w x y).hom)))) := by
  have hL1 : IsPlainAt _ _ (H (pack (A := braided A) ((Include.inclusion A).a w x (A.tensor y z)).hom)
      (I ((braided A).whiskerL ((braided A).tensor ((Include.inclusion A).homEquiv.toFun.mapObj w)
        ((Include.inclusion A).homEquiv.toFun.mapObj x)) ((Include.inclusion A).t y z)))) :=
    IsPlainAt.ofH (IsPlainAt.ofPack _ (plain_incl_a w x (A.tensor y z))) (IsPlainAt.ofI _)
      (clean_comp_short (short_liftR _ _))
      (clean_comp_eqL _ _ (clean_comp_right_eqR _ _ (clean_comp_short (short_liftL _ _))))
  have hL2 : IsPlainAt _ _ (H (I ((Include.inclusion A).t (A.tensor w x) (A.tensor y z)))
      (pack (A := braided A) ((braided A).G.interInv ((Include.inclusion A).t w x) ((Include.inclusion A).t y z)))) :=
    IsPlainAt.ofH (IsPlainAt.ofI _)
      (IsPlainAt.ofPack _ (plain_freeInterInv_lift (pathEq _) (pathEq _)))
      (cleanL _ _) (cleanL _ _)
  have hL3 : IsPlainAt _ _ (H (pack (A := braided A) ((Include.inclusion A).a (A.tensor w x) y z).hom)
      (I ((braided A).whiskerR ((braided A).whiskerR ((Include.inclusion A).t w x)
        ((Include.inclusion A).homEquiv.toFun.mapObj y)) ((Include.inclusion A).homEquiv.toFun.mapObj z)))) :=
    IsPlainAt.ofH (IsPlainAt.ofPack _ (plain_incl_a (A.tensor w x) y z)) (IsPlainAt.ofI _)
      (clean_comp_short (short_liftR _ _))
      (clean_comp_eqL _ _ (clean_comp_right_eqR _ _ (clean_comp_short (short_liftL _ _))))
  have hLa := (IsPlainAt.ofL ((Include.inclusion A).homEquiv.toFun.mapObj w)
    (IsPlainAt.ofPack _ (plain_incl_a x y z))).cast rfl
    (congrArg ([w] ++ ·) (congrArg (fun o => [o]) (A.G.assoc₁ x y z))) rfl rfl
  have hR1 := IsPlainAt.ofH (IsPlainAt.ofI ((Include.inclusion A).t w (A.tensor x (A.tensor y z))))
    hLa (cleanL _ _) (cleanL _ _)
  have hR2 : IsPlainAt _ _ (H (pack (A := braided A) ((Include.inclusion A).a w (A.tensor x y) z).hom)
      (I ((braided A).whiskerR ((braided A).whiskerL ((Include.inclusion A).homEquiv.toFun.mapObj w)
        ((Include.inclusion A).t x y)) ((Include.inclusion A).homEquiv.toFun.mapObj z)))) :=
    IsPlainAt.ofH (IsPlainAt.ofPack _ (plain_incl_a w (A.tensor x y) z)) (IsPlainAt.ofI _)
      (clean_comp_short (short_liftR _ _))
      (clean_comp_eqL _ _ (clean_comp_right_eqR _ _ (clean_comp_short (short_liftL _ _))))
  have hR3 : IsPlainAt _ _ (H (I ((Include.inclusion A).t (A.tensor (A.tensor w x) y) z))
      (Rop ((Include.inclusion A).homEquiv.toFun.mapObj z) (pack (A := braided A) ((Include.inclusion A).a w x y).hom))) :=
    IsPlainAt.ofH (IsPlainAt.ofI _) (IsPlainAt.ofR _ (IsPlainAt.ofPack _ (plain_incl_a w x y)))
      (cleanL _ _) (cleanL _ _)
  have hL23 := hL2.vcomp_cast hL3 rfl (congrArg (fun o => [o]) (A.G.assoc₁ (A.tensor w x) y z).symm) (by
    change (monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ (A.tensor w x) y z).symm))
        ((monoid A).comp₁ ((monoid A).comp₁ (Include.tensor (A.tensor w x) (A.tensor y z))
          ((monoid A).comp₁ ((monoid A).whiskerL [A.tensor w x] (Include.tensor y z))
            ((monoid A).whiskerR (Include.tensor w x) ([y] ++ [z])))) ((monoid A).id₁ _)) =
      (monoid A).comp₁
        ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ (A.tensor w x) y z).symm))
          ((monoid A).comp₁ (Include.tensor (A.tensor w x) (A.tensor y z))
            ((monoid A).comp₁ ((monoid A).whiskerL [A.tensor w x] (Include.tensor y z))
              ((monoid A).eqToHom₁ (List.append_assoc [A.tensor w x] [y] [z])))))
        ((monoid A).whiskerR ((monoid A).whiskerR (Include.tensor w x) [y]) [z])
    rw [b_comp₁_id, b_whiskerR_comp_obj]
    simp only [b_assoc₁, b_eq_id_any, b_id_comp₁, b_comp₁_id])
  have hL := hL1.vcomp_cast hL23 rfl (congrArg (fun o => [o]) (A.G.assoc₁ (A.tensor w x) y z).symm) (by
    change (monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ (A.tensor w x) y z).symm))
        ((monoid A).comp₁ ((monoid A).comp₁
          ((monoid A).comp₁ (Include.tensor (A.tensor w x) (A.tensor y z))
            ((monoid A).whiskerR (Include.tensor w x) [A.tensor y z]))
          ((monoid A).whiskerL ([w] ++ [x]) (Include.tensor y z))) ((monoid A).id₁ _)) =
      (monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ (A.tensor w x) y z).symm))
        ((monoid A).comp₁ ((monoid A).comp₁ (Include.tensor (A.tensor w x) (A.tensor y z))
          ((monoid A).comp₁ ((monoid A).whiskerR (Include.tensor w x) [A.tensor y z])
            ((monoid A).whiskerL ([w] ++ [x]) (Include.tensor y z)))) ((monoid A).id₁ _))
    simp only [b_assoc₁])
  have hR23 := hR2.vcomp_cast hR3 rfl
      (congrArg (fun o => [o]) (congrArg (fun t => A.tensor t z) (A.G.assoc₁ w x y).symm)) (by
    change (monoid A).comp₁ ((monoid A).eqToHom₁ _) ((monoid A).comp₁ ((monoid A).comp₁
        ((monoid A).comp₁ (Include.tensor (A.tensor w (A.tensor x y)) z)
          ((monoid A).whiskerR (Include.tensor w (A.tensor x y)) [z]))
        ((monoid A).whiskerR ((monoid A).whiskerL [w] (Include.tensor x y)) [z])) ((monoid A).id₁ _)) =
      (monoid A).comp₁ (Include.tensor (A.tensor (A.tensor w x) y) z)
        ((monoid A).whiskerR
          ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ w x y).symm))
            ((monoid A).comp₁ (Include.tensor w (A.tensor x y))
              ((monoid A).comp₁ ((monoid A).whiskerL [w] (Include.tensor x y))
                ((monoid A).eqToHom₁ (List.append_assoc [w] [x] [y]))))) [z])
    rw [b_comp₁_id, b_whiskerR_comp, b_whiskerR_comp, b_whiskerR_comp,
      braided_whiskerR_eqToHom₁, braided_whiskerR_eqToHom₁]
    simp only [b_eq_id_any, b_assoc₁]
    erw [b_comp₁_id]
    rw [← b_assoc₁, ← b_assoc₁, ← b_assoc₁, ← b_assoc₁]
    congr 2
    have h1 := braided_comp_lift_eq rfl
      (congrArg (fun o => [o]) (congrArg (fun t => A.tensor t z) (A.G.assoc₁ w x y).symm))
      (Include.pair (A.tensor w (A.tensor x y)) z)
      (by simp only [List.cons_append, List.nil_append, foldObj, tens_idR, tens_assoc])
    have h2 := braided_comp_lift_eq
      (congrArg (· ++ [z]) (congrArg (fun o => [o]) (A.G.assoc₁ w x y))) rfl
      (Include.pair (A.tensor (A.tensor w x) y) z)
      (by simp only [List.cons_append, List.nil_append, foldObj, tens_idR, tens_assoc])
    rw [b_eq_id, b_comp₁_id] at h1
    rw [b_eq_id, b_id_comp₁] at h2
    exact h1.trans h2.symm)
  have hR := hR1.vcomp_cast hR23 rfl
      (congrArg (fun o => [o])
        ((congrArg (A.tensor w) (A.G.assoc₁ x y z).symm).trans
          ((A.G.assoc₁ w (A.tensor x y) z).symm.trans
            (congrArg (fun t => A.tensor t z) (A.G.assoc₁ w x y).symm)))) (by
    change (monoid A).comp₁ ((monoid A).eqToHom₁ _) ((monoid A).comp₁
        ((monoid A).comp₁ (Include.tensor w (A.tensor x (A.tensor y z)))
          ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg ([w] ++ ·) (congrArg (fun o => [o]) (A.G.assoc₁ x y z))))
            ((monoid A).comp₁ ((monoid A).whiskerL [w] ((monoid A).comp₁ (Include.tensor (A.tensor x y) z)
              ((monoid A).whiskerR (Include.tensor x y) [z]))) ((monoid A).id₁ _)))) ((monoid A).id₁ _)) =
      (monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (congrArg (fun t => A.tensor t z) (A.G.assoc₁ w x y).symm)))
        ((monoid A).comp₁
          ((monoid A).comp₁
            ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ w (A.tensor x y) z).symm))
              ((monoid A).comp₁ (Include.tensor w (A.tensor (A.tensor x y) z))
                ((monoid A).comp₁ ((monoid A).whiskerL [w] (Include.tensor (A.tensor x y) z))
                  ((monoid A).eqToHom₁ (List.append_assoc [w] [A.tensor x y] [z])))))
            ((monoid A).whiskerR ((monoid A).whiskerL [w] (Include.tensor x y)) [z]))
          ((monoid A).id₁ _))
    rw [b_comp₁_id, b_comp₁_id, b_comp₁_id, b_whiskerL_comp, braided_whisker_mid]
    simp only [b_eq_id_any, b_id_comp₁, b_comp₁_id, b_assoc₁]
    have h1 := braided_comp_lift_eq (congrArg ([w] ++ ·) (congrArg (fun o => [o]) (A.G.assoc₁ x y z).symm))
      (congrArg (fun o => [o])
        ((congrArg (A.tensor w) (A.G.assoc₁ x y z).symm).trans
          ((A.G.assoc₁ w (A.tensor x y) z).symm.trans
            (congrArg (fun t => A.tensor t z) (A.G.assoc₁ w x y).symm))))
      (Include.pair w (A.tensor x (A.tensor y z)))
      (by simp only [List.cons_append, List.nil_append, foldObj, tens_idR, tens_assoc])
    have h2 := braided_comp_lift_eq rfl
      ((congrArg (fun o => [o]) (A.G.assoc₁ w (A.tensor x y) z).symm).trans
        (congrArg (fun o => [o]) (congrArg (fun t => A.tensor t z) (A.G.assoc₁ w x y).symm)))
      (Include.pair w (A.tensor (A.tensor x y) z))
      (by simp only [List.cons_append, List.nil_append, foldObj, tens_idR, tens_assoc])
    rw [b_eq_id, b_comp₁_id] at h2
    have hL_eq : (monoid A).comp₁
        ((monoid A).eqToHom₁ (congrArg (fun o => [o])
          ((congrArg (A.tensor w) (A.G.assoc₁ x y z).symm).trans
            ((A.G.assoc₁ w (A.tensor x y) z).symm.trans
              (congrArg (fun t => A.tensor t z) (A.G.assoc₁ w x y).symm)))))
        ((monoid A).comp₁ (Include.tensor w (A.tensor x (A.tensor y z)))
          ((monoid A).eqToHom₁ (congrArg ([w] ++ ·) (congrArg (fun o => [o]) (A.G.assoc₁ x y z))))) =
        (monoid A).comp₁
          ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (congrArg (fun t => A.tensor t z) (A.G.assoc₁ w x y).symm)))
          ((monoid A).comp₁
            ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ w (A.tensor x y) z).symm))
            (Include.tensor w (A.tensor (A.tensor x y) z))) := by
      rw [← b_assoc₁ ((monoid A).eqToHom₁ _) ((monoid A).eqToHom₁ _), b_eq_trans]
      exact h1.trans h2.symm
    rw [← b_assoc₁ (Include.tensor w (A.tensor x (A.tensor y z))), ← b_assoc₁ ((monoid A).eqToHom₁ _),
      hL_eq, b_assoc₁, b_assoc₁])
  refine hL.eq_cast hR rfl rfl ?_ ?_
  · change (monoid A).comp₁ ((monoid A).id₁ _) ((monoid A).comp₁
        ((monoid A).comp₁ ((monoid A).comp₁ (Include.tensor (A.tensor (A.tensor w x) y) z)
          ((monoid A).whiskerR (Include.tensor (A.tensor w x) y) [z]))
          ((monoid A).whiskerR ((monoid A).whiskerR (Include.tensor w x) [y]) [z])) ((monoid A).id₁ _)) =
      (monoid A).comp₁ (Include.tensor (A.tensor (A.tensor w x) y) z)
        ((monoid A).whiskerR ((monoid A).comp₁ (Include.tensor (A.tensor w x) y)
          ((monoid A).whiskerR (Include.tensor w x) [y])) [z])
    rw [b_id_comp₁, b_comp₁_id, b_whiskerR_comp, b_assoc₁]
  · change (monoid A).comp₁ ((monoid A).id₁ _) ((monoid A).comp₁
        ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ (A.tensor w x) y z).symm))
          ((monoid A).comp₁
            ((monoid A).comp₁
              ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ w x (A.tensor y z)).symm))
                ((monoid A).comp₁ (Include.tensor w (A.tensor x (A.tensor y z)))
                  ((monoid A).comp₁ ((monoid A).whiskerL [w] (Include.tensor x (A.tensor y z)))
                    ((monoid A).eqToHom₁ (List.append_assoc [w] [x] [A.tensor y z])))))
              ((monoid A).whiskerL ([w] ++ [x]) (Include.tensor y z)))
            ((monoid A).id₁ _))) ((monoid A).id₁ _)) =
      (monoid A).comp₁ ((monoid A).eqToHom₁ _) ((monoid A).comp₁
        ((monoid A).comp₁ (Include.tensor w (A.tensor x (A.tensor y z)))
          ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg ([w] ++ ·) (congrArg (fun o => [o]) (A.G.assoc₁ x y z))))
            ((monoid A).comp₁ ((monoid A).whiskerL [w]
              ((monoid A).comp₁ ((monoid A).eqToHom₁ (congrArg (fun o => [o]) (A.G.assoc₁ x y z).symm))
                ((monoid A).comp₁ (Include.tensor x (A.tensor y z))
                  ((monoid A).comp₁ ((monoid A).whiskerL [x] (Include.tensor y z))
                    ((monoid A).eqToHom₁ (List.append_assoc [x] [y] [z])))))) ((monoid A).id₁ _)))) ((monoid A).id₁ _))
    rw [b_whiskerL_comp, b_whiskerL_comp, b_whiskerL_comp,
      braided_whiskerL_eqToHom₁, braided_whiskerL_eqToHom₁, b_comp_whiskerL]
    simp only [b_eq_id_any, b_id_comp₁, b_comp₁_id, b_assoc₁]
    have hinv : (monoid A).comp₁
        ((monoid A).eqToHom₁ (congrArg ([w] ++ ·) (congrArg (fun o => [o]) (A.G.assoc₁ x y z))))
        ((monoid A).eqToHom₁ (congrArg ([w] ++ ·) (congrArg (fun o => [o]) (A.G.assoc₁ x y z).symm))) =
        (monoid A).id₁ _ := by
      rw [b_eq_trans, b_eq_id_any]
    rw [← b_assoc₁ ((monoid A).eqToHom₁ (congrArg ([w] ++ ·) (congrArg (fun o => [o]) (A.G.assoc₁ x y z)))),
      hinv]
    erw [b_id_comp₁, b_comp₁_id]
    rw [← b_assoc₁ ((monoid A).eqToHom₁ _), b_eq_trans]

#print axioms incl_tri_mid
#print axioms incl_tri_left
#print axioms incl_tri_right
#print axioms incl_pentagon

end InclusionMonoidal

#print axioms eval_pentagon
#print axioms eval_tri_mid
#print axioms eval_tri_left
#print axioms eval_tri_right

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
