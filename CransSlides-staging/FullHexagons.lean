import FullMonoidal

/-!
# Full Braided Hexagon Preservation (`b_hex₁` and `b_hex₂`)

Proves the braided hexagon preservation equations (`b_hex₁`, `b_hex₂`) for **both**:
1. `Slide.evaluation A.toBraidedGrayMonoid` (for ANY `A : FullBraidedGrayMonoid`), and
2. `Slide.Include.inclusion A.toBraidedGrayMonoid` (for ANY `A : FullBraidedGrayMonoid`).

Also establishes the two fundamental packed-cell decompositions of `evalR_iso` (`evalR_splitFirst`
and `evalR_splitSecond`) and the singleton normalization `evalR_singleton`.
-/

namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full
open Bridge FreeBraid Wire.Packed Cubical Slide
set_option autoImplicit false

section PackedAlgebra
variable {A : BraidedGrayMonoid}

theorem pack_isoA_trans {a b : A.Obj} {f g h : A.Hom a b}
    (u : IsoA A f g) (v : IsoA A g h) :
    pack (isoA_trans A u v).hom = V (pack v.hom) (pack u.hom) :=
  pv v.hom u.hom

theorem pack_isoA_symm_trans {a b : A.Obj} {f g h : A.Hom a b}
    (u : IsoA A f g) (v : IsoA A g h) :
    pack (isoA_trans A u v).inv = V (pack u.inv) (pack v.inv) :=
  pv u.inv v.inv

theorem V_I_left {a b : A.Obj} {f g : A.Hom a b} (u : A.Hom2 f g) :
    V (I g) (pack u) = pack u :=
  (pv (A.id₂ g) u).symm.trans (vl rfl u)

theorem V_I_right {a b : A.Obj} {f g : A.Hom a b} (u : A.Hom2 f g) :
    V (pack u) (I f) = pack u :=
  (pv u (A.id₂ f)).symm.trans (vr u rfl)

theorem V_I_left_eq {a b : A.Obj} {f g g' : A.Hom a b} (h : g = g') (u : A.Hom2 f g) :
    V (I g') (pack u) = pack u := by cases h; exact V_I_left u

theorem V_I_right_eq {a b : A.Obj} {f f' g : A.Hom a b} (h : f = f') (u : A.Hom2 f g) :
    V (pack u) (I f') = pack u := by cases h; exact V_I_right u

theorem H_I_eqToHom₁_left_eq {a b c d : A.Obj} {f g : A.Hom a b}
    (e : c = d) (hb : b = c) (u : A.Hom2 f g) :
    H (I (A.eqToHom₁ e)) (pack u) = pack u := by
  cases e; cases hb; exact (ph (A.id₂ (A.id₁ b)) u).symm.trans (hl rfl u)

theorem H_I_eqToHom₁_right_eq {a b c d : A.Obj} {f g : A.Hom c d}
    (u : A.Hom2 f g) (e : a = b) (hb : b = c) :
    H (pack u) (I (A.eqToHom₁ e)) = pack u := by
  cases e; cases hb; exact pre_id u

theorem V_assoc (P Q R : SetC A) : V (V P Q) R = V P (V Q R) := by
  funext z; apply propext; constructor
  · rintro ⟨x, y, f, g, h, pq, r, ⟨_, _, _, m, _, p, q, hp, hq, heq⟩, hr, hz⟩
    cases heq
    exact ⟨x, y, f, m, h, p, A.vcomp q r, hp, ⟨x, y, f, g, m, q, r, hq, hr, rfl⟩,
      hz.trans (congrArg Box.of (A.hom2Cat.vcomp_assoc p q r))⟩
  · rintro ⟨x, y, f, m, h, p, qr, hp, ⟨_, _, _, g, _, q, r, hq, hr, heq⟩, hz⟩
    cases heq
    exact ⟨x, y, f, g, h, A.vcomp p q, r, ⟨x, y, g, m, h, p, q, hp, hq, rfl⟩, hr,
      hz.trans (congrArg Box.of (A.hom2Cat.vcomp_assoc p q r).symm)⟩

theorem whiskerL_eqToHom₁ (x : A.Obj) {a b : A.Obj} (h : a = b) :
    A.whiskerL x (A.eqToHom₁ h) = A.eqToHom₁ (congrArg (A.tensor x) h) := by
  cases h; exact A.G.whiskerL₂_id x a

theorem whiskerR_eqToHom₁ {a b : A.Obj} (h : a = b) (x : A.Obj) :
    A.whiskerR (A.eqToHom₁ h) x = A.eqToHom₁ (congrArg (fun t => A.tensor t x) h) := by
  cases h; exact A.G.whiskerR₂_id a x

theorem I_R_congr {a a' b b' : A.Obj} (ha : a = a') (hb : b = b') :
    I (A.R a b) = I (A.R a' b') := by cases ha; cases hb; rfl

theorem I_evalB_congr {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p : Braid x₁ y₁) (q : Braid x₂ y₂) (hw : p.word = q.word) :
    I (evalB A p) = I (evalB A q) := by
  cases hx; cases hy; cases Braid.ext hw; rfl

theorem pack_isEqToHom₂_inv_src {a b : A.Obj} {f g : A.Hom a b} (e : A.homBicat.Iso2 f g)
    (h : A.hom2Cat.IsEqToHom₂ e.hom) : pack e.inv = I f := by
  obtain ⟨d, hd⟩ := h
  cases d
  have hi : A.hom2Cat.vcomp e.inv (A.hom2Cat.id₂ f) = A.hom2Cat.id₂ f := by
    have h0 := e.inv_hom
    rw [show e.hom = A.hom2Cat.id₂ f from hd] at h0
    exact h0
  rw [A.hom2Cat.vcomp_id] at hi
  rw [hi]

theorem H_V_distrib {a b c : A.Obj} {f₁ f₂ f₃ : A.Hom b c} {g₁ g₂ g₃ : A.Hom a b}
    (u₂ : A.Hom2 f₂ f₃) (u₁ : A.Hom2 f₁ f₂) (v₂ : A.Hom2 g₂ g₃) (v₁ : A.Hom2 g₁ g₂) :
    H (V (pack u₂) (pack u₁)) (V (pack v₂) (pack v₁)) =
      V (H (pack u₂) (pack v₂)) (H (pack u₁) (pack v₁)) := by
  rw [← pv, ← pv, ← ph, ← ph, ← ph, ← pv]
  exact congrArg (pack (A := A)) (A.hom2Cat.interchange u₂ u₁ v₂ v₁).symm

theorem pack_isEqToHom₂ {a b : A.Obj} {f g : A.Hom a b} {u : A.Hom2 f g}
    (h : A.hom2Cat.IsEqToHom₂ u) : pack u = I f := by
  obtain ⟨e, rfl⟩ := h; exact pack_eqToHom₂ e

theorem pack_isEqToHom₂_inv {a b : A.Obj} {f g : A.Hom a b} (e : A.homBicat.Iso2 f g)
    (h : A.hom2Cat.IsEqToHom₂ e.hom) : pack e.inv = I g := by
  obtain ⟨d, hd⟩ := h
  cases d
  have hi : A.hom2Cat.vcomp e.inv (A.hom2Cat.id₂ f) = A.hom2Cat.id₂ f := by
    have h0 := e.inv_hom
    rw [show e.hom = A.hom2Cat.id₂ f from hd] at h0
    exact h0
  rw [A.hom2Cat.vcomp_id] at hi
  rw [hi]

theorem pack_iso_inv_eq {a b : A.Obj} {f g : A.Hom a b}
    (u v : IsoA A f g) (h : pack u.hom = pack v.hom) :
    pack u.inv = pack v.inv := by
  have huv : u.hom = v.hom := inj h
  have hi : u.inv = v.inv := by
    have h1 := congrArg (fun t => A.hom2Cat.vcomp t v.inv) u.inv_hom
    rw [A.hom2Cat.id_vcomp, A.hom2Cat.vcomp_assoc, huv, v.hom_inv, A.hom2Cat.vcomp_id] at h1
    exact h1
  exact congrArg (pack (A := A)) hi

theorem pack_isoA_inv_eq {x y x' y' : A.Obj}
    {f g : A.Hom x y} {f' g' : A.Hom x' y'}
    (u : IsoA A f g) (v : IsoA A f' g')
    (h : pack u.hom = pack v.hom) :
    pack u.inv = pack v.inv := by
  have hb : pack v.hom (.of u.hom) := h ▸ (show pack u.hom (.of u.hom) from rfl)
  change Box.of u.hom = Box.of v.hom at hb
  have aux : ∀ {x₁ y₁ x₂ y₂ : A.Obj} {f₁ g₁ : A.Hom x₁ y₁} {f₂ g₂ : A.Hom x₂ y₂}
      {t₁ : A.Hom2 f₁ g₁} {t₂ : A.Hom2 f₂ g₂},
      Box.of t₁ = Box.of t₂ →
      ∀ (u : IsoA A f₁ g₁) (v : IsoA A f₂ g₂), u.hom = t₁ → v.hom = t₂ →
        pack u.inv = pack v.inv := by
    intro _ _ _ _ _ _ _ _ _ _ hbox u v hu hv
    cases hbox
    exact pack_iso_inv_eq u v (by rw [hu, hv])
  exact aux hb u v rfl rfl

theorem reP_inv {x y x' y' : A.Obj} (hx : x = x') (hy : y = y')
    {f g : A.Hom x y} (e : IsoA A f g) :
    pack (isoA_reidx A hx hy e).inv = pack e.inv := by
  cases hx; cases hy; rfl

theorem pack_pairIso_hom {a b c : A.Obj} {g h : A.Hom b c} {f l : A.Hom a b}
    (P : IsoA A g h) (Q : IsoA A f l) :
    pack (pairIso P Q).hom = H (pack P.hom) (pack Q.hom) :=
  ph P.hom Q.hom

theorem pack_pairIso_inv {a b c : A.Obj} {g h : A.Hom b c} {f l : A.Hom a b}
    (P : IsoA A g h) (Q : IsoA A f l) :
    pack (pairIso P Q).inv = H (pack P.inv) (pack Q.inv) :=
  ph P.inv Q.inv

theorem pack_whiskerL2_hom (x : A.Obj) {a b : A.Obj} {f g : A.Hom a b} (e : IsoA A f g) :
    pack (isoA_whiskerL2 A x e).hom = L x (pack e.hom) :=
  pl x e.hom

theorem pack_whiskerL2_inv (x : A.Obj) {a b : A.Obj} {f g : A.Hom a b} (e : IsoA A f g) :
    pack (isoA_whiskerL2 A x e).inv = L x (pack e.inv) :=
  pl x e.inv

theorem pack_whiskerR2_hom {a b : A.Obj} {f g : A.Hom a b} (e : IsoA A f g) (x : A.Obj) :
    pack (isoA_whiskerR2 A e x).hom = Rop x (pack e.hom) :=
  pr e.hom x

theorem pack_whiskerR2_inv {a b : A.Obj} {f g : A.Hom a b} (e : IsoA A f g) (x : A.Obj) :
    pack (isoA_whiskerR2 A e x).inv = Rop x (pack e.inv) :=
  pr e.inv x

private theorem splitFirst_reidx {M : BraidedGrayMonoid} (x y z : M.Obj) :
    M.splitFirst M.R x y z =
    reidxA M (M.G.assoc₁ x y z).symm (M.G.assoc₁ z x y)
      (M.comp₁ (M.whiskerR (M.R x z) y)
        (reidxA M rfl (M.G.assoc₁ x z y).symm (M.whiskerL x (M.R y z)))) := by
  unfold GrayMonoid.splitFirst GrayMonoid.eqToHom₁
  have h : ∀ {p₀ p₁ q₁ q₂ r₀ r₁ : M.Obj} (hp : p₀ = p₁) (hq : q₂ = q₁) (hr : r₁ = r₀)
      (g : M.Hom q₁ r₁) (f : M.Hom p₁ q₂),
      M.comp₁ (M.hom2Cat.eqToHom₁ hr)
        (M.comp₁ g (M.comp₁ (M.hom2Cat.eqToHom₁ hq) (M.comp₁ f (M.hom2Cat.eqToHom₁ hp)))) =
      reidxA M hp.symm hr (M.comp₁ g (reidxA M rfl hq f)) := by
    intro _ _ _ _ _ _ hp hq hr g f
    cases hp; cases hq; cases hr
    change M.hom2Cat.comp₁ (M.hom2Cat.id₁ _)
        (M.hom2Cat.comp₁ g (M.hom2Cat.comp₁ (M.hom2Cat.id₁ _)
          (M.hom2Cat.comp₁ f (M.hom2Cat.id₁ _)))) = _
    rw [M.hom2Cat.id_comp₁, M.hom2Cat.id_comp₁, M.hom2Cat.comp₁_id]; rfl
  exact h _ _ _ _ _

private theorem splitSecond_reidx {M : BraidedGrayMonoid} (x y z : M.Obj) :
    M.splitSecond M.R x y z =
    reidxA M (M.G.assoc₁ x y z) (M.G.assoc₁ y z x).symm
      (M.comp₁ (M.whiskerL y (M.R x z))
        (reidxA M rfl (M.G.assoc₁ y x z) (M.whiskerR (M.R x y) z))) := by
  unfold GrayMonoid.splitSecond GrayMonoid.eqToHom₁
  have h : ∀ {p₀ p₁ q₁ q₂ r₀ r₁ : M.Obj} (hp : p₀ = p₁) (hq : q₂ = q₁) (hr : r₁ = r₀)
      (g : M.Hom q₁ r₁) (f : M.Hom p₁ q₂),
      M.comp₁ (M.hom2Cat.eqToHom₁ hr)
        (M.comp₁ g (M.comp₁ (M.hom2Cat.eqToHom₁ hq) (M.comp₁ f (M.hom2Cat.eqToHom₁ hp)))) =
      reidxA M hp.symm hr (M.comp₁ g (reidxA M rfl hq f)) := by
    intro _ _ _ _ _ _ hp hq hr g f
    cases hp; cases hq; cases hr
    change M.hom2Cat.comp₁ (M.hom2Cat.id₁ _)
        (M.hom2Cat.comp₁ g (M.hom2Cat.comp₁ (M.hom2Cat.id₁ _)
          (M.hom2Cat.comp₁ f (M.hom2Cat.id₁ _)))) = _
    rw [M.hom2Cat.id_comp₁, M.hom2Cat.id_comp₁, M.hom2Cat.comp₁_id]; rfl
  exact h _ _ _ _ _

/-- Rewrite B1 (`hex₁_assoc`) in inverse form. -/
theorem hex₁_assoc_inv (A : FullBraidedGrayMonoid) (a b c d : A.Obj) :
    V (pack (A.hex₁ (A.tensor a b) c d).inv)
      (H (Rop c (pack (A.hex₁ a b d).inv)) (I (A.whiskerL (A.tensor a b) (A.R c d)))) =
    V (pack (A.hex₁ a (A.tensor b c) d).inv)
      (H (I (A.whiskerR (A.R a d) (A.tensor b c))) (L a (pack (A.hex₁ b c d).inv))) := by
  let M := A.toBraidedGrayMonoid
  let uL := isoA_trans M (asIso (M.hex₁ (M.tensor a b) c d))
      (isoA_trans M (isoA_eq M (splitFirst_reidx (M.tensor a b) c d))
        (isoA_reidx M _ _ (pairIso (isoA_whiskerR2 M (asIso (M.hex₁ a b d)) c) (isoA_id M _))))
  let uR := isoA_trans M (asIso (M.hex₁ a (M.tensor b c) d))
      (isoA_trans M (isoA_eq M (splitFirst_reidx a (M.tensor b c) d))
        (isoA_reidx M _ _ (pairIso (isoA_id M _) (isoA_reidx M rfl _ (isoA_whiskerL2 M a (asIso (M.hex₁ b c d)))))))
  have hL_hom : pack uL.hom =
      V (H (Rop c (pack (M.hex₁ a b d).hom)) (I (M.whiskerL (M.tensor a b) (M.R c d))))
        (pack (M.hex₁ (M.tensor a b) c d).hom) := by
    dsimp only [uL]
    rw [pack_isoA_trans, eql, reP, pack_pairIso_hom, pack_whiskerR2_hom]
    exact congrArg (fun t => V (H _ t) _) (reI _ _ _)
  have hR_hom : pack uR.hom =
      V (H (I (M.whiskerR (M.R a d) (M.tensor b c))) (L a (pack (M.hex₁ b c d).hom)))
        (pack (M.hex₁ a (M.tensor b c) d).hom) := by
    dsimp only [uR]
    rw [pack_isoA_trans, eql, reP, pack_pairIso_hom, reP, pack_whiskerL2_hom]
    rfl
  have hL_inv : pack uL.inv =
      V (pack (M.hex₁ (M.tensor a b) c d).inv)
        (H (Rop c (pack (M.hex₁ a b d).inv)) (I (M.whiskerL (M.tensor a b) (M.R c d)))) := by
    dsimp only [uL]
    rw [pack_isoA_symm_trans, pack_isoA_symm_trans]
    refine congrArg (V _) ?_
    have heq : pack (isoA_eq M (splitFirst_reidx (M.tensor a b) c d)).inv = I _ := identity _
    rw [heq, V_I_left, reP_inv, pack_pairIso_inv, pack_whiskerR2_inv]
    exact congrArg (H _) (reI _ _ _)
  have hR_inv : pack uR.inv =
      V (pack (M.hex₁ a (M.tensor b c) d).inv)
        (H (I (M.whiskerR (M.R a d) (M.tensor b c))) (L a (pack (M.hex₁ b c d).inv))) := by
    dsimp only [uR]
    rw [pack_isoA_symm_trans, pack_isoA_symm_trans]
    refine congrArg (V _) ?_
    have heq : pack (isoA_eq M (splitFirst_reidx a (M.tensor b c) d)).inv = I _ := identity _
    rw [heq, V_I_left, reP_inv, pack_pairIso_inv, reP_inv, pack_whiskerL2_inv]
    rfl
  rw [← hL_inv, ← hR_inv]
  exact pack_isoA_inv_eq uL uR (hL_hom.trans ((A.hex₁_assoc a b c d).trans hR_hom.symm))

/-- Rewrite B2 (`hex₂_assoc`) in inverse form. -/
theorem hex₂_assoc_inv (A : FullBraidedGrayMonoid) (a b c d : A.Obj) :
    V (pack (A.hex₂ a (A.tensor b c) d).inv)
      (H (I (A.whiskerL (A.tensor b c) (A.R a d))) (Rop d (pack (A.hex₂ a b c).inv))) =
    V (pack (A.hex₂ a b (A.tensor c d)).inv)
      (H (L b (pack (A.hex₂ a c d).inv)) (I (A.whiskerR (A.R a b) (A.tensor c d)))) := by
  let M := A.toBraidedGrayMonoid
  let uL := isoA_trans M (asIso (M.hex₂ a (M.tensor b c) d))
      (isoA_trans M (isoA_eq M (splitSecond_reidx a (M.tensor b c) d))
        (isoA_reidx M _ _ (pairIso (isoA_id M _) (isoA_reidx M rfl _ (isoA_whiskerR2 M (asIso (M.hex₂ a b c)) d)))))
  let uR := isoA_trans M (asIso (M.hex₂ a b (M.tensor c d)))
      (isoA_trans M (isoA_eq M (splitSecond_reidx a b (M.tensor c d)))
        (isoA_reidx M _ _ (pairIso (isoA_whiskerL2 M b (asIso (M.hex₂ a c d))) (isoA_id M _))))
  have hL_hom : pack uL.hom =
      V (H (I (M.whiskerL (M.tensor b c) (M.R a d))) (Rop d (pack (M.hex₂ a b c).hom)))
        (pack (M.hex₂ a (M.tensor b c) d).hom) := by
    dsimp only [uL]
    rw [pack_isoA_trans, eql, reP, pack_pairIso_hom, reP, pack_whiskerR2_hom]
    rfl
  have hR_hom : pack uR.hom =
      V (H (L b (pack (M.hex₂ a c d).hom)) (I (M.whiskerR (M.R a b) (M.tensor c d))))
        (pack (M.hex₂ a b (M.tensor c d)).hom) := by
    dsimp only [uR]
    rw [pack_isoA_trans, eql, reP, pack_pairIso_hom, pack_whiskerL2_hom]
    exact congrArg (fun t => V (H _ t) _) (reI _ _ _)
  have hL_inv : pack uL.inv =
      V (pack (M.hex₂ a (M.tensor b c) d).inv)
        (H (I (M.whiskerL (M.tensor b c) (M.R a d))) (Rop d (pack (M.hex₂ a b c).inv))) := by
    dsimp only [uL]
    rw [pack_isoA_symm_trans, pack_isoA_symm_trans]
    refine congrArg (V _) ?_
    have heq : pack (isoA_eq M (splitSecond_reidx a (M.tensor b c) d)).inv = I _ := identity _
    rw [heq, V_I_left, reP_inv, pack_pairIso_inv, reP_inv, pack_whiskerR2_inv]
    rfl
  have hR_inv : pack uR.inv =
      V (pack (M.hex₂ a b (M.tensor c d)).inv)
        (H (L b (pack (M.hex₂ a c d).inv)) (I (M.whiskerR (M.R a b) (M.tensor c d)))) := by
    dsimp only [uR]
    rw [pack_isoA_symm_trans, pack_isoA_symm_trans]
    refine congrArg (V _) ?_
    have heq : pack (isoA_eq M (splitSecond_reidx a b (M.tensor c d))).inv = I _ := identity _
    rw [heq, V_I_left, reP_inv, pack_pairIso_inv, pack_whiskerL2_inv]
    exact congrArg (H _) (reI _ _ _)
  rw [← hL_inv, ← hR_inv]
  exact pack_isoA_inv_eq uL uR (hL_hom.trans ((A.hex₂_assoc a b c d).trans hR_hom.symm))

end PackedAlgebra

section EvalRUnfold

private theorem L_unit {A : BraidedGrayMonoid} {x y : A.Obj} {f g : A.Hom x y}
    (u : A.Hom2 f g) : L A.unit (pack u) = pack u := by
  rw [← pl]
  have h := congrArg (pack (A := A)) (A.G.id_whiskerL₃ u)
  exact (hl _ _).symm.trans ((vl _ _).symm.trans (h.trans ((vr _ _).trans (hr _ _))))

private theorem H_V_right {A : BraidedGrayMonoid} {a b c : A.Obj}
    {f g : A.Hom b c} {p q r : A.Hom a b}
    (u : A.Hom2 f g) (v₂ : A.Hom2 q r) (v₁ : A.Hom2 p q) :
    H (pack u) (V (pack v₂) (pack v₁)) = V (H (I g) (pack v₂)) (H (pack u) (pack v₁)) :=
  (congrArg (fun t => H t _) (V_I_left u).symm).trans (H_V_distrib (A.id₂ g) u v₂ v₁)

private theorem H_V_right' {A : BraidedGrayMonoid} {a b c : A.Obj}
    {f g : A.Hom b c} {p q r : A.Hom a b}
    (u : A.Hom2 f g) (v₂ : A.Hom2 q r) (v₁ : A.Hom2 p q) :
    H (pack u) (V (pack v₂) (pack v₁)) = V (H (pack u) (pack v₂)) (H (I f) (pack v₁)) :=
  (congrArg (fun t => H t _) (V_I_right u).symm).trans (H_V_distrib u (A.id₂ f) v₂ v₁)

private theorem H_V_left {A : BraidedGrayMonoid} {a b c : A.Obj}
    {p q r : A.Hom b c} {f g : A.Hom a b}
    (u₂ : A.Hom2 q r) (u₁ : A.Hom2 p q) (v : A.Hom2 f g) :
    H (V (pack u₂) (pack u₁)) (pack v) = V (H (pack u₂) (I g)) (H (pack u₁) (pack v)) :=
  (congrArg (fun t => H _ t) (V_I_left v).symm).trans (H_V_distrib u₂ u₁ (A.id₂ g) v)

private theorem H_V_left' {A : BraidedGrayMonoid} {a b c : A.Obj}
    {p q r : A.Hom b c} {f g : A.Hom a b}
    (u₂ : A.Hom2 q r) (u₁ : A.Hom2 p q) (v : A.Hom2 f g) :
    H (V (pack u₂) (pack u₁)) (pack v) = V (H (pack u₂) (pack v)) (H (pack u₁) (I f)) :=
  (congrArg (fun t => H _ t) (V_I_right v).symm).trans (H_V_distrib u₂ u₁ v (A.id₂ f))

private theorem L_H_eq {A : BraidedGrayMonoid} (a : A.Obj) {x y₁ y₂ z : A.Obj}
    {g h : A.Hom y₂ z} {f k : A.Hom x y₁} (hy : y₁ = y₂) (u : A.Hom2 g h) (v : A.Hom2 f k) :
    L a (H (pack u) (pack v)) = H (L a (pack u)) (L a (pack v)) := by
  cases hy; rw [← ph, lh]

private theorem Rop_H_eq {A : BraidedGrayMonoid} (a : A.Obj) {x y₁ y₂ z : A.Obj}
    {g h : A.Hom y₂ z} {f k : A.Hom x y₁} (hy : y₁ = y₂) (u : A.Hom2 g h) (v : A.Hom2 f k) :
    Rop a (H (pack u) (pack v)) = H (Rop a (pack u)) (Rop a (pack v)) := by
  cases hy; rw [← ph, rh]

private theorem H_V_right_eq {A : BraidedGrayMonoid} {a b₁ b₂ c : A.Obj}
    {f g : A.Hom b₂ c} {p q r : A.Hom a b₁} (hb : b₁ = b₂)
    (u : A.Hom2 f g) (v₂ : A.Hom2 q r) (v₁ : A.Hom2 p q) :
    H (pack u) (V (pack v₂) (pack v₁)) = V (H (I g) (pack v₂)) (H (pack u) (pack v₁)) := by
  cases hb; exact H_V_right u v₂ v₁

private theorem H_V_right'_eq {A : BraidedGrayMonoid} {a b₁ b₂ c : A.Obj}
    {f g : A.Hom b₂ c} {p q r : A.Hom a b₁} (hb : b₁ = b₂)
    (u : A.Hom2 f g) (v₂ : A.Hom2 q r) (v₁ : A.Hom2 p q) :
    H (pack u) (V (pack v₂) (pack v₁)) = V (H (pack u) (pack v₂)) (H (I f) (pack v₁)) := by
  cases hb; exact H_V_right' u v₂ v₁

private theorem H_V_left_eq {A : BraidedGrayMonoid} {a b₁ b₂ c : A.Obj}
    {p q r : A.Hom b₂ c} {f g : A.Hom a b₁} (hb : b₁ = b₂)
    (u₂ : A.Hom2 q r) (u₁ : A.Hom2 p q) (v : A.Hom2 f g) :
    H (V (pack u₂) (pack u₁)) (pack v) = V (H (pack u₂) (I g)) (H (pack u₁) (pack v)) := by
  cases hb; exact H_V_left u₂ u₁ v

private theorem H_V_left'_eq {A : BraidedGrayMonoid} {a b₁ b₂ c : A.Obj}
    {p q r : A.Hom b₂ c} {f g : A.Hom a b₁} (hb : b₁ = b₂)
    (u₂ : A.Hom2 q r) (u₁ : A.Hom2 p q) (v : A.Hom2 f g) :
    H (V (pack u₂) (pack u₁)) (pack v) = V (H (pack u₂) (pack v)) (H (pack u₁) (I f)) := by
  cases hb; exact H_V_left' u₂ u₁ v

private theorem H_assoc_pack_eq {A : BraidedGrayMonoid} {a b₁ b₂ c₁ c₂ d : A.Obj}
    {f₁ f₂ : A.Hom c₂ d} {g₁ g₂ : A.Hom b₂ c₁} {h₁ h₂ : A.Hom a b₁}
    (hb : b₁ = b₂) (hc : c₁ = c₂) (u : A.Hom2 f₁ f₂) (v : A.Hom2 g₁ g₂) (w : A.Hom2 h₁ h₂) :
    H (H (pack u) (pack v)) (pack w) = H (pack u) (H (pack v) (pack w)) := by
  cases hb; cases hc; rw [← ph, ← ph, ← ph, ← ph]
  have k := congrArg (pack (A := A)) (A.hom2Cat.hcomp_assoc u v w)
  exact (vl _ _).symm.trans (k.trans (vr _ _))

private theorem L_V3_of_eq {A : BraidedGrayMonoid} (a : A.Obj)
    {x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : A.Obj}
    {f₀ g₀ : A.Hom x₀ y₀} {f₁ g₁ : A.Hom x₁ y₁} {f₂ g₂ : A.Hom x₂ y₂}
    {f₃ g₃ : A.Hom x₃ y₃} {f₄ g₄ : A.Hom x₄ y₄}
    {w : A.Hom2 f₀ g₀} {u : A.Hom2 f₁ g₁} {v₁ : A.Hom2 f₂ g₂} {v₂ : A.Hom2 f₃ g₃} {c : A.Hom2 f₄ g₄}
    (h : pack w = V (pack u) (V (H (pack v₁) (pack v₂)) (pack c))) :
    L a (pack w) = V (L a (pack u)) (V (H (L a (pack v₁)) (L a (pack v₂))) (L a (pack c))) := by
  have hw : V (pack u) (V (H (pack v₁) (pack v₂)) (pack c)) (.of w) := h ▸ rfl
  rcases hw with ⟨_, _, _, _, _, p, qr, hp, ⟨_, _, _, _, _, q, r, ⟨_, _, _, _, _, _, _, q₁, q₂, hq₁, hq₂, hq⟩, hr, hqr⟩, hEq⟩
  unfold pack at hp hq₁ hq₂ hr
  cases hp; cases hq₁; cases hq₂; cases hr; cases hq; cases hqr; cases hEq
  rw [lv, lv, lh]

private theorem Rop_V3_of_eq {A : BraidedGrayMonoid} (a : A.Obj)
    {x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : A.Obj}
    {f₀ g₀ : A.Hom x₀ y₀} {f₁ g₁ : A.Hom x₁ y₁} {f₂ g₂ : A.Hom x₂ y₂}
    {f₃ g₃ : A.Hom x₃ y₃} {f₄ g₄ : A.Hom x₄ y₄}
    {w : A.Hom2 f₀ g₀} {u : A.Hom2 f₁ g₁} {v₁ : A.Hom2 f₂ g₂} {v₂ : A.Hom2 f₃ g₃} {c : A.Hom2 f₄ g₄}
    (h : pack w = V (pack u) (V (H (pack v₁) (pack v₂)) (pack c))) :
    Rop a (pack w) = V (Rop a (pack u)) (V (H (Rop a (pack v₁)) (Rop a (pack v₂))) (Rop a (pack c))) := by
  have hw : V (pack u) (V (H (pack v₁) (pack v₂)) (pack c)) (.of w) := h ▸ rfl
  rcases hw with ⟨_, _, _, _, _, p, qr, hp, ⟨_, _, _, _, _, q, r, ⟨_, _, _, _, _, _, _, q₁, q₂, hq₁, hq₂, hq⟩, hr, hqr⟩, hEq⟩
  unfold pack at hp hq₁ hq₂ hr
  cases hp; cases hq₁; cases hq₂; cases hr; cases hq; cases hqr; cases hEq
  rw [rv, rv, rh]

private theorem H_V3_right_of_eq {A : BraidedGrayMonoid}
    {a b₁ b₂ c : A.Obj} {f g : A.Hom b₂ c} {p q : A.Hom a b₁}
    {x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : A.Obj}
    {f₁ g₁ : A.Hom x₁ y₁} {f₂ g₂ : A.Hom x₂ y₂} {f₃ g₃ : A.Hom x₃ y₃} {f₄ g₄ : A.Hom x₄ y₄}
    (hb : b₁ = b₂) (t : A.Hom2 f g) {w : A.Hom2 p q}
    {u : A.Hom2 f₁ g₁} {v₁ : A.Hom2 f₂ g₂} {v₂ : A.Hom2 f₃ g₃} {d : A.Hom2 f₄ g₄}
    (h : pack w = V (pack u) (V (H (pack v₁) (pack v₂)) (pack d))) :
    H (pack t) (pack w) =
      V (H (I g) (pack u)) (V (H (pack t) (H (pack v₁) (pack v₂))) (H (I f) (pack d))) := by
  cases hb
  have hw : V (pack u) (V (H (pack v₁) (pack v₂)) (pack d)) (.of w) := h ▸ rfl
  rcases hw with ⟨_, _, _, _, _, pu, qr, hpu, ⟨_, _, _, _, _, pq, pd, ⟨_, _, _, _, _, _, _, q₁, q₂, hq₁, hq₂, hpq⟩, hpd, hqr⟩, hEq⟩
  unfold pack at hpu hq₁ hq₂ hpd
  cases hpu; cases hq₁; cases hq₂; cases hpd; cases hpq; cases hqr; cases hEq
  rw [pv, H_V_right, pv, H_V_right', ph]

private theorem H_V3_left_of_eq {A : BraidedGrayMonoid}
    {a b₁ b₂ c : A.Obj} {p q : A.Hom b₂ c} {f g : A.Hom a b₁}
    {x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : A.Obj}
    {f₁ g₁ : A.Hom x₁ y₁} {f₂ g₂ : A.Hom x₂ y₂} {f₃ g₃ : A.Hom x₃ y₃} {f₄ g₄ : A.Hom x₄ y₄}
    (hb : b₁ = b₂) {w : A.Hom2 p q} (t : A.Hom2 f g)
    {u : A.Hom2 f₁ g₁} {v₁ : A.Hom2 f₂ g₂} {v₂ : A.Hom2 f₃ g₃} {d : A.Hom2 f₄ g₄}
    (h : pack w = V (pack u) (V (H (pack v₁) (pack v₂)) (pack d))) :
    H (pack w) (pack t) =
      V (H (pack u) (I g)) (V (H (H (pack v₁) (pack v₂)) (pack t)) (H (pack d) (I f))) := by
  cases hb
  have hw : V (pack u) (V (H (pack v₁) (pack v₂)) (pack d)) (.of w) := h ▸ rfl
  rcases hw with ⟨_, _, _, _, _, pu, qr, hpu, ⟨_, _, _, _, _, pq, pd, ⟨_, _, _, _, _, _, _, q₁, q₂, hq₁, hq₂, hpq⟩, hpd, hqr⟩, hEq⟩
  unfold pack at hpu hq₁ hq₂ hpd
  cases hpu; cases hq₁; cases hq₂; cases hpd; cases hpq; cases hqr; cases hEq
  rw [pv, H_V_left, pv, H_V_left', ph]

private theorem evalB_comp_congr {A : BraidedGrayMonoid}
    {x₁ x₂ y₁ y₂ z₁ z₂ : List A.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    (b₁ : Braid y₁ z₁) (c₁ : Braid x₁ y₁) (b₂ : Braid y₂ z₂) (c₂ : Braid x₂ y₂)
    (hb : b₁.word = b₂.word) (hc : c₁.word = c₂.word) :
    pack (evalB_comp A b₁ c₁).hom = pack (evalB_comp A b₂ c₂).hom := by
  cases hx; cases hy; cases hz; cases Braid.ext hb; cases Braid.ext hc; rfl

private theorem L_evalB_comp {A : BraidedGrayMonoid} (x : List A.Obj) {a b c : List A.Obj}
    (p : Braid b c) (q : Braid a b) :
    L (foldObj A x) (pack (evalB_comp A p q).hom) =
      pack (evalB_comp A (Braid.whiskerL x p) (Braid.whiskerL x q)).hom :=
  (pl _ _).symm.trans (Side.allBasis (A := A) (s := .left) x p q).symm

private theorem Rop_evalB_comp {A : BraidedGrayMonoid} (x : List A.Obj) {a b c : List A.Obj}
    (p : Braid b c) (q : Braid a b) :
    Rop (foldObj A x) (pack (evalB_comp A p q).hom) =
      pack (evalB_comp A (Braid.whiskerR p x) (Braid.whiskerR q x)).hom :=
  (pr _ _).symm.trans (Side.allBasis (A := A) (s := .right) x p q).symm

private theorem R_unit {A : BraidedGrayMonoid} {x y : A.Obj} {f g : A.Hom x y}
    (u : A.Hom2 f g) : Rop A.unit (pack u) = pack u := by
  rw [← pr]
  have h := congrArg (pack (A := A)) (A.G.whiskerR_id₃ u)
  exact (hl _ _).symm.trans ((vl _ _).symm.trans (h.trans ((vr _ _).trans (hr _ _))))

private theorem reidxB_eq_reidx {A : BraidedGrayMonoid} {x₁ x₂ y₁ y₂ : List A.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (p : Braid x₁ y₁) (q : Braid x₂ y₂)
    (hw : p.word = q.word) :
    Braid.reidx hx hy p = q := by
  cases hx; cases hy; exact Braid.ext hw

theorem evalR_iso_nil {A : BraidedGrayMonoid} (y : List A.Obj) :
    pack (evalR_iso (A := A) [] y).hom = I (A.R A.unit (foldObj A y)) := by
  unfold evalR_iso
  rw [identity]
  have h1 : evalB A (Braid.R [] y) =
      reidxA A rfl (congrArg (foldObj A) (List.append_nil y).symm) (A.id₁ (foldObj A y)) :=
    evalB_eq_reidxA A (Braid.R [] y)
  rw [h1, reI, A.R_unitL (foldObj A y), I_eqToHom₁]
  exact congrArg (IdS (A := A)) (A.G.id_comp₁ (foldObj A y)).symm

private theorem pack_evalB_comp_right_id {A : BraidedGrayMonoid} {x y z : List A.Obj}
    (b : Braid y z) (e : Braid x y) (he : e.word = []) :
    pack (evalB_comp A b e).hom = I (evalB A b) := by
  have hx : x = y := by
    have h := e.target
    rw [he] at h
    exact h
  cases hx
  have heid : e = Braid.id x := Braid.ext he
  cases heid
  exact (congrArg (pack (A := A)) (rightUnit A b)).trans
    ((pack_eqToHom₂ _).trans (congrArg (I (A := A)) (congrArg (evalB A) (Braid.comp_id b))))

private theorem pack_evalB_comp_left_id {A : BraidedGrayMonoid} {x y z : List A.Obj}
    (e : Braid y z) (b : Braid x y) (he : e.word = []) :
    pack (evalB_comp A e b).hom = I (evalB A b) := by
  have hy : y = z := by
    have h := e.target
    rw [he] at h
    exact h
  cases hy
  have heid : e = Braid.id y := Braid.ext he
  cases heid
  exact (congrArg (pack (A := A)) (leftUnit A b)).trans
    ((pack_eqToHom₂ _).trans (congrArg (I (A := A)) (congrArg (evalB A) (Braid.id_comp b))))

private theorem pack_evalR_iso_cons_unfold {A : BraidedGrayMonoid} (a : A.Obj) (x' y : List A.Obj)
    (e1 : IsoA A (evalB A (Braid.R [a] y))
      (reidxA A (foldObj_append A [a] y).symm (foldObj_append A y [a]).symm
        (A.R (foldObj A [a]) (foldObj A y)))) :
    let eR := isoA_reidx A (foldObj_append A ([a] ++ y) x').symm (foldObj_append A (y ++ [a]) x').symm
      (isoA_whiskerR2 A e1 (foldObj A x'))
    let eL := isoA_reidx A ((foldObj_append A [a] (x' ++ y)).symm.trans (congrArg (foldObj A) (List.append_assoc [a] x' y)))
      ((foldObj_append A [a] (y ++ x')).symm.trans (congrArg (foldObj A) (List.append_assoc [a] y x').symm))
      (isoA_whiskerL2 A (foldObj A [a]) (evalR_iso (A := A) x' y))
    pack (A.hcomp eR.hom eL.hom) =
      H (Rop (foldObj A x') (pack e1.hom)) (L (foldObj A [a]) (pack (evalR_iso (A := A) x' y).hom)) := by
  dsimp only
  rw [ph, reP, reP, pack_whiskerR2_hom, pack_whiskerL2_hom]

theorem evalR_iso_cons (A : FullBraidedGrayMonoid) (a : A.Obj) (x' y : List A.Obj) :
    pack (evalR_iso (A := A.toBraidedGrayMonoid) (a :: x') y).hom =
      V (pack (A.hex₁ (foldObj A.toBraidedGrayMonoid [a]) (foldObj A.toBraidedGrayMonoid x')
            (foldObj A.toBraidedGrayMonoid y)).inv)
        (V (H (Rop (foldObj A.toBraidedGrayMonoid x')
                (pack (evalR_iso (A := A.toBraidedGrayMonoid) [a] y).hom))
              (L (foldObj A.toBraidedGrayMonoid [a])
                (pack (evalR_iso (A := A.toBraidedGrayMonoid) x' y).hom)))
          (pack (evalB_comp A.toBraidedGrayMonoid (Braid.whiskerR (Braid.R [a] y) x')
            (Braid.reidx (List.append_assoc [a] x' y) (List.append_assoc [a] y x').symm
              (Braid.whiskerL [a] (Braid.R x' y)))).hom)) := by
  let M := A.toBraidedGrayMonoid
  -- Unfold outer `evalR_iso` on LHS (`a :: x'`) and on RHS (`[a]`):
  -- Both expose the exact same `evalR_left1 a y`!
  conv => lhs; unfold evalR_iso
  dsimp only
  rw [eql, pack_isoA_trans, pack_isoA_trans, eql, eqr, reP, reP, eql, ph, reP, reP, reP]
  conv =>
    rhs; arg 2; arg 1; arg 1; arg 2; arg 1
    unfold evalR_iso
  dsimp only
  rw [eql, pack_isoA_trans, pack_isoA_trans, eql, eqr, reP, reP, eql, ph, reP, reP, reP]
  -- Convert `isoA_whiskerR✝` and `isoA_whiskerL✝` to `Rop` and `L`:
  erw [pr, pl, pr, pl]
  -- Now simplify the `[a]` instance on RHS using `hex₁_unitM`, `evalR_iso_nil`, `rightUnit`, `R_unit`:
  have hhexM : pack (M.hex₁ (foldObj M [a]) (foldObj M []) (foldObj M y)).inv =
      I (M.R (M.tensor (foldObj M [a]) M.unit) (foldObj M y)) :=
    pack_isEqToHom₂_inv_src (M.hex₁ (foldObj M [a]) M.unit (foldObj M y)) (A.hex₁_unitM _ _)
  rw [hhexM]
  -- Simplify `evalB_comp` on both LHS and RHS:
  have hcomp_eq : ∀ (zs : List M.Obj) (b1 : Braid ([a] ++ y ++ zs) (y ++ [a] ++ zs))
      (b2 : Braid (([a] ++ zs) ++ y) ([a] ++ y ++ zs))
      (b2' : Braid (([a] ++ zs) ++ y) ([a] ++ y ++ zs)),
      b2.word = b2'.word →
      pack (evalB_comp M b1 b2).hom = pack (evalB_comp M b1 b2').hom := by
    intro _ _ _ _ hw; cases Braid.ext hw; rfl
  have hcomp_nil : pack (evalB_comp M (Braid.whiskerR (Braid.R [a] y) [])
      (Braid.reidx (List.append_assoc [a] [] y) (List.append_assoc [a] y []).symm
        (Braid.whiskerL [a] (Braid.R [] y)))).hom =
      I (evalB M (Braid.whiskerR (Braid.R [a] y) [])) :=
    pack_evalB_comp_right_id _ _ rfl
  erw [hcomp_eq x' _ _ (Braid.reidx (List.append_assoc [a] x' y) (List.append_assoc [a] y x').symm
      (Braid.whiskerL [a] (Braid.R x' y))) rfl]
  erw [hcomp_eq [] _ _ (Braid.reidx (List.append_assoc [a] [] y) (List.append_assoc [a] y []).symm
      (Braid.whiskerL [a] (Braid.R [] y))) rfl]
  rw [hcomp_nil, evalR_iso_nil, show foldObj M [] = M.unit from rfl, R_unit, L_I,
    M.R_unitL, whiskerL_eqToHom₁]
  erw [H_I_eqToHom₁_right_eq _ _
    ((congrArg (M.tensor (foldObj M [a])) (M.G.comp₁_id (foldObj M y))).trans
      (foldObj_append M [a] y).symm)]
  have hI_src : I (M.R (M.tensor (foldObj M [a]) M.unit) (foldObj M y)) =
      I (reidxA M (foldObj_append M [a] y).symm (foldObj_append M y [a]).symm
        (M.R (foldObj M [a]) (foldObj M y))) :=
    (I_R_congr (M.G.comp₁_id (foldObj M [a])) rfl).trans (reI _ _ _).symm
  have hI_dom : I (evalB M (Braid.whiskerR (Braid.R [a] y) [])) =
      I (evalB M (Braid.R [a] y)) :=
    I_evalB_congr (List.append_nil _) (List.append_nil _) _ _ rfl
  rw [hI_src, hI_dom, V_I_left, V_I_right, V_assoc]

theorem evalR_splitFirst (A : FullBraidedGrayMonoid) (x y z : List A.Obj) :
    pack (evalR_iso (A := A.toBraidedGrayMonoid) (x ++ y) z).hom =
      V (pack (A.hex₁ (foldObj A.toBraidedGrayMonoid x) (foldObj A.toBraidedGrayMonoid y)
            (foldObj A.toBraidedGrayMonoid z)).inv)
        (V (H (Rop (foldObj A.toBraidedGrayMonoid y)
                (pack (evalR_iso (A := A.toBraidedGrayMonoid) x z).hom))
              (L (foldObj A.toBraidedGrayMonoid x)
                (pack (evalR_iso (A := A.toBraidedGrayMonoid) y z).hom)))
          (pack (evalB_comp A.toBraidedGrayMonoid (Braid.whiskerR (Braid.R x z) y)
            (Braid.reidx (List.append_assoc x y z).symm (List.append_assoc x z y).symm
              (Braid.whiskerL x (Braid.R y z)))).hom)) := by
  let M := A.toBraidedGrayMonoid
  induction x with
  | nil =>
    have hhexL : pack (M.hex₁ (foldObj M []) (foldObj M y) (foldObj M z)).inv =
        I (M.R (M.tensor M.unit (foldObj M y)) (foldObj M z)) :=
      pack_isEqToHom₂_inv_src (M.hex₁ M.unit (foldObj M y) (foldObj M z)) (A.hex₁_unitL _ _)
    have hcomp_nil : pack (evalB_comp M (Braid.whiskerR (Braid.R [] z) y)
        (Braid.reidx (List.append_assoc [] y z).symm (List.append_assoc [] z y).symm
          (Braid.whiskerL [] (Braid.R y z)))).hom =
        I (evalB M (Braid.reidx (List.append_assoc [] y z).symm (List.append_assoc [] z y).symm
          (Braid.whiskerL [] (Braid.R y z)))) :=
      pack_evalB_comp_left_id _ _ rfl
    rw [hhexL, hcomp_nil, evalR_iso_nil, show foldObj M [] = M.unit from rfl,
      L_unit, R_I, M.R_unitL, whiskerR_eqToHom₁]
    erw [H_I_eqToHom₁_left_eq _ ((foldObj_append M z y).trans
      (congrArg (fun t => M.tensor t (foldObj M y)) (M.G.id_comp₁ (foldObj M z)).symm))]
    have hI_src : I (M.R (M.tensor M.unit (foldObj M y)) (foldObj M z)) =
        I (reidxA M (foldObj_append M y z).symm (foldObj_append M z y).symm
          (M.R (foldObj M y) (foldObj M z))) :=
      (I_R_congr (M.G.id_comp₁ (foldObj M y)) rfl).trans (reI _ _ _).symm
    have hI_dom : I (evalB M (Braid.reidx (List.append_assoc [] y z).symm (List.append_assoc [] z y).symm
        (Braid.whiskerL [] (Braid.R y z)))) = I (evalB M (Braid.R y z)) :=
      I_evalB_congr rfl rfl _ _ (shiftWord_zero _)
    rw [hI_src, hI_dom, V_I_right, V_I_left]
    rfl
  | cons a x' ih =>
    change pack (evalR_iso (A := M) (a :: (x' ++ y)) z).hom = _
    rw [evalR_iso_cons A a (x' ++ y) z]
    let e_a := (evalR_iso (A := M) [a] z).hom
    let e_x := (evalR_iso (A := M) x' z).hom
    let e_y := (evalR_iso (A := M) y z).hom
    let fa := foldObj M [a]
    let fx := foldObj M x'
    let fy := foldObj M y
    let fz := foldObj M z
    let c_xy := (evalB_comp M (Braid.whiskerR (Braid.R x' z) y)
      (Braid.reidx (List.append_assoc x' y z).symm (List.append_assoc x' z y).symm
        (Braid.whiskerL x' (Braid.R y z)))).hom
    let c_ax := (evalB_comp M (Braid.whiskerR (Braid.R [a] z) x')
      (Braid.reidx (List.append_assoc [a] x' z).symm (List.append_assoc [a] z x').symm
        (Braid.whiskerL [a] (Braid.R x' z)))).hom
    have hxy : foldObj M (x' ++ y) = M.tensor fx fy := foldObj_append M x' y
    have hax : foldObj M (a :: x') = M.tensor fa fx := foldObj_append M [a] x'
    have ih' : pack (evalR_iso (A := M) (x' ++ y) z).hom =
        V (pack (A.hex₁ fx fy fz).inv)
          (V (H (pack (M.whiskerR2 e_x fy)) (pack (M.whiskerL2 fx e_y))) (pack c_xy)) := by
      rw [pr, pl]; exact ih
    have hL_ih : pack (M.whiskerL2 fa (evalR_iso (A := M) (x' ++ y) z).hom) =
        V (pack (M.whiskerL2 fa (A.hex₁ fx fy fz).inv))
          (V (H (pack (M.whiskerL2 fa (M.whiskerR2 e_x fy)))
                (pack (M.whiskerL2 fa (M.whiskerL2 fx e_y))))
            (pack (M.whiskerL2 fa c_xy))) := by
      have h := L_V3_of_eq fa ih'
      rw [← pl, ← pl, ← pl, ← pl, ← pl] at h
      exact h
    have hax_eq : pack (evalR_iso (A := M) (a :: x') z).hom =
        V (pack (A.hex₁ fa fx fz).inv)
          (V (H (pack (M.whiskerR2 e_a fx)) (pack (M.whiskerL2 fa e_x))) (pack c_ax)) := by
      rw [pr, pl]; exact evalR_iso_cons A a x' z
    have hR_ax : pack (M.whiskerR2 (evalR_iso (A := M) (a :: x') z).hom fy) =
        V (pack (M.whiskerR2 (A.hex₁ fa fx fz).inv fy))
          (V (H (pack (M.whiskerR2 (M.whiskerR2 e_a fx) fy))
                (pack (M.whiskerR2 (M.whiskerL2 fa e_x) fy)))
            (pack (M.whiskerR2 c_ax fy))) := by
      have h := Rop_V3_of_eq fy hax_eq
      rw [← pr, ← pr, ← pr, ← pr, ← pr] at h
      exact h
    change V (pack (A.hex₁ fa (foldObj M (x' ++ y)) fz).inv)
        (V (H (Rop (foldObj M (x' ++ y)) (pack e_a)) (L fa (pack (evalR_iso (A := M) (x' ++ y) z).hom))) _) =
      V (pack (A.hex₁ (foldObj M (a :: x')) fy fz).inv)
        (V (H (Rop fy (pack (evalR_iso (A := M) (a :: x') z).hom)) (L (foldObj M (a :: x')) (pack e_y))) _)
    rw [← pr, ← pl, ← pr, ← pl]
    have hbL : M.tensor fa (foldObj M (z ++ (x' ++ y))) =
        M.tensor (foldObj M ([a] ++ z)) (foldObj M (x' ++ y)) := by
      rw [foldObj_append M z (x' ++ y), foldObj_append M [a] z]; exact (M.G.assoc₁ _ _ _).symm
    have hbR : M.tensor (foldObj M (a :: x')) (foldObj M (z ++ y)) =
        M.tensor (foldObj M ((a :: x') ++ z)) fy := by
      rw [foldObj_append M z y, foldObj_append M (a :: x') z]; exact (M.G.assoc₁ _ _ _).symm
    rw [H_V3_right_of_eq hbL (M.whiskerR2 e_a (foldObj M (x' ++ y))) hL_ih]
    rw [H_V3_left_of_eq hbR (M.whiskerL2 (foldObj M (a :: x')) e_y) hR_ax]
    -- Reassociate `V` on both sides into `(Top) ∘ (Mid) ∘ (Bot)`:
    rw [← V_assoc (pack (A.hex₁ fa (foldObj M (x' ++ y)) fz).inv)]
    rw [← V_assoc (pack (A.hex₁ (foldObj M (a :: x')) fy fz).inv)]
    -- Layer 1 (Top): B1 (`hex₁_assoc_inv`)
    have hTop : V (pack (A.hex₁ fa (foldObj M (x' ++ y)) fz).inv)
        (H (I (M.whiskerR (reidxA M (foldObj_append M [a] z).symm (foldObj_append M z [a]).symm (M.R fa fz)) (foldObj M (x' ++ y))))
          (pack (M.whiskerL2 fa (A.hex₁ fx fy fz).inv))) =
      V (pack (A.hex₁ (foldObj M (a :: x')) fy fz).inv)
        (H (pack (M.whiskerR2 (A.hex₁ fa fx fz).inv fy))
          (I (M.whiskerL (foldObj M (a :: x')) (reidxA M (foldObj_append M y z).symm (foldObj_append M z y).symm (M.R fy fz))))) := by
      rw [hxy, hax, pr, pl]
      have hI1 : I (M.whiskerR (reidxA M (foldObj_append M [a] z).symm (foldObj_append M z [a]).symm (M.R fa fz)) (M.tensor fx fy)) =
          I (M.whiskerR (M.R fa fz) (M.tensor fx fy)) := by
        rw [← R_I, reI, R_I]
      have hI2 : I (M.whiskerL (M.tensor fa fx) (reidxA M (foldObj_append M y z).symm (foldObj_append M z y).symm (M.R fy fz))) =
          I (M.whiskerL (M.tensor fa fx) (M.R fy fz)) := by
        rw [← L_I, reI, L_I]
      rw [hI1, hI2]
      exact (hex₁_assoc_inv A fa fx fy fz).symm
    -- Layer 2 (Middle): `H_assoc_pack_eq` + `rr`, `lr_comm`, `ll`
    have hMid : H (pack (M.whiskerR2 e_a (foldObj M (x' ++ y))))
        (H (pack (M.whiskerL2 fa (M.whiskerR2 e_x fy)))
          (pack (M.whiskerL2 fa (M.whiskerL2 fx e_y)))) =
      H (H (pack (M.whiskerR2 (M.whiskerR2 e_a fx) fy))
          (pack (M.whiskerR2 (M.whiskerL2 fa e_x) fy)))
        (pack (M.whiskerL2 (foldObj M (a :: x')) e_y)) := by
      have h1 : pack (M.whiskerR2 e_a (foldObj M (x' ++ y))) =
          pack (M.whiskerR2 (M.whiskerR2 e_a fx) fy) := by
        rw [hxy, pr, pr, pr, rr]
      have h2 : pack (M.whiskerL2 fa (M.whiskerR2 e_x fy)) =
          pack (M.whiskerR2 (M.whiskerL2 fa e_x) fy) := by
        rw [pl, pr, pr, pl, lr_comm]
      have h3 : pack (M.whiskerL2 fa (M.whiskerL2 fx e_y)) =
          pack (M.whiskerL2 (foldObj M (a :: x')) e_y) := by
        rw [hax, pl, pl, pl, ll]
      rw [h1, h2, h3]
      refine (H_assoc_pack_eq ?_ ?_ _ _ _).symm
      · rw [foldObj_append, foldObj_append, hax]
        exact (M.G.assoc₁ _ _ _).symm.trans (congrArg (fun t => M.tensor t fy) (M.G.assoc₁ _ _ _))
      · rw [foldObj_append, foldObj_append]
        exact congrArg (fun t => M.tensor t fy) (M.G.assoc₁ _ _ _).symm
    -- Layer 3 (Bottom): `assoc_image`
    have hBot : V (H (I (M.whiskerR (evalB M (Braid.R [a] z)) (foldObj M (x' ++ y))))
          (pack (M.whiskerL2 fa c_xy)))
        (pack (evalB_comp M (Braid.whiskerR (Braid.R [a] z) (x' ++ y))
          (Braid.reidx (List.append_assoc [a] (x' ++ y) z).symm (List.append_assoc [a] z (x' ++ y)).symm
            (Braid.whiskerL [a] (Braid.R (x' ++ y) z)))).hom) =
      V (H (pack (M.whiskerR2 c_ax fy))
          (I (M.whiskerL (foldObj M (a :: x')) (evalB M (Braid.R y z)))))
        (pack (evalB_comp M (Braid.whiskerR (Braid.R (a :: x') z) y)
          (Braid.reidx (List.append_assoc (a :: x') y z).symm (List.append_assoc (a :: x') z y).symm
            (Braid.whiskerL (a :: x') (Braid.R y z)))).hom) := by
      let w0 := ([a] ++ x') ++ y ++ z
      let w1 := [a] ++ (x' ++ (z ++ y))
      let w2 := [a] ++ ((z ++ x') ++ y)
      let w3 := (z ++ [a]) ++ (x' ++ y)
      let p1 : Braid w2 w3 :=
        Braid.reidx (by simp [w2, List.append_assoc]) (by simp [w3, List.append_assoc])
          (Braid.whiskerR (Braid.R [a] z) (x' ++ y))
      let p2 : Braid w1 w2 :=
        Braid.reidx (by simp [w1, List.append_assoc]) (by simp [w2, List.append_assoc])
          (Braid.whiskerL [a] (Braid.whiskerR (Braid.R x' z) y))
      let p3 : Braid w0 w1 :=
        Braid.reidx (by simp [w0, List.append_assoc]) (by simp [w1])
          (Braid.whiskerL ([a] ++ x') (Braid.R y z))
      have hassoc := assoc_image M p1 p2 p3
      have hI_p1 : I (M.whiskerR (evalB M (Braid.R [a] z)) (foldObj M (x' ++ y))) = I (evalB M p1) := by
        rw [← reI (foldObj_append M ([a] ++ z) (x' ++ y)).symm (foldObj_append M (z ++ [a]) (x' ++ y)).symm,
          ← evalB_whiskerR]
        exact I_evalB_congr (by simp [w2, List.append_assoc]) (by simp [w3, List.append_assoc]) _ _ rfl
      have hI_p3 : I (M.whiskerL (foldObj M (a :: x')) (evalB M (Braid.R y z))) = I (evalB M p3) := by
        rw [← reI (foldObj_append M (a :: x') (y ++ z)).symm (foldObj_append M (a :: x') (z ++ y)).symm,
          ← evalB_whiskerL]
        exact I_evalB_congr (by simp [w0, List.append_assoc]) (by simp [w1]) _ _ rfl
      have hL_p23 : pack (M.whiskerL2 fa c_xy) = pack (evalB_comp M p2 p3).hom := by
        rw [pl, L_evalB_comp]
        exact evalB_comp_congr (by simp [w0, List.append_assoc]) (by simp [w1])
          (by simp [w2, List.append_assoc]) _ _ _ _ rfl
          (by change shiftWord [a].length (shiftWord x'.length (Braid.R y z).word) =
                shiftWord ([a] ++ x').length (Braid.R y z).word
              rw [shiftWord_add, List.length_append])
      have hR_p12 : pack (M.whiskerR2 c_ax fy) = pack (evalB_comp M p1 p2).hom := by
        rw [pr, Rop_evalB_comp]
        exact evalB_comp_congr (by simp [w1, List.append_assoc]) (by simp [w2, List.append_assoc])
          (by simp [w3, List.append_assoc]) _ _ _ _ rfl rfl
      have hcL : pack (evalB_comp M (Braid.whiskerR (Braid.R [a] z) (x' ++ y))
            (Braid.reidx (List.append_assoc [a] (x' ++ y) z).symm (List.append_assoc [a] z (x' ++ y)).symm
              (Braid.whiskerL [a] (Braid.R (x' ++ y) z)))).hom =
          pack (evalB_comp M p1 (p2.comp p3)).hom :=
        evalB_comp_congr (by simp [w0, List.append_assoc]) (by simp [w2, List.append_assoc])
          (by simp [w3, List.append_assoc]) _ _ _ _ rfl (by
            have hw : (Braid.R (x' ++ y) z).word =
                ((Braid.whiskerR (Braid.R x' z) y).comp
                  (Braid.reidx rfl (List.append_assoc x' z y).symm
                    (Braid.whiskerL x' (Braid.R y z)))).word :=
              congrArg Braid.word (Braid.first_strict x' y z)
            change shiftWord [a].length (Braid.R (x' ++ y) z).word =
              appNF (shiftWord [a].length (Braid.R x' z).word)
                (shiftWord ([a] ++ x').length (Braid.R y z).word)
            rw [hw]
            change shiftWord [a].length (appNF (Braid.R x' z).word (shiftWord x'.length (Braid.R y z).word)) = _
            rw [← appNF_shift, shiftWord_add, List.length_append])
      have hcR : pack (evalB_comp M (Braid.whiskerR (Braid.R (a :: x') z) y)
            (Braid.reidx (List.append_assoc (a :: x') y z).symm (List.append_assoc (a :: x') z y).symm
              (Braid.whiskerL (a :: x') (Braid.R y z)))).hom =
          pack (evalB_comp M (p1.comp p2) p3).hom :=
        evalB_comp_congr (by simp [w0, List.append_assoc]) (by simp [w1, List.append_assoc])
          (by simp [w3, List.append_assoc]) _ _ _ _
          (congrArg Braid.word (Braid.first_strict [a] x' z)) rfl
      rw [hI_p1, hI_p3, hL_p23, hR_p12, hcL, hcR]
      exact hassoc.symm
    -- Combine Top, Mid, Bot!
    simp only [V_assoc]
    rw [← V_assoc (pack (A.hex₁ fa (foldObj M (x' ++ y)) fz).inv), hTop, V_assoc, hMid, hBot]

private theorem collapse_evalR_single (A : FullBraidedGrayMonoid) (a : A.Obj) (w : List A.Obj)
    (e1 : IsoA A.toBraidedGrayMonoid (evalB A.toBraidedGrayMonoid (Braid.R [a] w))
      (reidxA A.toBraidedGrayMonoid (foldObj_append A.toBraidedGrayMonoid [a] w).symm
        (foldObj_append A.toBraidedGrayMonoid w [a]).symm
        (A.R (foldObj A.toBraidedGrayMonoid [a]) (foldObj A.toBraidedGrayMonoid w))))
    (b2 : Braid (([a] ++ []) ++ w) ([a] ++ w ++ []))
    (hw : b2.word = (Braid.reidx (List.append_assoc [a] [] w) (List.append_assoc [a] w []).symm
      (Braid.whiskerL [a] (Braid.R [] w))).word) :
    V (V (pack (A.hex₁ (foldObj A.toBraidedGrayMonoid [a]) (foldObj A.toBraidedGrayMonoid [])
            (foldObj A.toBraidedGrayMonoid w)).inv)
        (H (Rop (foldObj A.toBraidedGrayMonoid []) (pack e1.hom))
          (L (foldObj A.toBraidedGrayMonoid [a]) (pack (evalR_iso (A := A.toBraidedGrayMonoid) [] w).hom))))
      (pack (evalB_comp A.toBraidedGrayMonoid (Braid.whiskerR (Braid.R [a] w) []) b2).hom) =
    pack e1.hom := by
  let M := A.toBraidedGrayMonoid
  have hhexM : pack (M.hex₁ (foldObj M [a]) (foldObj M []) (foldObj M w)).inv =
      I (M.R (M.tensor (foldObj M [a]) M.unit) (foldObj M w)) :=
    pack_isEqToHom₂_inv_src (M.hex₁ (foldObj M [a]) M.unit (foldObj M w)) (A.hex₁_unitM _ _)
  have hcomp_nil : pack (evalB_comp M (Braid.whiskerR (Braid.R [a] w) []) b2).hom =
      I (evalB M (Braid.whiskerR (Braid.R [a] w) [])) := by
    have heq : pack (evalB_comp M (Braid.whiskerR (Braid.R [a] w) []) b2).hom =
        pack (evalB_comp M (Braid.whiskerR (Braid.R [a] w) [])
          (Braid.reidx (List.append_assoc [a] [] w) (List.append_assoc [a] w []).symm
            (Braid.whiskerL [a] (Braid.R [] w)))).hom := by
      cases Braid.ext hw; rfl
    rw [heq]
    exact pack_evalB_comp_right_id _ _ rfl
  rw [hhexM, hcomp_nil, evalR_iso_nil]
  erw [R_unit (u := e1.hom)]
  rw [L_I, M.R_unitL, whiskerL_eqToHom₁]
  erw [H_I_eqToHom₁_right_eq _ _
    ((congrArg (M.tensor (foldObj M [a])) (M.G.comp₁_id (foldObj M w))).trans
      (foldObj_append M [a] w).symm)]
  have hI_src : I (M.R (M.tensor (foldObj M [a]) M.unit) (foldObj M w)) =
      I (reidxA M (foldObj_append M [a] w).symm (foldObj_append M w [a]).symm
        (M.R (foldObj M [a]) (foldObj M w))) :=
    (I_R_congr (M.G.comp₁_id (foldObj M [a])) rfl).trans (reI _ _ _).symm
  have hI_dom : I (evalB M (Braid.whiskerR (Braid.R [a] w) [])) =
      I (evalB M (Braid.R [a] w)) :=
    I_evalB_congr (List.append_nil _) (List.append_nil _) _ _ rfl
  rw [hI_src, hI_dom, V_I_left, V_I_right]

/-- Unfold `evalR_iso [a] []` to the identity cell on `A.R (foldObj [a]) unit`. -/
theorem evalR_iso_single_nil (A : FullBraidedGrayMonoid) (a : A.Obj) :
    pack (evalR_iso (A := A.toBraidedGrayMonoid) [a] []).hom =
      I (A.R (foldObj A.toBraidedGrayMonoid [a]) A.unit) := by
  let M := A.toBraidedGrayMonoid
  conv => lhs; unfold evalR_iso
  dsimp only
  rw [eql, pack_isoA_trans, pack_isoA_trans, eql, eqr, reP, reP, eql, ph, reP, reP, reP]
  erw [pr, pl, collapse_evalR_single A a [] _ _ rfl, identity]
  have h1 : evalB M (Braid.R [a] []) =
      reidxA M (congrArg (foldObj M) (List.append_nil [a]).symm) rfl (M.id₁ (foldObj M [a])) :=
    evalB_eq_reidxA M (Braid.R [a] [])
  rw [h1, reI, M.R_unitR (foldObj M [a]), I_eqToHom₁]
  exact congrArg (IdS (A := M)) (M.G.comp₁_id (foldObj M [a])).symm

private theorem I_evalB_R_singleton {A : BraidedGrayMonoid} (a b : A.Obj) :
    I (evalB A (Braid.R [a] [b])) = I (A.R a b) := by
  rw [val_braid]
  have hw : (Braid.R [a] [b]).word = [(0, false)] := by
    simp [Braid.R, tileR, tileR1, nf, ins]
  have aux : ∀ (w : List Step), w = [(0, false)] → I (evalWord A w [a, b]) = I (A.R a b) := by
    intro w h; subst h
    change I (A.comp₁ (evalStep A 0 false [a, b]) (A.id₁ (foldObj A [a, b]))) = I (A.R a b)
    rw [← hh, pre_id]
    change I (reidxA A _ _ (A.whiskerR (A.R a b) A.unit)) = I (A.R a b)
    erw [reI, ← R_I, R_unit]
  exact aux (Braid.R [a] [b]).word hw

/-- Unfold `evalR_iso [a] (b :: y')` via `hex₂`. -/
theorem evalR_iso_single_cons (A : FullBraidedGrayMonoid) (a b : A.Obj) (y' : List A.Obj) :
    pack (evalR_iso (A := A.toBraidedGrayMonoid) [a] (b :: y')).hom =
      V (pack (A.hex₂ (foldObj A.toBraidedGrayMonoid [a]) (foldObj A.toBraidedGrayMonoid [b])
            (foldObj A.toBraidedGrayMonoid y')).inv)
        (V (H (L (foldObj A.toBraidedGrayMonoid [b])
                (pack (evalR_iso (A := A.toBraidedGrayMonoid) [a] y').hom))
              (Rop (foldObj A.toBraidedGrayMonoid y')
                (pack (evalR_iso (A := A.toBraidedGrayMonoid) [a] [b]).hom)))
          (pack (evalB_comp A.toBraidedGrayMonoid (Braid.whiskerL [b] (Braid.R [a] y'))
            (Braid.reidx (List.append_assoc [a] [b] y').symm (List.append_assoc [b] [a] y').symm
              (Braid.whiskerR (Braid.R [a] [b]) y'))).hom)) := by
  let M := A.toBraidedGrayMonoid
  conv => lhs; unfold evalR_iso
  dsimp only
  rw [eql, pack_isoA_trans, pack_isoA_trans, eql, eqr, reP, reP, eql, ph, reP, reP, reP]
  erw [pr, pl, collapse_evalR_single A a (b :: y') _ _ rfl]
  conv =>
    rhs; arg 2; arg 1; arg 1; arg 2
    unfold evalR_iso
  dsimp only
  rw [eql, pack_isoA_trans, pack_isoA_trans, eql, eqr, reP, reP, eql, ph, reP, reP, reP]
  erw [pr, pl, collapse_evalR_single A a y' _ _ rfl]
  conv =>
    rhs; arg 2; arg 1; arg 2; arg 2
    unfold evalR_iso
  dsimp only
  rw [eql, pack_isoA_trans, pack_isoA_trans, eql, eqr, reP, reP, eql, ph, reP, reP, reP]
  erw [pr, pl, collapse_evalR_single A a [b] _ _ rfl]
  -- Reduce `evalR_left1✝ a (b :: y')` on LHS and `evalR_left1✝ a [b]` on RHS:
  conv => lhs; erw [eql]
  rw [pack_isoA_trans, pack_isoA_trans, eql, eqr, reP, reP, eql, ph, reP, reP, reP]
  erw [pl, pr]
  conv => rhs; arg 2; arg 1; arg 2; arg 2; erw [eql]
  rw [pack_isoA_trans, pack_isoA_trans, eql, eqr, reP, reP, eql, ph, reP, reP, reP]
  erw [pl, pr]
  have hhexR : pack (M.hex₂ (foldObj M [a]) (foldObj M [b]) (foldObj M [])).inv =
      I (M.R (foldObj M [a]) (M.tensor (foldObj M [b]) M.unit)) :=
    pack_isEqToHom₂_inv_src (M.hex₂ (foldObj M [a]) (foldObj M [b]) M.unit) (A.hex₂_unitR _ _)
  rw [hhexR]
  have hcomp_eq : ∀ (zs : List M.Obj) (b1 : Braid ([b] ++ ([a] ++ zs)) ([b] ++ (zs ++ [a])))
      (b2 b2' : Braid ([a] ++ ([b] ++ zs)) ([b] ++ ([a] ++ zs))),
      b2.word = b2'.word →
      pack (evalB_comp M b1 b2).hom = pack (evalB_comp M b1 b2').hom := by
    intro _ _ _ _ hw; cases Braid.ext hw; rfl
  erw [hcomp_eq y' _ _ (Braid.reidx (List.append_assoc [a] [b] y').symm (List.append_assoc [b] [a] y').symm
      (Braid.whiskerR (Braid.R [a] [b]) y')) rfl]
  erw [hcomp_eq [] _ _ (Braid.reidx (List.append_assoc [a] [b] []).symm (List.append_assoc [b] [a] []).symm
      (Braid.whiskerR (Braid.R [a] [b]) [])) rfl]
  have hcomp_nil2 : pack (evalB_comp M (Braid.whiskerL [b] (Braid.R [a] []))
      (Braid.reidx (List.append_assoc [a] [b] []).symm (List.append_assoc [b] [a] []).symm
        (Braid.whiskerR (Braid.R [a] [b]) []))).hom =
      I (evalB M (Braid.reidx (List.append_assoc [a] [b] []).symm (List.append_assoc [b] [a] []).symm
        (Braid.whiskerR (Braid.R [a] [b]) []))) :=
    pack_evalB_comp_left_id _ _ rfl
  rw [hcomp_nil2]
  erw [R_unit]
  have h1nil : I (evalB M (Braid.R [a] [])) = I (M.R (foldObj M [a]) M.unit) := by
    have h1 : evalB M (Braid.R [a] []) =
        reidxA M (congrArg (foldObj M) (List.append_nil [a]).symm) rfl (M.id₁ (foldObj M [a])) :=
      evalB_eq_reidxA M (Braid.R [a] [])
    rw [h1, reI, M.R_unitR (foldObj M [a]), I_eqToHom₁]
    exact congrArg (IdS (A := M)) (M.G.comp₁_id (foldObj M [a])).symm
  erw [identity, identity]
  rw [h1nil, L_I, M.R_unitR, whiskerL_eqToHom₁]
  erw [H_I_eqToHom₁_left_eq _
    ((foldObj_append M [b] [a]).trans
      (congrArg (M.tensor (foldObj M [b])) (M.G.comp₁_id (foldObj M [a])).symm))]
  have hI_src2 : I (M.R (foldObj M [a]) (M.tensor (foldObj M [b]) M.unit)) =
      I (evalB M (Braid.R [a] [b])) :=
    (I_R_congr (M.G.comp₁_id a) ((M.G.comp₁_id (foldObj M [b])).trans (M.G.comp₁_id b))).trans
      (I_evalB_R_singleton a b).symm
  have hI_dom2 : I (evalB M (Braid.reidx (List.append_assoc [a] [b] []).symm (List.append_assoc [b] [a] []).symm
        (Braid.whiskerR (Braid.R [a] [b]) []))) = I (evalB M (Braid.R [a] [b])) :=
    I_evalB_congr (List.append_nil _) (List.append_nil _) _ _ rfl
  rw [hI_src2, hI_dom2, V_I_left, V_I_right, V_assoc]

/-- `evalR_iso [a] [b]` is the identity cell on `A.R a b`. -/
theorem evalR_singleton (A : FullBraidedGrayMonoid) (a b : A.Obj) :
    pack (evalR_iso (A := A.toBraidedGrayMonoid) [a] [b]).hom = I (A.R a b) := by
  let M := A.toBraidedGrayMonoid
  conv => lhs; unfold evalR_iso
  dsimp only
  rw [eql, pack_isoA_trans, pack_isoA_trans, eql, eqr, reP, reP, eql, ph, reP, reP, reP]
  erw [pr, pl, collapse_evalR_single A a [b] _ _ rfl]
  erw [eql, pack_isoA_trans, pack_isoA_trans, eql, eqr, reP, reP, eql, ph, reP, reP, reP, pl, pr]
  have hhexR : pack (M.hex₂ (foldObj M [a]) (foldObj M [b]) (foldObj M [])).inv =
      I (M.R (foldObj M [a]) (M.tensor (foldObj M [b]) M.unit)) :=
    pack_isEqToHom₂_inv_src (M.hex₂ (foldObj M [a]) (foldObj M [b]) M.unit) (A.hex₂_unitR _ _)
  have hcomp_eq : ∀ (b1 : Braid ([b] ++ ([a] ++ [])) ([b] ++ ([] ++ [a])))
      (b2 b2' : Braid ([a] ++ ([b] ++ [])) ([b] ++ ([a] ++ []))),
      b2.word = b2'.word →
      pack (evalB_comp M b1 b2).hom = pack (evalB_comp M b1 b2').hom := by
    intro _ _ _ hw; cases Braid.ext hw; rfl
  have hcomp_nil2 : pack (evalB_comp M (Braid.whiskerL [b] (Braid.R [a] []))
      (Braid.reidx (List.append_assoc [a] [b] []).symm (List.append_assoc [b] [a] []).symm
        (Braid.whiskerR (Braid.R [a] [b]) []))).hom =
      I (evalB M (Braid.reidx (List.append_assoc [a] [b] []).symm (List.append_assoc [b] [a] []).symm
        (Braid.whiskerR (Braid.R [a] [b]) []))) :=
    pack_evalB_comp_left_id _ _ rfl
  rw [hhexR]
  erw [hcomp_eq _ _ (Braid.reidx (List.append_assoc [a] [b] []).symm (List.append_assoc [b] [a] []).symm
      (Braid.whiskerR (Braid.R [a] [b]) [])) rfl]
  rw [hcomp_nil2]
  erw [R_unit]
  have h1nil : I (evalB M (Braid.R [a] [])) = I (M.R (foldObj M [a]) M.unit) := by
    have h1 : evalB M (Braid.R [a] []) =
        reidxA M (congrArg (foldObj M) (List.append_nil [a]).symm) rfl (M.id₁ (foldObj M [a])) :=
      evalB_eq_reidxA M (Braid.R [a] [])
    rw [h1, reI, M.R_unitR (foldObj M [a]), I_eqToHom₁]
    exact congrArg (IdS (A := M)) (M.G.comp₁_id (foldObj M [a])).symm
  erw [identity]
  rw [h1nil, L_I, M.R_unitR, whiskerL_eqToHom₁]
  erw [H_I_eqToHom₁_left_eq _
    ((foldObj_append M [b] [a]).trans
      (congrArg (M.tensor (foldObj M [b])) (M.G.comp₁_id (foldObj M [a])).symm))]
  have hI_src2 : I (M.R (foldObj M [a]) (M.tensor (foldObj M [b]) M.unit)) =
      I (reidxA M (foldObj_append M [a] [b]).symm (foldObj_append M [b] [a]).symm
        (M.R (foldObj M [a]) (foldObj M [b]))) :=
    (I_R_congr rfl (M.G.comp₁_id (foldObj M [b]))).trans (reI _ _ _).symm
  have hI_dom2 : I (evalB M (Braid.reidx (List.append_assoc [a] [b] []).symm (List.append_assoc [b] [a] []).symm
        (Braid.whiskerR (Braid.R [a] [b]) []))) = I (evalB M (Braid.R [a] [b])) :=
    I_evalB_congr (List.append_nil _) (List.append_nil _) _ _ rfl
  rw [hI_src2, hI_dom2, V_I_left, V_I_right]
  -- Now LHS is `pack (evalR_singleton✝ a b).hom`, which is `isoA_eq`:
  erw [identity]
  exact I_evalB_R_singleton a b

/-- Split the second argument of `evalR_iso [a] (y ++ z)` using `hex₂_assoc_inv` (B2). -/
theorem evalR_splitSecond_single (A : FullBraidedGrayMonoid) (a : A.Obj) (y z : List A.Obj) :
    pack (evalR_iso (A := A.toBraidedGrayMonoid) [a] (y ++ z)).hom =
      V (pack (A.hex₂ (foldObj A.toBraidedGrayMonoid [a]) (foldObj A.toBraidedGrayMonoid y)
            (foldObj A.toBraidedGrayMonoid z)).inv)
        (V (H (L (foldObj A.toBraidedGrayMonoid y)
                (pack (evalR_iso (A := A.toBraidedGrayMonoid) [a] z).hom))
              (Rop (foldObj A.toBraidedGrayMonoid z)
                (pack (evalR_iso (A := A.toBraidedGrayMonoid) [a] y).hom)))
          (pack (evalB_comp A.toBraidedGrayMonoid (Braid.whiskerL y (Braid.R [a] z))
            (Braid.reidx (List.append_assoc [a] y z).symm (List.append_assoc y [a] z)
              (Braid.whiskerR (Braid.R [a] y) z))).hom)) := by
  let M := A.toBraidedGrayMonoid
  induction y with
  | nil =>
    have hhexM : pack (M.hex₂ (foldObj M [a]) (foldObj M []) (foldObj M z)).inv =
        I (M.R (foldObj M [a]) (M.tensor M.unit (foldObj M z))) :=
      pack_isEqToHom₂_inv_src (M.hex₂ (foldObj M [a]) M.unit (foldObj M z)) (A.hex₂_unitM _ _)
    have hcomp_nil : pack (evalB_comp M (Braid.whiskerL [] (Braid.R [a] z))
        (Braid.reidx (List.append_assoc [a] [] z).symm (List.append_assoc [] [a] z)
          (Braid.whiskerR (Braid.R [a] []) z))).hom =
        I (evalB M (Braid.whiskerL [] (Braid.R [a] z))) :=
      pack_evalB_comp_right_id _ _ rfl
    rw [hhexM, hcomp_nil, evalR_iso_single_nil, show foldObj M [] = M.unit from rfl,
      L_unit, R_I, M.R_unitR, whiskerR_eqToHom₁]
    erw [H_I_eqToHom₁_right_eq _ _
      ((congrArg (fun t => M.tensor t (foldObj M z)) (M.G.id_comp₁ (foldObj M [a]))).trans
        (foldObj_append M [a] z).symm)]
    have hI_src : I (M.R (foldObj M [a]) (M.tensor M.unit (foldObj M z))) =
        I (reidxA M (foldObj_append M [a] z).symm (foldObj_append M z [a]).symm
          (M.R (foldObj M [a]) (foldObj M z))) :=
      (I_R_congr rfl (M.G.id_comp₁ (foldObj M z))).trans (reI _ _ _).symm
    have hI_dom : I (evalB M (Braid.whiskerL [] (Braid.R [a] z))) = I (evalB M (Braid.R [a] z)) :=
      I_evalB_congr rfl rfl _ _ (shiftWord_zero _)
    rw [hI_src, hI_dom, V_I_right, V_I_left]
    rfl
  | cons b y' ih =>
    change pack (evalR_iso (A := M) [a] (b :: (y' ++ z))).hom = _
    rw [evalR_iso_single_cons A a b (y' ++ z)]
    let e_b := (evalR_iso (A := M) [a] [b]).hom
    let e_y := (evalR_iso (A := M) [a] y').hom
    let e_z := (evalR_iso (A := M) [a] z).hom
    let fa := foldObj M [a]
    let fb := foldObj M [b]
    let fy := foldObj M y'
    let fz := foldObj M z
    let c_yz := (evalB_comp M (Braid.whiskerL y' (Braid.R [a] z))
      (Braid.reidx (List.append_assoc [a] y' z).symm (List.append_assoc y' [a] z)
        (Braid.whiskerR (Braid.R [a] y') z))).hom
    let c_by := (evalB_comp M (Braid.whiskerL [b] (Braid.R [a] y'))
      (Braid.reidx (List.append_assoc [a] [b] y').symm (List.append_assoc [b] [a] y').symm
        (Braid.whiskerR (Braid.R [a] [b]) y'))).hom
    have hyz : foldObj M (y' ++ z) = M.tensor fy fz := foldObj_append M y' z
    have hby : foldObj M (b :: y') = M.tensor fb fy := foldObj_append M [b] y'
    have ih' : pack (evalR_iso (A := M) [a] (y' ++ z)).hom =
        V (pack (A.hex₂ fa fy fz).inv)
          (V (H (pack (M.whiskerL2 fy e_z)) (pack (M.whiskerR2 e_y fz))) (pack c_yz)) := by
      rw [pl, pr]; exact ih
    have hL_ih : pack (M.whiskerL2 fb (evalR_iso (A := M) [a] (y' ++ z)).hom) =
        V (pack (M.whiskerL2 fb (A.hex₂ fa fy fz).inv))
          (V (H (pack (M.whiskerL2 fb (M.whiskerL2 fy e_z)))
                (pack (M.whiskerL2 fb (M.whiskerR2 e_y fz))))
            (pack (M.whiskerL2 fb c_yz))) := by
      have h := L_V3_of_eq fb ih'
      rw [← pl, ← pl, ← pl, ← pl, ← pl] at h
      exact h
    have hby_eq : pack (evalR_iso (A := M) [a] (b :: y')).hom =
        V (pack (A.hex₂ fa fb fy).inv)
          (V (H (pack (M.whiskerL2 fb e_y)) (pack (M.whiskerR2 e_b fy))) (pack c_by)) := by
      rw [pl, pr]; exact evalR_iso_single_cons A a b y'
    have hR_by : pack (M.whiskerR2 (evalR_iso (A := M) [a] (b :: y')).hom fz) =
        V (pack (M.whiskerR2 (A.hex₂ fa fb fy).inv fz))
          (V (H (pack (M.whiskerR2 (M.whiskerL2 fb e_y) fz))
                (pack (M.whiskerR2 (M.whiskerR2 e_b fy) fz)))
            (pack (M.whiskerR2 c_by fz))) := by
      have h := Rop_V3_of_eq fz hby_eq
      rw [← pr, ← pr, ← pr, ← pr, ← pr] at h
      exact h
    change V (pack (A.hex₂ fa fb (foldObj M (y' ++ z))).inv)
        (V (H (L fb (pack (evalR_iso (A := M) [a] (y' ++ z)).hom)) (Rop (foldObj M (y' ++ z)) (pack e_b))) _) =
      V (pack (A.hex₂ fa (foldObj M (b :: y')) fz).inv)
        (V (H (L (foldObj M (b :: y')) (pack e_z)) (Rop fz (pack (evalR_iso (A := M) [a] (b :: y')).hom))) _)
    rw [← pl, ← pr, ← pl, ← pr]
    have hbL : M.tensor (foldObj M ([b] ++ [a])) (foldObj M (y' ++ z)) =
        M.tensor fb (foldObj M ([a] ++ (y' ++ z))) := by
      rw [foldObj_append M [b] [a], foldObj_append M [a] (y' ++ z)]; exact M.G.assoc₁ _ _ _
    have hbR : M.tensor (foldObj M ((b :: y') ++ [a])) fz =
        M.tensor (foldObj M (b :: y')) (foldObj M ([a] ++ z)) := by
      rw [foldObj_append M (b :: y') [a], foldObj_append M [a] z]; exact M.G.assoc₁ _ _ _
    rw [H_V3_left_of_eq hbL (M.whiskerR2 e_b (foldObj M (y' ++ z))) hL_ih]
    rw [H_V3_right_of_eq hbR (M.whiskerL2 (foldObj M (b :: y')) e_z) hR_by]
    -- Layer 1 (Top): B2 (`hex₂_assoc_inv`)
    have hTop : V (pack (A.hex₂ fa fb (foldObj M (y' ++ z))).inv)
        (H (pack (M.whiskerL2 fb (A.hex₂ fa fy fz).inv))
          (I (M.whiskerR (reidxA M (foldObj_append M [a] [b]).symm (foldObj_append M [b] [a]).symm (M.R fa fb)) (foldObj M (y' ++ z))))) =
      V (pack (A.hex₂ fa (foldObj M (b :: y')) fz).inv)
        (H (I (M.whiskerL (foldObj M (b :: y')) (reidxA M (foldObj_append M [a] z).symm (foldObj_append M z [a]).symm (M.R fa fz))))
          (pack (M.whiskerR2 (A.hex₂ fa fb fy).inv fz))) := by
      rw [hyz, hby, pl, pr]
      have hI1 : I (M.whiskerR (reidxA M (foldObj_append M [a] [b]).symm (foldObj_append M [b] [a]).symm (M.R fa fb)) (M.tensor fy fz)) =
          I (M.whiskerR (M.R fa fb) (M.tensor fy fz)) := by
        rw [← R_I, reI, R_I]
      have hI2 : I (M.whiskerL (M.tensor fb fy) (reidxA M (foldObj_append M [a] z).symm (foldObj_append M z [a]).symm (M.R fa fz))) =
          I (M.whiskerL (M.tensor fb fy) (M.R fa fz)) := by
        rw [← L_I, reI, L_I]
      rw [hI1, hI2]
      exact (hex₂_assoc_inv A fa fb fy fz).symm
    -- Layer 2 (Middle): `H_assoc_pack_eq` + `ll`, `lr_comm`, `rr`
    have hMid : H (H (pack (M.whiskerL2 fb (M.whiskerL2 fy e_z)))
          (pack (M.whiskerL2 fb (M.whiskerR2 e_y fz))))
        (pack (M.whiskerR2 e_b (foldObj M (y' ++ z)))) =
      H (pack (M.whiskerL2 (foldObj M (b :: y')) e_z))
        (H (pack (M.whiskerR2 (M.whiskerL2 fb e_y) fz))
          (pack (M.whiskerR2 (M.whiskerR2 e_b fy) fz))) := by
      have h1 : pack (M.whiskerL2 fb (M.whiskerL2 fy e_z)) =
          pack (M.whiskerL2 (foldObj M (b :: y')) e_z) := by
        rw [hby, pl, pl, pl, ll]
      have h2 : pack (M.whiskerL2 fb (M.whiskerR2 e_y fz)) =
          pack (M.whiskerR2 (M.whiskerL2 fb e_y) fz) := by
        rw [pl, pr, pr, pl, lr_comm]
      have h3 : pack (M.whiskerR2 e_b (foldObj M (y' ++ z))) =
          pack (M.whiskerR2 (M.whiskerR2 e_b fy) fz) := by
        rw [hyz, pr, pr, pr, rr]
      rw [h1, h2, h3]
      refine H_assoc_pack_eq ?_ ?_ _ _ _
      · rw [foldObj_append, foldObj_append]
        exact congrArg (fun t => M.tensor t fz) (M.G.assoc₁ _ _ _)
      · rw [foldObj_append, foldObj_append, hby]
        exact (congrArg (fun t => M.tensor t fz) (M.G.assoc₁ _ _ _).symm).trans (M.G.assoc₁ _ _ _)
    -- Layer 3 (Bottom): `assoc_image`
    have hBot : V (H (pack (M.whiskerL2 fb c_yz))
          (I (M.whiskerR (evalB M (Braid.R [a] [b])) (foldObj M (y' ++ z)))))
        (pack (evalB_comp M (Braid.whiskerL [b] (Braid.R [a] (y' ++ z)))
          (Braid.reidx (List.append_assoc [a] [b] (y' ++ z)).symm (List.append_assoc [b] [a] (y' ++ z)).symm
            (Braid.whiskerR (Braid.R [a] [b]) (y' ++ z)))).hom) =
      V (H (I (M.whiskerL (foldObj M (b :: y')) (evalB M (Braid.R [a] z))))
          (pack (M.whiskerR2 c_by fz)))
        (pack (evalB_comp M (Braid.whiskerL (b :: y') (Braid.R [a] z))
          (Braid.reidx (List.append_assoc [a] (b :: y') z).symm (List.append_assoc (b :: y') [a] z)
            (Braid.whiskerR (Braid.R [a] (b :: y')) z))).hom) := by
      let w0 := [a] ++ ([b] ++ y') ++ z
      let w1 := ([b] ++ [a]) ++ (y' ++ z)
      let w2 := ([b] ++ y') ++ ([a] ++ z)
      let w3 := ([b] ++ y') ++ (z ++ [a])
      let p1 : Braid w2 w3 :=
        Braid.reidx rfl rfl (Braid.whiskerL ([b] ++ y') (Braid.R [a] z))
      let p2 : Braid w1 w2 :=
        Braid.reidx (by simp [w1, List.append_assoc]) (by simp [w2, List.append_assoc])
          (Braid.whiskerL [b] (Braid.whiskerR (Braid.R [a] y') z))
      let p3 : Braid w0 w1 :=
        Braid.reidx (by simp [w0, List.append_assoc]) rfl
          (Braid.whiskerR (Braid.R [a] [b]) (y' ++ z))
      have hassoc := assoc_image M p1 p2 p3
      have hI_p1 : I (M.whiskerL (foldObj M (b :: y')) (evalB M (Braid.R [a] z))) = I (evalB M p1) := by
        rw [← reI (foldObj_append M (b :: y') ([a] ++ z)).symm (foldObj_append M (b :: y') (z ++ [a])).symm,
          ← evalB_whiskerL]
        exact I_evalB_congr rfl rfl _ _ rfl
      have hI_p3 : I (M.whiskerR (evalB M (Braid.R [a] [b])) (foldObj M (y' ++ z))) = I (evalB M p3) := by
        rw [← reI (foldObj_append M ([a] ++ [b]) (y' ++ z)).symm (foldObj_append M ([b] ++ [a]) (y' ++ z)).symm,
          ← evalB_whiskerR]
        exact I_evalB_congr (by simp [w0, List.append_assoc]) rfl _ _ rfl
      have hL_p12 : pack (M.whiskerL2 fb c_yz) = pack (evalB_comp M p1 p2).hom := by
        rw [pl, L_evalB_comp]
        exact evalB_comp_congr (by simp [w1, List.append_assoc]) (by simp [w2, List.append_assoc])
          (by simp [w3, List.append_assoc]) _ _ _ _
          (by change shiftWord [b].length (shiftWord y'.length (Braid.R [a] z).word) =
                shiftWord ([b] ++ y').length (Braid.R [a] z).word
              rw [shiftWord_add, List.length_append]) rfl
      have hR_p23 : pack (M.whiskerR2 c_by fz) = pack (evalB_comp M p2 p3).hom := by
        rw [pr, Rop_evalB_comp]
        exact evalB_comp_congr (by simp [w0, List.append_assoc]) (by simp [w1, List.append_assoc])
          (by simp [w2, List.append_assoc]) _ _ _ _ rfl rfl
      have hcL : pack (evalB_comp M (Braid.whiskerL [b] (Braid.R [a] (y' ++ z)))
            (Braid.reidx (List.append_assoc [a] [b] (y' ++ z)).symm (List.append_assoc [b] [a] (y' ++ z)).symm
              (Braid.whiskerR (Braid.R [a] [b]) (y' ++ z)))).hom =
          pack (evalB_comp M (p1.comp p2) p3).hom :=
        evalB_comp_congr (by simp [w0, List.append_assoc]) (by simp [w1, List.append_assoc])
          (by simp [w3, List.append_assoc]) _ _ _ _ (by
            have hw : (Braid.R [a] (y' ++ z)).word =
                ((Braid.whiskerL y' (Braid.R [a] z)).comp
                  (Braid.reidx rfl (List.append_assoc y' [a] z)
                    (Braid.whiskerR (Braid.R [a] y') z))).word :=
              congrArg Braid.word (Braid.second_strict [a] y' z)
            change shiftWord [b].length (Braid.R [a] (y' ++ z)).word =
              appNF (shiftWord ([b] ++ y').length (Braid.R [a] z).word)
                (shiftWord [b].length (Braid.R [a] y').word)
            rw [hw]
            change shiftWord [b].length (appNF (shiftWord y'.length (Braid.R [a] z).word) (Braid.R [a] y').word) = _
            rw [← appNF_shift, shiftWord_add, List.length_append]) rfl
      have hcR : pack (evalB_comp M (Braid.whiskerL (b :: y') (Braid.R [a] z))
            (Braid.reidx (List.append_assoc [a] (b :: y') z).symm (List.append_assoc (b :: y') [a] z)
              (Braid.whiskerR (Braid.R [a] (b :: y')) z))).hom =
          pack (evalB_comp M p1 (p2.comp p3)).hom :=
        evalB_comp_congr (by simp [w0, List.append_assoc]) (by simp [w2, List.append_assoc])
          (by simp [w3, List.append_assoc]) _ _ _ _ rfl
          (by change (Braid.R [a] ([b] ++ y')).word = _; exact congrArg Braid.word (Braid.second_strict [a] [b] y'))
      rw [hI_p1, hI_p3, hL_p12, hR_p23, hcL, hcR]
      exact hassoc
    simp only [V_assoc]
    rw [← V_assoc (pack (A.hex₂ fa fb (foldObj M (y' ++ z))).inv), hTop, V_assoc, hMid, hBot]

private theorem pack_inv_mixed {A : BraidedGrayMonoid}
    {x y x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ x₅ y₅ x₆ y₆ xp yp xq yq : A.Obj}
    {f g : A.Hom x y} {fp : A.Hom xp yp} {fq : A.Hom xq yq}
    {f₁ g₁ : A.Hom x₁ y₁} {f₂ g₂ : A.Hom x₂ y₂} {f₃ g₃ : A.Hom x₃ y₃}
    {f₄ g₄ : A.Hom x₄ y₄} {f₅ g₅ : A.Hom x₅ y₅} {f₆ g₆ : A.Hom x₆ y₆}
    (u : IsoA A f₁ g₁) (v₁ : IsoA A f₂ g₂) (v₂ : IsoA A f₃ g₃) (w₁ : IsoA A f₄ g₄)
    (r₁ : IsoA A f₅ g₅) (r₂ : IsoA A f₆ g₆) (w₂ : IsoA A f g)
    (hR_ne : ∃ b, V (H (pack r₁.hom) (pack r₂.hom)) (pack w₂.hom) b)
    (h : V (H (I fp) (H (pack u.hom) (I fq))) (V (H (pack v₁.hom) (pack v₂.hom)) (pack w₁.hom)) =
         V (H (pack r₁.hom) (pack r₂.hom)) (pack w₂.hom)) :
    V (pack w₁.inv) (V (H (pack v₁.inv) (pack v₂.inv)) (H (I fp) (H (pack u.inv) (I fq)))) =
    V (pack w₂.inv) (H (pack r₁.inv) (pack r₂.inv)) := by
  obtain ⟨b, hbR⟩ := hR_ne
  have hbL : V (H (I fp) (H (pack u.hom) (I fq))) (V (H (pack v₁.hom) (pack v₂.hom)) (pack w₁.hom)) b :=
    h ▸ hbR
  rcases hbR with ⟨_, _, _, _, _, r12, pw2, ⟨_, _, _, _, _, _, _, pr1, pr2, hr1, hr2, hr12⟩, hw2, hEqR⟩
  rcases hbL with ⟨_, _, _, _, _, pmid, pbot,
    ⟨_, _, _, _, _, _, _, pp, puq, hpp, ⟨_, _, _, _, _, _, _, pu, pq, hpu, hpq, hpuq⟩, hpmid⟩,
    ⟨_, _, _, _, _, pv12, pw1, ⟨_, _, _, _, _, _, _, pv1, pv2, hv1, hv2, hpv12⟩, hpw1, hpbot⟩, hEqL⟩
  unfold I at hpp hpq
  unfold pack at hr1 hr2 hw2 hpp hpu hpq hv1 hv2 hpw1
  have box_iso : ∀ {a₁ b₁ a₂ b₂ : A.Obj} {p₁ q₁ : A.Hom a₁ b₁} {p₂ q₂ : A.Hom a₂ b₂}
      {t₁ : A.Hom2 p₁ q₁} {t₂ : A.Hom2 p₂ q₂},
      Box.of t₁ = Box.of t₂ →
      ∀ (e : IsoA A p₂ q₂), e.hom = t₂ →
        ∃ (e' : IsoA A p₁ q₁), e'.hom = t₁ ∧ pack e'.inv = pack e.inv := by
    intro _ _ _ _ _ _ _ _ _ _ hbox e he
    cases hbox
    exact ⟨e, he, rfl⟩
  cases hr1; cases hr2; cases hw2; cases hEqR
  cases hpp; cases hpu; cases hpq; cases hv1; cases hv2; cases hpw1
  have h0 := box_iso hpuq (pairIso u (isoA_id A _)) rfl
  obtain ⟨eUQ, heUQ_hom, heUQ_inv⟩ := h0
  have h1 := box_iso hpmid (pairIso (isoA_id A _) eUQ) (by change A.hcomp (A.id₂ _) eUQ.hom = _; rw [heUQ_hom])
  obtain ⟨eMid, heMid_hom, heMid_inv⟩ := h1
  have h2 := box_iso hpv12 (pairIso v₁ v₂) rfl
  obtain ⟨eV12, heV12_hom, heV12_inv⟩ := h2
  have h3 := box_iso hpbot (isoA_trans A w₁ eV12) (by change A.vcomp eV12.hom w₁.hom = _; rw [heV12_hom])
  obtain ⟨eBot, heBot_hom, heBot_inv⟩ := h3
  have h4 := box_iso hr12 (pairIso r₁ r₂) rfl
  obtain ⟨eR12, heR12_hom, heR12_inv⟩ := h4
  let isoL := isoA_trans A eBot eMid
  let isoR := isoA_trans A w₂ eR12
  have hhom : pack isoL.hom = pack isoR.hom := by
    change pack (A.vcomp eMid.hom eBot.hom) = pack (A.vcomp eR12.hom w₂.hom)
    rw [heMid_hom, heBot_hom, heR12_hom]
    funext z; apply propext; simp only [pack, hEqL]
  have hinv := pack_isoA_inv_eq isoL isoR hhom
  rw [pack_isoA_symm_trans, pack_isoA_symm_trans, heMid_inv, heBot_inv, heR12_inv,
    pack_isoA_symm_trans, heV12_inv, pack_pairIso_inv, pack_pairIso_inv, heUQ_inv,
    pack_pairIso_inv, pack_pairIso_inv, V_assoc] at hinv
  exact hinv

/-- Rewrite B3 (`hex_mixed`) in inverse form. -/
theorem hex_mixed_inv (A : FullBraidedGrayMonoid) (a b c d : A.Obj) :
    V (pack (A.hex₁ a b (A.tensor c d)).inv)
      (V (H (Rop b (pack (A.hex₂ a c d).inv)) (L a (pack (A.hex₂ b c d).inv)))
        (H (I (A.whiskerR (A.whiskerL c (A.R a d)) b))
          (H (pack (A.G.interInv (A.R a c) (A.R b d)))
            (I (A.whiskerL a (A.whiskerR (A.R b c) d)))))) =
    V (pack (A.hex₂ (A.tensor a b) c d).inv)
      (H (L c (pack (A.hex₁ a b d).inv)) (Rop d (pack (A.hex₁ a b c).inv))) := by
  let M := A.toBraidedGrayMonoid
  let mInt : IsoA M (M.comp₁ (M.whiskerR (M.R a c) (M.tensor d b)) (M.whiskerL (M.tensor a c) (M.R b d)))
      (M.comp₁ (M.whiskerL (M.tensor c a) (M.R b d)) (M.whiskerR (M.R a c) (M.tensor b d))) :=
    { hom := M.inter (M.R a c) (M.R b d)
      inv := M.G.interInv (M.R a c) (M.R b d)
      inv_hom := M.G.inter_inv_comp (M.R a c) (M.R b d)
      hom_inv := M.G.inter_comp_inv (M.R a c) (M.R b d) }
  have hR_ne : ∃ b₀, V (H (pack (isoA_whiskerL2 M c (asIso (M.hex₁ a b d))).hom)
      (pack (isoA_whiskerR2 M (asIso (M.hex₁ a b c)) d).hom))
      (pack (asIso (M.hex₂ (M.tensor a b) c d)).hom) b₀ := by
    let uR := isoA_trans M (asIso (M.hex₂ (M.tensor a b) c d))
      (isoA_trans M (isoA_eq M (splitSecond_reidx (M.tensor a b) c d))
        (isoA_reidx M _ _ (pairIso (isoA_whiskerL2 M c (asIso (M.hex₁ a b d)))
          (isoA_reidx M rfl _ (isoA_whiskerR2 M (asIso (M.hex₁ a b c)) d)))))
    have hR : pack uR.hom = V (H (pack (isoA_whiskerL2 M c (asIso (M.hex₁ a b d))).hom)
        (pack (isoA_whiskerR2 M (asIso (M.hex₁ a b c)) d).hom))
        (pack (asIso (M.hex₂ (M.tensor a b) c d)).hom) := by
      dsimp only [uR]
      rw [pack_isoA_trans, eql, reP, pack_pairIso_hom, reP]
    exact ⟨.of uR.hom, hR ▸ rfl⟩
  have hfwd := A.hex_mixed a b c d
  rw [← pl, ← pr, ← pl, ← pr] at hfwd
  have hres := pack_inv_mixed mInt
    (isoA_whiskerR2 M (asIso (M.hex₂ a c d)) b)
    (isoA_whiskerL2 M a (asIso (M.hex₂ b c d)))
    (asIso (M.hex₁ a b (M.tensor c d)))
    (isoA_whiskerL2 M c (asIso (M.hex₁ a b d)))
    (isoA_whiskerR2 M (asIso (M.hex₁ a b c)) d)
    (asIso (M.hex₂ (M.tensor a b) c d))
    hR_ne hfwd
  simpa only [mInt, asIso, pack_whiskerL2_inv, pack_whiskerR2_inv] using hres

private theorem interInv_natural {A : BraidedGrayMonoid} {a a' b b' : A.Obj}
    {f₁ g₁ : A.Hom a a'} {f₂ g₂ : A.Hom b b'}
    (u : A.Hom2 f₁ g₁) (v : A.Hom2 f₂ g₂) :
    V (pack (A.G.interInv g₁ g₂)) (H (L a' (pack v)) (Rop b (pack u))) =
      V (H (Rop b' (pack u)) (L a (pack v))) (pack (A.G.interInv f₁ f₂)) := by
  have hnat : V (H (L a' (pack v)) (Rop b (pack u))) (pack (A.inter f₁ f₂)) =
      V (pack (A.inter g₁ g₂)) (H (Rop b' (pack u)) (L a (pack v))) := by
    rw [← pl, ← pr, ← pl, ← pr, ← ph, ← ph, ← pv, ← pv]
    exact congrArg (pack (A := A)) (A.G.inter_natural u v)
  have hL : V (pack (A.G.interInv g₁ g₂)) (pack (A.inter g₁ g₂)) =
      I (A.comp₁ (A.whiskerR g₁ b') (A.whiskerL a g₂)) :=
    (pv _ _).symm.trans (congrArg (pack (A := A)) (A.G.inter_inv_comp g₁ g₂))
  have hR : V (pack (A.inter f₁ f₂)) (pack (A.G.interInv f₁ f₂)) =
      I (A.comp₁ (A.whiskerL a' f₂) (A.whiskerR f₁ b)) :=
    (pv _ _).symm.trans (congrArg (pack (A := A)) (A.G.inter_comp_inv f₁ f₂))
  have h1 := congrArg (fun t => V (pack (A.G.interInv g₁ g₂)) (V t (pack (A.G.interInv f₁ f₂)))) hnat
  simp only [V_assoc] at h1
  rw [hR] at h1
  rw [← V_assoc (pack (A.G.interInv g₁ g₂)) (pack (A.inter g₁ g₂)), hL] at h1
  rw [← pl, ← pr, ← ph, V_I_right] at h1
  rw [← pr, ← pl, ← ph, ← V_assoc, V_I_left] at h1
  rw [ph, ph, pl, pr, pr, pl] at h1
  exact h1

private theorem evalB_comp_interInv {A : BraidedGrayMonoid} {x y z w : List A.Obj}
    (g : Braid x y) (f : Braid z w) :
    V (pack (A.G.interInv (evalB A g) (evalB A f)))
      (pack (evalB_comp A (Braid.whiskerL y f) (Braid.whiskerR g z)).hom) =
    pack (evalB_comp A (Braid.whiskerR g w) (Braid.whiskerL x f)).hom := by
  obtain ⟨heq, hcell⟩ := Sharp.pureInter A g f
  have h1 : freeInter (A := A) (.pure g) (.pure f) = A.eqToHom₂ (congrArg (eval A) heq) := by
    have aux : ∀ {p q : Hom1 A (x ++ z) (y ++ w)} (e : p = q),
        (strict A).eqToHom₂ e = A.eqToHom₂ (congrArg (eval A) e) := by
      intro _ _ e; cases e; rfl
    exact hcell.trans (aux heq)
  have hinv_eq : freeInterInv (A := A) (.pure g) (.pure f) =
      A.eqToHom₂ (congrArg (eval A) heq.symm) := by
    have hc := cross_inv (A := A) (.pure g) (.pure f)
    rw [h1] at hc
    have aux : ∀ {a b : A.Obj} {p q : A.Hom a b} (e : p = q) (u : A.Hom2 q p),
        A.vcomp u (A.eqToHom₂ e) = A.id₂ p → u = A.eqToHom₂ e.symm := by
      intro _ _ _ _ e u hu; cases e; simpa [A.hom2Cat.vcomp_id] using hu
    exact aux (congrArg (eval A) heq) _ hc
  have hpack_inv : pack (freeInterInv (A := A) (.pure g) (.pure f)) =
      I (eval A (comp1 A (whiskerL1 A y (.pure f)) (whiskerR1 A (.pure g) z))) := by
    rw [hinv_eq, pack_eqToHom₂]
  have hconj : pack (freeInterInv (A := A) (.pure g) (.pure f)) =
      V (pack (src (A := A) (.pure g) (.pure f)).inv)
        (V (pack (A.G.interInv (evalB A g) (evalB A f)))
          (pack (tgt (A := A) (.pure g) (.pure f)).hom)) := by
    rw [show freeInterInv (A := A) (.pure g) (.pure f) =
        conj (tgt (A := A) (.pure g) (.pure f)) (src (A := A) (.pure g) (.pure f))
          (uncross (A := A) (.pure g) (.pure f)) from
        asConj _ _ _ _ _]
    unfold conj
    rw [pv, pv, readUncross]
    rfl
  rw [hconj] at hpack_inv
  have hmul := congrArg (V (pack (src (A := A) (.pure g) (.pure f)).hom)) hpack_inv
  rw [← V_assoc, ← pv,
    show A.vcomp (src (A := A) (.pure g) (.pure f)).hom (src (A := A) (.pure g) (.pure f)).inv =
      A.id₂ _ from (src (A := A) (.pure g) (.pure f)).hom_inv] at hmul
  -- On LHS: `V (I (A.comp₁ (evalB (whiskerR g w)) (evalB (whiskerL x f)))) (V (pack interInv) (pack tgt.hom))`
  -- On RHS: `V (pack src.hom) (I (eval A (comp1 (whiskerL1 y f) (whiskerR1 g z))))`
  have hdom_src : I (eval A (comp1 A (whiskerL1 A y (.pure f)) (whiskerR1 A (.pure g) z))) =
      I (eval A (comp1 A (whiskerR1 A (.pure g) w) (whiskerL1 A x (.pure f)))) :=
    congrArg (I (A := A)) (congrArg (eval A) heq.symm)
  rw [hdom_src, V_I_right] at hmul
  have htgt_inter : I (A.comp₁ (evalB A (Braid.whiskerR g w)) (evalB A (Braid.whiskerL x f))) =
      I (A.comp₁ (A.whiskerR (evalB A g) (foldObj A w)) (A.whiskerL (foldObj A x) (evalB A f))) := by
    rw [evalB_whiskerR, evalB_whiskerL]
    have aux : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : A.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
        (u : A.Hom b₁ c₁) (v : A.Hom a₁ b₁),
        I (A.comp₁ (reidxA A hb hc u) (reidxA A ha hb v)) = I (A.comp₁ u v) := by
      intro _ _ _ _ _ _ ha hb hc u v; cases ha; cases hb; cases hc; rfl
    exact aux (foldObj_append A x z).symm (foldObj_append A x w).symm (foldObj_append A y w).symm _ _
  change V (I (A.comp₁ (evalB A (Braid.whiskerR g w)) (evalB A (Braid.whiskerL x f))))
      (V (pack (A.G.interInv (evalB A g) (evalB A f)))
        (pack (evalB_comp A (Braid.whiskerL y f) (Braid.whiskerR g z)).hom)) =
    pack (evalB_comp A (Braid.whiskerR g w) (Braid.whiskerL x f)).hom at hmul
  rw [htgt_inter, ← V_assoc, V_I_left] at hmul
  exact hmul

/-- Factor any 4-fold braid comparison `((q1 ∘ q2) ∘ (q3 ∘ q4))` through the middle pair `q2 ∘ q3`. -/
private theorem evalB_comp4_factor {A : BraidedGrayMonoid} {w0 w1 w2 w3 w4 : List A.Obj}
    (q1 : Braid w3 w4) (q2 : Braid w2 w3) (q3 : Braid w1 w2) (q4 : Braid w0 w1) :
    V (H (pack (evalB_comp A q1 q2).hom) (pack (evalB_comp A q3 q4).hom))
      (pack (evalB_comp A (q1.comp q2) (q3.comp q4)).hom) =
    V (H (I (evalB A q1)) (H (pack (evalB_comp A q2 q3).hom) (I (evalB A q4))))
      (V (H (I (evalB A q1)) (pack (evalB_comp A (q2.comp q3) q4).hom))
        (pack (evalB_comp A q1 ((q2.comp q3).comp q4)).hom)) := by
  -- Step 1: Split `H (pack c12) (pack c34)` as `V (H (pack c12) (I (q3 ∘ q4))) (H (I (q1 ∘ q2)) (pack c34))` —
  -- wait: `c12 : evalB (q1 ∘ q2) ⇒ evalB q1 ∘ evalB q2`, `c34 : evalB (q3 ∘ q4) ⇒ evalB q3 ∘ evalB q4`,
  -- so `H (pack c12) (pack c34) = V (H (I (evalB q1 ∘ evalB q2)) (pack c34)) (H (pack c12) (I (evalB (q3 ∘ q4))))`!
  -- Actually even simpler: split as `V (H (pack c12) (I (evalB q3 ∘ evalB q4))) (H (I (evalB (q1 ∘ q2))) (pack c34))`?
  -- Let's use `H_V_distrib` with `(c12, id)` and `(id, c34)` so `c12` is on the bottom next to `evalB_comp (q1 ∘ q2) (q3 ∘ q4)`:
  have h1 : H (pack (evalB_comp A q1 q2).hom) (pack (evalB_comp A q3 q4).hom) =
      V (H (I (A.comp₁ (evalB A q1) (evalB A q2))) (pack (evalB_comp A q3 q4).hom))
        (H (pack (evalB_comp A q1 q2).hom) (I (evalB A (q3.comp q4)))) :=
    ((congrArg (fun x => H x _) (V_I_left (evalB_comp A q1 q2).hom).symm).trans
      (congrArg (H _) (V_I_right (evalB_comp A q3 q4).hom).symm)).trans (H_V_distrib _ _ _ _)
  rw [h1, V_assoc, assoc_image A q1 q2 (q3.comp q4)]
  -- Now we have:
  -- `V (H (I (q1 ∘ q2)) (pack c34)) (V (H (I q1) (pack (evalB_comp q2 (q3 ∘ q4)))) (pack (evalB_comp q1 (q2 ∘ (q3 ∘ q4)))))`
  -- Rewrite `H (I (evalB q1 ∘ evalB q2)) (pack c34)` as `H (I (evalB q1)) (H (I (evalB q2)) (pack c34))` using `← hh` and `H_assoc_pack_eq`:
  have h2 : H (I (A.comp₁ (evalB A q1) (evalB A q2))) (pack (evalB_comp A q3 q4).hom) =
      H (I (evalB A q1)) (H (I (evalB A q2)) (pack (evalB_comp A q3 q4).hom)) := by
    rw [← hh, H_assoc_pack_eq rfl rfl]
  rw [h2, ← V_assoc]
  -- Combine the two `H (I (evalB A q1)) _` terms via `H_V_distrib`:
  have h3 : V (H (I (evalB A q1)) (H (I (evalB A q2)) (pack (evalB_comp A q3 q4).hom)))
      (H (I (evalB A q1)) (pack (evalB_comp A q2 (q3.comp q4)).hom)) =
      H (I (evalB A q1))
        (V (H (I (evalB A q2)) (pack (evalB_comp A q3 q4).hom))
          (pack (evalB_comp A q2 (q3.comp q4)).hom)) := by
    rw [← ph, ← H_V_distrib, V_I_left]
  rw [h3, ← assoc_image A q2 q3 q4]
  -- Distribute `H (I (evalB A q1))` back out over `V`:
  have h4 : H (I (evalB A q1))
      (V (H (pack (evalB_comp A q2 q3).hom) (I (evalB A q4)))
        (pack (evalB_comp A (q2.comp q3) q4).hom)) =
      V (H (I (evalB A q1)) (H (pack (evalB_comp A q2 q3).hom) (I (evalB A q4))))
        (H (I (evalB A q1)) (pack (evalB_comp A (q2.comp q3) q4).hom)) := by
    rw [← ph, ← H_V_distrib, V_I_left]
  rw [h4, V_assoc]
  -- Finally `q2.comp (q3.comp q4) = (q2.comp q3).comp q4` by `Braid.assoc`:
  exact congrArg (V _) (congrArg (V _) (evalB_comp_congr rfl rfl rfl _ _ _ _ rfl
    (congrArg Braid.word (Braid.assoc q2 q3 q4)).symm))

/-- Split the second argument of `evalR_iso x (y ++ z)` for ANY `x y z : List A.Obj`! -/
theorem evalR_splitSecond (A : FullBraidedGrayMonoid) (x y z : List A.Obj) :
    pack (evalR_iso (A := A.toBraidedGrayMonoid) x (y ++ z)).hom =
      V (pack (A.hex₂ (foldObj A.toBraidedGrayMonoid x) (foldObj A.toBraidedGrayMonoid y)
            (foldObj A.toBraidedGrayMonoid z)).inv)
        (V (H (L (foldObj A.toBraidedGrayMonoid y)
                (pack (evalR_iso (A := A.toBraidedGrayMonoid) x z).hom))
              (Rop (foldObj A.toBraidedGrayMonoid z)
                (pack (evalR_iso (A := A.toBraidedGrayMonoid) x y).hom)))
          (pack (evalB_comp A.toBraidedGrayMonoid (Braid.whiskerL y (Braid.R x z))
            (Braid.reidx (List.append_assoc x y z) (List.append_assoc y x z)
              (Braid.whiskerR (Braid.R x y) z))).hom)) := by
  let M := A.toBraidedGrayMonoid
  induction x with
  | nil =>
    have hhexL : pack (M.hex₂ (foldObj M []) (foldObj M y) (foldObj M z)).inv =
        I (M.R M.unit (M.tensor (foldObj M y) (foldObj M z))) :=
      pack_isEqToHom₂_inv_src (M.hex₂ M.unit (foldObj M y) (foldObj M z)) (A.hex₂_unitL _ _)
    have hcomp_nil : pack (evalB_comp M (Braid.whiskerL y (Braid.R [] z))
        (Braid.reidx (List.append_assoc [] y z) (List.append_assoc y [] z)
          (Braid.whiskerR (Braid.R [] y) z))).hom =
        I (evalB M (Braid.whiskerL y (Braid.R [] z))) :=
      pack_evalB_comp_right_id _ _ rfl
    rw [hhexL, hcomp_nil, evalR_iso_nil, evalR_iso_nil, evalR_iso_nil,
      L_I, R_I, M.R_unitL, M.R_unitL, M.R_unitL, M.R_unitL, whiskerL_eqToHom₁, whiskerR_eqToHom₁]
    rw [H_I_eqToHom₁_right_eq _ _
      ((congrArg (fun t => M.tensor t (foldObj M z)) (M.G.comp₁_id (foldObj M y))).trans
        (congrArg (M.tensor (foldObj M y)) (M.G.id_comp₁ (foldObj M z)).symm))]
    have hI1 : I (M.eqToHom₁ (congrArg (M.tensor (foldObj M y))
        ((M.G.id_comp₁ (foldObj M z)).trans (M.G.comp₁_id (foldObj M z)).symm))) =
        IdS (M.tensor M.unit (M.tensor (foldObj M y) (foldObj M z))) := by
      rw [I_eqToHom₁]
      exact congrArg (IdS (A := M)) ((congrArg (M.tensor (foldObj M y)) (M.G.id_comp₁ _)).trans
        (M.G.id_comp₁ _).symm)
    have hI2 : I (evalB M (Braid.whiskerL y (Braid.R [] z))) =
        IdS (M.tensor M.unit (M.tensor (foldObj M y) (foldObj M z))) := by
      have h1 : evalB M (Braid.whiskerL y (Braid.R [] z)) =
          reidxA M rfl (congrArg (foldObj M) (by simp)) (M.id₁ (foldObj M (y ++ z))) :=
        evalB_eq_reidxA M (Braid.whiskerL y (Braid.R [] z))
      rw [h1, reI]
      exact congrArg (IdS (A := M)) ((foldObj_append M y z).trans (M.G.id_comp₁ _).symm)
    rw [I_eqToHom₁, I_eqToHom₁]
    change I (M.id₁ _) = V (I (M.id₁ _)) (V (I (M.eqToHom₁ _)) _)
    rw [I_eqToHom₁, hI2]
    have hId_eq : IdS (M.tensor (foldObj M y) (M.tensor M.unit (foldObj M z))) =
        IdS (M.tensor M.unit (M.tensor (foldObj M y) (foldObj M z))) :=
      congrArg (IdS (A := M)) ((congrArg (M.tensor (foldObj M y)) (M.G.id_comp₁ _)).trans
        (M.G.id_comp₁ _).symm)
    have hId_eq2 : IdS (M.tensor M.unit (foldObj M (y ++ z))) =
        IdS (M.tensor M.unit (M.tensor (foldObj M y) (foldObj M z))) :=
      congrArg (IdS (A := M)) (congrArg (M.tensor M.unit) (foldObj_append M y z))
    change IdS (M.tensor M.unit (foldObj M (y ++ z))) =
      V (IdS (M.tensor M.unit (M.tensor (foldObj M y) (foldObj M z))))
        (V (IdS (M.tensor (foldObj M y) (M.tensor M.unit (foldObj M z))))
          (IdS (M.tensor M.unit (M.tensor (foldObj M y) (foldObj M z)))))
    rw [hId_eq, hId_eq2, V_I_right, V_I_left]
  | cons a x' ih =>
    -- Prove RHS = LHS by starting from RHS and sliding `interInv` from Top (B3) through Mid (`interInv_natural`) to Bot (`evalB_comp4_factor` + `evalB_comp_interInv`)!
    symm
    change V (pack (A.hex₂ (foldObj M (a :: x')) (foldObj M y) (foldObj M z)).inv) _ =
      pack (evalR_iso (A := M) (a :: x') (y ++ z)).hom
    rw [evalR_iso_cons A a x' (y ++ z)]
    let fa := foldObj M [a]
    let fx := foldObj M x'
    let fy := foldObj M y
    let fz := foldObj M z
    let e_az := (evalR_iso (A := M) [a] z).hom
    let e_ay := (evalR_iso (A := M) [a] y).hom
    let e_xz := (evalR_iso (A := M) x' z).hom
    let e_xy := (evalR_iso (A := M) x' y).hom
    have hax : foldObj M (a :: x') = M.tensor fa fx := foldObj_append M [a] x'
    have hyz : foldObj M (y ++ z) = M.tensor fy fz := foldObj_append M y z
    -- Expand `evalR_iso (a :: x') z`, `evalR_iso (a :: x') y` (on LHS of our flipped goal = old RHS)
    -- and `evalR_iso [a] (y ++ z)`, `evalR_iso x' (y ++ z)` (on RHS of our flipped goal = old LHS):
    let c1_z := (evalB_comp M (Braid.whiskerR (Braid.R [a] z) x')
      (Braid.reidx (List.append_assoc [a] x' z).symm (List.append_assoc [a] z x').symm
        (Braid.whiskerL [a] (Braid.R x' z)))).hom
    let c1_y := (evalB_comp M (Braid.whiskerR (Braid.R [a] y) x')
      (Braid.reidx (List.append_assoc [a] x' y).symm (List.append_assoc [a] y x').symm
        (Braid.whiskerL [a] (Braid.R x' y)))).hom
    let c2_a := (evalB_comp M (Braid.whiskerL y (Braid.R [a] z))
      (Braid.reidx (List.append_assoc [a] y z).symm (List.append_assoc y [a] z)
        (Braid.whiskerR (Braid.R [a] y) z))).hom
    let c2_x := (evalB_comp M (Braid.whiskerL y (Braid.R x' z))
      (Braid.reidx (List.append_assoc x' y z) (List.append_assoc y x' z)
        (Braid.whiskerR (Braid.R x' y) z))).hom
    have hR_z : pack (M.whiskerL2 fy (evalR_iso (A := M) (a :: x') z).hom) =
        V (pack (M.whiskerL2 fy (A.hex₁ fa fx fz).inv))
          (V (H (pack (M.whiskerL2 fy (M.whiskerR2 e_az fx)))
                (pack (M.whiskerL2 fy (M.whiskerL2 fa e_xz))))
            (pack (M.whiskerL2 fy c1_z))) := by
      have h0 : pack (evalR_iso (A := M) (a :: x') z).hom =
          V (pack (A.hex₁ fa fx fz).inv)
            (V (H (pack (M.whiskerR2 e_az fx)) (pack (M.whiskerL2 fa e_xz))) (pack c1_z)) := by
        rw [pr, pl]; exact evalR_iso_cons A a x' z
      have h := L_V3_of_eq fy h0
      rw [← pl, ← pl, ← pl, ← pl, ← pl] at h; exact h
    have hR_y : pack (M.whiskerR2 (evalR_iso (A := M) (a :: x') y).hom fz) =
        V (pack (M.whiskerR2 (A.hex₁ fa fx fy).inv fz))
          (V (H (pack (M.whiskerR2 (M.whiskerR2 e_ay fx) fz))
                (pack (M.whiskerR2 (M.whiskerL2 fa e_xy) fz)))
            (pack (M.whiskerR2 c1_y fz))) := by
      have h0 : pack (evalR_iso (A := M) (a :: x') y).hom =
          V (pack (A.hex₁ fa fx fy).inv)
            (V (H (pack (M.whiskerR2 e_ay fx)) (pack (M.whiskerL2 fa e_xy))) (pack c1_y)) := by
        rw [pr, pl]; exact evalR_iso_cons A a x' y
      have h := Rop_V3_of_eq fz h0
      rw [← pr, ← pr, ← pr, ← pr, ← pr] at h; exact h
    have hL_a : pack (M.whiskerR2 (evalR_iso (A := M) [a] (y ++ z)).hom fx) =
        V (pack (M.whiskerR2 (A.hex₂ fa fy fz).inv fx))
          (V (H (pack (M.whiskerR2 (M.whiskerL2 fy e_az) fx))
                (pack (M.whiskerR2 (M.whiskerR2 e_ay fz) fx)))
            (pack (M.whiskerR2 c2_a fx))) := by
      have h0 : pack (evalR_iso (A := M) [a] (y ++ z)).hom =
          V (pack (A.hex₂ fa fy fz).inv)
            (V (H (pack (M.whiskerL2 fy e_az)) (pack (M.whiskerR2 e_ay fz))) (pack c2_a)) := by
        rw [pl, pr]; exact evalR_splitSecond_single A a y z
      have h := Rop_V3_of_eq fx h0
      rw [← pr, ← pr, ← pr, ← pr, ← pr] at h; exact h
    have hL_x : pack (M.whiskerL2 fa (evalR_iso (A := M) x' (y ++ z)).hom) =
        V (pack (M.whiskerL2 fa (A.hex₂ fx fy fz).inv))
          (V (H (pack (M.whiskerL2 fa (M.whiskerL2 fy e_xz)))
                (pack (M.whiskerL2 fa (M.whiskerR2 e_xy fz))))
            (pack (M.whiskerL2 fa c2_x))) := by
      have h0 : pack (evalR_iso (A := M) x' (y ++ z)).hom =
          V (pack (A.hex₂ fx fy fz).inv)
            (V (H (pack (M.whiskerL2 fy e_xz)) (pack (M.whiskerR2 e_xy fz))) (pack c2_x)) := by
        rw [pl, pr]; exact ih
      have h := L_V3_of_eq fa h0
      rw [← pl, ← pl, ← pl, ← pl, ← pl] at h; exact h
    -- Helper: distribute `H (pack w₁) (pack w₂)` where BOTH `w₁` and `w₂` are 3-layer `V`s with `H` in the middle!
    have H_V3_both : ∀ {x₀ y₀ z₀ y₁ : M.Obj} {f₁ g₁ : M.Hom y₁ z₀} {f₂ g₂ : M.Hom x₀ y₀}
        (hy : y₀ = y₁) (w₁ : M.Hom2 f₁ g₁) (w₂ : M.Hom2 f₂ g₂)
        {a₁ b₁ a₂ b₂ a₂' b₂' a₃ b₃ c₁ d₁ c₂ d₂ c₂' d₂' c₃ d₃ : M.Obj}
        {p1 q1 : M.Hom a₁ b₁} {p2 q2 : M.Hom a₂ b₂} {p2' q2' : M.Hom a₂' b₂'} {p3 q3 : M.Hom a₃ b₃}
        {r1 s1 : M.Hom c₁ d₁} {r2 s2 : M.Hom c₂ d₂} {r2' s2' : M.Hom c₂' d₂'} {r3 s3 : M.Hom c₃ d₃}
        {u1 : M.Hom2 p1 q1} {u2 : M.Hom2 p2 q2} {u2' : M.Hom2 p2' q2'} {u3 : M.Hom2 p3 q3}
        {v1 : M.Hom2 r1 s1} {v2 : M.Hom2 r2 s2} {v2' : M.Hom2 r2' s2'} {v3 : M.Hom2 r3 s3},
        pack w₁ = V (pack u1) (V (H (pack u2) (pack u2')) (pack u3)) →
        pack w₂ = V (pack v1) (V (H (pack v2) (pack v2')) (pack v3)) →
        H (pack w₁) (pack w₂) =
          V (H (pack u1) (pack v1))
            (V (H (H (pack u2) (pack u2')) (H (pack v2) (pack v2')))
              (H (pack u3) (pack v3))) := by
      intro _ _ _ _ _ _ _ _ hy w₁ w₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        u1 u2 u2' u3 v1 v2 v2' v3 h1 h2
      cases hy
      have hw1 : V (pack u1) (V (H (pack u2) (pack u2')) (pack u3)) (.of w₁) := h1 ▸ rfl
      have hw2 : V (pack v1) (V (H (pack v2) (pack v2')) (pack v3)) (.of w₂) := h2 ▸ rfl
      rcases hw1 with ⟨_, _, _, _, _, pu1, pu23, hpu1,
        ⟨_, _, _, _, _, pu2, pu3, ⟨_, _, _, _, _, _, _, pa, pb, hpa, hpb, hpu2⟩, hpu3, h23⟩, hEq1⟩
      rcases hw2 with ⟨_, _, _, _, _, pv1, pv23, hpv1,
        ⟨_, _, _, _, _, pv2, pv3, ⟨_, _, _, _, _, _, _, pc, pd, hpc, hpd, hpv2⟩, hpv3, hv23⟩, hEq2⟩
      unfold pack at hpu1 hpa hpb hpu3 hpv1 hpc hpd hpv3
      cases hpu1; cases hpa; cases hpb; cases hpu3; cases hpu2; cases h23; cases hEq1
      cases hpv1; cases hpc; cases hpd; cases hpv3; cases hpv2; cases hv23; cases hEq2
      rw [pv u1, pv v1, H_V_distrib, pv, pv, H_V_distrib, ph, ph]
    change V (pack (A.hex₂ (foldObj M (a :: x')) fy fz).inv)
        (V (H (L fy (pack (evalR_iso (A := M) (a :: x') z).hom))
              (Rop fz (pack (evalR_iso (A := M) (a :: x') y).hom))) _) =
      V (pack (A.hex₁ fa fx (foldObj M (y ++ z))).inv)
        (V (H (Rop fx (pack (evalR_iso (A := M) [a] (y ++ z)).hom))
              (L fa (pack (evalR_iso (A := M) x' (y ++ z)).hom))) _)
    rw [← pl, ← pr, ← pr, ← pl]
    have hbR : M.tensor (foldObj M (y ++ (a :: x'))) fz = M.tensor fy (foldObj M ((a :: x') ++ z)) := by
      rw [foldObj_append M y (a :: x'), foldObj_append M (a :: x') z]; exact M.G.assoc₁ _ _ _
    have hbL : M.tensor fa (foldObj M ((y ++ z) ++ x')) = M.tensor (foldObj M ([a] ++ (y ++ z))) fx := by
      rw [foldObj_append M (y ++ z) x', foldObj_append M [a] (y ++ z)]; exact (M.G.assoc₁ _ _ _).symm
    rw [H_V3_both hbR _ _ hR_z hR_y, H_V3_both hbL _ _ hL_a hL_x]
    -- Layer 1 (Top): `hex_mixed_inv A fa fx fy fz`
    have hTop : V (pack (A.hex₂ (foldObj M (a :: x')) fy fz).inv)
        (H (pack (M.whiskerL2 fy (A.hex₁ fa fx fz).inv))
          (pack (M.whiskerR2 (A.hex₁ fa fx fy).inv fz))) =
      V (V (pack (A.hex₁ fa fx (foldObj M (y ++ z))).inv)
          (H (pack (M.whiskerR2 (A.hex₂ fa fy fz).inv fx))
            (pack (M.whiskerL2 fa (A.hex₂ fx fy fz).inv))))
        (H (I (M.whiskerR (M.whiskerL fy (M.R fa fz)) fx))
          (H (pack (M.G.interInv (M.R fa fy) (M.R fx fz)))
            (I (M.whiskerL fa (M.whiskerR (M.R fx fy) fz))))) := by
      rw [hax, hyz, pl, pr, pr, pl, V_assoc]
      exact (hex_mixed_inv A fa fx fy fz).symm
    -- Layer 2 (Middle): slide `I ⊗ interInv (R fa fy) (R fx fz) ⊗ I` past `Mid-R` to `Mid-L ∘ (I ⊗ interInv (evalB (R [a] y)) (evalB (R x' z)) ⊗ I)`!
    have hMid : V (H (I (M.whiskerR (M.whiskerL fy (M.R fa fz)) fx))
          (H (pack (M.G.interInv (M.R fa fy) (M.R fx fz)))
            (I (M.whiskerL fa (M.whiskerR (M.R fx fy) fz)))))
        (H (H (pack (M.whiskerL2 fy (M.whiskerR2 e_az fx)))
              (pack (M.whiskerL2 fy (M.whiskerL2 fa e_xz))))
          (H (pack (M.whiskerR2 (M.whiskerR2 e_ay fx) fz))
              (pack (M.whiskerR2 (M.whiskerL2 fa e_xy) fz)))) =
      V (H (H (pack (M.whiskerR2 (M.whiskerL2 fy e_az) fx))
              (pack (M.whiskerR2 (M.whiskerR2 e_ay fz) fx)))
          (H (pack (M.whiskerL2 fa (M.whiskerL2 fy e_xz)))
              (pack (M.whiskerL2 fa (M.whiskerR2 e_xy fz)))))
        (H (I (M.whiskerR (M.whiskerL fy (evalB M (Braid.R [a] z))) fx))
          (H (pack (M.G.interInv (evalB M (Braid.R [a] y)) (evalB M (Braid.R x' z))))
            (I (M.whiskerL fa (M.whiskerR (evalB M (Braid.R x' y)) fz))))) := by
      -- First normalize the 4 factors on LHS and RHS to identical `pack`s:
      have hf1 : pack (M.whiskerL2 fy (M.whiskerR2 e_az fx)) = pack (M.whiskerR2 (M.whiskerL2 fy e_az) fx) := by
        rw [pl, pr, pr, pl, lr_comm]
      have hf2 : pack (M.whiskerL2 fy (M.whiskerL2 fa e_xz)) = pack (M.whiskerL2 (M.tensor fy fa) e_xz) := by
        rw [pl, pl, pl, ll]
      have hf2' : pack (M.whiskerL2 fa (M.whiskerL2 fy e_xz)) = pack (M.whiskerL2 (M.tensor fa fy) e_xz) := by
        rw [pl, pl, pl, ll]
      have hf3 : pack (M.whiskerR2 (M.whiskerR2 e_ay fx) fz) = pack (M.whiskerR2 e_ay (M.tensor fx fz)) := by
        rw [pr, pr, pr, rr]
      have hf3' : pack (M.whiskerR2 (M.whiskerR2 e_ay fz) fx) = pack (M.whiskerR2 e_ay (M.tensor fz fx)) := by
        rw [pr, pr, pr, rr]
      have hf4 : pack (M.whiskerR2 (M.whiskerL2 fa e_xy) fz) = pack (M.whiskerL2 fa (M.whiskerR2 e_xy fz)) := by
        rw [pr, pl, pl, pr, lr_comm]
      -- Reassociate `H (H A B) (H C D) = H A (H (H B C) D)` on both sides:
      have H4_reassoc : ∀ {x₀ x₁ x₁' x₂ x₂' x₃ x₃' x₄ : M.Obj}
          {f₁ g₁ : M.Hom x₃' x₄} {f₂ g₂ : M.Hom x₂' x₃} {f₃ g₃ : M.Hom x₁' x₂} {f₄ g₄ : M.Hom x₀ x₁}
          (_ : x₁ = x₁') (_ : x₂ = x₂') (_ : x₃ = x₃')
          (a : M.Hom2 f₁ g₁) (b : M.Hom2 f₂ g₂) (c : M.Hom2 f₃ g₃) (d : M.Hom2 f₄ g₄),
          H (H (pack a) (pack b)) (H (pack c) (pack d)) =
            H (pack a) (H (H (pack b) (pack c)) (pack d)) := by
        intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 a b c d
        cases h1; cases h2; cases h3
        rw [← ph c d, H_assoc_pack_eq rfl rfl a b (M.hcomp c d), ph c d, ← H_assoc_pack_eq rfl rfl b c d]
      rw [hf1, hf2, hf3, hf4, hf2', hf3']
      rw [H4_reassoc
        (by rw [foldObj_append, foldObj_append]
            exact (congrArg (M.tensor fa) (M.G.assoc₁ _ _ _)).trans (M.G.assoc₁ _ _ _).symm)
        (by rw [foldObj_append, foldObj_append])
        (by rw [foldObj_append, foldObj_append]
            exact (M.G.assoc₁ _ _ _).symm.trans (congrArg (fun t => M.tensor t fx) (M.G.assoc₁ _ _ _)))]
      rw [H4_reassoc
        (by rw [foldObj_append, foldObj_append]
            exact (congrArg (M.tensor fa) (M.G.assoc₁ _ _ _)).trans (M.G.assoc₁ _ _ _).symm)
        (by rw [foldObj_append, foldObj_append])
        (by rw [foldObj_append, foldObj_append]
            exact (M.G.assoc₁ _ _ _).symm.trans (congrArg (fun t => M.tensor t fx) (M.G.assoc₁ _ _ _)))]
      -- Helper: slide `H (I p) (H (pack u) (I q))` past `H (pack a) (H (pack bc) (pack d))`:
      have hslide : ∀ {x₀ x₁ x₃ x₄ : M.Obj}
          {f₁ g₁ : M.Hom x₃ x₄} {f₂ g₂ : M.Hom x₁ x₃} {f₃ g₃ : M.Hom x₀ x₁}
          {h₂ f₂' : M.Hom x₁ x₃}
          (a : M.Hom2 f₁ g₁) (bc : M.Hom2 f₂ g₂) (bc' : M.Hom2 f₂' h₂) (d : M.Hom2 f₃ g₃)
          (u : M.Hom2 g₂ h₂) (u' : M.Hom2 f₂ f₂'),
          V (pack u) (pack bc) = V (pack bc') (pack u') →
          V (H (I g₁) (H (pack u) (I g₃))) (H (pack a) (H (pack bc) (pack d))) =
            V (H (pack a) (H (pack bc') (pack d))) (H (I f₁) (H (pack u') (I f₃))) := by
        intro _ _ _ _ f₁ g₁ _ _ f₃ g₃ _ _ a bc bc' d u u' hmid
        rw [← ph u (M.id₂ g₃), ← ph bc d, ← H_V_distrib, V_I_left,
          ← ph u' (M.id₂ f₃), ← ph bc' d, ← H_V_distrib, V_I_right,
          ph, ph, ph, ph, ← H_V_distrib, ← H_V_distrib, V_I_left, V_I_right, hmid]
      -- Normalize `I (whiskerR (whiskerL fy (R fa fz)) fx)` and `I (whiskerL fa (whiskerR (R fx fy) fz))` to match `a` and `d` targets:
      have hI_a_tgt : I (M.whiskerR (M.whiskerL fy (M.R fa fz)) fx) =
          I (M.whiskerR (M.whiskerL fy (reidxA M (foldObj_append M [a] z).symm (foldObj_append M z [a]).symm (M.R fa fz))) fx) := by
        rw [← R_I, ← L_I, ← R_I, ← L_I, reI]
      have hI_d_tgt : I (M.whiskerL fa (M.whiskerR (M.R fx fy) fz)) =
          I (M.whiskerL fa (M.whiskerR (reidxA M (foldObj_append M x' y).symm (foldObj_append M y x').symm (M.R fx fy)) fz)) := by
        rw [← L_I, ← R_I, ← L_I, ← R_I, reI]
      -- And apply `interInv_natural` to `e_ay` and `e_xz` (after aligning `M.tensor fy fa = foldObj (y ++ [a])` etc.):
      have hnat_mid : V (pack (M.G.interInv (M.R fa fy) (M.R fx fz)))
          (H (pack (M.whiskerL2 (M.tensor fy fa) e_xz)) (pack (M.whiskerR2 e_ay (M.tensor fx fz)))) =
        V (H (pack (M.whiskerR2 e_ay (M.tensor fz fx))) (pack (M.whiskerL2 (M.tensor fa fy) e_xz)))
          (pack (M.G.interInv (evalB M (Braid.R [a] y)) (evalB M (Braid.R x' z)))) := by
        have h := interInv_natural e_ay e_xz
        rw [pl, pr, pr, pl]
        have hI1 : pack (M.G.interInv (reidxA M (foldObj_append M [a] y).symm (foldObj_append M y [a]).symm (M.R fa fy))
            (reidxA M (foldObj_append M x' z).symm (foldObj_append M z x').symm (M.R fx fz))) =
            pack (M.G.interInv (M.R fa fy) (M.R fx fz)) := by
          have aux : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : M.Obj}
              (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
              (u : M.Hom a₁ b₁) (v : M.Hom c₁ d₁),
              pack (M.G.interInv (reidxA M ha hb u) (reidxA M hc hd v)) = pack (M.G.interInv u v) := by
            intro _ _ _ _ _ _ _ _ ha hb hc hd u v; cases ha; cases hb; cases hc; cases hd; rfl
          exact aux _ _ _ _ _ _
        rw [hI1] at h
        have hL1 : L (foldObj M (y ++ [a])) (pack e_xz) = L (M.tensor fy fa) (pack e_xz) := by
          rw [foldObj_append M y [a]]
        have hL2 : L (foldObj M ([a] ++ y)) (pack e_xz) = L (M.tensor fa fy) (pack e_xz) := by
          rw [foldObj_append M [a] y]
        have hR1 : Rop (foldObj M (x' ++ z)) (pack e_ay) = Rop (M.tensor fx fz) (pack e_ay) := by
          rw [foldObj_append M x' z]
        have hR2 : Rop (foldObj M (z ++ x')) (pack e_ay) = Rop (M.tensor fz fx) (pack e_ay) := by
          rw [foldObj_append M z x']
        rw [hL1, hL2, hR1, hR2] at h
        exact h
      rw [hI_a_tgt, hI_d_tgt]
      -- Now apply `hslide` via `cases` on the intermediate object equalities (using `V_H_pack` witness):
      have halign : ∀ {x₀ x₁ x₁' x₁'' x₂ x₂' x₂'' x₂''' x₃ x₃' x₃'' x₄ : M.Obj}
          {f₁ g₁ : M.Hom x₃' x₄} {f₂ g₂ : M.Hom x₂' x₃} {f₃ g₃ : M.Hom x₁' x₂} {f₄ g₄ : M.Hom x₀ x₁}
          {f₂' g₂' : M.Hom x₂''' x₃''} {f₃' g₃' : M.Hom x₁'' x₂''}
          {p₁ p₂ : M.Obj} {u₁ u₂ : M.Hom p₁ p₂} {q₁ q₂ : M.Obj} {v₁ v₂ : M.Hom q₁ q₂}
          (_ : x₁ = x₁') (_ : x₁'' = x₁') (_ : x₂ = x₂') (_ : x₂'' = x₂''') (_ : x₃ = x₃') (_ : x₃'' = x₃)
          (_ : p₁ = x₁') (_ : p₂ = x₃) (_ : q₁ = x₁') (_ : q₂ = x₃)
          (a : M.Hom2 f₁ g₁) (b : M.Hom2 f₂ g₂) (c : M.Hom2 f₃ g₃)
          (b' : M.Hom2 f₂' g₂') (c' : M.Hom2 f₃' g₃') (d : M.Hom2 f₄ g₄)
          (u : M.Hom2 u₁ u₂) (u' : M.Hom2 v₁ v₂)
          (_ : ∃ w, V (pack u) (H (pack b) (pack c)) w)
          (_ : V (pack u) (H (pack b) (pack c)) = V (H (pack b') (pack c')) (pack u')),
          V (H (I g₁) (H (pack u) (I g₄))) (H (pack a) (H (H (pack b) (pack c)) (pack d))) =
            V (H (pack a) (H (H (pack b') (pack c')) (pack d))) (H (I f₁) (H (pack u') (I f₄))) := by
        intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          h1 h1' h2 h2' h3 h3' hp1 hp2 hq1 hq2 a b c b' c' d u u' hne hmid
        cases h1; cases h1'; cases h2; cases h2'; cases h3; cases h3'; cases hp1; cases hp2; cases hq1; cases hq2
        obtain ⟨w, hwL⟩ := hne
        have hwR : V (H (pack b') (pack c')) (pack u') w := hmid ▸ hwL
        rcases hwL with ⟨_, _, _, _, _, pu, pbc, hpu, ⟨_, _, _, _, _, _, _, pb, pc, hpb, hpc, hpbc⟩, hEqL⟩
        rcases hwR with ⟨_, _, _, _, _, pbc', pu', ⟨_, _, _, _, _, _, _, pb', pc', hpb', hpc', hpbc'⟩, hpu', hEqR⟩
        unfold pack at hpu hpb hpc hpb' hpc' hpu'
        cases hpu; cases hpb; cases hpc; cases hpb'; cases hpc'; cases hpu'
        cases hpbc; cases hpbc'
        have hEqLR : Box.of (M.vcomp u (M.hcomp b c)) = Box.of (M.vcomp (M.hcomp b' c') u') :=
          hEqL.symm.trans hEqR
        have hdom_cod : ∀ {x y : M.Obj} {f₁ g₁ f₂ g₂ : M.Hom x y}
            {t₁ : M.Hom2 f₁ g₁} {t₂ : M.Hom2 f₂ g₂},
            Box.of t₁ = Box.of t₂ → f₁ = f₂ ∧ g₁ = g₂ := by
          intro _ _ _ _ _ _ _ _ h; cases h; exact ⟨rfl, rfl⟩
        obtain ⟨hsrc, htgt⟩ := hdom_cod hEqLR
        cases hsrc; cases htgt
        rw [← ph b c, ← ph b' c'] at hmid ⊢
        exact hslide a (M.hcomp b c) (M.hcomp b' c') d u u' hmid
      have hne_mid : ∃ w, V (pack (M.G.interInv (M.R fa fy) (M.R fx fz)))
          (H (pack (M.whiskerL2 (M.tensor fy fa) e_xz)) (pack (M.whiskerR2 e_ay (M.tensor fx fz)))) w := by
        have hL1 : L (foldObj M (y ++ [a])) (pack e_xz) = L (M.tensor fy fa) (pack e_xz) := by
          rw [foldObj_append M y [a]]
        have hR1 : Rop (foldObj M (x' ++ z)) (pack e_ay) = Rop (M.tensor fx fz) (pack e_ay) := by
          rw [foldObj_append M x' z]
        have hI1 : pack (M.G.interInv (reidxA M (foldObj_append M [a] y).symm (foldObj_append M y [a]).symm (M.R fa fy))
            (reidxA M (foldObj_append M x' z).symm (foldObj_append M z x').symm (M.R fx fz))) =
            pack (M.G.interInv (M.R fa fy) (M.R fx fz)) := by
          have aux : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : M.Obj}
              (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
              (u : M.Hom a₁ b₁) (v : M.Hom c₁ d₁),
              pack (M.G.interInv (reidxA M ha hb u) (reidxA M hc hd v)) = pack (M.G.interInv u v) := by
            intro _ _ _ _ _ _ _ _ ha hb hc hd u v; cases ha; cases hb; cases hc; cases hd; rfl
          exact aux _ _ _ _ _ _
        refine ⟨.of (M.vcomp (M.G.interInv (reidxA M (foldObj_append M [a] y).symm (foldObj_append M y [a]).symm (M.R fa fy))
            (reidxA M (foldObj_append M x' z).symm (foldObj_append M z x').symm (M.R fx fz)))
            (M.hcomp (M.whiskerL2 (foldObj M (y ++ [a])) e_xz) (M.whiskerR2 e_ay (foldObj M (x' ++ z))))), ?_⟩
        have hw0 : V (pack (M.G.interInv (reidxA M (foldObj_append M [a] y).symm (foldObj_append M y [a]).symm (M.R fa fy))
            (reidxA M (foldObj_append M x' z).symm (foldObj_append M z x').symm (M.R fx fz))))
            (H (L (foldObj M (y ++ [a])) (pack e_xz)) (Rop (foldObj M (x' ++ z)) (pack e_ay)))
            (.of (M.vcomp (M.G.interInv (reidxA M (foldObj_append M [a] y).symm (foldObj_append M y [a]).symm (M.R fa fy))
              (reidxA M (foldObj_append M x' z).symm (foldObj_append M z x').symm (M.R fx fz)))
              (M.hcomp (M.whiskerL2 (foldObj M (y ++ [a])) e_xz) (M.whiskerR2 e_ay (foldObj M (x' ++ z)))))) := by
          rw [← pl, ← pr, ← ph, ← pv]; rfl
        rw [hI1, hL1, hR1, ← pl, ← pr] at hw0
        exact hw0
      refine halign ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ hne_mid hnat_mid
      · rw [foldObj_append, foldObj_append]
        exact (congrArg (M.tensor fa) (M.G.assoc₁ _ _ _)).trans (M.G.assoc₁ _ _ _).symm
      · rw [foldObj_append, foldObj_append]
      · rw [foldObj_append, foldObj_append]
      · rw [foldObj_append, foldObj_append]
      · rw [foldObj_append, foldObj_append]
        exact (M.G.assoc₁ _ _ _).symm.trans (congrArg (fun t => M.tensor t fx) (M.G.assoc₁ _ _ _))
      · rw [foldObj_append, foldObj_append]
      · rw [foldObj_append]
      · rw [foldObj_append]
      · rw [foldObj_append, foldObj_append]
      · rw [foldObj_append, foldObj_append]
    -- Layer 3 (Bottom): `evalB_comp4_factor` + `evalB_comp_interInv`
    have hBot : V (H (I (M.whiskerR (M.whiskerL fy (evalB M (Braid.R [a] z))) fx))
          (H (pack (M.G.interInv (evalB M (Braid.R [a] y)) (evalB M (Braid.R x' z))))
            (I (M.whiskerL fa (M.whiskerR (evalB M (Braid.R x' y)) fz)))))
        (V (H (pack (M.whiskerL2 fy c1_z)) (pack (M.whiskerR2 c1_y fz)))
          (pack (evalB_comp M (Braid.whiskerL y (Braid.R (a :: x') z))
            (Braid.reidx (List.append_assoc (a :: x') y z) (List.append_assoc y (a :: x') z)
              (Braid.whiskerR (Braid.R (a :: x') y) z))).hom)) =
      V (H (pack (M.whiskerR2 c2_a fx)) (pack (M.whiskerL2 fa c2_x)))
        (pack (evalB_comp M (Braid.whiskerR (Braid.R [a] (y ++ z)) x')
          (Braid.reidx (List.append_assoc [a] x' (y ++ z)) (List.append_assoc [a] (y ++ z) x').symm
            (Braid.whiskerL [a] (Braid.R x' (y ++ z))))).hom) := by
      let w0 := [a] ++ x' ++ y ++ z
      let w1 := ([a] ++ y) ++ (x' ++ z)
      let w2R := (y ++ [a]) ++ (x' ++ z)
      let w2L := ([a] ++ y) ++ (z ++ x')
      let w3 := (y ++ [a]) ++ (z ++ x')
      let w4 := y ++ z ++ ([a] ++ x')
      let q1 : Braid w3 w4 :=
        Braid.reidx (by simp [w3, List.append_assoc]) (by simp [w4, List.append_assoc])
          (Braid.whiskerR (Braid.whiskerL y (Braid.R [a] z)) x')
      let q2R : Braid w2R w3 := Braid.whiskerL (y ++ [a]) (Braid.R x' z)
      let q3R : Braid w1 w2R := Braid.whiskerR (Braid.R [a] y) (x' ++ z)
      let q2L : Braid w2L w3 := Braid.whiskerR (Braid.R [a] y) (z ++ x')
      let q3L : Braid w1 w2L := Braid.whiskerL ([a] ++ y) (Braid.R x' z)
      let q4 : Braid w0 w1 :=
        Braid.reidx (by simp [w0, List.append_assoc]) (by simp [w1, List.append_assoc])
          (Braid.whiskerL [a] (Braid.whiskerR (Braid.R x' y) z))
      have hI_q1 : I (M.whiskerR (M.whiskerL fy (evalB M (Braid.R [a] z))) fx) = I (evalB M q1) := by
        rw [← R_I, ← reI (foldObj_append M y ([a] ++ z)).symm (foldObj_append M y (z ++ [a])).symm,
          ← evalB_whiskerL, R_I]
        rw [← reI (foldObj_append M (y ++ ([a] ++ z)) x').symm (foldObj_append M (y ++ (z ++ [a])) x').symm,
          ← evalB_whiskerR]
        exact I_evalB_congr (by simp [w3, List.append_assoc]) (by simp [w4, List.append_assoc]) _ _ rfl
      have hI_q4 : I (M.whiskerL fa (M.whiskerR (evalB M (Braid.R x' y)) fz)) = I (evalB M q4) := by
        rw [← L_I, ← reI (foldObj_append M (x' ++ y) z).symm (foldObj_append M (y ++ x') z).symm,
          ← evalB_whiskerR, L_I]
        rw [← reI (foldObj_append M [a] ((x' ++ y) ++ z)).symm (foldObj_append M [a] ((y ++ x') ++ z)).symm,
          ← evalB_whiskerL]
        exact I_evalB_congr (by simp [w0, List.append_assoc]) (by simp [w1, List.append_assoc]) _ _ rfl
      have h12R : pack (M.whiskerL2 fy c1_z) = pack (evalB_comp M q1 q2R).hom := by
        rw [pl, L_evalB_comp]
        exact evalB_comp_congr (by simp [w2R, List.append_assoc]) (by simp [w3, List.append_assoc])
          (by simp [w4, List.append_assoc]) _ _ _ _ rfl
          (by change shiftWord y.length (shiftWord [a].length (Braid.R x' z).word) =
                shiftWord (y ++ [a]).length (Braid.R x' z).word
              rw [shiftWord_add, List.length_append])
      have h34R : pack (M.whiskerR2 c1_y fz) = pack (evalB_comp M q3R q4).hom := by
        rw [pr, Rop_evalB_comp]
        exact evalB_comp_congr (by simp [w0, List.append_assoc]) (by simp [w1, List.append_assoc])
          (by simp [w2R, List.append_assoc]) _ _ _ _ rfl rfl
      have hR_bot : pack (evalB_comp M (Braid.whiskerL y (Braid.R (a :: x') z))
            (Braid.reidx (List.append_assoc (a :: x') y z) (List.append_assoc y (a :: x') z)
              (Braid.whiskerR (Braid.R (a :: x') y) z))).hom =
          pack (evalB_comp M (q1.comp q2R) (q3R.comp q4)).hom :=
        evalB_comp_congr (by simp [w0, List.append_assoc]) (by simp [w2R, List.append_assoc])
          (by simp [w4, List.append_assoc]) _ _ _ _ (by
            have hw := congrArg Braid.word (Braid.first_strict [a] x' z)
            change shiftWord y.length (Braid.R ([a] ++ x') z).word =
              appNF (shiftWord y.length (Braid.R [a] z).word) (shiftWord (y ++ [a]).length (Braid.R x' z).word)
            rw [hw]
            change shiftWord y.length (appNF (Braid.R [a] z).word (shiftWord [a].length (Braid.R x' z).word)) = _
            rw [← appNF_shift, shiftWord_add, List.length_append])
          (by change (Braid.R ([a] ++ x') y).word = _; exact congrArg Braid.word (Braid.first_strict [a] x' y))
      have h12L : pack (M.whiskerR2 c2_a fx) = pack (evalB_comp M q1 q2L).hom := by
        rw [pr, Rop_evalB_comp]
        exact evalB_comp_congr (by simp [w2L, List.append_assoc]) (by simp [w3, List.append_assoc])
          (by simp [w4, List.append_assoc]) _ _ _ _ rfl rfl
      have h34L : pack (M.whiskerL2 fa c2_x) = pack (evalB_comp M q3L q4).hom := by
        rw [pl, L_evalB_comp]
        exact evalB_comp_congr (by simp [w0, List.append_assoc]) (by simp [w1, List.append_assoc])
          (by simp [w2L, List.append_assoc]) _ _ _ _
          (by change shiftWord [a].length (shiftWord y.length (Braid.R x' z).word) =
                shiftWord ([a] ++ y).length (Braid.R x' z).word
              rw [shiftWord_add, List.length_append]) rfl
      have hL_bot : pack (evalB_comp M (Braid.whiskerR (Braid.R [a] (y ++ z)) x')
            (Braid.reidx (List.append_assoc [a] x' (y ++ z)) (List.append_assoc [a] (y ++ z) x').symm
              (Braid.whiskerL [a] (Braid.R x' (y ++ z))))).hom =
          pack (evalB_comp M (q1.comp q2L) (q3L.comp q4)).hom :=
        evalB_comp_congr (by simp [w0, List.append_assoc]) (by simp [w2L, List.append_assoc])
          (by simp [w4, List.append_assoc]) _ _ _ _
          (congrArg Braid.word (Braid.second_strict [a] y z)) (by
            have hw := congrArg Braid.word (Braid.second_strict x' y z)
            change shiftWord [a].length (Braid.R x' (y ++ z)).word =
              appNF (shiftWord ([a] ++ y).length (Braid.R x' z).word) (shiftWord [a].length (Braid.R x' y).word)
            rw [hw]
            change shiftWord [a].length (appNF (shiftWord y.length (Braid.R x' z).word) (Braid.R x' y).word) = _
            rw [← appNF_shift, shiftWord_add, List.length_append])
      rw [hI_q1, hI_q4, h12R, h34R, hR_bot, h12L, h34L, hL_bot]
      rw [evalB_comp4_factor q1 q2R q3R q4, evalB_comp4_factor q1 q2L q3L q4]
      rw [← V_assoc]
      have hmid_inter : V (H (I (evalB M q1)) (H (pack (M.G.interInv (evalB M (Braid.R [a] y)) (evalB M (Braid.R x' z)))) (I (evalB M q4))))
          (H (I (evalB M q1)) (H (pack (evalB_comp M q2R q3R).hom) (I (evalB M q4)))) =
        H (I (evalB M q1)) (H (pack (evalB_comp M q2L q3L).hom) (I (evalB M q4))) := by
        have hstep := evalB_comp_interInv (A := M) (Braid.R [a] y) (Braid.R x' z)
        have aux : ∀ {a₁ b₁ c₂ d₁ x₁ y₁ x₂ y₂ x₃ y₃ : M.Obj}
            {f₁ : M.Hom c₂ d₁} {f₄ : M.Hom a₁ b₁}
            {p₁ q₁ : M.Hom x₁ y₁} {p₂ q₂ : M.Hom x₂ y₂} {p₃ q₃ : M.Hom x₃ y₃}
            (u : M.Hom2 p₁ q₁) (v : M.Hom2 p₂ q₂) (w : M.Hom2 p₃ q₃)
            (_ : b₁ = x₃) (_ : y₃ = c₂)
            (_ : V (pack u) (pack v) = pack w),
            V (H (I f₁) (H (pack u) (I f₄))) (H (I f₁) (H (pack v) (I f₄))) =
              H (I f₁) (H (pack w) (I f₄)) := by
          intro _ _ _ _ _ _ _ _ _ _ f₁ f₄ _ _ _ _ _ _ u v w hb hc hEq
          have hw : V (pack u) (pack v) (.of w) := hEq.symm ▸ rfl
          rcases hw with ⟨_, _, _, _, _, pu, pv_, hpu, hpv_, hEqw⟩
          unfold pack at hpu hpv_
          cases hpu; cases hpv_; cases hEqw; cases hb; cases hc
          rw [← ph u (M.id₂ f₄), ← ph pv_ (M.id₂ f₄), ← H_V_distrib, V_I_left, ph u, ph pv_, ← H_V_distrib, V_I_left, ← pv]
        exact aux (f₁ := evalB M q1) (f₄ := evalB M q4) _ _ _ rfl rfl hstep
      rw [hmid_inter]
      have hsharp : q2R.comp q3R = q2L.comp q3L := (Braid.mixed_sharp [a] x' y z).symm
      rw [hsharp]
    -- Combine Top, Mid, Bot!
    simp only [V_assoc]
    rw [← V_assoc (pack (A.hex₂ (foldObj M (a :: x')) fy fz).inv), hTop, V_assoc, V_assoc]
    refine congrArg (V _) (congrArg (V _) ?_)
    rw [← V_assoc (H (I _) _), hMid, V_assoc, hBot]

end EvalRUnfold

/-! ## Hexagon Preservation for `Slide.evaluation A` (`eval_b_hex₁`, `eval_b_hex₂`) -/

private theorem move₁_eqToHom₁_inv {A : BraidedGrayMonoid} {x y : A.Obj} (h : x = y) (z : A.Obj) :
    pack (A.move₁ (A.eqToHom₁ h) z).inv =
      I (A.comp₁ (A.R y z) (A.whiskerR (A.eqToHom₁ h) z)) := by
  cases h
  exact pack_isEqToHom₂_inv_src (A.move₁ (A.id₁ x) z) (A.move₁_id x z)

private theorem move₂_eqToHom₁_inv {A : BraidedGrayMonoid} (x : A.Obj) {y z : A.Obj} (h : y = z) :
    pack (A.move₂ x (A.eqToHom₁ h)).inv =
      I (A.comp₁ (A.R x z) (A.whiskerL x (A.eqToHom₁ h))) := by
  cases h
  exact pack_isEqToHom₂_inv_src (A.move₂ x (A.id₁ y)) (A.move₂_id x y)

private theorem pack_inv_split3 {A : BraidedGrayMonoid}
    {x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : A.Obj}
    {f₀ g₀ : A.Hom x₀ y₀} {f₁ g₁ : A.Hom x₁ y₁} {f₂ g₂ : A.Hom x₂ y₂}
    {f₃ g₃ : A.Hom x₃ y₃} {f₄ g₄ : A.Hom x₄ y₄}
    (w : IsoA A f₀ g₀) (u : IsoA A f₁ g₁) (v₁ : IsoA A f₂ g₂) (v₂ : IsoA A f₃ g₃) (c : IsoA A f₄ g₄)
    (h : pack w.hom = V (pack u.hom) (V (H (pack v₁.hom) (pack v₂.hom)) (pack c.hom))) :
    pack w.inv = V (pack c.inv) (V (H (pack v₁.inv) (pack v₂.inv)) (pack u.inv)) := by
  have hw : V (pack u.hom) (V (H (pack v₁.hom) (pack v₂.hom)) (pack c.hom)) (.of w.hom) := h ▸ rfl
  rcases hw with ⟨_, _, _, _, _, pu, qrc, hpu,
    ⟨_, _, _, _, _, pq, pc, ⟨_, _, _, _, _, _, _, pv1, pv2, hpv1, hpv2, hpq⟩, hpc, hqrc⟩, hEq⟩
  unfold pack at hpu hpv1 hpv2 hpc
  cases hpu; cases hpv1; cases hpv2; cases hpc; cases hpq; cases hqrc
  let isoR := isoA_trans A (isoA_trans A c (pairIso v₁ v₂)) u
  have hhom : pack w.hom = pack isoR.hom := by
    change pack w.hom = pack (A.vcomp u.hom (A.vcomp (A.hcomp v₁.hom v₂.hom) c.hom))
    funext z; apply propext; simp only [pack, hEq]
  have hinv := pack_isoA_inv_eq w isoR hhom
  rw [pack_isoA_symm_trans, pack_isoA_symm_trans, pack_pairIso_inv, V_assoc] at hinv
  exact hinv

private theorem eval_comp_pure_eqToHom₁_left {A : BraidedGrayMonoid} {x y z : List A.Obj}
    (h : y = z) (b : Braid x y) :
    pack ((Slide.evaluation A).homEquiv.toFun.mapCompHom ((braided A).eqToHom₁ h) (.pure b)) =
      I (evalB A b) := by
  cases h
  change pack (evalB_comp A (Braid.id y) b).inv = I (evalB A b)
  have hinv := pack_isoA_inv_eq (evalB_comp A (Braid.id y) b)
    (isoA_eq A ((congrArg (evalB A) (Braid.id_comp b)).trans (A.hom2Cat.id_comp₁ (evalB A b)).symm))
    (by
      change pack (evalB_comp A (Braid.id y) b).hom = pack (A.eqToHom₂ _)
      rw [pack_evalB_comp_left_id _ b rfl, pack_eqToHom₂]
      exact congrArg (I (A := A)) (congrArg (evalB A) (Braid.id_comp b)).symm)
  exact hinv.trans (by
    have aux : ∀ {a b : A.Obj} {p q : A.Hom a b} (e : p = q), pack (isoA_eq A e).inv = I q := by
      intro _ _ _ _ e; cases e; rfl
    rw [aux]
    exact congrArg (I (A := A)) (A.hom2Cat.id_comp₁ (evalB A b)))

private theorem eval_comp_pure_eqToHom₁_right {A : BraidedGrayMonoid} {x y z : List A.Obj}
    (b : Braid y z) (h : x = y) :
    pack ((Slide.evaluation A).homEquiv.toFun.mapCompHom (.pure b) ((braided A).eqToHom₁ h)) =
      I (evalB A b) := by
  cases h
  change pack (evalB_comp A b (Braid.id x)).inv = I (evalB A b)
  have hinv := pack_isoA_inv_eq (evalB_comp A b (Braid.id x))
    (isoA_eq A ((congrArg (evalB A) (Braid.comp_id b)).trans (A.hom2Cat.comp₁_id (evalB A b)).symm))
    (by
      change pack (evalB_comp A b (Braid.id x)).hom = pack (A.eqToHom₂ _)
      rw [pack_evalB_comp_right_id b _ rfl, pack_eqToHom₂]
      exact congrArg (I (A := A)) (congrArg (evalB A) (Braid.comp_id b)).symm)
  exact hinv.trans (by
    have aux : ∀ {a b : A.Obj} {p q : A.Hom a b} (e : p = q), pack (isoA_eq A e).inv = I q := by
      intro _ _ _ _ e; cases e; rfl
    rw [aux]
    exact congrArg (I (A := A)) (A.hom2Cat.comp₁_id (evalB A b)))

private theorem eval_mapCast {A : BraidedGrayMonoid} {x y : List A.Obj} (e : x = y) :
    pack (mapCast (Slide.evaluation A).homEquiv.toFun e) =
      I ((Slide.evaluation A).homEquiv.toFun.mapHom ((braided A).eqToHom₁ e)) := by
  cases e; rfl

private theorem eval_mapSplitFirst (A : BraidedGrayMonoid) (x y z : List A.Obj) :
    mapSplitFirst (Slide.evaluation A).homEquiv.toFun x y z =
      pack (evalB_comp A (Braid.whiskerR (Braid.R x z) y)
        (Braid.reidx (List.append_assoc x y z).symm (List.append_assoc x z y).symm
          (Braid.whiskerL x (Braid.R y z)))).inv := by
  unfold mapSplitFirst
  rw [eval_mapCast, eval_mapCast, eval_mapCast, hh, V_I_right]
  have h1 : ∀ {u v w : List A.Obj} (h : u = v) (b : Braid v w),
      (braided A).comp₁ (.pure b) ((braided A).eqToHom₁ h) =
        .pure (Braid.reidx h.symm rfl b) := by
    intro _ _ _ h b; cases h; exact congrArg Hom1.pure (Braid.comp_id b)
  have h2 : ∀ {u v w : List A.Obj} (h : v = w) (b : Braid u v),
      (braided A).comp₁ ((braided A).eqToHom₁ h) (.pure b) =
        .pure (Braid.reidx rfl h b) := by
    intro _ _ _ h b; cases h; exact congrArg Hom1.pure (Braid.id_comp b)
  have hcomp_reidx : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : List A.Obj}
      (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
      (b₁ : Braid y₁ z₁) (c₁ : Braid x₁ y₁) (b₂ : Braid y₂ z₂) (c₂ : Braid x₂ y₂),
      b₁.word = b₂.word → c₁.word = c₂.word →
      pack (evalB_comp A b₁ c₁).inv = pack (evalB_comp A b₂ c₂).inv := by
    intro _ _ _ _ _ _ hx hy hz _ _ _ _ hb hc
    cases hx; cases hy; cases hz; cases Braid.ext hb; cases Braid.ext hc; rfl
  -- Simplify all 3 `eqToHom₁` `mapCompHom` terms in `mapSplitFirst`:
  erw [h1 (List.append_assoc x y z) (Braid.whiskerL x (Braid.R y z))]
  erw [h2 (List.append_assoc x z y).symm _]
  erw [show (braided A).comp₁ ((braided A).whiskerR ((braided A).R x z) y)
      (.pure (Braid.reidx rfl (List.append_assoc x z y).symm
        (Braid.reidx (List.append_assoc x y z).symm rfl (Braid.whiskerL x (Braid.R y z))))) =
      .pure ((Braid.whiskerR (Braid.R x z) y).comp
        (Braid.reidx (List.append_assoc x y z).symm (List.append_assoc x z y).symm
          (Braid.whiskerL x (Braid.R y z)))) from rfl]
  erw [eval_comp_pure_eqToHom₁_left (List.append_assoc z x y)]
  erw [eval_comp_pure_eqToHom₁_left (List.append_assoc x z y).symm]
  erw [eval_comp_pure_eqToHom₁_right (Braid.whiskerL x (Braid.R y z)) (List.append_assoc x y z)]
  -- Also reduce the `I (mapHom (eqToHom₁ ...))` factors via `H_I_eqToHom₁_left_eq`/`right_eq`:
  have hmap_eq : ∀ {u v : List A.Obj} (h : u = v),
      (Slide.evaluation A).homEquiv.toFun.mapHom ((braided A).eqToHom₁ h) =
        A.eqToHom₁ (congrArg (foldObj A) h) := by
    intro _ _ h; cases h; rfl
  rw [hmap_eq, hmap_eq]
  change V (I (evalB A ((Braid.whiskerR (Braid.R x z) y).comp
        (Braid.reidx (List.append_assoc x y z).symm (List.append_assoc x z y).symm
          (Braid.whiskerL x (Braid.R y z))))))
      (V (H (I (A.eqToHom₁ _))
          (pack (evalB_comp A (Braid.whiskerR (Braid.R x z) y)
            (Braid.reidx rfl (List.append_assoc x z y).symm
              (Braid.reidx (List.append_assoc x y z).symm rfl (Braid.whiskerL x (Braid.R y z))))).inv))
        (V (H (I (A.eqToHom₁ _))
            (H (I (evalB A (Braid.whiskerR (Braid.R x z) y)))
              (I (evalB A (Braid.reidx (List.append_assoc x y z).symm rfl (Braid.whiskerL x (Braid.R y z)))))))
          (H (I (A.eqToHom₁ _))
            (H (I (evalB A (Braid.whiskerR (Braid.R x z) y)))
              (H (I (A.eqToHom₁ _)) (I (evalB A (Braid.whiskerL x (Braid.R y z))))))))) = _
  erw [H_I_eqToHom₁_left_eq _ rfl, H_I_eqToHom₁_left_eq _ rfl]
  have hI_dom : I (evalB A (Braid.reidx (List.append_assoc x y z).symm rfl (Braid.whiskerL x (Braid.R y z)))) =
      I (evalB A (Braid.reidx (List.append_assoc x y z).symm (List.append_assoc x z y).symm
        (Braid.whiskerL x (Braid.R y z)))) :=
    I_evalB_congr rfl (List.append_assoc x z y).symm _ _ rfl
  have hI_dom2 : I (evalB A (Braid.whiskerL x (Braid.R y z))) =
      I (evalB A (Braid.reidx (List.append_assoc x y z).symm (List.append_assoc x z y).symm
        (Braid.whiskerL x (Braid.R y z)))) :=
    I_evalB_congr (List.append_assoc x y z).symm (List.append_assoc x z y).symm _ _ rfl
  change V _ (V _ (V _ (H _ (H _ (I (evalB A (Braid.whiskerL x (Braid.R y z)))))))) = _
  rw [hI_dom, hI_dom2, hh]
  erw [H_I_eqToHom₁_left_eq _ rfl]
  change V (I (evalB A ((Braid.whiskerR (Braid.R x z) y).comp
        (Braid.reidx (List.append_assoc x y z).symm (List.append_assoc x z y).symm
          (Braid.whiskerL x (Braid.R y z))))))
      (V (pack (evalB_comp A (Braid.whiskerR (Braid.R x z) y)
          (Braid.reidx rfl (List.append_assoc x z y).symm
            (Braid.reidx (List.append_assoc x y z).symm rfl (Braid.whiskerL x (Braid.R y z))))).inv)
        (V (I (A.comp₁ (evalB A (Braid.whiskerR (Braid.R x z) y))
            (evalB A (Braid.reidx (List.append_assoc x y z).symm (List.append_assoc x z y).symm
              (Braid.whiskerL x (Braid.R y z))))))
          (I (A.comp₁ (evalB A (Braid.whiskerR (Braid.R x z) y))
            (evalB A (Braid.reidx (List.append_assoc x y z).symm (List.append_assoc x z y).symm
              (Braid.whiskerL x (Braid.R y z)))))))) = _
  erw [V_I_left, V_I_right, V_I_left]
  exact hcomp_reidx rfl rfl rfl _ _ _ _ rfl rfl

private theorem eval_mapSplitSecond (A : BraidedGrayMonoid) (x y z : List A.Obj) :
    mapSplitSecond (Slide.evaluation A).homEquiv.toFun x y z =
      pack (evalB_comp A (Braid.whiskerL y (Braid.R x z))
        (Braid.reidx (List.append_assoc x y z) (List.append_assoc y x z)
          (Braid.whiskerR (Braid.R x y) z))).inv := by
  unfold mapSplitSecond
  rw [eval_mapCast, eval_mapCast, eval_mapCast, hh, V_I_right]
  have h1 : ∀ {u v w : List A.Obj} (h : u = v) (b : Braid v w),
      (braided A).comp₁ (.pure b) ((braided A).eqToHom₁ h) =
        .pure (Braid.reidx h.symm rfl b) := by
    intro _ _ _ h b; cases h; exact congrArg Hom1.pure (Braid.comp_id b)
  have h2 : ∀ {u v w : List A.Obj} (h : v = w) (b : Braid u v),
      (braided A).comp₁ ((braided A).eqToHom₁ h) (.pure b) =
        .pure (Braid.reidx rfl h b) := by
    intro _ _ _ h b; cases h; exact congrArg Hom1.pure (Braid.id_comp b)
  have hcomp_reidx : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : List A.Obj}
      (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
      (b₁ : Braid y₁ z₁) (c₁ : Braid x₁ y₁) (b₂ : Braid y₂ z₂) (c₂ : Braid x₂ y₂),
      b₁.word = b₂.word → c₁.word = c₂.word →
      pack (evalB_comp A b₁ c₁).inv = pack (evalB_comp A b₂ c₂).inv := by
    intro _ _ _ _ _ _ hx hy hz _ _ _ _ hb hc
    cases hx; cases hy; cases hz; cases Braid.ext hb; cases Braid.ext hc; rfl
  erw [h1 (List.append_assoc x y z).symm (Braid.whiskerR (Braid.R x y) z)]
  erw [h2 (List.append_assoc y x z) _]
  erw [show (braided A).comp₁ ((braided A).whiskerL y ((braided A).R x z))
      (.pure (Braid.reidx rfl (List.append_assoc y x z)
        (Braid.reidx (List.append_assoc x y z) rfl (Braid.whiskerR (Braid.R x y) z)))) =
      .pure ((Braid.whiskerL y (Braid.R x z)).comp
        (Braid.reidx (List.append_assoc x y z) (List.append_assoc y x z)
          (Braid.whiskerR (Braid.R x y) z))) from rfl]
  erw [eval_comp_pure_eqToHom₁_left (List.append_assoc y z x).symm]
  erw [eval_comp_pure_eqToHom₁_left (List.append_assoc y x z)]
  erw [eval_comp_pure_eqToHom₁_right (Braid.whiskerR (Braid.R x y) z) (List.append_assoc x y z).symm]
  have hmap_eq : ∀ {u v : List A.Obj} (h : u = v),
      (Slide.evaluation A).homEquiv.toFun.mapHom ((braided A).eqToHom₁ h) =
        A.eqToHom₁ (congrArg (foldObj A) h) := by
    intro _ _ h; cases h; rfl
  rw [hmap_eq, hmap_eq]
  change V (I (evalB A ((Braid.whiskerL y (Braid.R x z)).comp
        (Braid.reidx (List.append_assoc x y z) (List.append_assoc y x z)
          (Braid.whiskerR (Braid.R x y) z)))))
      (V (H (I (A.eqToHom₁ _))
          (pack (evalB_comp A (Braid.whiskerL y (Braid.R x z))
            (Braid.reidx rfl (List.append_assoc y x z)
              (Braid.reidx (List.append_assoc x y z) rfl (Braid.whiskerR (Braid.R x y) z)))).inv))
        (V (H (I (A.eqToHom₁ _))
            (H (I (evalB A (Braid.whiskerL y (Braid.R x z))))
              (I (evalB A (Braid.reidx (List.append_assoc x y z) rfl (Braid.whiskerR (Braid.R x y) z))))))
          (H (I (A.eqToHom₁ _))
            (H (I (evalB A (Braid.whiskerL y (Braid.R x z))))
              (H (I (A.eqToHom₁ _)) (I (evalB A (Braid.whiskerR (Braid.R x y) z)))))))) = _
  erw [H_I_eqToHom₁_left_eq _ rfl, H_I_eqToHom₁_left_eq _ rfl]
  have hI_dom : I (evalB A (Braid.reidx (List.append_assoc x y z) rfl (Braid.whiskerR (Braid.R x y) z))) =
      I (evalB A (Braid.reidx (List.append_assoc x y z) (List.append_assoc y x z)
        (Braid.whiskerR (Braid.R x y) z))) :=
    I_evalB_congr rfl (List.append_assoc y x z) _ _ rfl
  have hI_dom2 : I (evalB A (Braid.whiskerR (Braid.R x y) z)) =
      I (evalB A (Braid.reidx (List.append_assoc x y z) (List.append_assoc y x z)
        (Braid.whiskerR (Braid.R x y) z))) :=
    I_evalB_congr (List.append_assoc x y z) (List.append_assoc y x z) _ _ rfl
  change V _ (V _ (V _ (H _ (H _ (I (evalB A (Braid.whiskerR (Braid.R x y) z))))))) = _
  rw [hI_dom, hI_dom2, hh]
  erw [H_I_eqToHom₁_left_eq _ rfl]
  change V (I (evalB A ((Braid.whiskerL y (Braid.R x z)).comp
        (Braid.reidx (List.append_assoc x y z) (List.append_assoc y x z)
          (Braid.whiskerR (Braid.R x y) z)))))
      (V (pack (evalB_comp A (Braid.whiskerL y (Braid.R x z))
          (Braid.reidx rfl (List.append_assoc y x z)
            (Braid.reidx (List.append_assoc x y z) rfl (Braid.whiskerR (Braid.R x y) z)))).inv)
        (V (I (A.comp₁ (evalB A (Braid.whiskerL y (Braid.R x z)))
            (evalB A (Braid.reidx (List.append_assoc x y z) (List.append_assoc y x z)
              (Braid.whiskerR (Braid.R x y) z)))))
          (I (A.comp₁ (evalB A (Braid.whiskerL y (Braid.R x z)))
            (evalB A (Braid.reidx (List.append_assoc x y z) (List.append_assoc y x z)
              (Braid.whiskerR (Braid.R x y) z))))))) = _
  erw [V_I_left, V_I_right, V_I_left]
  exact hcomp_reidx rfl rfl rfl _ _ _ _ rfl rfl

private theorem pack_pathIso_inv_id {A : BraidedGrayMonoid} {a b : A.Obj} {f g : A.Hom a b}
    (P : PathArrow f) (Q : PathArrow g) :
    pack (pathIso P Q).inv = I (A.id₁ a) := by
  obtain ⟨e₁, rfl⟩ := P; obtain ⟨e₂, rfl⟩ := Q
  cases e₁
  have h : (pathIso (pathEq rfl) (pathEq e₂)).inv = A.eqToHom₂ (by cases e₂; rfl) := rfl
  rw [h]; exact pack_eqToHom₂ _

private theorem pack_eval_a_hom (M : BraidedGrayMonoid) (x y z : List M.Obj) :
    pack ((Slide.evaluation M).a x y z).hom =
      IdS (M.tensor (M.tensor (foldObj M x) (foldObj M y)) (foldObj M z)) := by
  dsimp only [Slide.evaluation]; exact pack_pathIso_id _ _

private theorem pack_eval_a_inv (M : BraidedGrayMonoid) (x y z : List M.Obj) :
    pack ((Slide.evaluation M).a x y z).inv =
      IdS (M.tensor (M.tensor (foldObj M x) (foldObj M y)) (foldObj M z)) := by
  dsimp only [Slide.evaluation]; exact pack_pathIso_inv_id _ _

theorem eval_b_hex₁ (A : FullBraidedGrayMonoid) (x y z : List A.Obj) :
    let E := Slide.evaluation A.toBraidedGrayMonoid
    let B := A.toBraidedGrayMonoid
    let C := braided B
    V (H (pack (E.homEquiv.toFun.mapHom2 (C.hex₁ x y z).hom))
        (H (I (E.t (C.tensor x y) z)) (I (B.whiskerR (E.t x y) (E.homEquiv.toFun.mapObj z)))))
      (V (H (pack (E.b (C.tensor x y) z).hom) (I (B.whiskerR (E.t x y) (E.homEquiv.toFun.mapObj z))))
        (H (I (E.t z (C.tensor x y))) (pack (B.move₁ (E.t x y) (E.homEquiv.toFun.mapObj z)).inv))) =
    V (H (mapSplitFirst E.homEquiv.toFun x y z) (pack (E.a x y z).inv))
      (V (H (I (E.homEquiv.toFun.mapHom (C.whiskerR (C.R x z) y)))
          (H (pack (E.l x (C.R y z)).hom) (I (B.whiskerL (E.homEquiv.toFun.mapObj x) (E.t y z)))))
        (V (H (I (E.homEquiv.toFun.mapHom (C.whiskerR (C.R x z) y)))
            (H (I (E.t x (C.tensor z y))) (L (E.homEquiv.toFun.mapObj x) (pack (E.b y z).hom))))
          (V (H (I (E.homEquiv.toFun.mapHom (C.whiskerR (C.R x z) y)))
              (H (pack (E.a x z y).hom) (I (B.whiskerL (E.homEquiv.toFun.mapObj x) (B.R (E.homEquiv.toFun.mapObj y) (E.homEquiv.toFun.mapObj z))))))
            (V (H (pack (E.r (C.R x z) y).hom)
                (H (I (B.whiskerR (E.t x z) (E.homEquiv.toFun.mapObj y)))
                  (I (B.whiskerL (E.homEquiv.toFun.mapObj x) (B.R (E.homEquiv.toFun.mapObj y) (E.homEquiv.toFun.mapObj z))))))
              (V (H (I (E.t (C.tensor z x) y))
                  (H (Rop (E.homEquiv.toFun.mapObj y) (pack (E.b x z).hom))
                    (I (B.whiskerL (E.homEquiv.toFun.mapObj x) (B.R (E.homEquiv.toFun.mapObj y) (E.homEquiv.toFun.mapObj z))))))
                (V (H (pack (E.a z x y).inv)
                    (I (B.splitFirst B.R (E.homEquiv.toFun.mapObj x) (E.homEquiv.toFun.mapObj y) (E.homEquiv.toFun.mapObj z))))
                  (H (H (I (E.t z (C.tensor x y))) (I (B.whiskerL (E.homEquiv.toFun.mapObj z) (E.t x y))))
                    (pack (B.hex₁ (E.homEquiv.toFun.mapObj x) (E.homEquiv.toFun.mapObj y) (E.homEquiv.toFun.mapObj z)).hom)))))))) := by
  let M := A.toBraidedGrayMonoid
  dsimp only
  have hhexC : pack ((Slide.evaluation M).homEquiv.toFun.mapHom2 ((braided M).hex₁ x y z).hom) =
      I (evalB M (Braid.R (x ++ y) z)) := by
    have h0 : ((sharp M).hex₁ x y z).hom = (strict M).eqToHom₂ ((sharp M).first_strict x y z) :=
      (sharp M).hex₁_strict x y z
    have aux : ∀ {p q : Hom1 M ((x ++ y) ++ z) (z ++ (x ++ y))} (e : p = q),
        pack ((strict M).eqToHom₂ e) = I (eval M p) := by
      intro _ _ e; cases e; rfl
    exact (congrArg (pack (A := M)) h0).trans (aux _)
  have hLHS : V (H (pack ((Slide.evaluation M).homEquiv.toFun.mapHom2 ((braided M).hex₁ x y z).hom))
        (H (I ((Slide.evaluation M).t ((braided M).tensor x y) z))
          (I (M.whiskerR ((Slide.evaluation M).t x y) ((Slide.evaluation M).homEquiv.toFun.mapObj z)))))
      (V (H (pack ((Slide.evaluation M).b ((braided M).tensor x y) z).hom)
          (I (M.whiskerR ((Slide.evaluation M).t x y) ((Slide.evaluation M).homEquiv.toFun.mapObj z))))
        (H (I ((Slide.evaluation M).t z ((braided M).tensor x y)))
          (pack (M.move₁ ((Slide.evaluation M).t x y) ((Slide.evaluation M).homEquiv.toFun.mapObj z)).inv))) =
      pack (evalR_iso (A := M) (x ++ y) z).inv := by
    rw [hhexC]
    change V (H (I (evalB M (Braid.R (x ++ y) z)))
        (H (I (ten (x ++ y) z)) (I (M.whiskerR (ten x y) (foldObj M z)))))
      (V (H (pack (braidCell (x ++ y) z).hom) (I (M.whiskerR (ten x y) (foldObj M z))))
        (H (I (ten z (x ++ y))) (pack (M.move₁ (ten x y) (foldObj M z)).inv))) = _
    rw [readB, move₁_eqToHom₁_inv, whiskerR_eqToHom₁]
    rw [H_I_eqToHom₁_right_eq _ _ rfl,
      H_I_eqToHom₁_right_eq _ _ (by rw [foldObj_append]),
      H_I_eqToHom₁_left_eq _ (by rw [foldObj_append]),
      H_I_eqToHom₁_right_eq _ _ (foldObj_append M (x ++ y) z).symm]
    have hI_dom : I (M.comp₁ (M.R (foldObj M (x ++ y)) (foldObj M z))
        (M.eqToHom₁ (congrArg (fun t => M.tensor t (foldObj M z)) (foldObj_append M x y).symm))) =
        I (reidxA M (foldObj_append M (x ++ y) z).symm (foldObj_append M z (x ++ y)).symm
          (M.R (foldObj M (x ++ y)) (foldObj M z))) := by
      rw [← hh, H_I_eqToHom₁_right_eq _ _ rfl, reI]
    change V (I (evalB M (Braid.R (x ++ y) z)))
        (V (pack (evalR_iso (A := M) (x ++ y) z).inv) (I _)) = _
    rw [hI_dom, V_I_right, V_I_left]
  rw [hLHS]
  -- Now simplify RHS to `V (pack (evalB_comp ...).inv) (V (H (Rop y (pack (evalR_iso x z).inv)) (L x (pack (evalR_iso y z).inv))) (pack (A.hex₁ x y z).hom))`:
  rw [eval_mapSplitFirst]
  have hRHS_a1 := pack_eval_a_inv M x y z
  have hRHS_a2 := pack_eval_a_hom M x z y
  have hRHS_a3 := pack_eval_a_inv M z x y
  have hRHS_l : pack ((Slide.evaluation M).l x ((braided M).R y z)).hom =
      I (M.comp₁ (ten x (z ++ y)) (M.whiskerL (foldObj M x) (evalB M (Braid.R y z)))) := identity _
  have hRHS_r : pack ((Slide.evaluation M).r ((braided M).R x z) y).hom =
      I (M.comp₁ (ten (z ++ x) y) (M.whiskerR (evalB M (Braid.R x z)) (foldObj M y))) := identity _
  rw [hRHS_a1, hRHS_a2, hRHS_a3, hRHS_l, hRHS_r]
  change _ = V (H (pack (evalB_comp M (Braid.whiskerR (Braid.R x z) y)
      (Braid.reidx (List.append_assoc x y z).symm (List.append_assoc x z y).symm
        (Braid.whiskerL x (Braid.R y z)))).inv) (IdS _))
    (V (H (I (evalB M (Braid.whiskerR (Braid.R x z) y)))
        (H (I (M.comp₁ (ten x (z ++ y)) (M.whiskerL (foldObj M x) (evalB M (Braid.R y z)))))
          (I (M.whiskerL (foldObj M x) (ten y z)))))
      (V (H (I (evalB M (Braid.whiskerR (Braid.R x z) y)))
          (H (I (ten x (z ++ y))) (L (foldObj M x) (pack (braidCell y z).hom))))
        (V (H (I (evalB M (Braid.whiskerR (Braid.R x z) y)))
            (H (IdS _) (I (M.whiskerL (foldObj M x) (M.R (foldObj M y) (foldObj M z))))))
          (V (H (I (M.comp₁ (ten (z ++ x) y) (M.whiskerR (evalB M (Braid.R x z)) (foldObj M y))))
              (H (I (M.whiskerR (ten x z) (foldObj M y)))
                (I (M.whiskerL (foldObj M x) (M.R (foldObj M y) (foldObj M z))))))
            (V (H (I (ten (z ++ x) y))
                (H (Rop (foldObj M y) (pack (braidCell x z).hom))
                  (I (M.whiskerL (foldObj M x) (M.R (foldObj M y) (foldObj M z))))))
              (V (H (IdS _) (I (M.splitFirst M.R (foldObj M x) (foldObj M y) (foldObj M z))))
                (H (H (I (ten z (x ++ y))) (I (M.whiskerL (foldObj M z) (ten x y))))
                  (pack (M.hex₁ (foldObj M x) (foldObj M y) (foldObj M z)).hom))))))))
  rw [readB, readB, whiskerL_eqToHom₁, whiskerR_eqToHom₁, whiskerL_eqToHom₁]
  -- Collapse every `IdS` / `eqToHom₁` factor on RHS:
  have hId_R : ∀ {p q r : M.Obj} {f g : M.Hom q r} (u : M.Hom2 f g) (h : p = q),
      H (pack u) (IdS p) = pack u := fun u h => by cases h; exact pre_id u
  have hId_L : ∀ {p q r : M.Obj} {f g : M.Hom p q} (h : q = r) (u : M.Hom2 f g),
      H (IdS r) (pack u) = pack u := fun h u => by cases h; exact H_I_eqToHom₁_left_eq rfl rfl u
  -- Collapse each of the 8 layers of RHS cleanly:
  rw [hId_R _ (by rw [foldObj_append, foldObj_append])]
  rw [H_I_eqToHom₁_right_eq _ _ rfl]
  rw [hId_L (M.G.assoc₁ _ _ _).symm]
  rw [H_I_eqToHom₁_left_eq _ (M.G.assoc₁ _ _ _).symm]
  rw [H_I_eqToHom₁_left_eq _ (by rw [foldObj_append])]
  rw [H_I_eqToHom₁_left_eq _ rfl]
  -- Collapse all 4 `eqToHom₁` / `IdS` layers on RHS cleanly:
  have hL2 : H (I (evalB M (Braid.whiskerR (Braid.R x z) y)))
      (I (M.comp₁ (ten x (z ++ y)) (M.whiskerL (foldObj M x) (evalB M (Braid.R y z))))) =
      I (M.comp₁ (evalB M (Braid.whiskerR (Braid.R x z) y))
        (evalB M (Braid.reidx (List.append_assoc x y z).symm (List.append_assoc x z y).symm
          (Braid.whiskerL x (Braid.R y z))))) := by
    rw [← hh, H_I_eqToHom₁_left_eq _ rfl]
    change H (I (evalB M (Braid.whiskerR (Braid.R x z) y)))
      (I (M.whiskerL (foldObj M x) (evalB M (Braid.R y z)))) = _
    rw [← reI (foldObj_append M x (y ++ z)).symm (foldObj_append M x (z ++ y)).symm,
      ← evalB_whiskerL]
    rw [I_evalB_congr (List.append_assoc x y z).symm (List.append_assoc x z y).symm
      (Braid.whiskerL x (Braid.R y z))
      (Braid.reidx (List.append_assoc x y z).symm (List.append_assoc x z y).symm
        (Braid.whiskerL x (Braid.R y z))) rfl, hh]
  have hL3 : H (I (evalB M (Braid.whiskerR (Braid.R x z) y)))
      (H (I (ten x (z ++ y))) (L (foldObj M x) (pack (evalR_iso (A := M) y z).inv))) =
      H (I (M.whiskerR (evalB M (Braid.R x z)) (foldObj M y)))
        (L (foldObj M x) (pack (evalR_iso (A := M) y z).inv)) := by
    rw [← pl, H_I_eqToHom₁_left_eq _ (by rw [foldObj_append]), pl, evalB_whiskerR, reI]
  have hL4 : H (I (evalB M (Braid.whiskerR (Braid.R x z) y)))
      (I (M.whiskerL (foldObj M x) (M.R (foldObj M y) (foldObj M z)))) =
      H (I (M.whiskerR (evalB M (Braid.R x z)) (foldObj M y)))
        (I (M.whiskerL (foldObj M x) (reidxA M (foldObj_append M y z).symm (foldObj_append M z y).symm
          (M.R (foldObj M y) (foldObj M z))))) := by
    rw [evalB_whiskerR, reI, ← L_I, ← L_I, reI]
  have hL5 : H (I (M.comp₁ (ten (z ++ x) y) (M.whiskerR (evalB M (Braid.R x z)) (foldObj M y))))
      (I (M.whiskerL (foldObj M x) (M.R (foldObj M y) (foldObj M z)))) =
      H (I (M.whiskerR (evalB M (Braid.R x z)) (foldObj M y)))
        (I (M.whiskerL (foldObj M x) (reidxA M (foldObj_append M y z).symm (foldObj_append M z y).symm
          (M.R (foldObj M y) (foldObj M z))))) := by
    rw [← hh, H_I_eqToHom₁_left_eq _ rfl, ← L_I, ← L_I, reI]
  have hL6 : H (I (ten (z ++ x) y))
      (H (Rop (foldObj M y) (pack (evalR_iso (A := M) x z).inv))
        (I (M.whiskerL (foldObj M x) (M.R (foldObj M y) (foldObj M z))))) =
      H (Rop (foldObj M y) (pack (evalR_iso (A := M) x z).inv))
        (I (M.whiskerL (foldObj M x) (reidxA M (foldObj_append M y z).symm (foldObj_append M z y).symm
          (M.R (foldObj M y) (foldObj M z))))) := by
    rw [← pr, ← L_I, ← reI (foldObj_append M y z).symm (foldObj_append M z y).symm, L_I]
    have hmid : M.tensor (foldObj M x) (foldObj M (z ++ y)) = M.tensor (foldObj M (x ++ z)) (foldObj M y) := by
      rw [foldObj_append, foldObj_append]; exact (M.G.assoc₁ _ _ _).symm
    have aux : ∀ {a₁ b₁ b₂ c₁ d₁ : M.Obj} {f₁ g₁ : M.Hom b₂ c₁} {f₂ : M.Hom a₁ b₁}
        (hb : b₁ = b₂) (hc : c₁ = d₁) (u : M.Hom2 f₁ g₁),
        H (I (M.eqToHom₁ hc)) (H (pack u) (I f₂)) = H (pack u) (I f₂) := by
      intro _ _ _ _ _ _ _ _ hb hc u; cases hb; cases hc
      rw [← ph, H_I_eqToHom₁_left_eq rfl rfl]
    exact aux hmid (foldObj_append M (z ++ x) y).symm _
  have hL7 : H (IdS (M.tensor (M.tensor (foldObj M z) (foldObj M x)) (foldObj M y)))
      (I (M.splitFirst M.R (foldObj M x) (foldObj M y) (foldObj M z))) =
      I (M.splitFirst M.R (foldObj M x) (foldObj M y) (foldObj M z)) :=
    hId_L (M.G.assoc₁ _ _ _).symm _
  rw [hL2, hL3, hL4, hL5, hL6, hL7]
  -- Absorb `hL2` into `evalB_comp.inv`, `hL7` into `hex₁.hom`, `hL4`/`hL5` into `hL3`/`hL6`, and combine `hL3`+`hL6`!
  rw [← V_assoc (pack (evalB_comp M _ _).inv), V_I_right]
  rw [V_I_left (M.hex₁ (foldObj M x) (foldObj M y) (foldObj M z)).hom]
  have hcomb : V (H (I (M.whiskerR (evalB M (Braid.R x z)) (foldObj M y)))
        (L (foldObj M x) (pack (evalR_iso (A := M) y z).inv)))
      (V (H (I (M.whiskerR (evalB M (Braid.R x z)) (foldObj M y)))
          (I (M.whiskerL (foldObj M x) (reidxA M (foldObj_append M y z).symm (foldObj_append M z y).symm
            (M.R (foldObj M y) (foldObj M z))))))
        (V (H (I (M.whiskerR (evalB M (Braid.R x z)) (foldObj M y)))
            (I (M.whiskerL (foldObj M x) (reidxA M (foldObj_append M y z).symm (foldObj_append M z y).symm
              (M.R (foldObj M y) (foldObj M z))))))
          (H (Rop (foldObj M y) (pack (evalR_iso (A := M) x z).inv))
            (I (M.whiskerL (foldObj M x) (reidxA M (foldObj_append M y z).symm (foldObj_append M z y).symm
              (M.R (foldObj M y) (foldObj M z)))))))) =
      H (Rop (foldObj M y) (pack (evalR_iso (A := M) x z).inv))
        (L (foldObj M x) (pack (evalR_iso (A := M) y z).inv)) := by
    rw [← pl, ← pr]
    have hmid : M.tensor (foldObj M x) (foldObj M (z ++ y)) = M.tensor (foldObj M (x ++ z)) (foldObj M y) := by
      rw [foldObj_append, foldObj_append]; exact (M.G.assoc₁ _ _ _).symm
    have aux : ∀ {a₁ b₁ b₂ c₁ : M.Obj} {f₁ g₁ : M.Hom b₂ c₁} {f₂ g₂ : M.Hom a₁ b₁}
        (hb : b₁ = b₂) (u : M.Hom2 f₁ g₁) (v : M.Hom2 f₂ g₂),
        V (H (I g₁) (pack v)) (V (H (I g₁) (I f₂)) (V (H (I g₁) (I f₂)) (H (pack u) (I f₂)))) =
          H (pack u) (pack v) := by
      intro _ _ _ _ _ _ _ _ hb u v; cases hb
      have hidL : ∀ {p q : M.Obj} {f g : M.Hom p q} (w : M.Hom2 f g), M.vcomp (M.id₂ g) w = w :=
        fun w => M.hom2Cat.id_vcomp w
      have hidR : ∀ {p q : M.Obj} {f g : M.Hom p q} (w : M.Hom2 f g), M.vcomp w (M.id₂ f) = w :=
        fun w => M.hom2Cat.vcomp_id w
      change V (H (pack (M.id₂ _)) (pack v))
        (V (H (pack (M.id₂ _)) (pack (M.id₂ _)))
          (V (H (pack (M.id₂ _)) (pack (M.id₂ _))) (H (pack u) (pack (M.id₂ _))))) = _
      rw [← H_V_distrib, ← pv, hidL, ← pv, hidL,
        ← H_V_distrib, ← pv, hidL, ← pv, hidL,
        ← H_V_distrib, ← pv, hidL, ← pv, hidR]
    exact aux hmid _ _
  have hinv := pack_inv_split3 (evalR_iso (A := M) (x ++ y) z)
    (isoA_symm M (asIso (M.hex₁ (foldObj M x) (foldObj M y) (foldObj M z))))
    (isoA_whiskerR2 M (evalR_iso (A := M) x z) (foldObj M y))
    (isoA_whiskerL2 M (foldObj M x) (evalR_iso (A := M) y z))
    (evalB_comp M (Braid.whiskerR (Braid.R x z) y)
      (Braid.reidx (List.append_assoc x y z).symm (List.append_assoc x z y).symm
        (Braid.whiskerL x (Braid.R y z))))
    (by rw [pack_whiskerR2_hom, pack_whiskerL2_hom]; exact evalR_splitFirst A x y z)
  rw [pack_whiskerR2_inv, pack_whiskerL2_inv] at hinv
  rw [hinv]
  refine congrArg (V _) ?_
  rw [← V_assoc (H (I _) (L _ _)), ← V_assoc (V _ _), ← V_assoc (V _ _),
    V_assoc (H (I _) (L _ _)), V_assoc (H (I _) (L _ _)), V_assoc (H (I _) (I _)), hcomb]
  rfl

theorem eval_b_hex₂ (A : FullBraidedGrayMonoid) (x y z : List A.Obj) :
    let E := Slide.evaluation A.toBraidedGrayMonoid
    let B := A.toBraidedGrayMonoid
    let C := braided B
    V (H (pack (E.homEquiv.toFun.mapHom2 (C.hex₂ x y z).hom))
        (H (I (E.t x (C.tensor y z))) (I (B.whiskerL (E.homEquiv.toFun.mapObj x) (E.t y z)))))
      (V (H (pack (E.b x (C.tensor y z)).hom) (I (B.whiskerL (E.homEquiv.toFun.mapObj x) (E.t y z))))
        (H (I (E.t (C.tensor y z) x)) (pack (B.move₂ (E.homEquiv.toFun.mapObj x) (E.t y z)).inv))) =
    V (H (mapSplitSecond E.homEquiv.toFun x y z) (pack (E.a x y z).hom))
      (V (H (I (E.homEquiv.toFun.mapHom (C.whiskerL y (C.R x z))))
          (H (pack (E.r (C.R x y) z).hom) (I (B.whiskerR (E.t x y) (E.homEquiv.toFun.mapObj z)))))
        (V (H (I (E.homEquiv.toFun.mapHom (C.whiskerL y (C.R x z))))
            (H (I (E.t (C.tensor y x) z)) (Rop (E.homEquiv.toFun.mapObj z) (pack (E.b x y).hom))))
          (V (H (I (E.homEquiv.toFun.mapHom (C.whiskerL y (C.R x z))))
              (H (pack (E.a y x z).inv) (I (B.whiskerR (B.R (E.homEquiv.toFun.mapObj x) (E.homEquiv.toFun.mapObj y)) (E.homEquiv.toFun.mapObj z)))))
            (V (H (pack (E.l y (C.R x z)).hom)
                (H (I (B.whiskerL (E.homEquiv.toFun.mapObj y) (E.t x z)))
                  (I (B.whiskerR (B.R (E.homEquiv.toFun.mapObj x) (E.homEquiv.toFun.mapObj y)) (E.homEquiv.toFun.mapObj z)))))
              (V (H (I (E.t y (C.tensor z x)))
                  (H (L (E.homEquiv.toFun.mapObj y) (pack (E.b x z).hom))
                    (I (B.whiskerR (B.R (E.homEquiv.toFun.mapObj x) (E.homEquiv.toFun.mapObj y)) (E.homEquiv.toFun.mapObj z)))))
                (V (H (pack (E.a y z x).hom)
                    (I (B.splitSecond B.R (E.homEquiv.toFun.mapObj x) (E.homEquiv.toFun.mapObj y) (E.homEquiv.toFun.mapObj z))))
                  (H (H (I (E.t (C.tensor y z) x)) (I (B.whiskerR (E.t y z) (E.homEquiv.toFun.mapObj x))))
                    (pack (B.hex₂ (E.homEquiv.toFun.mapObj x) (E.homEquiv.toFun.mapObj y) (E.homEquiv.toFun.mapObj z)).hom)))))))) := by
  let M := A.toBraidedGrayMonoid
  dsimp only
  have hhexC : pack ((Slide.evaluation M).homEquiv.toFun.mapHom2 ((braided M).hex₂ x y z).hom) =
      I (evalB M (Braid.R x (y ++ z))) := by
    have h0 : ((sharp M).hex₂ x y z).hom = (strict M).eqToHom₂ ((sharp M).second_strict x y z) :=
      (sharp M).hex₂_strict x y z
    have aux : ∀ {p q : Hom1 M (x ++ (y ++ z)) ((y ++ z) ++ x)} (e : p = q),
        pack ((strict M).eqToHom₂ e) = I (eval M p) := by
      intro _ _ e; cases e; rfl
    exact (congrArg (pack (A := M)) h0).trans (aux _)
  have hLHS : V (H (pack ((Slide.evaluation M).homEquiv.toFun.mapHom2 ((braided M).hex₂ x y z).hom))
        (H (I ((Slide.evaluation M).t x ((braided M).tensor y z)))
          (I (M.whiskerL ((Slide.evaluation M).homEquiv.toFun.mapObj x) ((Slide.evaluation M).t y z)))))
      (V (H (pack ((Slide.evaluation M).b x ((braided M).tensor y z)).hom)
          (I (M.whiskerL ((Slide.evaluation M).homEquiv.toFun.mapObj x) ((Slide.evaluation M).t y z))))
        (H (I ((Slide.evaluation M).t ((braided M).tensor y z) x))
          (pack (M.move₂ ((Slide.evaluation M).homEquiv.toFun.mapObj x) ((Slide.evaluation M).t y z)).inv))) =
      pack (evalR_iso (A := M) x (y ++ z)).inv := by
    rw [hhexC]
    change V (H (I (evalB M (Braid.R x (y ++ z))))
        (H (I (ten x (y ++ z))) (I (M.whiskerL (foldObj M x) (ten y z)))))
      (V (H (pack (braidCell x (y ++ z)).hom) (I (M.whiskerL (foldObj M x) (ten y z))))
        (H (I (ten (y ++ z) x)) (pack (M.move₂ (foldObj M x) (ten y z)).inv))) = _
    rw [readB, move₂_eqToHom₁_inv, whiskerL_eqToHom₁]
    rw [H_I_eqToHom₁_right_eq _ _ rfl,
      H_I_eqToHom₁_right_eq _ _ (by rw [foldObj_append]),
      H_I_eqToHom₁_left_eq _ (by rw [foldObj_append]),
      H_I_eqToHom₁_right_eq _ _ (foldObj_append M x (y ++ z)).symm]
    have hI_dom : I (M.comp₁ (M.R (foldObj M x) (foldObj M (y ++ z)))
        (M.eqToHom₁ (congrArg (M.tensor (foldObj M x)) (foldObj_append M y z).symm))) =
        I (reidxA M (foldObj_append M x (y ++ z)).symm (foldObj_append M (y ++ z) x).symm
          (M.R (foldObj M x) (foldObj M (y ++ z)))) := by
      rw [← hh, H_I_eqToHom₁_right_eq _ _ rfl, reI]
    change V (I (evalB M (Braid.R x (y ++ z))))
        (V (pack (evalR_iso (A := M) x (y ++ z)).inv) (I _)) = _
    rw [hI_dom, V_I_right, V_I_left]
  rw [hLHS, eval_mapSplitSecond]
  have hRHS_a1 := pack_eval_a_hom M x y z
  have hRHS_a2 := pack_eval_a_inv M y x z
  have hRHS_a3 := pack_eval_a_hom M y z x
  have hRHS_r : pack ((Slide.evaluation M).r ((braided M).R x y) z).hom =
      I (M.comp₁ (ten (y ++ x) z) (M.whiskerR (evalB M (Braid.R x y)) (foldObj M z))) := identity _
  have hRHS_l : pack ((Slide.evaluation M).l y ((braided M).R x z)).hom =
      I (M.comp₁ (ten y (z ++ x)) (M.whiskerL (foldObj M y) (evalB M (Braid.R x z)))) := identity _
  rw [hRHS_a1, hRHS_a2, hRHS_a3, hRHS_r, hRHS_l]
  change _ = V (H (pack (evalB_comp M (Braid.whiskerL y (Braid.R x z))
      (Braid.reidx (List.append_assoc x y z) (List.append_assoc y x z)
        (Braid.whiskerR (Braid.R x y) z))).inv) (IdS _))
    (V (H (I (evalB M (Braid.whiskerL y (Braid.R x z))))
        (H (I (M.comp₁ (ten (y ++ x) z) (M.whiskerR (evalB M (Braid.R x y)) (foldObj M z))))
          (I (M.whiskerR (ten x y) (foldObj M z)))))
      (V (H (I (evalB M (Braid.whiskerL y (Braid.R x z))))
          (H (I (ten (y ++ x) z)) (Rop (foldObj M z) (pack (braidCell x y).hom))))
        (V (H (I (evalB M (Braid.whiskerL y (Braid.R x z))))
            (H (IdS _) (I (M.whiskerR (M.R (foldObj M x) (foldObj M y)) (foldObj M z)))))
          (V (H (I (M.comp₁ (ten y (z ++ x)) (M.whiskerL (foldObj M y) (evalB M (Braid.R x z)))))
              (H (I (M.whiskerL (foldObj M y) (ten x z)))
                (I (M.whiskerR (M.R (foldObj M x) (foldObj M y)) (foldObj M z)))))
            (V (H (I (ten y (z ++ x)))
                (H (L (foldObj M y) (pack (braidCell x z).hom))
                  (I (M.whiskerR (M.R (foldObj M x) (foldObj M y)) (foldObj M z)))))
              (V (H (IdS _) (I (M.splitSecond M.R (foldObj M x) (foldObj M y) (foldObj M z))))
                (H (H (I (ten (y ++ z) x)) (I (M.whiskerR (ten y z) (foldObj M x))))
                  (pack (M.hex₂ (foldObj M x) (foldObj M y) (foldObj M z)).hom))))))))
  rw [readB, readB, whiskerR_eqToHom₁, whiskerL_eqToHom₁, whiskerR_eqToHom₁]
  have hId_R : ∀ {p q r : M.Obj} {f g : M.Hom q r} (u : M.Hom2 f g) (h : p = q),
      H (pack u) (IdS p) = pack u := fun u h => by cases h; exact pre_id u
  have hId_L : ∀ {p q r : M.Obj} {f g : M.Hom p q} (h : q = r) (u : M.Hom2 f g),
      H (IdS r) (pack u) = pack u := fun h u => by cases h; exact H_I_eqToHom₁_left_eq rfl rfl u
  rw [hId_R _ (by rw [foldObj_append, foldObj_append]; exact M.G.assoc₁ _ _ _)]
  rw [H_I_eqToHom₁_right_eq _ _ rfl]
  rw [H_I_eqToHom₁_left_eq _ (M.G.assoc₁ _ _ _)]
  rw [hId_L rfl]
  rw [H_I_eqToHom₁_left_eq _ (by rw [foldObj_append])]
  rw [H_I_eqToHom₁_left_eq _ rfl]
  have hL2 : H (I (evalB M (Braid.whiskerL y (Braid.R x z))))
      (I (M.comp₁ (ten (y ++ x) z) (M.whiskerR (evalB M (Braid.R x y)) (foldObj M z)))) =
      I (M.comp₁ (evalB M (Braid.whiskerL y (Braid.R x z)))
        (evalB M (Braid.reidx (List.append_assoc x y z) (List.append_assoc y x z)
          (Braid.whiskerR (Braid.R x y) z)))) := by
    rw [← hh, H_I_eqToHom₁_left_eq _ rfl]
    change H (I (evalB M (Braid.whiskerL y (Braid.R x z))))
      (I (M.whiskerR (evalB M (Braid.R x y)) (foldObj M z))) = _
    rw [← reI (foldObj_append M (x ++ y) z).symm (foldObj_append M (y ++ x) z).symm,
      ← evalB_whiskerR]
    rw [I_evalB_congr (List.append_assoc x y z) (List.append_assoc y x z)
      (Braid.whiskerR (Braid.R x y) z)
      (Braid.reidx (List.append_assoc x y z) (List.append_assoc y x z)
        (Braid.whiskerR (Braid.R x y) z)) rfl, hh]
  have hL3 : H (I (evalB M (Braid.whiskerL y (Braid.R x z))))
      (H (I (ten (y ++ x) z)) (Rop (foldObj M z) (pack (evalR_iso (A := M) x y).inv))) =
      H (I (M.whiskerL (foldObj M y) (evalB M (Braid.R x z))))
        (Rop (foldObj M z) (pack (evalR_iso (A := M) x y).inv)) := by
    rw [← pr, H_I_eqToHom₁_left_eq _ (by rw [foldObj_append]), pr, evalB_whiskerL, reI]
  have hL4 : H (I (evalB M (Braid.whiskerL y (Braid.R x z))))
      (I (M.whiskerR (M.R (foldObj M x) (foldObj M y)) (foldObj M z))) =
      H (I (M.whiskerL (foldObj M y) (evalB M (Braid.R x z))))
        (I (M.whiskerR (reidxA M (foldObj_append M x y).symm (foldObj_append M y x).symm
          (M.R (foldObj M x) (foldObj M y))) (foldObj M z))) := by
    rw [evalB_whiskerL, reI, ← R_I, ← R_I, reI]
  have hL5 : H (I (M.comp₁ (ten y (z ++ x)) (M.whiskerL (foldObj M y) (evalB M (Braid.R x z)))))
      (I (M.whiskerR (M.R (foldObj M x) (foldObj M y)) (foldObj M z))) =
      H (I (M.whiskerL (foldObj M y) (evalB M (Braid.R x z))))
        (I (M.whiskerR (reidxA M (foldObj_append M x y).symm (foldObj_append M y x).symm
          (M.R (foldObj M x) (foldObj M y))) (foldObj M z))) := by
    rw [← hh, H_I_eqToHom₁_left_eq _ rfl, ← R_I, ← R_I, reI]
  have hL6 : H (I (ten y (z ++ x)))
      (H (L (foldObj M y) (pack (evalR_iso (A := M) x z).inv))
        (I (M.whiskerR (M.R (foldObj M x) (foldObj M y)) (foldObj M z)))) =
      H (L (foldObj M y) (pack (evalR_iso (A := M) x z).inv))
        (I (M.whiskerR (reidxA M (foldObj_append M x y).symm (foldObj_append M y x).symm
          (M.R (foldObj M x) (foldObj M y))) (foldObj M z))) := by
    rw [← pl, ← R_I, ← reI (foldObj_append M x y).symm (foldObj_append M y x).symm, R_I]
    have hmid : M.tensor (foldObj M (y ++ x)) (foldObj M z) = M.tensor (foldObj M y) (foldObj M (x ++ z)) := by
      rw [foldObj_append, foldObj_append]; exact M.G.assoc₁ _ _ _
    have aux : ∀ {a₁ b₁ b₂ c₁ d₁ : M.Obj} {f₁ g₁ : M.Hom b₂ c₁} {f₂ : M.Hom a₁ b₁}
        (hb : b₁ = b₂) (hc : c₁ = d₁) (u : M.Hom2 f₁ g₁),
        H (I (M.eqToHom₁ hc)) (H (pack u) (I f₂)) = H (pack u) (I f₂) := by
      intro _ _ _ _ _ _ _ _ hb hc u; cases hb; cases hc
      rw [← ph, H_I_eqToHom₁_left_eq rfl rfl]
    exact aux hmid (foldObj_append M y (z ++ x)).symm _
  have hL7 : H (IdS (M.tensor (M.tensor (foldObj M y) (foldObj M z)) (foldObj M x)))
      (I (M.splitSecond M.R (foldObj M x) (foldObj M y) (foldObj M z))) =
      I (M.splitSecond M.R (foldObj M x) (foldObj M y) (foldObj M z)) :=
    hId_L rfl _
  erw [hL2, hL3, hL4, hL5, hL6, hL7]
  rw [← V_assoc (pack (evalB_comp M _ _).inv), V_I_right]
  rw [V_I_left (M.hex₂ (foldObj M x) (foldObj M y) (foldObj M z)).hom]
  have hcomb : V (H (I (M.whiskerL (foldObj M y) (evalB M (Braid.R x z))))
        (Rop (foldObj M z) (pack (evalR_iso (A := M) x y).inv)))
      (V (H (I (M.whiskerL (foldObj M y) (evalB M (Braid.R x z))))
          (I (M.whiskerR (reidxA M (foldObj_append M x y).symm (foldObj_append M y x).symm
            (M.R (foldObj M x) (foldObj M y))) (foldObj M z))))
        (V (H (I (M.whiskerL (foldObj M y) (evalB M (Braid.R x z))))
            (I (M.whiskerR (reidxA M (foldObj_append M x y).symm (foldObj_append M y x).symm
              (M.R (foldObj M x) (foldObj M y))) (foldObj M z))))
          (H (L (foldObj M y) (pack (evalR_iso (A := M) x z).inv))
            (I (M.whiskerR (reidxA M (foldObj_append M x y).symm (foldObj_append M y x).symm
              (M.R (foldObj M x) (foldObj M y))) (foldObj M z)))))) =
      H (L (foldObj M y) (pack (evalR_iso (A := M) x z).inv))
        (Rop (foldObj M z) (pack (evalR_iso (A := M) x y).inv)) := by
    rw [← pr, ← pl]
    have hmid : M.tensor (foldObj M (y ++ x)) (foldObj M z) = M.tensor (foldObj M y) (foldObj M (x ++ z)) := by
      rw [foldObj_append, foldObj_append]; exact M.G.assoc₁ _ _ _
    have aux : ∀ {a₁ b₁ b₂ c₁ : M.Obj} {f₁ g₁ : M.Hom b₂ c₁} {f₂ g₂ : M.Hom a₁ b₁}
        (hb : b₁ = b₂) (u : M.Hom2 f₁ g₁) (v : M.Hom2 f₂ g₂),
        V (H (I g₁) (pack v)) (V (H (I g₁) (I f₂)) (V (H (I g₁) (I f₂)) (H (pack u) (I f₂)))) =
          H (pack u) (pack v) := by
      intro _ _ _ _ _ _ _ _ hb u v; cases hb
      have hidL : ∀ {p q : M.Obj} {f g : M.Hom p q} (w : M.Hom2 f g), M.vcomp (M.id₂ g) w = w :=
        fun w => M.hom2Cat.id_vcomp w
      have hidR : ∀ {p q : M.Obj} {f g : M.Hom p q} (w : M.Hom2 f g), M.vcomp w (M.id₂ f) = w :=
        fun w => M.hom2Cat.vcomp_id w
      change V (H (pack (M.id₂ _)) (pack v))
        (V (H (pack (M.id₂ _)) (pack (M.id₂ _)))
          (V (H (pack (M.id₂ _)) (pack (M.id₂ _))) (H (pack u) (pack (M.id₂ _))))) = _
      rw [← H_V_distrib, ← pv, hidL, ← pv, hidL,
        ← H_V_distrib, ← pv, hidL, ← pv, hidL,
        ← H_V_distrib, ← pv, hidL, ← pv, hidR]
    exact aux hmid _ _
  have hinv := pack_inv_split3 (evalR_iso (A := M) x (y ++ z))
    (isoA_symm M (asIso (M.hex₂ (foldObj M x) (foldObj M y) (foldObj M z))))
    (isoA_whiskerL2 M (foldObj M y) (evalR_iso (A := M) x z))
    (isoA_whiskerR2 M (evalR_iso (A := M) x y) (foldObj M z))
    (evalB_comp M (Braid.whiskerL y (Braid.R x z))
      (Braid.reidx (List.append_assoc x y z) (List.append_assoc y x z)
        (Braid.whiskerR (Braid.R x y) z)))
    (by rw [pack_whiskerL2_hom, pack_whiskerR2_hom]; exact evalR_splitSecond A x y z)
  rw [pack_whiskerL2_inv, pack_whiskerR2_inv] at hinv
  rw [hinv]
  refine congrArg (V _) ?_
  rw [← V_assoc (H (I _) (Rop _ _)), ← V_assoc (V _ _), ← V_assoc (V _ _),
    V_assoc (H (I _) (Rop _ _)), V_assoc (H (I _) (Rop _ _)), V_assoc (H (I _) (I _)), hcomb]
  rfl

#print axioms hex₁_assoc_inv
#print axioms hex₂_assoc_inv
#print axioms evalR_iso_nil

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full

/-! ## Pasting through charts

A boundary remembers the free arrow as well as its evaluation chart.
The witnesses in `Film` ensure that each packed composite is inhabited.
-/
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full
open Bridge FreeBraid Wire.Packed Cubical Slide
set_option autoImplicit false

namespace Diagram
variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}
variable {p q r : Hom1 A x y} {g : Hom1 A y z}

/-- A boundary records the actual free arrow and its chart, including both endpoints. -/
inductive Edge (A : BraidedGrayMonoid) where
  | mk {x y : List A.Obj} {p : Hom1 A x y} (P : Chart p)

abbrev Label (A : BraidedGrayMonoid) := Edge A → Prop
def tag (P : Chart p) : Label A := fun e => e = .mk P
def cat (D C : Label A) : Label A := fun e =>
  ∃ (x y z : List A.Obj) (g : Hom1 A y z) (f : Hom1 A x y) (Q : Chart g) (P : Chart f),
    D (.mk Q) ∧ C (.mk P) ∧ e = .mk (join Q P)

theorem key {p' : Hom1 A i j} {P : Chart p} {Q : Chart p'}
    (h : I (A := braided A) p = I (A := braided A) p') (k : face P = face Q) :
    (Edge.mk P : Edge A) = .mk Q := by
  have a : Box.of (A := braided A) ((braided A).id₂ p) =
      Box.of (A := braided A) ((braided A).id₂ p') :=
    show I (A := braided A) p' (.of ((braided A).id₂ p)) from h ▸ (show I (A := braided A) p (.of _) from rfl)
  cases a
  rcases P with ⟨d,s⟩
  rcases Q with ⟨e,t⟩
  change pack (A := A) s.hom = pack t.hom at k
  have b : Box.of (A := A) s.hom = Box.of (A := A) t.hom :=
    show pack t.hom (.of s.hom) from k ▸ (show pack s.hom (.of _) from rfl)
  have l : d = e := by injection b
  subst e
  have inv := inj (inverse s t k)
  have hom := inj k
  cases s; cases t
  dsimp only at hom inv
  cases hom; cases inv; rfl

theorem single {p' : Hom1 A i j} {P : Chart p} {Q : Chart p'}
    (h : I (A := braided A) p = I (A := braided A) p') (k : face P = face Q) :
    tag P = tag Q := by unfold tag; rw [key h k]

theorem cat_tag (Q : Chart g) (P : Chart p) :
    cat (tag Q) (tag P) = tag (join Q P) := by
  funext e; apply propext; constructor
  · rintro ⟨_,_,_,_,_,_,_,a,b,rfl⟩
    unfold tag at a b; cases a; cases b; rfl
  · intro h; exact ⟨_,_,_,_,_,Q,P,rfl,rfl,h⟩

theorem assoc (D C B : Label A) : cat (cat D C) B = cat D (cat C B) := by
  funext e; apply propext; constructor
  · rintro ⟨_,_,_,_,_,_,R,⟨_,_,_,_,_,Q,P,d,c,h⟩,b,rfl⟩
    cases h
    exact ⟨_,_,_,_,_,Q,join P R,d,⟨_,_,_,_,_,P,R,c,b,rfl⟩,
      key (congrArg (I (A := braided A)) (assoc1 A _ _ _)) (align _ _ _)⟩
  · rintro ⟨_,_,_,_,_,Q,_,d,⟨_,_,_,_,_,P,R,c,b,h⟩,rfl⟩
    cases h
    exact ⟨_,_,_,_,_,join Q P,R,⟨_,_,_,_,_,Q,P,d,c,rfl⟩,b,
      (key (congrArg (I (A := braided A)) (assoc1 A _ _ _)) (align _ _ _)).symm⟩

def layer (s : Side) (i : List A.Obj) (P : Chart p) : Chart (s.arrow i p) :=
  ⟨_, isoA_trans A (isoA_eq A (s.image i p))
    (isoA_reidx A _ _ (s.actIso i P.iso))⟩
theorem layer_face (s : Side) (i : List A.Obj) (P : Chart p) :
    face (layer s i P) = pack (s.cell i P.iso.hom) := by
  unfold face layer; dsimp only; rw [eql,reP]; rfl
def side (s : Side) (i : List A.Obj) (C : Label A) : Label A := fun e =>
  ∃ (x y : List A.Obj) (p : Hom1 A x y) (P : Chart p), C (.mk P) ∧ e = .mk (layer s i P)
abbrev l := @side A .left
abbrev rgt := @side A .right
theorem side_tag (s : Side) (i : List A.Obj) (P : Chart p) :
    side s i (tag P) = tag (layer s i P) := by
  funext e; apply propext; constructor
  · rintro ⟨_,_,_,_,h,rfl⟩; unfold tag at h; cases h; rfl
  · intro h; exact ⟨_,_,_,P,rfl,h⟩

theorem layer_join (s : Side) (i : List A.Obj) (Q : Chart g) (P : Chart p) :
    tag (layer s i (join Q P)) = tag (join (layer s i Q) (layer s i P)) := by
  apply single (congrArg (I (A := braided A)) (s.compArrow i g p))
  rw [layer_face,joinFace,layer_face,layer_face,s.tensor_mu]
  change pack (s.cell i (A.vcomp (A.hcomp Q.iso.hom P.iso.hom) (eval_comp A g p).hom)) = _
  rw [s.sv,pv,s.sh]


theorem lface (i : List A.Obj) (P : Chart p) :
    face (layer .left i P) = L (foldObj A i) (face P) :=
  (layer_face _ _ _).trans (pl _ _)
theorem rface (i : List A.Obj) (P : Chart p) :
    face (layer .right i P) = Rop (foldObj A i) (face P) :=
  (layer_face _ _ _).trans (pr _ _)

theorem multil (i j : List A.Obj) (P : Chart p) :
    l i (l j (tag P)) = l (i ++ j) (tag P) := by
  unfold l; rw [side_tag,side_tag,side_tag]
  apply single
  · exact (L_I (A := braided A) _ _).symm.trans
      ((congrArg (L (A := braided A) i) (L_I _ _).symm).trans
      ((ll (A := braided A) _ _ _).trans (L_I _ _)))
  · rw [lface,lface,lface,foldObj_append]; exact ll _ _ _

theorem multir (i j : List A.Obj) (P : Chart p) :
    rgt j (rgt i (tag P)) = rgt (i ++ j) (tag P) := by
  unfold rgt; rw [side_tag,side_tag,side_tag]
  apply single
  · exact (R_I (A := braided A) _ _).symm.trans
      ((congrArg (Rop (A := braided A) j) (R_I _ _).symm).trans
      ((rr (A := braided A) _ _ _).trans (R_I _ _)))
  · rw [rface,rface,rface,foldObj_append]; exact rr _ _ _

theorem middle (i j : List A.Obj) (P : Chart p) :
    rgt j (l i (tag P)) = l i (rgt j (tag P)) := by
  unfold l rgt; rw [side_tag,side_tag,side_tag,side_tag]
  apply single
  · exact (R_I (A := braided A) _ _).symm.trans
      ((congrArg (Rop (A := braided A) j) (L_I _ _).symm).trans
      ((lr_comm (A := braided A) _ _ _).trans
      ((congrArg (L (A := braided A) i) (R_I _ _)).trans (L_I _ _))))
  · rw [rface,lface,lface,rface]; exact lr_comm _ _ _

/-- Both sides of a pasting are singletons, with the displayed cell computed by the chart. -/
def Film (x y : List A.Obj) (C D : Label A) (U : SetC (braided A)) (T : SetC A) : Prop :=
  ∃ (p q : Hom1 A x y) (P : Chart p) (Q : Chart q) (u : A.Hom2 (eval A p) (eval A q)),
    C = tag P ∧ D = tag Q ∧ U = pack (A := braided A) (f := p) (g := q) u ∧ Shows P Q u T

variable {C D E F : Label A} {U V' : SetC (braided A)} {T S : SetC A}

theorem showAt {P : Chart p} {Q : Chart q} {u : A.Hom2 (eval A p) (eval A q)}
    (h : Shows P Q u T) :
    Film x y (tag P) (tag Q) (pack (A := braided A) (f := p) (g := q) u) T :=
  ⟨_,_,_,_,_,rfl,rfl,rfl,h⟩

theorem tags {P : Chart p} {q : Hom1 A i j} {Q : Chart q}
    (h : tag P = tag Q) : Edge.mk P = .mk Q :=
  show tag Q (.mk P) from h ▸ (show tag P (.mk P) from rfl)

theorem Film.eq (a : Film x y C D U T) (b : Film i j E F V' S)
    (hs : C = E) (ht : D = F) (h : T = S) : U = V' := by
  subst E F S
  obtain ⟨_,_,_,_,_,rfl,rfl,rfl,a⟩ := a
  obtain ⟨_,_,_,_,_,c,d,rfl,b⟩ := b
  cases tags c; cases tags d
  cases a.same b; rfl

theorem Film.v (a : Film x y C D U T) (b : Film i j E F V' S) (h : F = C) :
    Film x y E D (V U V') (V T S) := by
  subst F
  obtain ⟨_,_,_,_,_,rfl,rfl,rfl,a⟩ := a
  obtain ⟨_,_,_,_,_,rfl,c,rfl,b⟩ := b
  cases tags c
  exact ⟨_,_,_,_,_,rfl,rfl,(pv (A := braided A) _ _).symm,b.vertical a⟩

theorem Film.h (a : Film x y C D U T) (b : Film i j E F V' S) (h : j = x) :
    Film i y (cat C E) (cat D F) (H U V') (H T S) := by
  subst j
  obtain ⟨_,_,_,_,_,rfl,rfl,rfl,a⟩ := a
  obtain ⟨_,_,_,_,_,rfl,rfl,rfl,b⟩ := b
  exact ⟨_,_,_,_,_,cat_tag _ _,cat_tag _ _,(ph (A := braided A) _ _).symm,a.horizontal b⟩

theorem Film.swap (a : Film x y C D U T) (hc : C = E) (hd : D = F) (ht : T = S) :
    Film x y E F U S := hc ▸ hd ▸ ht ▸ a

theorem ident (P : Chart p) : Film x y (tag P) (tag P) (I (A := braided A) p) (I P.dst) :=
  showAt (fixed P)


theorem layer_paint (s : Side) (i : List A.Obj) (P : Chart p) (Q : Chart q)
    (u : A.Hom2 (eval A p) (eval A q)) :
    pack (paint (layer s i P) (layer s i Q) (s.two i u)) =
    pack (s.cell i (paint P Q u)) := by
  have inv := inverse (layer s i P).iso (s.actIso i P.iso) (layer_face s i P)
  change pack (A.vcomp (layer s i Q).iso.hom (A.vcomp (s.two i u) (layer s i P).iso.inv)) =
    pack (s.cell i (A.vcomp Q.iso.hom (A.vcomp u P.iso.inv)))
  rw [s.sv,s.sv,pv,pv,pv,pv,s.imageTwo,inv]
  exact both (layer_face s i Q) rfl

theorem Film.left (a : Film x y C D U T) (i : List A.Obj) :
    Film (i ++ x) (i ++ y) (l i C) (l i D) (L i U) (L (foldObj A i) T) := by
  obtain ⟨_,_,P,Q,u,rfl,rfl,rfl,a⟩ := a
  refine ⟨_,_,layer .left i P,layer .left i Q,_,side_tag _ _ _,side_tag _ _ _,
    (pl (A := braided A) _ _).symm,?_⟩
  exact (layer_paint .left i P Q u).trans ((pl _ _).trans (congrArg (L _) a))

theorem Film.right (a : Film x y C D U T) (i : List A.Obj) :
    Film (x ++ i) (y ++ i) (rgt i C) (rgt i D) (Rop i U) (Rop (foldObj A i) T) := by
  obtain ⟨_,_,P,Q,u,rfl,rfl,rfl,a⟩ := a
  refine ⟨_,_,layer .right i P,layer .right i Q,_,side_tag _ _ _,side_tag _ _ _,
    (pr (A := braided A) _ _).symm,?_⟩
  exact (layer_paint .right i P Q u).trans ((pr _ _).trans (congrArg (Rop _) a))

theorem reverse {P : Chart p} {Q : Chart q} (u : IsoA A (eval A p) (eval A q))
    {a b : A.Obj} {f g : A.Hom a b} (v : IsoA A f g)
    (h : Shows P Q u.hom (pack v.hom)) : Shows Q P u.inv (pack v.inv) := by
  let t : IsoA A P.dst Q.dst := {
    hom := paint P Q u.hom
    inv := paint Q P u.inv
    inv_hom := by
      exact (conj_comp _ _ _ u.inv u.hom).trans ((congrArg (conj _ _) u.inv_hom).trans (conj_id _))
    hom_inv := by
      exact (conj_comp _ _ _ u.hom u.inv).trans ((congrArg (conj _ _) u.hom_inv).trans (conj_id _)) }
  exact inverse t v h

theorem Film.flip {a b : A.Obj} {f g : A.Hom a b}
    (u : (braided A).homBicat.Iso2 p q) (v : A.homBicat.Iso2 f g)
    (a : Film x y C D (pack (A := braided A) u.hom) (pack v.hom)) :
    Film x y D C (pack (A := braided A) u.inv) (pack v.inv) := by
  obtain ⟨_,_,P,Q,t,rfl,rfl,h,k⟩ := a
  have e : Box.of (A := braided A) t = Box.of (A := braided A) u.hom :=
    show pack (A := braided A) u.hom (.of t) from h.symm ▸ (show pack (A := braided A) t (.of t) from rfl)
  cases e
  exact showAt (reverse (P := P) (Q := Q) ⟨u.hom,u.inv,u.inv_hom,u.hom_inv⟩ (asIso v) k)

theorem stepOne (P : Chart p) (i : List A.Obj) :
    Film (x ++ i) (i ++ y) (cat (tag (braid y i)) (rgt i (tag P)))
      (cat (l i (tag P)) (tag (braid x i))) (pack (A := braided A) ((braided A).move₁ p i).hom)
      (pack (A := A) (A.move₁ P.dst (foldObj A i)).hom) := by
  unfold l rgt; erw [side_tag,side_tag,cat_tag,cat_tag]
  apply showAt
  apply display _ rfl
  have h := (step₁ p i).square
  have k := congrArg (pack (A := A)) (A.move₁_nat2 P.iso.hom (foldObj A i))
  have s : Square (H (I (braid (A := A) y i).dst) (face (layer .right i P)))
      (H (face (layer .left i P)) (I (braid x i).dst))
      (pack (A := A) (A.move₁ (eval A p) (foldObj A i)).hom)
      (pack (A := A) (A.move₁ P.dst (foldObj A i)).hom) := by
    unfold Square
    erw [dest,dest,layer_face,layer_face,I,I,← ph,← ph,← pv,← pv]
    exact k
  have t := widen h s
  unfold src₁ dst₁ at t
  simp only [joinFace,← va] at t
  erw [← divideL (braid y i).iso.hom (layer .right i P).iso.hom,
      ← divideR (layer .left i P).iso.hom (braid x i).iso.hom] at t
  erw [joinFace,joinFace]; exact t


theorem stepTwo (P : Chart p) (i : List A.Obj) :
    Film (i ++ x) (y ++ i) (cat (tag (braid i y)) (l i (tag P)))
      (cat (rgt i (tag P)) (tag (braid i x))) (pack (A := braided A) ((braided A).move₂ i p).hom)
      (pack (A := A) (A.move₂ (foldObj A i) P.dst).hom) := by
  unfold l rgt; erw [side_tag,side_tag,cat_tag,cat_tag]
  apply showAt
  apply display _ rfl
  have h := (step₂ p i).square
  have k := congrArg (pack (A := A)) (A.move₂_nat2 (foldObj A i) P.iso.hom)
  have s : Square (H (I (braid (A := A) i y).dst) (face (layer .left i P)))
      (H (face (layer .right i P)) (I (braid i x).dst))
      (pack (A := A) (A.move₂ (foldObj A i) (eval A p)).hom)
      (pack (A := A) (A.move₂ (foldObj A i) P.dst).hom) := by
    unfold Square
    erw [dest,dest,layer_face,layer_face,I,I,← ph,← ph,← pv,← pv]
    exact k
  have t := widen h s
  unfold src₂ dst₂ at t
  simp only [joinFace,← va] at t
  erw [← divideL (braid i y).iso.hom (layer .left i P).iso.hom,
      ← divideR (layer .right i P).iso.hom (braid i x).iso.hom] at t
  erw [joinFace,joinFace]; exact t


theorem crossAt {f : Hom1 A i j} (P : Chart p) (Q : Chart f) :
    Film (x ++ i) (y ++ j) (cat (rgt j (tag P)) (l x (tag Q)))
      (cat (l y (tag Q)) (rgt i (tag P))) (pack (A := braided A) ((braided A).inter p f))
      (pack (A := A) (A.inter P.dst Q.dst)) := by
  unfold l rgt; erw [side_tag,side_tag,side_tag,side_tag,cat_tag,cat_tag]
  apply showAt; apply display _ rfl
  erw [joinFace,joinFace,layer_face,layer_face,layer_face,layer_face]
  apply widen (baseSquare p f)
  unfold Square
  erw [← ph,← ph,← pv,← pv]
  exact congrArg (pack (A := A)) (A.G.inter_natural P.iso.hom Q.iso.hom)

def interIso {a b c d : A.Obj} (u : A.Hom a b) (v : A.Hom c d) :
    A.homBicat.Iso2 (A.comp₁ (A.whiskerR u d) (A.whiskerL a v))
      (A.comp₁ (A.whiskerL b v) (A.whiskerR u c)) :=
  ⟨A.inter u v,A.G.interInv u v,A.G.inter_inv_comp u v,A.G.inter_comp_inv u v⟩

theorem crossBack {f : Hom1 A i j} (P : Chart p) (Q : Chart f) :
    Film (x ++ i) (y ++ j) (cat (l y (tag Q)) (rgt i (tag P)))
      (cat (rgt j (tag P)) (l x (tag Q))) (pack (A := braided A) (interIso (A := braided A) p f).inv)
      (pack (A := A) (interIso P.dst Q.dst).inv) :=
  Film.flip (interIso (A := braided A) p f) (interIso P.dst Q.dst) (crossAt P Q)

theorem side_cat (s : Side) (i : List A.Obj) (D C : Label A) :
    side s i (cat D C) = cat (side s i D) (side s i C) := by
  funext e; apply propext; constructor
  · rintro ⟨_,_,_,_,⟨_,_,_,_,_,Q,P,d,c,k⟩,rfl⟩
    cases k
    exact ⟨_,_,_,_,_,_,_,⟨_,_,_,Q,d,rfl⟩,⟨_,_,_,P,c,rfl⟩,tags (layer_join s i Q P)⟩
  · rintro ⟨_,_,_,_,_,_,_,⟨a,b,_,Q,d,h⟩,⟨c,t,_,P,k,g⟩,rfl⟩
    cases h
    have u : t = a := by
      have v : s.word i a = s.word i t := congrArg (fun e : Edge A => match e with
        | .mk (x := _) (y := z) _ => z) g
      cases s
      · exact List.append_cancel_left v.symm
      · exact List.append_cancel_right v.symm
    subst t; cases g
    exact ⟨_,_,_,join Q P,⟨_,_,_,_,_,Q,P,d,k,rfl⟩,(tags (layer_join s i Q P)).symm⟩

theorem layer_id (s : Side) (i : List A.Obj) (p : Hom1 A x y) :
    tag (base (s.arrow i p)) = side s i (tag (base p)) := by
  rw [side_tag]; apply single rfl
  rw [layer_face]
  change I (eval A _) = pack (s.cell i (A.id₂ _))
  rw [s.sid,s.image]; exact reI _ _ _

#print axioms stepOne
#print axioms stepTwo
#print axioms crossBack


theorem split {a b : A.Obj} {f g : A.Hom a b} (v : A.homBicat.Iso2 f g)
    {m : Braid y z} {n : Braid i j} {d : Braid w k}
    (Q : Chart (A := A) (.pure m)) (P : Chart (A := A) (.pure n)) (R : Chart (A := A) (.pure d))
    (e : i = w) (h : j = y) (t : z = k)
    (hd : d = Braid.reidx e t (m.comp (Braid.reidx rfl h n)))
    (hs : face R = V (pack v.inv) (V (H (face Q) (face P))
      (pack (evalB_comp A m (Braid.reidx e h n)).hom))) :
    Film w k (tag R) (cat (tag Q) (tag P)) (I (A := braided A) (.pure d)) (pack v.hom) := by
  cases e; cases h; cases t; subst d
  rw [cat_tag]
  have r : Shows (join Q P) R (A.id₂ _) (pack v.inv) := by
    apply display _ rfl
    unfold Square
    erw [V_I_right,joinFace,mu_pp]
    exact hs
  exact showAt (reverse (isoA_id A _) (isoA_symm A (asIso v)) r)

section
variable (M : FullBraidedGrayMonoid)
local notation "G" => M.toBraidedGrayMonoid
local notation "W" => braided M.toBraidedGrayMonoid

theorem cutOne (x y z : List M.Obj) :
    Film (A := G) ((x ++ y) ++ z) (z ++ (x ++ y)) (tag (braid (x ++ y) z))
      (cat (rgt y (tag (braid x z))) (l x (tag (braid y z))))
      (pack (A := W) ((W).hex₁ x y z).hom)
      (pack (A := G) (M.hex₁ (foldObj G x) (foldObj G y) (foldObj G z)).hom) := by
  unfold l rgt
  rw [side_tag,side_tag,pack_isEqToHom₂ (A := W) (u := ((W).hex₁ x y z).hom) ⟨first G x y z,rfl⟩]
  refine split (A := G) (m := (Braid.R x z).whiskerR y) (n := (Braid.R y z).whiskerL x)
    (d := Braid.R (x ++ y) z) _ _ _ _ (List.append_assoc x y z).symm
    (List.append_assoc x z y).symm (List.append_assoc z x y) (Braid.first_strict x y z) ?_
  erw [rface,lface]; exact evalR_splitFirst M x y z

theorem cutTwo (x y z : List M.Obj) :
    Film (A := G) (x ++ (y ++ z)) ((y ++ z) ++ x) (tag (braid x (y ++ z)))
      (cat (l y (tag (braid x z))) (rgt z (tag (braid x y))))
      (pack (A := W) ((W).hex₂ x y z).hom)
      (pack (A := G) (M.hex₂ (foldObj G x) (foldObj G y) (foldObj G z)).hom) := by
  unfold l rgt
  rw [side_tag,side_tag,pack_isEqToHom₂ (A := W) (u := ((W).hex₂ x y z).hom) ⟨second G x y z,rfl⟩]
  refine split (A := G) (m := (Braid.R x z).whiskerL y) (n := (Braid.R x y).whiskerR z)
    (d := Braid.R x (y ++ z)) _ _ _ _ (List.append_assoc x y z)
    (List.append_assoc y x z) (List.append_assoc y z x).symm (Braid.second_strict x y z) ?_
  erw [lface,rface]; exact evalR_splitSecond M x y z

#print axioms cutOne
#print axioms cutTwo
end
end Diagram
end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full
open Bridge FreeBraid Wire.Packed Cubical Slide
set_option autoImplicit false

namespace Diagram
variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}
variable {p q r : Hom1 A x y} {g : Hom1 A y z}

variable {C D E F : Label A} {U V' : SetC (braided A)} {T S : SetC A}

/-- Every comparison used in a pasting is inhabited on both sides. -/
theorem Film.hit (a : Film x y C D U T) : ∃ b, T b := by
  obtain ⟨_,_,_,_,_,_,_,_,e⟩ := a
  unfold Shows at e; subst T; exact ⟨_,rfl⟩

def Quiet (x y : List A.Obj) (C D : Label A) (U : SetC (braided A)) :=
  ∃ (a b : A.Obj) (f : A.Hom a b), Film x y C D U (I f)

theorem quiet {a b : A.Obj} {f : A.Hom a b} (e : Film x y C D U (I f)) : Quiet x y C D U :=
  ⟨_,_,_,e⟩
theorem plainQuiet {p q : Hom1 A x y} (u : (braided A).Hom2 p q) (h : Plain (A := A) u) :
    Quiet x y (tag (base p)) (tag (base q)) (pack (A := braided A) u) := by
  have k := showAt (bare (p := p) (p' := q) u)
  obtain ⟨e,t⟩ := h
  exact quiet (k.swap rfl rfl ((congrArg (pack (A := A)) t).trans (pack_eqToHom₂ e)))

theorem Quiet.swap (a : Quiet x y C D U) (hc : C = E) (hd : D = F) : Quiet x y E F U :=
  hc ▸ hd ▸ a

theorem Film.thenQuiet (a : Film x y C D U T) (b : Quiet i j E F V') (h : D = E) :
    Film i j C F (V V' U) T := by
  obtain ⟨_,_,f,b⟩ := b
  have t := b.v a h
  apply t.swap rfl rfl
  obtain ⟨_,_,_,_,_,_,_,_,k⟩ := a
  unfold Shows at k; subst T
  obtain ⟨_,_,_,_,_,_,_,_,m,n,_⟩ := t.hit
  unfold I pack at m; cases m; unfold pack at n; cases n
  exact V_I_left _

theorem Film.beforeQuiet (a : Film x y C D U T) (b : Quiet i j E F V') (h : F = C) :
    Film x y E D (V U V') T := by
  obtain ⟨_,_,f,b⟩ := b
  have t := a.v b h
  apply t.swap rfl rfl
  obtain ⟨_,_,_,_,_,_,_,_,k⟩ := a
  unfold Shows at k; subst T
  obtain ⟨_,_,_,_,_,_,_,_,m,n,_⟩ := t.hit
  unfold I pack at n; cases n; unfold pack at m; cases m
  exact V_I_right _

theorem Quiet.v (a : Quiet x y C D U) (b : Quiet i j E F V') (h : F = C) :
    Quiet x y E D (V U V') := by
  obtain ⟨_,_,_,a⟩ := a
  exact quiet (a.beforeQuiet b h)

theorem Quiet.h (a : Quiet x y C D U) (b : Quiet i j E F V') (h : j = x) :
    Quiet i y (cat C E) (cat D F) (H U V') := by
  obtain ⟨_,_,g,a⟩ := a
  obtain ⟨_,_,f,b⟩ := b
  have t := a.h b h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,m,n,_⟩ := t.hit
  unfold I pack at m n; cases m; cases n
  exact quiet (t.swap rfl rfl (hh _ _))

theorem Quiet.left (a : Quiet x y C D U) (i : List A.Obj) :
    Quiet (i ++ x) (i ++ y) (l i C) (l i D) (L i U) := by
  obtain ⟨_,_,_,a⟩ := a; exact quiet ((a.left i).swap rfl rfl (L_I _ _))
theorem Quiet.right (a : Quiet x y C D U) (i : List A.Obj) :
    Quiet (x ++ i) (y ++ i) (rgt i C) (rgt i D) (Rop i U) := by
  obtain ⟨_,_,_,a⟩ := a; exact quiet ((a.right i).swap rfl rfl (R_I _ _))

theorem Film.padL (a : Film x y C D U T) {d : A.Obj}
    (b : Film i j E F V' (IdS d)) (h : y = i) :
    Film x j (cat E C) (cat F D) (H V' U) T := by
  have t := b.h a h
  apply t.swap rfl rfl
  obtain ⟨_,_,_,_,_,_,_,_,k⟩ := a
  unfold Shows at k; subst T
  obtain ⟨_,_,_,_,_,_,_,_,_,_,m,n,_⟩ := t.hit
  unfold IdS I pack at m; cases m; unfold pack at n; cases n
  exact (ph _ _).symm.trans (hl rfl _)
theorem Film.padR (a : Film x y C D U T) {d : A.Obj}
    (b : Film i j E F V' (IdS d)) (h : j = x) :
    Film i y (cat C E) (cat D F) (H U V') T := by
  have t := a.h b h
  apply t.swap rfl rfl
  obtain ⟨_,_,_,_,_,_,_,_,k⟩ := a
  unfold Shows at k; subst T
  obtain ⟨_,_,_,_,_,_,_,_,_,_,m,n,_⟩ := t.hit
  unfold IdS I pack at n; cases n; unfold pack at m; cases m
  exact (ph _ _).symm.trans (hr _ rfl)

theorem cleanTag (g : Hom1 A y z) (p : Hom1 A x y) (h : Clean g p) :
    tag (base (comp1 A g p)) = cat (tag (base g)) (tag (base p)) := by
  rw [cat_tag]; apply single rfl; rw [simple]
  obtain ⟨e,t⟩ := h
  exact ((congrArg (pack (A := A)) t).trans (pack_eqToHom₂ e)).symm

theorem castL {w : List A.Obj} (e : y = w) (p : Hom1 A x y) :
    tag (base (comp1 A ((braided A).eqToHom₁ e) p)) = tag (base p) := by
  cases e; rw [show comp1 A ((braided A).eqToHom₁ (rfl : y = y)) p = p from id_comp1 A p]
theorem castR {w : List A.Obj} (e : w = x) (p : Hom1 A x y) :
    tag (base (comp1 A p ((braided A).eqToHom₁ e))) = tag (base p) := by
  cases e; rw [show comp1 A p ((braided A).eqToHom₁ (rfl : x = x)) = p from comp1_id A p]


end Diagram
end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full
open Bridge FreeBraid Wire.Packed Cubical Slide
set_option autoImplicit false

namespace Diagram
variable {A : BraidedGrayMonoid} {w x y z i j k : List A.Obj}
variable {p q r : Hom1 A x y} {g : Hom1 A y z}

variable {a b c d : A.Obj}
open Slide.Include
abbrev jt (a b : A.Obj) := tag (base (tensor a b))
abbrev ja (u : A.Hom a b) := tag (base (Mixed.j u))
abbrev br (x y : List A.Obj) := tag (Slide.braid (A := A) x y)
local notation "W" => braided A
local notation "J₀" => Include.inclusion A

theorem jlTag (i : List A.Obj) (p : Hom1 A x y) :
    tag (base (whiskerL1 A i p)) = Diagram.l i (tag (base p)) := layer_id .left i p
theorem jrTag (p : Hom1 A x y) (i : List A.Obj) :
    tag (base (whiskerR1 A p i)) = rgt i (tag (base p)) := layer_id .right i p

theorem pathT (a b : A.Obj) : PathArrow (eval A (tensor a b)) := by
  unfold tensor; rw [value]; exact pathEq _

theorem tensorI (a b : A.Obj) :
    Film ([a] ++ [b]) [A.tensor a b] (jt a b) (jt a b) (I (A := W) (tensor a b))
      (IdS (foldObj A ([a] ++ [b]))) :=
  (ident (base (tensor a b))).swap rfl rfl (I_path (pathT _ _))
theorem tensorL (a b c : A.Obj) :
    Film ([a] ++ ([b] ++ [c])) ([a] ++ [A.tensor b c])
      (Diagram.l [a] (jt b c)) (Diagram.l [a] (jt b c))
      (I (A := W) ((W).whiskerL [a] (tensor b c)))
      (IdS (A.tensor (foldObj A [a]) (foldObj A ([b] ++ [c])))) := by
  rw [← L_I]; exact ((tensorI b c).left [a]).swap rfl rfl (L_I_id _ _)
theorem tensorR (a b c : A.Obj) :
    Film (([a] ++ [b]) ++ [c]) ([A.tensor a b] ++ [c])
      (rgt [c] (jt a b)) (rgt [c] (jt a b))
      (I (A := W) ((W).whiskerR (tensor a b) [c]))
      (IdS (A.tensor (foldObj A ([a] ++ [b])) (foldObj A [c]))) := by
  rw [← R_I]; exact ((tensorI a b).right [c]).swap rfl rfl (R_I_id _ _)

theorem idJ (u : A.Hom a b) :
    Quiet [a] [b] (ja u) (ja u) (I (A := W) (Mixed.j u)) :=
  quiet (ident (base (Mixed.j u)))

theorem imageJ {u v : A.Hom a b} (t : A.Hom2 u v) :
    Film [a] [b] (ja u) (ja v) (pack (A := W) ((J A).mapHom2 t)) (pack t) :=
  (showAt (bare (p := Mixed.j u) (p' := Mixed.j v) (j₂ t))).swap rfl rfl (image_j t)

theorem imageComp (g : A.Hom b c) (f : A.Hom a b) :
    Quiet [a] [c] (cat (ja g) (ja f)) (ja (A.comp₁ g f))
      (pack (A := W) ((J A).mapCompHom g f)) :=
  (plainQuiet (A := A) ((J A).mapCompHom g f) (jcPlain g f)).swap
    (cleanTag _ _ (cleanL _ _)) rfl
theorem jlQuiet (a : A.Obj) (f : A.Hom b c) :
    Quiet ([a] ++ [b]) [A.tensor a c] (cat (jt a c) (Diagram.l [a] (ja f)))
      (cat (ja (A.whiskerL a f)) (jt a b)) (pack (A := W) ((J₀).l a f).hom) := by
  refine (plainQuiet (A := A) (leftCell a f).hom (lFlat a f)).swap ?_ (cleanTag _ _ (cleanL _ _))
  exact (cleanTag _ _ (cleanL _ _)).trans (congrArg (cat _) (jlTag _ _))
theorem jrQuiet (f : A.Hom a b) (c : A.Obj) :
    Quiet ([a] ++ [c]) [A.tensor b c] (cat (jt b c) (rgt [c] (ja f)))
      (cat (ja (A.whiskerR f c)) (jt a c)) (pack (A := W) ((J₀).r f c).hom) := by
  refine (plainQuiet (A := A) (rightCell f c).hom (rFlat f c)).swap ?_ (cleanTag _ _ (cleanL _ _))
  exact (cleanTag _ _ (cleanL _ _)).trans (congrArg (cat _) (jrTag _ _))

theorem aSrc (a b c : A.Obj) :
    tag (base (comp1 A (tensor (A.tensor a b) c) (whiskerR1 A (tensor a b) [c]))) =
      cat (jt (A.tensor a b) c) (rgt [c] (jt a b)) :=
  (cleanTag _ _ (cleanL _ _)).trans (congrArg (cat _) (jrTag _ _))

theorem aDst (a b c : A.Obj) :
    tag (base (comp1 A ((W).eqToHom₁ (congrArg (fun u => [u]) (A.G.assoc₁ a b c).symm))
      (comp1 A (tensor a (A.tensor b c))
        (comp1 A (whiskerL1 A [a] (tensor b c))
          ((W).eqToHom₁ (List.append_assoc [a] [b] [c])))))) =
      cat (jt a (A.tensor b c)) (Diagram.l [a] (jt b c)) := by
  erw [castL,cleanTag _ _ (cleanL _ _),castR,jlTag]

theorem aQuiet (a b c : A.Obj) :
    Quiet (([a] ++ [b]) ++ [c]) [A.tensor (A.tensor a b) c]
      (cat (jt (A.tensor a b) c) (rgt [c] (jt a b)))
      (cat (jt a (A.tensor b c)) (Diagram.l [a] (jt b c))) (pack (A := W) ((J₀).a a b c).hom) :=
  (plainQuiet (A := A) ((J₀).a a b c).hom (plain_incl_a a b c)).swap (aSrc a b c) (aDst a b c)

theorem aBack (a b c : A.Obj) :
    Quiet (([a] ++ [b]) ++ [c]) [A.tensor (A.tensor a b) c]
      (cat (jt a (A.tensor b c)) (Diagram.l [a] (jt b c)))
      (cat (jt (A.tensor a b) c) (rgt [c] (jt a b))) (pack (A := W) ((J₀).a a b c).inv) := by
  let t := (J₀).a a b c
  let u : IsoA A (eval A _) (eval A _) := ⟨t.hom,t.inv,t.inv_hom,t.hom_inv⟩
  exact (plainQuiet (A := A) t.inv (plainInv u (plain_incl_a a b c))).swap (aDst a b c) (aSrc a b c)

theorem brQuiet (M : FullBraidedGrayMonoid) (a b : M.Obj) :
    let D := M.toBraidedGrayMonoid
    Quiet (A := D) ([a] ++ [b]) [M.tensor b a]
      (cat (jt b a) (br [a] [b])) (cat (ja (M.R a b)) (jt a b))
      (pack (A := braided D) ((Include.inclusion D).b a b).hom) := by
  let D := M.toBraidedGrayMonoid
  have h := evalR_singleton M a b
  have t : tag (base (freeR D [a] [b])) = br [a] [b] := by
    apply single rfl
    have k := plainAny (A := D) h
    obtain ⟨e,u⟩ := k
    exact ((congrArg (pack (A := D)) u).trans (pack_eqToHom₂ e)).symm
  refine (plainQuiet (A := D) (braidCmp a b).hom (plainAny ((cmpImage _ _).trans h))).swap ?_
    (cleanTag _ _ (cleanL _ _))
  exact (cleanTag _ _ (cleanL _ _)).trans (congrArg (cat _) t)


/-- An identity in the source is a step in the inclusion, whereas
the identity of a free word is a pure braid. Hence the unit comparisons
in the two mapped splits cannot simply be omitted. -/
theorem inclusion_non_normal (a : A.Obj) :
    (J A).mapHom (A.id₁ a) ≠ (braided A).id₁ [a] := by
  change Hom1.step _ _ _ ≠ Hom1.pure _
  intro h
  cases h

abbrev pathJ (e : a = b) := tag (base (A := A) ((braided A).eqToHom₁ (congrArg (fun u => [u]) e)))
theorem imageCast (e : a = b) :
    Quiet [a] [b] (pathJ (A := A) e) (ja (A.eqToHom₁ e))
      (pack (A := W) (mapCast (J A) e)) := by
  cases e; exact plainQuiet (A := A) ((J A).mapIdHom a) (jiPlain a)

theorem skipStart (e : a = b) (f : A.Hom b c) :
    cat (ja f) (pathJ (A := A) e) = ja f := by
  cases e
  exact (cleanTag _ _ (clean_idR (Mixed.j f))).symm.trans (congrArg (fun p => tag (base p)) (comp1_id _ _))
theorem skipEnd (e : b = c) (f : A.Hom a b) :
    cat (pathJ (A := A) e) (ja f) = ja f := by
  cases e
  exact (cleanTag _ _ (clean_idL (Mixed.j f))).symm.trans (congrArg (fun p => tag (base p)) (id_comp1 _ _))
theorem skipBoth {m : A.Obj} (e : c = d) (f : A.Hom b c) (g : A.Hom a m) :
    cat (pathJ (A := A) e) (cat (ja f) (ja g)) = cat (ja f) (ja g) := by
  rw [← assoc,skipEnd]

theorem mapChain {m n : A.Obj} (e : a = b) (f : A.Hom b c) (h : c = d)
    (g : A.Hom d m) (k : m = n) :
    let i := A.eqToHom₁ e
    let j := A.eqToHom₁ h
    let o := A.eqToHom₁ k
    let F := J A
    Quiet [a] [n] (cat (ja g) (ja f))
      (ja (A.comp₁ o (A.comp₁ g (A.comp₁ j (A.comp₁ f i)))))
      (V (pack (A := W) (F.mapCompHom o (A.comp₁ g (A.comp₁ j (A.comp₁ f i)))))
        (V (H (I (A := W) (F.mapHom o)) (pack (A := W) (F.mapCompHom g (A.comp₁ j (A.comp₁ f i)))))
          (V (H (I (A := W) (F.mapHom o)) (H (I (A := W) (F.mapHom g)) (pack (A := W) (F.mapCompHom j (A.comp₁ f i)))))
            (H (pack (A := W) (mapCast F k)) (H (I (A := W) (F.mapHom g))
              (H (pack (A := W) (mapCast F h)) (V (pack (A := W) (F.mapCompHom f i))
                (H (I (A := W) (F.mapHom f)) (pack (A := W) (mapCast F e)))))))))) := by
  let i := A.eqToHom₁ e
  let j := A.eqToHom₁ h
  let o := A.eqToHom₁ k
  have s := (imageComp f i).v ((idJ f).h (imageCast e) rfl) rfl
  have t := (imageCast k).h ((idJ g).h ((imageCast h).h s rfl) rfl) rfl
  have u := (idJ o).h ((idJ g).h (imageComp j (A.comp₁ f i)) rfl) rfl
  have v := (idJ o).h (imageComp g (A.comp₁ j (A.comp₁ f i))) rfl
  have w := imageComp o (A.comp₁ g (A.comp₁ j (A.comp₁ f i)))
  exact (w.v (v.v (u.v t rfl) rfl) rfl).swap (by rw [skipStart,skipEnd,skipBoth]) rfl

theorem chainOne (a b c : A.Obj) :
    Quiet (A := A) [A.tensor (A.tensor a b) c] [A.tensor c (A.tensor a b)]
      (cat (ja (A.whiskerR (A.R a c) b)) (ja (A.whiskerL a (A.R b c))))
      (ja (A.splitFirst A.R a b c)) (mapSplitFirst (J A) a b c) :=
  mapChain (A.G.assoc₁ a b c) (A.whiskerL a (A.R b c)) (A.G.assoc₁ a c b).symm
    (A.whiskerR (A.R a c) b) (A.G.assoc₁ c a b)

theorem chainTwo (a b c : A.Obj) :
    Quiet (A := A) [A.tensor a (A.tensor b c)] [A.tensor (A.tensor b c) a]
      (cat (ja (A.whiskerL b (A.R a c))) (ja (A.whiskerR (A.R a b) c)))
      (ja (A.splitSecond A.R a b c)) (mapSplitSecond (J A) a b c) :=
  mapChain (A.G.assoc₁ a b c).symm (A.whiskerR (A.R a b) c) (A.G.assoc₁ b a c)
    (A.whiskerL b (A.R a c)) (A.G.assoc₁ b c a).symm

theorem slideBack₁ (a b c : A.Obj) :
    Quiet (([a] ++ [b]) ++ [c]) ([c] ++ [A.tensor a b])
      (cat (Diagram.l [c] (jt a b)) (br ([a] ++ [b]) [c]))
      (cat (br [A.tensor a b] [c]) (rgt [c] (jt a b)))
      (pack (A := W) ((W).move₁ (tensor a b) [c]).inv) := by
  have h := Film.flip ((W).move₁ (tensor a b) [c]) (A.move₁ (eval A (tensor a b)) (foldObj A [c]))
    (stepOne (base (tensor a b)) [c])
  have t : A.hom2Cat.IsEqToHom₂ (A.move₁ (eval A (tensor a b)) (foldObj A [c])).hom := by
    suffices ∀ {x y : A.Obj} (p : A.Hom x y), PathArrow p →
        A.hom2Cat.IsEqToHom₂ (A.move₁ p (foldObj A [c])).hom from this _ (pathT a b)
    rintro _ _ _ ⟨e,rfl⟩; cases e; exact A.move₁_id _ _
  exact quiet (h.swap rfl rfl (pack_isEqToHom₂_inv _ t))

theorem slideBack₂ (a b c : A.Obj) :
    Quiet ([a] ++ ([b] ++ [c])) ([A.tensor b c] ++ [a])
      (cat (rgt [a] (jt b c)) (br [a] ([b] ++ [c])))
      (cat (br [a] [A.tensor b c]) (Diagram.l [a] (jt b c)))
      (pack (A := W) ((W).move₂ [a] (tensor b c)).inv) := by
  have h := Film.flip ((W).move₂ [a] (tensor b c)) (A.move₂ (foldObj A [a]) (eval A (tensor b c)))
    (stepTwo (base (tensor b c)) [a])
  have t : A.hom2Cat.IsEqToHom₂ (A.move₂ (foldObj A [a]) (eval A (tensor b c))).hom := by
    suffices ∀ {x y : A.Obj} (p : A.Hom x y), PathArrow p →
        A.hom2Cat.IsEqToHom₂ (A.move₂ (foldObj A [a]) p).hom from this _ (pathT b c)
    rintro _ _ _ ⟨e,rfl⟩; cases e; exact A.move₂_id _ _
  exact quiet (h.swap rfl rfl (pack_isEqToHom₂_inv _ t))
#print axioms chainOne
#print axioms chainTwo
#print axioms brQuiet


theorem braL (a b c : A.Obj) :
    Quiet ([a] ++ ([b] ++ [c])) ([a] ++ ([c] ++ [b]))
      (Diagram.l [a] (br [b] [c])) (Diagram.l [a] (br [b] [c]))
      (I (A := W) ((W).whiskerL [a] ((W).R [b] [c]))) := by
  rw [← L_I]; exact (quiet (ident (Slide.braid [b] [c]))).left [a]
theorem braR (a b c : A.Obj) :
    Quiet (([a] ++ [b]) ++ [c]) (([b] ++ [a]) ++ [c])
      (rgt [c] (br [a] [b])) (rgt [c] (br [a] [b]))
      (I (A := W) ((W).whiskerR ((W).R [a] [b]) [c])) := by
  rw [← R_I]; exact (quiet (ident (Slide.braid [a] [b]))).right [c]

theorem splitI₁ (a b c : A.Obj) :
    let t := cat (rgt [b] (br (A := A) [a] [c])) (Diagram.l [a] (br [b] [c]))
    Quiet (([a] ++ [b]) ++ [c]) ([c] ++ ([a] ++ [b])) t t
      (I (A := W) ((W).splitFirst (W).R [a] [b] [c])) := by
  have t := (braR a c b).h (braL a b c) rfl
  have h : (W).splitFirst (W).R [a] [b] [c] =
      (W).comp₁ ((W).whiskerR ((W).R [a] [c]) [b]) ((W).whiskerL [a] ((W).R [b] [c])) := by
    exact (first A [a] [b] [c]).symm.trans (congrArg (Hom1.pure (A := A)) (Braid.first_strict [a] [b] [c]))
  rw [h,← hh]; exact t
theorem splitI₂ (a b c : A.Obj) :
    let t := cat (Diagram.l [b] (br (A := A) [a] [c])) (rgt [c] (br [a] [b]))
    Quiet ([a] ++ ([b] ++ [c])) (([b] ++ [c]) ++ [a]) t t
      (I (A := W) ((W).splitSecond (W).R [a] [b] [c])) := by
  have t := (braL b a c).h (braR a b c) rfl
  have h : (W).splitSecond (W).R [a] [b] [c] =
      (W).comp₁ ((W).whiskerL [b] ((W).R [a] [c])) ((W).whiskerR ((W).R [a] [b]) [c]) := by
    exact (second A [a] [b] [c]).symm.trans (congrArg (Hom1.pure (A := A)) (Braid.second_strict [a] [b] [c]))
  rw [h,← hh]; exact t

theorem tl (i : List A.Obj) (C D : Label A) :
    Diagram.l i (cat C D) = cat (Diagram.l i C) (Diagram.l i D) := side_cat .left i C D
theorem tr (i : List A.Obj) (C D : Label A) :
    rgt i (cat C D) = cat (rgt i C) (rgt i D) := side_cat .right i C D
end Diagram
end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full
open Bridge FreeBraid Wire.Packed Cubical Slide
set_option autoImplicit false

open Diagram
local macro "seams" : tactic =>
  `(tactic| (first | rfl | simp only [Diagram.tl, Diagram.tr, Diagram.assoc] <;> rfl))

theorem incl_b_hex₁ (M : FullBraidedGrayMonoid) (x y z : M.Obj) :
    let A := M.toBraidedGrayMonoid
    let B := braided A
    let K := Include.inclusion A
    V (H (pack (A := B) (K.homEquiv.toFun.mapHom2 (A.hex₁ x y z).hom))
        (H (I (A := B) (K.t (A.tensor x y) z)) (I (A := B) (B.whiskerR (K.t x y) (K.homEquiv.toFun.mapObj z)))))
      (V (H (pack (A := B) (K.b (A.tensor x y) z).hom) (I (A := B) (B.whiskerR (K.t x y) (K.homEquiv.toFun.mapObj z))))
        (H (I (A := B) (K.t z (A.tensor x y))) (pack (A := B) (B.move₁ (K.t x y) (K.homEquiv.toFun.mapObj z)).inv))) =
    V (H (mapSplitFirst K.homEquiv.toFun x y z) (pack (A := B) (K.a x y z).inv))
      (V (H (I (A := B) (K.homEquiv.toFun.mapHom (A.whiskerR (A.R x z) y)))
          (H (pack (A := B) (K.l x (A.R y z)).hom) (I (A := B) (B.whiskerL (K.homEquiv.toFun.mapObj x) (K.t y z)))))
        (V (H (I (A := B) (K.homEquiv.toFun.mapHom (A.whiskerR (A.R x z) y)))
            (H (I (A := B) (K.t x (A.tensor z y))) (L (K.homEquiv.toFun.mapObj x) (pack (A := B) (K.b y z).hom))))
          (V (H (I (A := B) (K.homEquiv.toFun.mapHom (A.whiskerR (A.R x z) y)))
              (H (pack (A := B) (K.a x z y).hom) (I (A := B) (B.whiskerL (K.homEquiv.toFun.mapObj x) (B.R (K.homEquiv.toFun.mapObj y) (K.homEquiv.toFun.mapObj z))))))
            (V (H (pack (A := B) (K.r (A.R x z) y).hom)
                (H (I (A := B) (B.whiskerR (K.t x z) (K.homEquiv.toFun.mapObj y)))
                  (I (A := B) (B.whiskerL (K.homEquiv.toFun.mapObj x) (B.R (K.homEquiv.toFun.mapObj y) (K.homEquiv.toFun.mapObj z))))))
              (V (H (I (A := B) (K.t (A.tensor z x) y))
                  (H (Rop (K.homEquiv.toFun.mapObj y) (pack (A := B) (K.b x z).hom))
                    (I (A := B) (B.whiskerL (K.homEquiv.toFun.mapObj x) (B.R (K.homEquiv.toFun.mapObj y) (K.homEquiv.toFun.mapObj z))))))
                (V (H (pack (A := B) (K.a z x y).inv)
                    (I (A := B) (B.splitFirst B.R (K.homEquiv.toFun.mapObj x) (K.homEquiv.toFun.mapObj y) (K.homEquiv.toFun.mapObj z))))
                  (H (H (I (A := B) (K.t z (A.tensor x y))) (I (A := B) (B.whiskerL (K.homEquiv.toFun.mapObj z) (K.t x y))))
                    (pack (A := B) (B.hex₁ (K.homEquiv.toFun.mapObj x) (K.homEquiv.toFun.mapObj y) (K.homEquiv.toFun.mapObj z)).hom)))))))) := by
  let A := M.toBraidedGrayMonoid

  have s := ((quiet (tensorI z (A.tensor x y))).h (slideBack₁ x y z) rfl)
  have b := (brQuiet M (A.tensor x y) z).h (quiet (tensorR x y z)) rfl
  have k := ((tensorI (A.tensor x y) z).h (tensorR x y z) rfl).swap rfl rfl (H_I_id (by simp only [foldObj_append, sing] <;> rfl))
  have lhs := ((imageJ (A.hex₁ x y z).hom).padR k rfl).beforeQuiet
    (b.v s (by seams)) (by seams)
  have p := ((tensorI z (A.tensor x y)).h (tensorL z x y) rfl).swap rfl rfl (H_I_id (by simp only [foldObj_append, sing] <;> rfl))
  have h := (cutOne M [x] [y] [z]).padL p rfl
  have r₁ := (aBack z x y).h (splitI₁ x y z) rfl
  have r₂ := (quiet (tensorI (A.tensor z x) y)).h
    (((brQuiet M x z).right [y]).h (braL x y z) rfl) rfl
  have r₃ := (jrQuiet (A.R x z) y).h ((quiet (tensorR x z y)).h (braL x y z) rfl) rfl
  have j := idJ (A.whiskerR (A.R x z) y)
  have r₄ := j.h ((aQuiet x z y).h (braL x y z) rfl) rfl
  have r₅ := j.h ((quiet (tensorI x (A.tensor z y))).h ((brQuiet M y z).left [x]) rfl) (congrArg (fun t => [t]) (A.G.assoc₁ x z y).symm)
  have r₆ := j.h ((jlQuiet x (A.R y z)).h (quiet (tensorL x y z)) rfl) (congrArg (fun t => [t]) (A.G.assoc₁ x z y).symm)
  have r₇ := (chainOne x y z).h (aBack x y z) rfl
  have rhs := h.thenQuiet r₁ (by seams)
  have rhs := rhs.thenQuiet r₂ (by seams)
  have rhs := rhs.thenQuiet r₃ (by seams)
  have rhs := rhs.thenQuiet r₄ (by seams)
  have rhs := rhs.thenQuiet r₅ (by seams)
  have rhs := rhs.thenQuiet r₆ (by seams)
  have rhs := rhs.thenQuiet r₇ (by seams)
  exact lhs.eq rhs (by seams) (by seams) (by erw [sing x,sing y,sing z])

theorem incl_b_hex₂ (M : FullBraidedGrayMonoid) (x y z : M.Obj) :
    let A := M.toBraidedGrayMonoid
    let B := braided A
    let K := Include.inclusion A
    V (H (pack (A := B) (K.homEquiv.toFun.mapHom2 (A.hex₂ x y z).hom))
        (H (I (A := B) (K.t x (A.tensor y z))) (I (A := B) (B.whiskerL (K.homEquiv.toFun.mapObj x) (K.t y z)))))
      (V (H (pack (A := B) (K.b x (A.tensor y z)).hom) (I (A := B) (B.whiskerL (K.homEquiv.toFun.mapObj x) (K.t y z))))
        (H (I (A := B) (K.t (A.tensor y z) x)) (pack (A := B) (B.move₂ (K.homEquiv.toFun.mapObj x) (K.t y z)).inv))) =
    V (H (mapSplitSecond K.homEquiv.toFun x y z) (pack (A := B) (K.a x y z).hom))
      (V (H (I (A := B) (K.homEquiv.toFun.mapHom (A.whiskerL y (A.R x z))))
          (H (pack (A := B) (K.r (A.R x y) z).hom) (I (A := B) (B.whiskerR (K.t x y) (K.homEquiv.toFun.mapObj z)))))
        (V (H (I (A := B) (K.homEquiv.toFun.mapHom (A.whiskerL y (A.R x z))))
            (H (I (A := B) (K.t (A.tensor y x) z)) (Rop (K.homEquiv.toFun.mapObj z) (pack (A := B) (K.b x y).hom))))
          (V (H (I (A := B) (K.homEquiv.toFun.mapHom (A.whiskerL y (A.R x z))))
              (H (pack (A := B) (K.a y x z).inv) (I (A := B) (B.whiskerR (B.R (K.homEquiv.toFun.mapObj x) (K.homEquiv.toFun.mapObj y)) (K.homEquiv.toFun.mapObj z)))))
            (V (H (pack (A := B) (K.l y (A.R x z)).hom)
                (H (I (A := B) (B.whiskerL (K.homEquiv.toFun.mapObj y) (K.t x z)))
                  (I (A := B) (B.whiskerR (B.R (K.homEquiv.toFun.mapObj x) (K.homEquiv.toFun.mapObj y)) (K.homEquiv.toFun.mapObj z)))))
              (V (H (I (A := B) (K.t y (A.tensor z x)))
                  (H (L (K.homEquiv.toFun.mapObj y) (pack (A := B) (K.b x z).hom))
                    (I (A := B) (B.whiskerR (B.R (K.homEquiv.toFun.mapObj x) (K.homEquiv.toFun.mapObj y)) (K.homEquiv.toFun.mapObj z)))))
                (V (H (pack (A := B) (K.a y z x).hom)
                    (I (A := B) (B.splitSecond B.R (K.homEquiv.toFun.mapObj x) (K.homEquiv.toFun.mapObj y) (K.homEquiv.toFun.mapObj z))))
                  (H (H (I (A := B) (K.t (A.tensor y z) x)) (I (A := B) (B.whiskerR (K.t y z) (K.homEquiv.toFun.mapObj x))))
                    (pack (A := B) (B.hex₂ (K.homEquiv.toFun.mapObj x) (K.homEquiv.toFun.mapObj y) (K.homEquiv.toFun.mapObj z)).hom)))))))) := by
  let A := M.toBraidedGrayMonoid

  have s := (quiet (tensorI (A.tensor y z) x)).h (slideBack₂ x y z) rfl
  have b := (brQuiet M x (A.tensor y z)).h (quiet (tensorL x y z)) rfl
  have k := ((tensorI x (A.tensor y z)).h (tensorL x y z) rfl).swap rfl rfl (H_I_id (by simp only [foldObj_append, sing] <;> rfl))
  have lhs := ((imageJ (A.hex₂ x y z).hom).padR k rfl).beforeQuiet
    (b.v s (by seams)) (by seams)
  have p := ((tensorI (A.tensor y z) x).h (tensorR y z x) rfl).swap rfl rfl (H_I_id (by simp only [foldObj_append, sing] <;> rfl))
  have h := (cutTwo M [x] [y] [z]).padL p rfl
  have r₁ := (aQuiet y z x).h (splitI₂ x y z) rfl
  have r₂ := (quiet (tensorI y (A.tensor z x))).h
    (((brQuiet M x z).left [y]).h (braR x y z) rfl) rfl
  have r₃ := (jlQuiet y (A.R x z)).h ((quiet (tensorL y x z)).h (braR x y z) rfl) rfl
  have j := idJ (A.whiskerL y (A.R x z))
  have r₄ := j.h ((aBack y x z).h (braR x y z) rfl) (congrArg (fun t => [t]) (A.G.assoc₁ y x z))
  have r₅ := j.h ((quiet (tensorI (A.tensor y x) z)).h ((brQuiet M x y).right [z]) rfl) (congrArg (fun t => [t]) (A.G.assoc₁ y x z))
  have r₆ := j.h ((jrQuiet (A.R x y) z).h (quiet (tensorR x y z)) rfl) (congrArg (fun t => [t]) (A.G.assoc₁ y x z))
  have r₇ := (chainTwo x y z).h (aQuiet x y z) (congrArg (fun t => [t]) (A.G.assoc₁ x y z))
  have rhs := h.thenQuiet r₁ (by seams)
  have rhs := rhs.thenQuiet r₂ (by seams)
  have rhs := rhs.thenQuiet r₃ (by seams)
  have rhs := rhs.thenQuiet r₄ (by seams)
  have rhs := rhs.thenQuiet r₅ (by seams)
  have rhs := rhs.thenQuiet r₆ (by seams)
  have rhs := rhs.thenQuiet r₇ (by seams)
  exact lhs.eq rhs (by seams) (by seams) (by erw [sing x,sing y,sing z])

#print axioms Diagram.inclusion_non_normal
#print axioms evalR_splitFirst
#print axioms evalR_splitSecond
#print axioms evalR_singleton
#print axioms incl_b_hex₁
#print axioms incl_b_hex₂
#print axioms eval_b_hex₁
#print axioms eval_b_hex₂
end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Full
