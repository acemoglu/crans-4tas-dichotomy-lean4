import WeakBraidMod

/-!
# Coherence preservation under unit normalization (`WeakNormalize`)

Proves that if a pseudonatural adjoint braiding `r : Crossing (tensor M)` and
invertible hexagon families `b : SplitCells r` satisfy the 10 raw higher
coherence laws (`CoherentSplits r b`: 6 modification naturality laws + B1–B4),
then the unit-normalized braiding `normalizedBraiding b d : Braided`
automatically satisfies **all 16** `FullBraided` axioms:
- All 6 hexagon naturality laws and B1–B4 are transported across the invertible
  modification `normalIso d r (derivedUnits b)`.
- All 6 hexagon unit laws (`hex₁_unitL/M/R`, `hex₂_unitL/M/R`) are derived
  algebraically from B1, B2, B3 and the `squash` construction in `WeakUnits`.
-/

namespace TriDHTT.CransPowers.Adjoint.Transport.NormCoh
open Bridge Replace Raw
set_option autoImplicit false

section RawAlgebra
variable {M : GrayMonoid}

/-- Right-whiskering on `Raw.SetC M`, exact dual of `Raw.L`. -/
def Rop (a : M.Obj) (P : SetC M) : SetC M := fun z =>
  ∃ (x y : M.Obj) (f g : M.Hom x y) (p : M.Hom2 f g),
    P (.of p) ∧ z = .of (M.whiskerR2 p a)

theorem pr {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) (a : M.Obj) :
    pack (M.whiskerR2 u a) = Rop a (pack u) := by
  funext b; apply propext; constructor
  · intro t; exact ⟨_,_,_,_,u,rfl,t⟩
  · rintro ⟨_,_,_,_,_,m,t⟩; unfold pack at m; cases m; exact t

theorem R_I {x y : M.Obj} (f : M.Hom x y) (a : M.Obj) :
    Rop a (I f) = I (M.whiskerR f a) := by
  rw [I, ← pr]; exact congrArg (pack (A := M)) (M.G.whiskerR₃_id f a)

theorem L_I {x y : M.Obj} (a : M.Obj) (f : M.Hom x y) :
    L a (I f) = I (M.whiskerL a f) := by
  rw [I, ← pl]; exact congrArg (pack (A := M)) (M.G.whiskerL₃_id a f)

theorem pv_assoc (P Q R : SetC M) : V (V P Q) R = V P (V Q R) := by
  funext b; apply propext; constructor
  · rintro ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,hp,hq,he⟩,hr,rfl⟩
    cases he
    exact ⟨_,_,_,_,_,_,_,hp,⟨_,_,_,_,_,_,_,hq,hr,rfl⟩,congrArg Box.of (M.hom2Cat.vcomp_assoc _ _ _)⟩
  · rintro ⟨_,_,_,_,_,_,_,hp,⟨_,_,_,_,_,_,_,hq,hr,he⟩,rfl⟩
    cases he
    exact ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,hp,hq,rfl⟩,hr,congrArg Box.of (M.hom2Cat.vcomp_assoc _ _ _).symm⟩

theorem ph_assoc (P Q R : SetC M) : H (H P Q) R = H P (H Q R) := by
  funext b; apply propext; constructor
  · rintro ⟨_,_,_,_,_,_,_,pq,r,⟨_,_,_,_,_,_,_,p,q,hp,hq,he⟩,hr,rfl⟩
    cases he
    have ha := congrArg (pack (A := M)) (M.hom2Cat.hcomp_assoc p q r)
    rw [vl, vr] at ha
    have hmem : pack (M.hcomp (M.hcomp p q) r) (.of (M.hcomp p (M.hcomp q r))) := ha ▸ rfl
    exact ⟨_,_,_,_,_,_,_,p,M.hcomp q r,hp,⟨_,_,_,_,_,_,_,q,r,hq,hr,rfl⟩,hmem.symm⟩
  · rintro ⟨_,_,_,_,_,_,_,p,qr,hp,⟨_,_,_,_,_,_,_,q,r,hq,hr,he⟩,rfl⟩
    cases he
    have ha := congrArg (pack (A := M)) (M.hom2Cat.hcomp_assoc p q r)
    rw [vl, vr] at ha
    have hmem : pack (M.hcomp p (M.hcomp q r)) (.of (M.hcomp (M.hcomp p q) r)) := ha.symm ▸ rfl
    exact ⟨_,_,_,_,_,_,_,M.hcomp p q,r,⟨_,_,_,_,_,_,_,p,q,hp,hq,rfl⟩,hr,hmem.symm⟩

theorem V_I_left {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) :
    V (I g) (pack u) = pack u := by
  rw [I, ← pv]; exact congrArg (pack (A := M)) (M.hom2Cat.id_vcomp u)

theorem V_I_right {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) :
    V (pack u) (I f) = pack u := by
  rw [I, ← pv]; exact congrArg (pack (A := M)) (M.hom2Cat.vcomp_id u)

theorem H_V_distrib_any {x y₁ y₂ z : M.Obj} {f₁ g₁ h₁ : M.Hom y₁ z} {f₂ g₂ h₂ : M.Hom x y₂}
    (u₂ : M.Hom2 g₁ h₁) (u₁ : M.Hom2 f₁ g₁) (v₂ : M.Hom2 g₂ h₂) (v₁ : M.Hom2 f₂ g₂) :
    H (V (pack u₂) (pack u₁)) (V (pack v₂) (pack v₁)) =
      V (H (pack u₂) (pack v₂)) (H (pack u₁) (pack v₁)) := by
  funext b; apply propext; constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,hu₂,hu₁,he₁⟩,⟨_,_,_,_,_,_,_,hv₂,hv₁,he₂⟩,rfl⟩
    cases hu₂; cases hu₁; cases hv₂; cases hv₁; cases he₁; cases he₂
    exact ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,_,_,rfl,rfl,rfl⟩,⟨_,_,_,_,_,_,_,_,_,rfl,rfl,rfl⟩,
      congrArg Box.of (M.hom2Cat.interchange u₂ u₁ v₂ v₁).symm⟩
  · rintro ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,_,_,hu₂,hv₂,he₂⟩,⟨_,_,_,_,_,_,_,_,_,hu₁,hv₁,he₁⟩,rfl⟩
    cases hu₂; cases hu₁; cases hv₂; cases hv₁; cases he₁; cases he₂
    exact ⟨_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,rfl,rfl,rfl⟩,⟨_,_,_,_,_,_,_,rfl,rfl,rfl⟩,
      congrArg Box.of (M.hom2Cat.interchange _ _ _ _)⟩

theorem H_V_distrib {x y z : M.Obj} {f₁ g₁ h₁ : M.Hom y z} {f₂ g₂ h₂ : M.Hom x y}
    (u₂ : M.Hom2 g₁ h₁) (u₁ : M.Hom2 f₁ g₁) (v₂ : M.Hom2 g₂ h₂) (v₁ : M.Hom2 f₂ g₂) :
    H (V (pack u₂) (pack u₁)) (V (pack v₂) (pack v₁)) =
      V (H (pack u₂) (pack v₂)) (H (pack u₁) (pack v₁)) :=
  H_V_distrib_any u₂ u₁ v₂ v₁

theorem H_V_distrib3 {x y₁ y₂ z₁ z₂ w : M.Obj}
    {f₁ g₁ h₁ : M.Hom z₂ w} {f₂ g₂ h₂ : M.Hom y₂ z₁} {f₃ g₃ h₃ : M.Hom x y₁}
    (u₂ : M.Hom2 g₁ h₁) (u₁ : M.Hom2 f₁ g₁)
    (v₂ : M.Hom2 g₂ h₂) (v₁ : M.Hom2 f₂ g₂)
    (w₂ : M.Hom2 g₃ h₃) (w₁ : M.Hom2 f₃ g₃) :
    H (V (pack u₂) (pack u₁)) (H (V (pack v₂) (pack v₁)) (V (pack w₂) (pack w₁))) =
      V (H (pack u₂) (H (pack v₂) (pack w₂))) (H (pack u₁) (H (pack v₁) (pack w₁))) := by
  funext b; apply propext; constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,hu₂,hu₁,he₁⟩,
      ⟨_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,hv₂,hv₁,he₂⟩,⟨_,_,_,_,_,_,_,hw₂,hw₁,he₃⟩,he₂₃⟩,rfl⟩
    cases hu₂; cases hu₁; cases hv₂; cases hv₁; cases hw₂; cases hw₁
    cases he₁; cases he₂; cases he₃; cases he₂₃
    refine ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,_,_,rfl,⟨_,_,_,_,_,_,_,_,_,rfl,rfl,rfl⟩,rfl⟩,
      ⟨_,_,_,_,_,_,_,_,_,rfl,⟨_,_,_,_,_,_,_,_,_,rfl,rfl,rfl⟩,rfl⟩,?_⟩
    exact congrArg Box.of ((congrArg (M.hom2Cat.hcomp _) (M.hom2Cat.interchange _ _ _ _).symm).trans
      (M.hom2Cat.interchange _ _ _ _).symm)
  · rintro ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,_,_,hu₂,⟨_,_,_,_,_,_,_,_,_,hv₂,hw₂,he₂₃⟩,he₂⟩,
      ⟨_,_,_,_,_,_,_,_,_,hu₁,⟨_,_,_,_,_,_,_,_,_,hv₁,hw₁,he₁₃⟩,he₁⟩,rfl⟩
    cases hu₂; cases hu₁; cases hv₂; cases hv₁; cases hw₂; cases hw₁
    cases he₂₃; cases he₁₃; cases he₂; cases he₁
    refine ⟨_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,rfl,rfl,rfl⟩,
      ⟨_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,rfl,rfl,rfl⟩,⟨_,_,_,_,_,_,_,rfl,rfl,rfl⟩,rfl⟩,?_⟩
    exact congrArg Box.of ((M.hom2Cat.interchange _ _ _ _).trans
      (congrArg (M.hom2Cat.hcomp _) (M.hom2Cat.interchange _ _ _ _)))

theorem H_V_left_any {x y₁ y₂ z : M.Obj} {f₁ g₁ h₁ : M.Hom y₁ z} {f₂ : M.Hom x y₂}
    (u₂ : M.Hom2 g₁ h₁) (u₁ : M.Hom2 f₁ g₁) :
    H (V (pack u₂) (pack u₁)) (I f₂) =
      V (H (pack u₂) (I f₂)) (H (pack u₁) (I f₂)) := by
  have h := H_V_distrib_any u₂ u₁ (M.id₂ f₂) (M.id₂ f₂)
  rw [V_I_left] at h; exact h

theorem H_V_left {x y z : M.Obj} {f₁ g₁ h₁ : M.Hom y z} {f₂ : M.Hom x y}
    (u₂ : M.Hom2 g₁ h₁) (u₁ : M.Hom2 f₁ g₁) :
    H (V (pack u₂) (pack u₁)) (I f₂) =
      V (H (pack u₂) (I f₂)) (H (pack u₁) (I f₂)) :=
  H_V_left_any u₂ u₁

theorem H_V_right_any {x y₁ y₂ z : M.Obj} {f₁ : M.Hom y₁ z} {f₂ g₂ h₂ : M.Hom x y₂}
    (v₂ : M.Hom2 g₂ h₂) (v₁ : M.Hom2 f₂ g₂) :
    H (I f₁) (V (pack v₂) (pack v₁)) =
      V (H (I f₁) (pack v₂)) (H (I f₁) (pack v₁)) := by
  have h := H_V_distrib_any (M.id₂ f₁) (M.id₂ f₁) v₂ v₁
  rw [V_I_left] at h; exact h

theorem H_V_right {x y z : M.Obj} {f₁ : M.Hom y z} {f₂ g₂ h₂ : M.Hom x y}
    (v₂ : M.Hom2 g₂ h₂) (v₁ : M.Hom2 f₂ g₂) :
    H (I f₁) (V (pack v₂) (pack v₁)) =
      V (H (I f₁) (pack v₂)) (H (I f₁) (pack v₁)) :=
  H_V_right_any v₂ v₁

theorem H_V_swap_any {x y₁ y₂ z : M.Obj} {f₁ g₁ : M.Hom y₁ z} {f₂ g₂ : M.Hom x y₂}
    (u : M.Hom2 f₁ g₁) (v : M.Hom2 f₂ g₂) :
    H (pack u) (pack v) = V (H (pack u) (I g₂)) (H (I f₁) (pack v)) := by
  rw [← H_V_distrib_any, V_I_right, V_I_left]

theorem H_V_swap'_any {x y₁ y₂ z : M.Obj} {f₁ g₁ : M.Hom y₁ z} {f₂ g₂ : M.Hom x y₂}
    (u : M.Hom2 f₁ g₁) (v : M.Hom2 f₂ g₂) :
    H (pack u) (pack v) = V (H (I g₁) (pack v)) (H (pack u) (I f₂)) := by
  rw [← H_V_distrib_any, V_I_left, V_I_right]

theorem H_I_left {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) (e : y = y) :
    H (I (M.eqToHom₁ e)) (pack u) = pack u := by
  rw [I, ← ph]; exact hl e u

theorem H_I_right {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) (e : x = x) :
    H (pack u) (I (M.eqToHom₁ e)) = pack u := by
  rw [I, ← ph]; exact hr u e

theorem L_vcomp {x y : M.Obj} (a : M.Obj) {f g h : M.Hom x y}
    (u : M.Hom2 g h) (v : M.Hom2 f g) :
    L a (V (pack u) (pack v)) = V (L a (pack u)) (L a (pack v)) := by
  rw [← pv, ← pl, ← pl, ← pl, ← pv]
  exact congrArg (pack (A := M)) (M.G.whiskerL₃_vcomp a u v)

theorem R_vcomp {x y : M.Obj} {f g h : M.Hom x y}
    (u : M.Hom2 g h) (v : M.Hom2 f g) (a : M.Obj) :
    Rop a (V (pack u) (pack v)) = V (Rop a (pack u)) (Rop a (pack v)) := by
  rw [← pv, ← pr, ← pr, ← pr, ← pv]
  exact congrArg (pack (A := M)) (M.G.whiskerR₃_vcomp u v a)

theorem L_hcomp {x y z : M.Obj} (a : M.Obj) {i j : M.Hom y z} {f g : M.Hom x y}
    (u : M.Hom2 i j) (v : M.Hom2 f g) :
    L a (H (pack u) (pack v)) = H (L a (pack u)) (L a (pack v)) := by
  rw [← ph, ← pl, ← pl, ← pl, ← ph]
  have k := congrArg (pack (A := M)) (M.G.whiskerL₃_hcomp a u v)
  exact (vl _ _).symm.trans (k.trans (vr _ _))

theorem R_hcomp {x y z : M.Obj} {i j : M.Hom y z} {f g : M.Hom x y}
    (u : M.Hom2 i j) (v : M.Hom2 f g) (a : M.Obj) :
    Rop a (H (pack u) (pack v)) = H (Rop a (pack u)) (Rop a (pack v)) := by
  rw [← ph, ← pr, ← pr, ← pr, ← ph]
  have k := congrArg (pack (A := M)) (M.G.whiskerR₃_hcomp u v a)
  exact (vl _ _).symm.trans (k.trans (vr _ _))

theorem L_L {x y : M.Obj} (a b : M.Obj) {f g : M.Hom x y} (u : M.Hom2 f g) :
    L a (L b (pack u)) = L (M.tensor a b) (pack u) := by
  rw [← pl, ← pl, ← pl]
  have k := congrArg (pack (A := M)) (M.G.comp_whiskerL₃ a b u)
  exact ((hl _ _).symm.trans ((vl _ _).symm.trans (k.trans ((vr _ _).trans (hr _ _))))).symm

theorem R_R {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) (a b : M.Obj) :
    Rop b (Rop a (pack u)) = Rop (M.tensor a b) (pack u) := by
  rw [← pr, ← pr, ← pr]
  have k := congrArg (pack (A := M)) (M.G.whiskerR_comp₃ u a b)
  exact (hl _ _).symm.trans ((vl _ _).symm.trans (k.trans ((vr _ _).trans (hr _ _))))

theorem L_R_comm {x y : M.Obj} (a : M.Obj) {f g : M.Hom x y} (u : M.Hom2 f g) (b : M.Obj) :
    Rop b (L a (pack u)) = L a (Rop b (pack u)) := by
  rw [← pl, ← pr, ← pr, ← pl]
  have k := congrArg (pack (A := M)) (M.G.whisker_mid₃ a u b)
  exact (hl _ _).symm.trans ((vl _ _).symm.trans (k.trans ((vr _ _).trans (hr _ _))))

theorem L_unit {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) :
    L M.unit (pack u) = pack u := by
  rw [← pl]
  have k := congrArg (pack (A := M)) (M.G.id_whiskerL₃ u)
  exact (hl _ _).symm.trans ((vl _ _).symm.trans (k.trans ((vr _ _).trans (hr _ _))))

theorem R_unit {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) :
    Rop M.unit (pack u) = pack u := by
  rw [← pr]
  have k := congrArg (pack (A := M)) (M.G.whiskerR_id₃ u)
  exact (hl _ _).symm.trans ((vl _ _).symm.trans (k.trans ((vr _ _).trans (hr _ _))))

theorem pack_eq_I {x y : M.Obj} {f g : M.Hom x y} (e : f = g) :
    pack (M.eqToHom₂ e) = I f := by cases e; rfl

theorem pack_iso_inv_hom {x y : M.Obj} {f g : M.Hom x y} (i : M.homBicat.Iso2 f g) :
    V (pack i.inv) (pack i.hom) = I f := by
  rw [← pv]; exact congrArg (pack (A := M)) i.inv_hom

theorem pack_iso_hom_inv {x y : M.Obj} {f g : M.Hom x y} (i : M.homBicat.Iso2 f g) :
    V (pack i.hom) (pack i.inv) = I g := by
  rw [← pv]; exact congrArg (pack (A := M)) i.hom_inv

theorem pack_inter_nat {a b c d : M.Obj} {f f' : M.Hom a b} {g g' : M.Hom c d}
    (u : M.Hom2 f f') (v : M.Hom2 g g') :
    V (H (L b (pack v)) (Rop c (pack u))) (pack (M.inter f g)) =
      V (pack (M.inter f' g')) (H (Rop d (pack u)) (L a (pack v))) := by
  rw [← pl, ← pr, ← pr, ← pl, ← ph, ← ph, ← pv, ← pv]
  exact congrArg (pack (A := M)) (M.G.inter_natural u v)

theorem pack_interInv_nat {a b c d : M.Obj} {f f' : M.Hom a b} {g g' : M.Hom c d}
    (u : M.Hom2 f f') (v : M.Hom2 g g') :
    V (H (Rop d (pack u)) (L a (pack v))) (pack (M.G.interInv f g)) =
      V (pack (M.G.interInv f' g')) (H (L b (pack v)) (Rop c (pack u))) := by
  rw [← pl, ← pr, ← pr, ← pl, ← ph, ← ph, ← pv, ← pv]
  exact congrArg (pack (A := M)) (M.G.interInv_natural u v)

theorem pack_inter_eq_left {a b c d : M.Obj} {e : a = b} {g : M.Hom c d} :
    pack (M.inter (M.eqToHom₁ e) g) = I (M.whiskerL a g) := by
  cases e
  exact Raw.unitL a g

theorem pack_inter_eq_right {a b c d : M.Obj} {f : M.Hom a b} {e : c = d} :
    pack (M.inter f (M.eqToHom₁ e)) = I (M.whiskerR f c) := by
  cases e
  exact Raw.unitR f c

theorem H_V_swap {x y z : M.Obj} {f₁ g₁ : M.Hom y z} {f₂ g₂ : M.Hom x y}
    (u : M.Hom2 f₁ g₁) (v : M.Hom2 f₂ g₂) :
    H (pack u) (pack v) = V (H (pack u) (I g₂)) (H (I f₁) (pack v)) := by
  rw [← H_V_distrib, V_I_right, V_I_left]

theorem H_V_swap' {x y z : M.Obj} {f₁ g₁ : M.Hom y z} {f₂ g₂ : M.Hom x y}
    (u : M.Hom2 f₁ g₁) (v : M.Hom2 f₂ g₂) :
    H (pack u) (pack v) = V (H (I g₁) (pack v)) (H (pack u) (I f₂)) := by
  rw [← H_V_distrib, V_I_left, V_I_right]

theorem pack_vcomp_cancel_right {x y : M.Obj} {f g h : M.Hom x y}
    {u v : M.Hom2 g h} (i : M.homBicat.Iso2 f g)
    (heq : V (pack u) (pack i.hom) = V (pack v) (pack i.hom)) :
    pack u = pack v := by
  have h1 := congrArg (fun P => V P (pack i.inv)) heq
  rw [pv_assoc, pv_assoc, pack_iso_hom_inv, V_I_right, V_I_right] at h1
  exact h1

end RawAlgebra

/-! ## Universal property of `squash` (`WeakUnits.lean`) -/
section SquashLaw
variable {M : GrayMonoid}

/-- Packed formula for `squash rfl a h`. -/
theorem pack_squash {x : M.Obj} {f : M.Hom x x}
    (a : BicatAdjEquiv M.homBicat f)
    (h : M.homBicat.Iso2 f (M.comp₁ f (M.comp₁ (M.eqToHom₁ rfl) f))) :
    pack (squash (M := M) rfl a h).hom =
      V (pack a.unitInv) (V (H (I a.inv) (pack h.inv)) (H (pack a.unitHom) (I f))) := by
  have hcast : ∀ {g₁ g₂ : M.Hom x x} (eq : M.homBicat.Iso2 f g₁ = M.homBicat.Iso2 f g₂)
      (k : M.homBicat.Iso2 f g₁),
      (∃ he : g₁ = g₂, eq = congrArg (M.homBicat.Iso2 f) he) → pack (eq.mp k).inv = pack k.inv := by
    rintro g₁ g₂ eq k ⟨rfl, rfl⟩; rfl
  have hassocI : pack (M.homBicat.assoc a.inv f f).hom = I (M.comp₁ (M.comp₁ a.inv f) f) :=
    pack_eq_I _
  have hlunI : pack (M.homBicat.leftUnitor f).inv = I f := pack_eq_I _
  unfold squash
  dsimp only [chain, flip, horizontal, ident]
  erw [pv, pv, pv, pv, ph, ph]
  rw [hassocI, hlunI]
  have hcast_h : pack (Eq.mp (congrArg (fun t => M.homBicat.Iso2 f (M.comp₁ f t))
      (M.hom2Cat.id_comp₁ f)) h).inv = pack h.inv := by
    apply hcast _ h
    exact ⟨congrArg (M.comp₁ f) (M.hom2Cat.id_comp₁ f), by
      have aux : ∀ {t u : M.Hom x x} (e : t = u),
          congrArg (fun s => M.homBicat.Iso2 f (M.comp₁ f s)) e =
            congrArg (M.homBicat.Iso2 f) (congrArg (M.comp₁ f) e) := by
        intro t u e; cases e; rfl
      exact aux (M.hom2Cat.id_comp₁ f)⟩
  erw [hcast_h]
  simp only [pv_assoc]
  have h1 : V (H (pack a.unitHom) (I f)) (I f) = H (pack a.unitHom) (I f) := by
    rw [← ph]
    have heq : M.comp₁ (M.id₁ x) f = f := M.hom2Cat.id_comp₁ f
    rw [← congrArg (I (A := M)) heq, V_I_right]
  have h2 : V (I (M.comp₁ (M.comp₁ a.inv f) f)) (H (pack a.unitHom) (I f)) =
      H (pack a.unitHom) (I f) := by
    rw [← ph, V_I_left]
  rw [h1, h2]; rfl

/-- Helper: cancellation law when the target is already `M.comp₁ f f`. -/
theorem squash_cancel_core {x : M.Obj} {f : M.Hom x x}
    (a : BicatAdjEquiv M.homBicat f)
    (h : M.homBicat.Iso2 f (M.comp₁ f f))
    (hassoc : V (H (pack h.hom) (I f)) (pack h.hom) = V (H (I f) (pack h.hom)) (pack h.hom)) :
    V (H (V (pack a.unitInv) (V (H (I a.inv) (pack h.inv)) (H (pack a.unitHom) (I f)))) (I f))
      (pack h.hom) = I f := by
  have hcomm : H (pack h.hom) (I f) = H (I f) (pack h.hom) := by
    have h1 := congrArg (fun P => V P (pack h.inv)) hassoc
    rw [pv_assoc, pv_assoc, pack_iso_hom_inv] at h1
    have hR1 : V (H (pack h.hom) (I f)) (I (M.comp₁ f f)) = H (pack h.hom) (I f) := by
      rw [← ph, V_I_right]
    have hR2 : V (H (I f) (pack h.hom)) (I (M.comp₁ f f)) = H (I f) (pack h.hom) := by
      rw [← ph, V_I_right]
    rw [hR1, hR2] at h1
    exact h1
  have hcancel : V (H (pack h.inv) (I f)) (H (I f) (pack h.hom)) = I (M.comp₁ f f) := by
    rw [← hcomm, ← H_V_left, pack_iso_inv_hom, hh]
  have hdist : H (V (pack a.unitInv) (V (H (I a.inv) (pack h.inv)) (H (pack a.unitHom) (I f)))) (I f) =
      V (H (pack a.unitInv) (I f))
        (V (H (I a.inv) (H (pack h.inv) (I f))) (H (pack a.unitHom) (I (M.comp₁ f f)))) := by
    let u₁ : M.Hom2 (M.comp₁ (M.id₁ x) f) (M.comp₁ a.inv (M.comp₁ f f)) :=
      M.vcomp (M.eqToHom₂ (M.hom2Cat.assoc₁ a.inv f f)) (M.hcomp a.unitHom (M.id₂ f))
    have hu₁ : pack u₁ = H (pack a.unitHom) (I f) := by
      dsimp only [u₁]; rw [vl, ph]
    have hA : V (H (I a.inv) (pack h.inv)) (H (pack a.unitHom) (I f)) =
        pack (M.vcomp (M.hcomp (M.id₂ a.inv) h.inv) u₁) := by
      rw [pv, ph, hu₁]
    rw [hA, H_V_left, ← hA, ← hu₁, ← ph (M.id₂ a.inv) h.inv, H_V_left, hu₁,
      ph, ph_assoc, ph_assoc, hh]
  rw [hdist, pv_assoc, pv_assoc]
  have hslide : V (H (pack a.unitHom) (I (M.comp₁ f f))) (pack h.hom) =
      V (H (I a.inv) (H (I f) (pack h.hom))) (H (pack a.unitHom) (I f)) := by
    have hL : V (H (pack a.unitHom) (I (M.comp₁ f f))) (pack h.hom) = H (pack a.unitHom) (pack h.hom) := by
      calc V (H (pack a.unitHom) (I (M.comp₁ f f))) (pack h.hom)
          = V (H (pack a.unitHom) (I (M.comp₁ f f))) (H (I (M.id₁ x)) (pack h.hom)) := by rw [post_id]
        _ = H (pack a.unitHom) (pack h.hom) := by rw [← H_V_distrib, V_I_right, V_I_left]
    have hR : V (H (I a.inv) (H (I f) (pack h.hom))) (H (pack a.unitHom) (I f)) = H (pack a.unitHom) (pack h.hom) := by
      rw [← ph_assoc, hh, ← H_V_distrib, V_I_left, V_I_right]
    exact hL.trans hR.symm
  rw [hslide, ← pv_assoc (H (I a.inv) _)]
  have hmid0 : V (H (I a.inv) (H (pack h.inv) (I f))) (H (I a.inv) (H (I f) (pack h.hom))) =
      H (I a.inv) (V (H (pack h.inv) (I f)) (H (I f) (pack h.hom))) := by
    have hL : H (pack h.inv) (I f) = pack (M.vcomp (M.hcomp h.inv (M.id₂ f))
        (M.eqToHom₂ (M.hom2Cat.assoc₁ f f f).symm)) := by
      rw [vr, ph]
    have hR : H (I f) (pack h.hom) = pack (M.hcomp (M.id₂ f) h.hom) := (ph _ _).symm
    rw [hL, hR, ← H_V_right]
  rw [hmid0, hcancel, hh]
  have hmid : V (I (M.comp₁ a.inv (M.comp₁ f f))) (H (pack a.unitHom) (I f)) =
      H (pack a.unitHom) (I f) := by
    have heq : M.comp₁ a.inv (M.comp₁ f f) = M.comp₁ (M.comp₁ a.inv f) f :=
      (M.hom2Cat.assoc₁ a.inv f f).symm
    rw [congrArg (I (A := M)) heq, ← ph, V_I_left]
  rw [hmid, ← H_V_left]
  have hunit : V (pack a.unitInv) (pack a.unitHom) = I (M.id₁ x) := by
    rw [← pv]; exact congrArg (pack (A := M)) a.unit_inv_hom
  rw [hunit, hh]
  exact congrArg (I (A := M)) (M.hom2Cat.id_comp₁ f)

/-- For an associative idempotent equivalence `h : f ≅ f ∘ f`, `squash e a h : f ≅ eqToHom₁ e`
satisfies `(s ⋆ id_f) ∘ h = id_f`! -/
theorem squash_cancel_left {x y : M.Obj} {f : M.Hom x y} (e : x = y)
    (a : BicatAdjEquiv M.homBicat f)
    (h : M.homBicat.Iso2 f (M.comp₁ f (M.comp₁ (M.eqToHom₁ e.symm) f)))
    (hassoc : V (H (pack h.hom) (I f)) (pack h.hom) = V (H (I f) (pack h.hom)) (pack h.hom)) :
    V (H (pack (squash (M := M) e a h).hom) (I f)) (pack h.hom) = I f := by
  subst y
  rw [pack_squash]
  have hid : M.comp₁ f (M.comp₁ (M.eqToHom₁ (rfl : x = x)) f) = M.comp₁ f f :=
    congrArg (M.comp₁ f) (M.hom2Cat.id_comp₁ f)
  have hcast : ∀ {g : M.Hom x x} (eq : g = M.comp₁ f f) (k : M.homBicat.Iso2 f g),
      pack (eq ▸ k : M.homBicat.Iso2 f (M.comp₁ f f)).hom = pack k.hom ∧
      pack (eq ▸ k : M.homBicat.Iso2 f (M.comp₁ f f)).inv = pack k.inv := by
    intro g eq k; cases eq; exact ⟨rfl, rfl⟩
  let h' : M.homBicat.Iso2 f (M.comp₁ f f) := hid ▸ h
  obtain ⟨hh1, hh2⟩ := hcast hid h
  rw [← hh1] at hassoc ⊢
  rw [← hh2]
  exact squash_cancel_core a h' hassoc

end SquashLaw

/-! ## Raw Higher Coherence on `SplitCells` -/
section CoherentSplitsDef
variable {M : GrayMonoid}

/-- The 10 raw higher coherence laws (6 hexagon naturality laws + B1, B2, B3, B4)
on a pseudonatural adjoint braiding `r : Crossing (tensor M)` and invertible
hexagon families `b : SplitCells r`, before unit normalization. -/
structure CoherentSplits (r : Crossing (tensor M)) (b : SplitCells r) : Prop where
  hex₁_nat₁ : ∀ {x x' : M.Obj} (u : M.Hom x x') (y z : M.Obj),
    V (H (I (M.whiskerL z (M.whiskerR u y))) (pack (b.first x y z).hom))
      (pack (Raw.m₁ r (M.whiskerR u y) z).hom) =
    V (H (Rop y (pack (Raw.m₁ r u z).hom)) (I (M.whiskerL x (Raw.R r y z))))
      (V (H (I (M.whiskerR (Raw.R r x' z) y))
          (pack (M.G.interInv u (Raw.R r y z))))
        (H (pack (b.first x' y z).hom) (I (M.whiskerR (M.whiskerR u y) z))))

  hex₁_nat₂ : ∀ (x : M.Obj) {y y' : M.Obj} (v : M.Hom y y') (z : M.Obj),
    V (H (I (M.whiskerL z (M.whiskerL x v))) (pack (b.first x y z).hom))
      (pack (Raw.m₁ r (M.whiskerL x v) z).hom) =
    V (H (pack (M.inter (Raw.R r x z) v)) (I (M.whiskerL x (Raw.R r y z))))
      (V (H (I (M.whiskerR (Raw.R r x z) y')) (L x (pack (Raw.m₁ r v z).hom)))
        (H (pack (b.first x y' z).hom) (I (M.whiskerR (M.whiskerL x v) z))))

  hex₁_nat₃ : ∀ (x y : M.Obj) {z z' : M.Obj} (w : M.Hom z z'),
    V (H (I (M.whiskerR w (M.tensor x y))) (pack (b.first x y z).hom))
      (pack (Raw.m₂ r (M.tensor x y) w).hom) =
    V (H (Rop y (pack (Raw.m₂ r x w).hom)) (I (M.whiskerL x (Raw.R r y z))))
      (V (H (I (M.whiskerR (Raw.R r x z') y)) (L x (pack (Raw.m₂ r y w).hom)))
        (H (pack (b.first x y z').hom) (I (M.whiskerL (M.tensor x y) w))))

  hex₂_nat₁ : ∀ {x x' : M.Obj} (u : M.Hom x x') (y z : M.Obj),
    V (H (I (M.whiskerL (M.tensor y z) u)) (pack (b.second x y z).hom))
      (pack (Raw.m₁ r u (M.tensor y z)).hom) =
    V (H (L y (pack (Raw.m₁ r u z).hom)) (I (M.whiskerR (Raw.R r x y) z)))
      (V (H (I (M.whiskerL y (Raw.R r x' z))) (Rop z (pack (Raw.m₁ r u y).hom)))
        (H (pack (b.second x' y z).hom) (I (M.whiskerR u (M.tensor y z)))))

  hex₂_nat₂ : ∀ (x : M.Obj) {y y' : M.Obj} (v : M.Hom y y') (z : M.Obj),
    V (H (I (M.whiskerR (M.whiskerR v z) x)) (pack (b.second x y z).hom))
      (pack (Raw.m₂ r x (M.whiskerR v z)).hom) =
    V (H (pack (M.G.interInv v (Raw.R r x z))) (I (M.whiskerR (Raw.R r x y) z)))
      (V (H (I (M.whiskerL y' (Raw.R r x z))) (Rop z (pack (Raw.m₂ r x v).hom)))
        (H (pack (b.second x y' z).hom) (I (M.whiskerL x (M.whiskerR v z)))))

  hex₂_nat₃ : ∀ (x y : M.Obj) {z z' : M.Obj} (w : M.Hom z z'),
    V (H (I (M.whiskerR (M.whiskerL y w) x)) (pack (b.second x y z).hom))
      (pack (Raw.m₂ r x (M.whiskerL y w)).hom) =
    V (H (L y (pack (Raw.m₂ r x w).hom)) (I (M.whiskerR (Raw.R r x y) z)))
      (V (H (I (M.whiskerL y (Raw.R r x z'))) (pack (M.inter (Raw.R r x y) w)))
        (H (pack (b.second x y z').hom) (I (M.whiskerL x (M.whiskerL y w)))))

  hex₁_assoc : ∀ a b₁ c d : M.Obj,
    V (H (Rop c (pack (b.first a b₁ d).hom))
        (I (M.whiskerL (M.tensor a b₁) (Raw.R r c d))))
      (pack (b.first (M.tensor a b₁) c d).hom) =
    V (H (I (M.whiskerR (Raw.R r a d) (M.tensor b₁ c)))
        (L a (pack (b.first b₁ c d).hom)))
      (pack (b.first a (M.tensor b₁ c) d).hom)

  hex₂_assoc : ∀ a b₁ c d : M.Obj,
    V (H (I (M.whiskerL (M.tensor b₁ c) (Raw.R r a d)))
        (Rop d (pack (b.second a b₁ c).hom)))
      (pack (b.second a (M.tensor b₁ c) d).hom) =
    V (H (L b₁ (pack (b.second a c d).hom))
        (I (M.whiskerR (Raw.R r a b₁) (M.tensor c d))))
      (pack (b.second a b₁ (M.tensor c d)).hom)

  hex_mixed : ∀ a b₁ c d : M.Obj,
    V (H (I (M.whiskerR (M.whiskerL c (Raw.R r a d)) b₁))
        (H (pack (M.inter (Raw.R r a c) (Raw.R r b₁ d)))
          (I (M.whiskerL a (M.whiskerR (Raw.R r b₁ c) d)))))
      (V (H (Rop b₁ (pack (b.second a c d).hom)) (L a (pack (b.second b₁ c d).hom)))
        (pack (b.first a b₁ (M.tensor c d)).hom)) =
    V (H (L c (pack (b.first a b₁ d).hom)) (Rop d (pack (b.first a b₁ c).hom)))
      (pack (b.second (M.tensor a b₁) c d).hom)

  yang_baxter : ∀ a b₁ c : M.Obj,
    V (H (I (M.whiskerL c (Raw.R r a b₁))) (pack (b.first a b₁ c).hom))
      (V (pack (Raw.m₁ r (Raw.R r a b₁) c).hom)
        (H (pack (b.first b₁ a c).inv) (I (M.whiskerR (Raw.R r a b₁) c)))) =
    V (H (pack (b.second a c b₁).hom) (I (M.whiskerL a (Raw.R r b₁ c))))
      (V (pack (Raw.m₂ r a (Raw.R r b₁ c)).inv)
        (H (I (M.whiskerR (Raw.R r b₁ c) a)) (pack (b.second a b₁ c).inv)))

end CoherentSplitsDef

/-! ## Transport of the 10 Raw Coherence Laws under Unit Normalization -/
section NormalizeTransport
variable {M : GrayMonoid} (d : UnitTest M) (r : Crossing (tensor M)) (u : UnitCells r)

private abbrev ePick (x y : M.Obj) : M.homBicat.Iso2 (Raw.R r x y) (Raw.R (normal d r u) x y) :=
  (pick d r u x y).iso

theorem pack_normal_m₁ {x y : M.Obj} (f : M.Hom x y) (z : M.Obj) :
    pack (Raw.m₁ (normal d r u) f z).hom =
      V (H (I (M.whiskerL z f)) (pack (ePick d r u x z).hom))
        (V (pack (Raw.m₁ r f z).hom)
          (H (pack (ePick d r u y z).inv) (I (M.whiskerR f z)))) := by
  rw [Raw.see₁, Raw.see₁]
  have hsq := Replace.square r.toFun (fun a => (pick d r u a.1 a.2).val)
    (fun a => (pick d r u a.1 a.2).iso) (a := (x, z)) (b := (y, z)) (f, M.id₁ z)
  have hsqp := congrArg (pack (A := M)) hsq
  dsimp only [horizontal, ident] at hsqp
  erw [pv, pv, ph, ph] at hsqp
  have h1 := congrArg (fun P => V P (H (pack (ePick d r u y z).inv) (I (M.G.interSrc f (M.id₁ z))))) hsqp
  rw [pv_assoc, pv_assoc] at h1
  have hcan : V (H (pack (ePick d r u y z).hom) (I (M.G.interSrc f (M.id₁ z))))
      (H (pack (ePick d r u y z).inv) (I (M.G.interSrc f (M.id₁ z)))) =
      I (M.comp₁ (Raw.R (normal d r u) y z) (M.G.interSrc f (M.id₁ z))) := by
    rw [← H_V_left, pack_iso_hom_inv, hh]
  erw [hcan, V_I_right] at h1
  erw [← h1]
  have hL : pack (M.hom2Cat.id₂ (M.G.interSrc (M.id₁ z) f)) = I (M.whiskerL z f) :=
    congrArg (I (A := M)) (M.G.interSrc_id_left z f)
  have hR : I (M.G.interSrc f (M.id₁ z)) = I (M.whiskerR f z) :=
    congrArg (I (A := M)) (M.G.interSrc_id_right f z)
  rw [hL, hR]; rfl

theorem pack_normal_m₂ (x : M.Obj) {y z : M.Obj} (g : M.Hom y z) :
    pack (Raw.m₂ (normal d r u) x g).hom =
      V (H (I (M.whiskerR g x)) (pack (ePick d r u x y).hom))
        (V (pack (Raw.m₂ r x g).hom)
          (H (pack (ePick d r u x z).inv) (I (M.whiskerL x g)))) := by
  rw [Raw.see₂, Raw.see₂]
  have hsq := Replace.square r.toFun (fun a => (pick d r u a.1 a.2).val)
    (fun a => (pick d r u a.1 a.2).iso) (a := (x, y)) (b := (x, z)) (M.id₁ x, g)
  have hsqp := congrArg (pack (A := M)) hsq
  dsimp only [horizontal, ident] at hsqp
  erw [pv, pv, ph, ph] at hsqp
  have h1 := congrArg (fun P => V P (H (pack (ePick d r u x z).inv) (I (M.G.interSrc (M.id₁ x) g)))) hsqp
  rw [pv_assoc, pv_assoc] at h1
  have hcan : V (H (pack (ePick d r u x z).hom) (I (M.G.interSrc (M.id₁ x) g)))
      (H (pack (ePick d r u x z).inv) (I (M.G.interSrc (M.id₁ x) g))) =
      I (M.comp₁ (Raw.R (normal d r u) x z) (M.G.interSrc (M.id₁ x) g)) := by
    rw [← H_V_left, pack_iso_hom_inv, hh]
  erw [hcan, V_I_right] at h1
  erw [← h1]
  have hL : pack (M.hom2Cat.id₂ (M.G.interSrc g (M.id₁ x))) = I (M.whiskerR g x) :=
    congrArg (I (A := M)) (M.G.interSrc_id_right g x)
  have hR : I (M.G.interSrc (M.id₁ x) g) = I (M.whiskerL x g) :=
    congrArg (I (A := M)) (M.G.interSrc_id_left x g)
  rw [hL, hR]; rfl

theorem pack_normal_m₂_inv (x : M.Obj) {y z : M.Obj} (g : M.Hom y z) :
    pack (Raw.m₂ (normal d r u) x g).inv =
      V (H (pack (ePick d r u x z).hom) (I (M.whiskerL x g)))
        (V (pack (Raw.m₂ r x g).inv)
          (H (I (M.whiskerR g x)) (pack (ePick d r u x y).inv))) := by
  have hm := pack_normal_m₂ d r u x g
  have h1 := congrArg (fun P => V (pack (Raw.m₂ (normal d r u) x g).inv) P) hm
  rw [pack_iso_inv_hom] at h1
  have h2 := congrArg (fun P => V P (H (pack (ePick d r u x z).hom) (I (M.whiskerL x g)))) h1
  rw [← ph (ePick d r u x z).hom (M.id₂ (M.whiskerL x g)), V_I_left, pv_assoc, pv_assoc, pv_assoc] at h2
  have hc1 : V (H (pack (ePick d r u x z).inv) (I (M.whiskerL x g)))
      (pack (M.hcomp (ePick d r u x z).hom (M.id₂ (M.whiskerL x g)))) =
      I (M.comp₁ (Raw.R r x z) (M.whiskerL x g)) := by
    rw [ph, ← H_V_left, pack_iso_inv_hom, hh]
  rw [hc1, V_I_right] at h2
  have h3 := congrArg (fun P => V P (pack (Raw.m₂ r x g).inv)) h2
  rw [pv_assoc, pv_assoc, pack_iso_hom_inv, ← ph (M.id₂ (M.whiskerR g x)) (ePick d r u x y).hom,
    V_I_right, ph] at h3
  have h4 := congrArg (fun P => V P (H (I (M.whiskerR g x)) (pack (ePick d r u x y).inv))) h3
  rw [pv_assoc, pv_assoc, ph (M.id₂ (M.whiskerR g x)) (ePick d r u x y).hom,
    ← H_V_right, pack_iso_hom_inv, hh, V_I_right] at h4
  exact h4.symm

private theorem H_eq_left {x y z : M.Obj} {f g : M.Hom x y} (e : y = z) (t : M.Hom2 f g) :
    H (I (M.eqToHom₁ e)) (pack t) = pack t := by
  rw [I, ← ph]; exact hl e t

private theorem H_eq_right {x y z : M.Obj} {f g : M.Hom x y} (t : M.Hom2 f g) (e : z = x) :
    H (pack t) (I (M.eqToHom₁ e)) = pack t := by
  rw [I, ← ph]; exact hr t e

theorem pack_normal_hex₁ (b : SplitCells r) (x y z : M.Obj) :
    pack ((normalize d r u b).first x y z).hom =
      V (H (Rop y (pack (ePick d r u x z).hom)) (L x (pack (ePick d r u y z).hom)))
        (V (pack (b.first x y z).hom) (pack (ePick d r u (M.tensor x y) z).inv)) := by
  unfold normalize changeFirst
  dsimp only [chain, flip, horizontal, ident, whiskerL, whiskerR]
  erw [pv, pv, ph, ph, ph, ph, H_eq_right, H_eq_left, ← ph_assoc, H_eq_left, pr, pl, pv_assoc]

theorem pack_normal_hex₁_inv (b : SplitCells r) (x y z : M.Obj) :
    pack ((normalize d r u b).first x y z).inv =
      V (pack (ePick d r u (M.tensor x y) z).hom)
        (V (pack (b.first x y z).inv)
          (H (Rop y (pack (ePick d r u x z).inv)) (L x (pack (ePick d r u y z).inv)))) := by
  unfold normalize changeFirst
  dsimp only [chain, flip, horizontal, ident, whiskerL, whiskerR]
  erw [pv, pv, ph, ph, ph, ph, H_eq_right, H_eq_left, ← ph_assoc, H_eq_left, pr, pl]

theorem pack_normal_hex₂ (b : SplitCells r) (x y z : M.Obj) :
    pack ((normalize d r u b).second x y z).hom =
      V (H (L y (pack (ePick d r u x z).hom)) (Rop z (pack (ePick d r u x y).hom)))
        (V (pack (b.second x y z).hom) (pack (ePick d r u x (M.tensor y z)).inv)) := by
  unfold normalize changeSecond
  dsimp only [chain, flip, horizontal, ident, whiskerL, whiskerR]
  erw [pv, pv, ph, ph, ph, ph, H_eq_right, H_eq_left, ← ph_assoc, H_eq_left, pl, pr, pv_assoc]

theorem pack_normal_hex₂_inv (b : SplitCells r) (x y z : M.Obj) :
    pack ((normalize d r u b).second x y z).inv =
      V (pack (ePick d r u x (M.tensor y z)).hom)
        (V (pack (b.second x y z).inv)
          (H (L y (pack (ePick d r u x z).inv)) (Rop z (pack (ePick d r u x y).inv)))) := by
  unfold normalize changeSecond
  dsimp only [chain, flip, horizontal, ident, whiskerL, whiskerR]
  erw [pv, pv, ph, ph, ph, ph, H_eq_right, H_eq_left, ← ph_assoc, H_eq_left, pl, pr]

private theorem I_whiskerL_comp {x y : M.Obj} (a b : M.Obj) (f : M.Hom x y) :
    I (M.whiskerL a (M.whiskerL b f)) = I (M.whiskerL (M.tensor a b) f) := by
  rw [← L_I, ← L_I, ← L_I, L_L]

private theorem I_whiskerR_comp {x y : M.Obj} (f : M.Hom x y) (a b : M.Obj) :
    I (M.whiskerR (M.whiskerR f a) b) = I (M.whiskerR f (M.tensor a b)) := by
  rw [← R_I, ← R_I, ← R_I, R_R]

private theorem I_whisker_mid {x y : M.Obj} (a : M.Obj) (f : M.Hom x y) (b : M.Obj) :
    I (M.whiskerR (M.whiskerL a f) b) = I (M.whiskerL a (M.whiskerR f b)) := by
  rw [← R_I, ← L_I, ← L_I, ← R_I, L_R_comm]

private theorem I_whiskerL_unit {x y : M.Obj} (f : M.Hom x y) :
    I (M.whiskerL M.unit f) = I f := by
  rw [← L_I, L_unit]

private theorem I_whiskerR_unit {x y : M.Obj} (f : M.Hom x y) :
    I (M.whiskerR f M.unit) = I f := by
  rw [← R_I, R_unit]

private theorem H_slide_lr {x y z : M.Obj} {f₁ g₁ : M.Hom y z} {f₂ g₂ : M.Hom x y}
    (u : M.Hom2 f₁ g₁) (v : M.Hom2 f₂ g₂) :
    V (H (I g₁) (pack v)) (H (pack u) (I f₂)) = V (H (pack u) (I g₂)) (H (I f₁) (pack v)) := by
  rw [← H_V_swap', ← H_V_swap]

private theorem H_I_vcomp_right {x y z : M.Obj} {f : M.Hom y z} {g h : M.Hom x y}
    (u : M.Hom2 g h) : V (H (I f) (pack u)) (I (M.comp₁ f g)) = H (I f) (pack u) := by
  rw [← ph, V_I_right, ph]

private theorem H_vcomp_I_right {x y z : M.Obj} {f g : M.Hom y z} {h : M.Hom x y}
    (u : M.Hom2 f g) : V (H (pack u) (I h)) (I (M.comp₁ f h)) = H (pack u) (I h) := by
  rw [← ph, V_I_right, ph]

private theorem H_I_vcomp_left {x y z : M.Obj} {f : M.Hom y z} {g h : M.Hom x y}
    (u : M.Hom2 g h) : V (I (M.comp₁ f h)) (H (I f) (pack u)) = H (I f) (pack u) := by
  rw [← ph, V_I_left, ph]

private theorem H_vcomp_I_left {x y z : M.Obj} {f g : M.Hom y z} {h : M.Hom x y}
    (u : M.Hom2 f g) : V (I (M.comp₁ g h)) (H (pack u) (I h)) = H (pack u) (I h) := by
  rw [← ph, V_I_left, ph]

private theorem H_V_left_H {x y z w : M.Obj}
    {f₁ g₁ h₁ : M.Hom z w} {f₂ g₂ h₂ : M.Hom y z} {k : M.Hom x y}
    (u₂ : M.Hom2 g₁ h₁) (u₁ : M.Hom2 f₁ g₁) (v₂ : M.Hom2 g₂ h₂) (v₁ : M.Hom2 f₂ g₂) :
    H (V (H (pack u₂) (pack v₂)) (H (pack u₁) (pack v₁))) (I k) =
      V (H (H (pack u₂) (pack v₂)) (I k)) (H (H (pack u₁) (pack v₁)) (I k)) := by
  rw [← ph u₂ v₂, ← ph u₁ v₁, H_V_left]

private theorem pack_changeFirst (x y z : M.Obj) :
    pack (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) (ePick d r u) x y z).hom =
      H (Rop y (pack (ePick d r u x z).hom)) (L x (pack (ePick d r u y z).hom)) := by
  unfold changeFirst; dsimp only [horizontal, ident, whiskerL, whiskerR]
  erw [ph, ph, ph, ph, H_eq_right, H_eq_left, ← ph_assoc, H_eq_left, pr, pl]

private theorem pack_changeSecond (x y z : M.Obj) :
    pack (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) (ePick d r u) x y z).hom =
      H (L y (pack (ePick d r u x z).hom)) (Rop z (pack (ePick d r u x y).hom)) := by
  unfold changeSecond; dsimp only [horizontal, ident, whiskerL, whiskerR]
  erw [ph, ph, ph, ph, H_eq_right, H_eq_left, ← ph_assoc, H_eq_left, pl, pr]

private theorem R_eqToHom₁ {x y : M.Obj} (e : x = y) (c : M.Obj) :
    Rop c (I (M.eqToHom₁ e)) = I (M.eqToHom₁ (congrArg (fun t => M.tensor t c) e)) := by
  cases e; rw [R_I]; exact congrArg (I (A := M)) (M.G.whiskerR₂_id x c)

private theorem L_eqToHom₁ {x y : M.Obj} (a : M.Obj) (e : x = y) :
    L a (I (M.eqToHom₁ e)) = I (M.eqToHom₁ (congrArg (M.tensor a) e)) := by
  cases e; rw [L_I]; exact congrArg (I (A := M)) (M.G.whiskerL₂_id a x)

private theorem R_vcomp_inv_hom {x y : M.Obj} {f g : M.Hom x y} (i : M.homBicat.Iso2 f g) (c : M.Obj) :
    V (Rop c (pack i.inv)) (Rop c (pack i.hom)) = I (M.whiskerR f c) := by
  rw [← R_vcomp, pack_iso_inv_hom, R_I]

private theorem R_vcomp_hom_inv {x y : M.Obj} {f g : M.Hom x y} (i : M.homBicat.Iso2 f g) (c : M.Obj) :
    V (Rop c (pack i.hom)) (Rop c (pack i.inv)) = I (M.whiskerR g c) := by
  rw [← R_vcomp, pack_iso_hom_inv, R_I]

private theorem L_vcomp_inv_hom (a : M.Obj) {x y : M.Obj} {f g : M.Hom x y} (i : M.homBicat.Iso2 f g) :
    V (L a (pack i.inv)) (L a (pack i.hom)) = I (M.whiskerL a f) := by
  rw [← L_vcomp, pack_iso_inv_hom, L_I]

private theorem L_vcomp_hom_inv (a : M.Obj) {x y : M.Obj} {f g : M.Hom x y} (i : M.homBicat.Iso2 f g) :
    V (L a (pack i.hom)) (L a (pack i.inv)) = I (M.whiskerL a g) := by
  rw [← L_vcomp, pack_iso_hom_inv, L_I]

private theorem R_changeFirst (x y z c : M.Obj) :
    Rop c (pack (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) (ePick d r u) x y z).hom) =
      H (Rop (M.tensor y c) (pack (ePick d r u x z).hom)) (L x (Rop c (pack (ePick d r u y z).hom))) := by
  unfold changeFirst; dsimp only [horizontal, ident, whiskerL, whiskerR]
  erw [ph, R_hcomp, ph, R_hcomp, ph, R_hcomp, ph, R_hcomp,
    R_eqToHom₁, R_eqToHom₁, R_eqToHom₁, ← pr, ← pr]
  erw [H_eq_right, H_eq_left, ← ph_assoc, H_eq_left]
  rw [pr, pr, pr, pl, R_R, L_R_comm]

private theorem L_changeFirst (a x y z : M.Obj) :
    L a (pack (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) (ePick d r u) x y z).hom) =
      H (L a (Rop y (pack (ePick d r u x z).hom))) (L (M.tensor a x) (pack (ePick d r u y z).hom)) := by
  unfold changeFirst; dsimp only [horizontal, ident, whiskerL, whiskerR]
  erw [ph, L_hcomp, ph, L_hcomp, ph, L_hcomp, ph, L_hcomp,
    L_eqToHom₁, L_eqToHom₁, L_eqToHom₁, ← pl, ← pl]
  erw [H_eq_right, H_eq_left, ← ph_assoc, H_eq_left]
  rw [pl, pl, pr, pl, L_L]

private theorem R_changeSecond (x y z c : M.Obj) :
    Rop c (pack (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) (ePick d r u) x y z).hom) =
      H (L y (Rop c (pack (ePick d r u x z).hom))) (Rop (M.tensor z c) (pack (ePick d r u x y).hom)) := by
  unfold changeSecond; dsimp only [horizontal, ident, whiskerL, whiskerR]
  erw [ph, R_hcomp, ph, R_hcomp, ph, R_hcomp, ph, R_hcomp,
    R_eqToHom₁, R_eqToHom₁, R_eqToHom₁, ← pr, ← pr]
  erw [H_eq_right, H_eq_left, ← ph_assoc, H_eq_left]
  rw [pr, pr, pl, pr, R_R, L_R_comm]

private theorem L_changeSecond (a x y z : M.Obj) :
    L a (pack (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) (ePick d r u) x y z).hom) =
      H (L (M.tensor a y) (pack (ePick d r u x z).hom)) (L a (Rop z (pack (ePick d r u x y).hom))) := by
  unfold changeSecond; dsimp only [horizontal, ident, whiskerL, whiskerR]
  erw [ph, L_hcomp, ph, L_hcomp, ph, L_hcomp, ph, L_hcomp,
    L_eqToHom₁, L_eqToHom₁, L_eqToHom₁, ← pl, ← pl]
  erw [H_eq_right, H_eq_left, ← ph_assoc, H_eq_left]
  rw [pl, pl, pl, pr, L_L]

/-- **Transport of B1 (`hex₁_assoc`)** across unit normalization. -/
theorem norm_hex₁_assoc {b : SplitCells r} (h : CoherentSplits r b) (a b₁ c d₀ : M.Obj) :
    V (H (Rop c (pack ((normalize d r u b).first a b₁ d₀).hom))
        (I (M.whiskerL (M.tensor a b₁) (Raw.R (normal d r u) c d₀))))
      (pack ((normalize d r u b).first (M.tensor a b₁) c d₀).hom) =
    V (H (I (M.whiskerR (Raw.R (normal d r u) a d₀) (M.tensor b₁ c)))
        (L a (pack ((normalize d r u b).first b₁ c d₀).hom)))
      (pack ((normalize d r u b).first a (M.tensor b₁ c) d₀).hom) := by
  let e := ePick d r u
  let cf1 := (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e a b₁ d₀).hom
  let cf2 := (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e b₁ c d₀).hom
  have hcf1 : pack cf1 = H (Rop b₁ (pack (e a d₀).hom)) (L a (pack (e b₁ d₀).hom)) :=
    pack_changeFirst d r u a b₁ d₀
  have hcf2 : pack cf2 = H (Rop c (pack (e b₁ d₀).hom)) (L b₁ (pack (e c d₀).hom)) :=
    pack_changeFirst d r u b₁ c d₀
  -- Simplify LHS:
  have hLHS :
      V (H (Rop c (pack ((normalize d r u b).first a b₁ d₀).hom))
          (I (M.whiskerL (M.tensor a b₁) (Raw.R (normal d r u) c d₀))))
        (pack ((normalize d r u b).first (M.tensor a b₁) c d₀).hom) =
      V (H (Rop c (pack cf1)) (L (M.tensor a b₁) (pack (e c d₀).hom)))
        (V (V (H (Rop c (pack (b.first a b₁ d₀).hom))
                  (I (M.whiskerL (M.tensor a b₁) (Raw.R r c d₀))))
              (pack (b.first (M.tensor a b₁) c d₀).hom))
          (pack (e (M.tensor (M.tensor a b₁) c) d₀).inv)) := by
    rw [pack_normal_hex₁, pack_normal_hex₁, ← hcf1, ← pv (b.first a b₁ d₀).hom,
      R_vcomp, ← pr cf1 c, ← pr (M.vcomp (b.first a b₁ d₀).hom (e (M.tensor a b₁) d₀).inv) c,
      H_V_left_any, pr (M.vcomp _ _) c, pv, R_vcomp, ← pr (b.first a b₁ d₀).hom c,
      ← pr (e (M.tensor a b₁) d₀).inv c, H_V_left_any, pv_assoc, pv_assoc]
    have hbot : V (H (pack (M.whiskerR2 (e (M.tensor a b₁) d₀).inv c))
          (I (M.whiskerL (M.tensor a b₁) (Raw.R (normal d r u) c d₀))))
        (H (Rop c (pack (e (M.tensor a b₁) d₀).hom)) (L (M.tensor a b₁) (pack (e c d₀).hom))) =
        H (I (M.whiskerR (Raw.R r (M.tensor a b₁) d₀) c)) (L (M.tensor a b₁) (pack (e c d₀).hom)) := by
      rw [← pr, ← pl, H_V_swap_any (M.whiskerR2 (e (M.tensor a b₁) d₀).hom c),
        ← pv_assoc, ← H_V_left_any, pr, pr, R_vcomp_inv_hom, ← H_V_right_any, V_I_left, pl]
    rw [← pv_assoc (H (pack (M.whiskerR2 (e (M.tensor a b₁) d₀).inv c)) _), hbot]
    have hmid : V (H (pack (M.whiskerR2 (b.first a b₁ d₀).hom c))
          (I (M.whiskerL (M.tensor a b₁) (Raw.R (normal d r u) c d₀))))
        (H (I (M.whiskerR (Raw.R r (M.tensor a b₁) d₀) c)) (L (M.tensor a b₁) (pack (e c d₀).hom))) =
        V (H (I (M.whiskerR (M.splitFirst (Raw.R r) a b₁ d₀) c)) (L (M.tensor a b₁) (pack (e c d₀).hom)))
          (H (Rop c (pack (b.first a b₁ d₀).hom)) (I (M.whiskerL (M.tensor a b₁) (Raw.R r c d₀)))) := by
      rw [← pl, ← H_V_swap_any, H_V_swap'_any, pr]
    rw [← pv_assoc (H (pack (M.whiskerR2 (b.first a b₁ d₀).hom c)) _), hmid, pv_assoc]
    have htop : V (H (pack (M.whiskerR2 cf1 c))
          (I (M.whiskerL (M.tensor a b₁) (Raw.R (normal d r u) c d₀))))
        (H (I (M.whiskerR (M.splitFirst (Raw.R r) a b₁ d₀) c)) (L (M.tensor a b₁) (pack (e c d₀).hom))) =
        H (Rop c (pack cf1)) (L (M.tensor a b₁) (pack (e c d₀).hom)) := by
      rw [← pl, ← H_V_swap_any, pr]
    rw [← pv_assoc (H (pack (M.whiskerR2 cf1 c)) _), htop, pv_assoc, pr, pr]
  -- Simplify RHS symmetrically:
  have hRHS :
      V (H (I (M.whiskerR (Raw.R (normal d r u) a d₀) (M.tensor b₁ c)))
          (L a (pack ((normalize d r u b).first b₁ c d₀).hom)))
        (pack ((normalize d r u b).first a (M.tensor b₁ c) d₀).hom) =
      V (H (Rop (M.tensor b₁ c) (pack (e a d₀).hom)) (L a (pack cf2)))
        (V (V (H (I (M.whiskerR (Raw.R r a d₀) (M.tensor b₁ c)))
                  (L a (pack (b.first b₁ c d₀).hom)))
              (pack (b.first a (M.tensor b₁ c) d₀).hom))
          (pack (e (M.tensor a (M.tensor b₁ c)) d₀).inv)) := by
    rw [pack_normal_hex₁, pack_normal_hex₁, ← hcf2, ← pv (b.first b₁ c d₀).hom,
      L_vcomp, ← pl a cf2, ← pl a (M.vcomp (b.first b₁ c d₀).hom (e (M.tensor b₁ c) d₀).inv),
      H_V_right_any, pl a (M.vcomp _ _), pv, L_vcomp, ← pl a (b.first b₁ c d₀).hom,
      ← pl a (e (M.tensor b₁ c) d₀).inv, H_V_right_any, pv_assoc, pv_assoc]
    have hbot : V (H (I (M.whiskerR (Raw.R (normal d r u) a d₀) (M.tensor b₁ c)))
          (pack (M.whiskerL2 a (e (M.tensor b₁ c) d₀).inv)))
        (H (Rop (M.tensor b₁ c) (pack (e a d₀).hom)) (L a (pack (e (M.tensor b₁ c) d₀).hom))) =
        H (Rop (M.tensor b₁ c) (pack (e a d₀).hom)) (I (M.whiskerL a (Raw.R r (M.tensor b₁ c) d₀))) := by
      rw [← pr, ← pl, H_V_swap'_any (M.whiskerR2 (e a d₀).hom (M.tensor b₁ c)),
        ← pv_assoc, ← H_V_right_any, pl, pl, L_vcomp_inv_hom, ← H_V_left_any, V_I_left, pr]
    rw [← pv_assoc (H (I _) (pack (M.whiskerL2 a (e (M.tensor b₁ c) d₀).inv))), hbot]
    have hmid : V (H (I (M.whiskerR (Raw.R (normal d r u) a d₀) (M.tensor b₁ c)))
          (pack (M.whiskerL2 a (b.first b₁ c d₀).hom)))
        (H (Rop (M.tensor b₁ c) (pack (e a d₀).hom)) (I (M.whiskerL a (Raw.R r (M.tensor b₁ c) d₀)))) =
        V (H (Rop (M.tensor b₁ c) (pack (e a d₀).hom)) (I (M.whiskerL a (M.splitFirst (Raw.R r) b₁ c d₀))))
          (H (I (M.whiskerR (Raw.R r a d₀) (M.tensor b₁ c))) (L a (pack (b.first b₁ c d₀).hom))) := by
      rw [← pr, ← H_V_swap'_any, H_V_swap_any, pl]
    rw [← pv_assoc (H (I _) (pack (M.whiskerL2 a (b.first b₁ c d₀).hom))), hmid, pv_assoc]
    have htop : V (H (I (M.whiskerR (Raw.R (normal d r u) a d₀) (M.tensor b₁ c)))
          (pack (M.whiskerL2 a cf2)))
        (H (Rop (M.tensor b₁ c) (pack (e a d₀).hom)) (I (M.whiskerL a (M.splitFirst (Raw.R r) b₁ c d₀)))) =
        H (Rop (M.tensor b₁ c) (pack (e a d₀).hom)) (L a (pack cf2)) := by
      rw [← pr, ← H_V_swap'_any, pl]
    rw [← pv_assoc (H (I _) (pack (M.whiskerL2 a cf2))), htop, pv_assoc, pl, pl]
  rw [hLHS, hRHS, h.hex₁_assoc a b₁ c d₀]
  have htopEq : H (Rop c (pack cf1)) (L (M.tensor a b₁) (pack (e c d₀).hom)) =
      H (Rop (M.tensor b₁ c) (pack (e a d₀).hom)) (L a (pack cf2)) := by
    rw [R_changeFirst, L_changeFirst, ph_assoc]
  have heq : pack (e (M.tensor (M.tensor a b₁) c) d₀).inv =
      pack (e (M.tensor a (M.tensor b₁ c)) d₀).inv := by
    have aux : ∀ {x y : M.Obj} (eq : x = y), pack (e x d₀).inv = pack (e y d₀).inv := by
      intro x y eq; cases eq; rfl
    exact aux (M.G.assoc₁ a b₁ c)
  rw [htopEq, heq]

/-- **Transport of B2 (`hex₂_assoc`)** across unit normalization. -/
theorem norm_hex₂_assoc {b : SplitCells r} (h : CoherentSplits r b) (a b₁ c d₀ : M.Obj) :
    V (H (I (M.whiskerL (M.tensor b₁ c) (Raw.R (normal d r u) a d₀)))
        (Rop d₀ (pack ((normalize d r u b).second a b₁ c).hom)))
      (pack ((normalize d r u b).second a (M.tensor b₁ c) d₀).hom) =
    V (H (L b₁ (pack ((normalize d r u b).second a c d₀).hom))
        (I (M.whiskerR (Raw.R (normal d r u) a b₁) (M.tensor c d₀))))
      (pack ((normalize d r u b).second a b₁ (M.tensor c d₀)).hom) := by
  let e := ePick d r u
  let cs1 := (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e a b₁ c).hom
  let cs2 := (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e a c d₀).hom
  have hcs1 : pack cs1 = H (L b₁ (pack (e a c).hom)) (Rop c (pack (e a b₁).hom)) :=
    pack_changeSecond d r u a b₁ c
  have hcs2 : pack cs2 = H (L c (pack (e a d₀).hom)) (Rop d₀ (pack (e a c).hom)) :=
    pack_changeSecond d r u a c d₀
  have hLHS :
      V (H (I (M.whiskerL (M.tensor b₁ c) (Raw.R (normal d r u) a d₀)))
          (Rop d₀ (pack ((normalize d r u b).second a b₁ c).hom)))
        (pack ((normalize d r u b).second a (M.tensor b₁ c) d₀).hom) =
      V (H (L (M.tensor b₁ c) (pack (e a d₀).hom)) (Rop d₀ (pack cs1)))
        (V (V (H (I (M.whiskerL (M.tensor b₁ c) (Raw.R r a d₀)))
                  (Rop d₀ (pack (b.second a b₁ c).hom)))
              (pack (b.second a (M.tensor b₁ c) d₀).hom))
          (pack (e a (M.tensor (M.tensor b₁ c) d₀)).inv)) := by
    rw [pack_normal_hex₂, pack_normal_hex₂, ← hcs1, ← pv (b.second a b₁ c).hom,
      R_vcomp, ← pr cs1 d₀, ← pr (M.vcomp (b.second a b₁ c).hom (e a (M.tensor b₁ c)).inv) d₀,
      H_V_right_any, pr (M.vcomp _ _) d₀, pv, R_vcomp, ← pr (b.second a b₁ c).hom d₀,
      ← pr (e a (M.tensor b₁ c)).inv d₀, H_V_right_any, pv_assoc, pv_assoc]
    have hbot : V (H (I (M.whiskerL (M.tensor b₁ c) (Raw.R (normal d r u) a d₀)))
          (pack (M.whiskerR2 (e a (M.tensor b₁ c)).inv d₀)))
        (H (L (M.tensor b₁ c) (pack (e a d₀).hom)) (Rop d₀ (pack (e a (M.tensor b₁ c)).hom))) =
        H (L (M.tensor b₁ c) (pack (e a d₀).hom)) (I (M.whiskerR (Raw.R r a (M.tensor b₁ c)) d₀)) := by
      rw [← pl, ← pr, H_V_swap'_any (M.whiskerL2 (M.tensor b₁ c) (e a d₀).hom),
        ← pv_assoc, ← H_V_right_any, pr, pr, R_vcomp_inv_hom, ← H_V_left_any, V_I_left, pl]
    rw [← pv_assoc (H (I _) (pack (M.whiskerR2 (e a (M.tensor b₁ c)).inv d₀))), hbot]
    have hmid : V (H (I (M.whiskerL (M.tensor b₁ c) (Raw.R (normal d r u) a d₀)))
          (pack (M.whiskerR2 (b.second a b₁ c).hom d₀)))
        (H (L (M.tensor b₁ c) (pack (e a d₀).hom)) (I (M.whiskerR (Raw.R r a (M.tensor b₁ c)) d₀))) =
        V (H (L (M.tensor b₁ c) (pack (e a d₀).hom)) (I (M.whiskerR (M.splitSecond (Raw.R r) a b₁ c) d₀)))
          (H (I (M.whiskerL (M.tensor b₁ c) (Raw.R r a d₀))) (Rop d₀ (pack (b.second a b₁ c).hom))) := by
      rw [← pl, ← H_V_swap'_any, H_V_swap_any, pr]
    rw [← pv_assoc (H (I _) (pack (M.whiskerR2 (b.second a b₁ c).hom d₀))), hmid, pv_assoc]
    have htop : V (H (I (M.whiskerL (M.tensor b₁ c) (Raw.R (normal d r u) a d₀)))
          (pack (M.whiskerR2 cs1 d₀)))
        (H (L (M.tensor b₁ c) (pack (e a d₀).hom)) (I (M.whiskerR (M.splitSecond (Raw.R r) a b₁ c) d₀))) =
        H (L (M.tensor b₁ c) (pack (e a d₀).hom)) (Rop d₀ (pack cs1)) := by
      rw [← pl, ← H_V_swap'_any, pr]
    rw [← pv_assoc (H (I _) (pack (M.whiskerR2 cs1 d₀))), htop, pv_assoc, pr, pr]
  have hRHS :
      V (H (L b₁ (pack ((normalize d r u b).second a c d₀).hom))
          (I (M.whiskerR (Raw.R (normal d r u) a b₁) (M.tensor c d₀))))
        (pack ((normalize d r u b).second a b₁ (M.tensor c d₀)).hom) =
      V (H (L b₁ (pack cs2)) (Rop (M.tensor c d₀) (pack (e a b₁).hom)))
        (V (V (H (L b₁ (pack (b.second a c d₀).hom))
                  (I (M.whiskerR (Raw.R r a b₁) (M.tensor c d₀))))
              (pack (b.second a b₁ (M.tensor c d₀)).hom))
          (pack (e a (M.tensor b₁ (M.tensor c d₀))).inv)) := by
    rw [pack_normal_hex₂, pack_normal_hex₂, ← hcs2, ← pv (b.second a c d₀).hom,
      L_vcomp, ← pl b₁ cs2, ← pl b₁ (M.vcomp (b.second a c d₀).hom (e a (M.tensor c d₀)).inv),
      H_V_left_any, pl b₁ (M.vcomp _ _), pv, L_vcomp, ← pl b₁ (b.second a c d₀).hom,
      ← pl b₁ (e a (M.tensor c d₀)).inv, H_V_left_any, pv_assoc, pv_assoc]
    have hbot : V (H (pack (M.whiskerL2 b₁ (e a (M.tensor c d₀)).inv))
          (I (M.whiskerR (Raw.R (normal d r u) a b₁) (M.tensor c d₀))))
        (H (L b₁ (pack (e a (M.tensor c d₀)).hom)) (Rop (M.tensor c d₀) (pack (e a b₁).hom))) =
        H (I (M.whiskerL b₁ (Raw.R r a (M.tensor c d₀)))) (Rop (M.tensor c d₀) (pack (e a b₁).hom)) := by
      rw [← pl, ← pr, H_V_swap_any (M.whiskerL2 b₁ (e a (M.tensor c d₀)).hom),
        ← pv_assoc, ← H_V_left_any, pl, pl, L_vcomp_inv_hom, ← H_V_right_any, V_I_left, pr]
    rw [← pv_assoc (H (pack (M.whiskerL2 b₁ (e a (M.tensor c d₀)).inv)) _), hbot]
    have hmid : V (H (pack (M.whiskerL2 b₁ (b.second a c d₀).hom))
          (I (M.whiskerR (Raw.R (normal d r u) a b₁) (M.tensor c d₀))))
        (H (I (M.whiskerL b₁ (Raw.R r a (M.tensor c d₀)))) (Rop (M.tensor c d₀) (pack (e a b₁).hom))) =
        V (H (I (M.whiskerL b₁ (M.splitSecond (Raw.R r) a c d₀))) (Rop (M.tensor c d₀) (pack (e a b₁).hom)))
          (H (L b₁ (pack (b.second a c d₀).hom)) (I (M.whiskerR (Raw.R r a b₁) (M.tensor c d₀)))) := by
      rw [← pr, ← H_V_swap_any, H_V_swap'_any, pl]
    rw [← pv_assoc (H (pack (M.whiskerL2 b₁ (b.second a c d₀).hom)) _), hmid, pv_assoc]
    have htop : V (H (pack (M.whiskerL2 b₁ cs2))
          (I (M.whiskerR (Raw.R (normal d r u) a b₁) (M.tensor c d₀))))
        (H (I (M.whiskerL b₁ (M.splitSecond (Raw.R r) a c d₀))) (Rop (M.tensor c d₀) (pack (e a b₁).hom))) =
        H (L b₁ (pack cs2)) (Rop (M.tensor c d₀) (pack (e a b₁).hom)) := by
      rw [← pr, ← H_V_swap_any, pl]
    rw [← pv_assoc (H (pack (M.whiskerL2 b₁ cs2)) _), htop, pv_assoc, pl, pl]
  rw [hLHS, hRHS, h.hex₂_assoc a b₁ c d₀]
  have htopEq : H (L (M.tensor b₁ c) (pack (e a d₀).hom)) (Rop d₀ (pack cs1)) =
      H (L b₁ (pack cs2)) (Rop (M.tensor c d₀) (pack (e a b₁).hom)) := by
    rw [R_changeSecond, L_changeSecond, ph_assoc]
  have heq : pack (e a (M.tensor (M.tensor b₁ c) d₀)).inv =
      pack (e a (M.tensor b₁ (M.tensor c d₀))).inv := by
    have aux : ∀ {x y : M.Obj} (eq : x = y), pack (e a x).inv = pack (e a y).inv := by
      intro x y eq; cases eq; rfl
    exact aux (M.G.assoc₁ b₁ c d₀)
  rw [htopEq, heq]

/-- **Transport of B3 (`hex_mixed`)** across unit normalization. -/
theorem norm_hex_mixed {b : SplitCells r} (h : CoherentSplits r b) (a b₁ c d₀ : M.Obj) :
    V (H (I (M.whiskerR (M.whiskerL c (Raw.R (normal d r u) a d₀)) b₁))
        (H (pack (M.inter (Raw.R (normal d r u) a c) (Raw.R (normal d r u) b₁ d₀)))
          (I (M.whiskerL a (M.whiskerR (Raw.R (normal d r u) b₁ c) d₀)))))
      (V (H (Rop b₁ (pack ((normalize d r u b).second a c d₀).hom))
          (L a (pack ((normalize d r u b).second b₁ c d₀).hom)))
        (pack ((normalize d r u b).first a b₁ (M.tensor c d₀)).hom)) =
    V (H (L c (pack ((normalize d r u b).first a b₁ d₀).hom))
        (Rop d₀ (pack ((normalize d r u b).first a b₁ c).hom)))
      (pack ((normalize d r u b).second (M.tensor a b₁) c d₀).hom) := by
  let e := ePick d r u
  let csA := (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e a c d₀).hom
  let csB := (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e b₁ c d₀).hom
  let cfD := (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e a b₁ d₀).hom
  let cfC := (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e a b₁ c).hom
  have hcsA : pack csA = H (L c (pack (e a d₀).hom)) (Rop d₀ (pack (e a c).hom)) :=
    pack_changeSecond d r u a c d₀
  have hcsB : pack csB = H (L c (pack (e b₁ d₀).hom)) (Rop d₀ (pack (e b₁ c).hom)) :=
    pack_changeSecond d r u b₁ c d₀
  have hcfD : pack cfD = H (Rop b₁ (pack (e a d₀).hom)) (L a (pack (e b₁ d₀).hom)) :=
    pack_changeFirst d r u a b₁ d₀
  have hcfC : pack cfC = H (Rop b₁ (pack (e a c).hom)) (L a (pack (e b₁ c).hom)) :=
    pack_changeFirst d r u a b₁ c
  -- Step 1: Simplify the bottom two layers of LHS (without `inter` yet):
  have hLHS_bot :
      V (H (Rop b₁ (pack ((normalize d r u b).second a c d₀).hom))
          (L a (pack ((normalize d r u b).second b₁ c d₀).hom)))
        (pack ((normalize d r u b).first a b₁ (M.tensor c d₀)).hom) =
      V (H (Rop b₁ (pack csA)) (L a (pack csB)))
        (V (V (H (Rop b₁ (pack (b.second a c d₀).hom)) (L a (pack (b.second b₁ c d₀).hom)))
              (pack (b.first a b₁ (M.tensor c d₀)).hom))
          (pack (e (M.tensor a b₁) (M.tensor c d₀)).inv)) := by
    rw [pack_normal_hex₂, pack_normal_hex₂, pack_normal_hex₁, ← hcsA, ← hcsB,
      ← pv (b.second a c d₀).hom, ← pv (b.second b₁ c d₀).hom, R_vcomp, L_vcomp,
      ← pr csA b₁, ← pr (M.vcomp (b.second a c d₀).hom (e a (M.tensor c d₀)).inv) b₁,
      ← pl a csB, ← pl a (M.vcomp (b.second b₁ c d₀).hom (e b₁ (M.tensor c d₀)).inv),
      H_V_distrib_any, pr (M.vcomp _ _) b₁, pl a (M.vcomp _ _), pv, pv, R_vcomp, L_vcomp,
      ← pr (b.second a c d₀).hom b₁, ← pr (e a (M.tensor c d₀)).inv b₁,
      ← pl a (b.second b₁ c d₀).hom, ← pl a (e b₁ (M.tensor c d₀)).inv,
      H_V_distrib_any, pv_assoc, pv_assoc]
    have hcan : V (H (pack (M.whiskerR2 (e a (M.tensor c d₀)).inv b₁))
          (pack (M.whiskerL2 a (e b₁ (M.tensor c d₀)).inv)))
        (H (Rop b₁ (pack (e a (M.tensor c d₀)).hom)) (L a (pack (e b₁ (M.tensor c d₀)).hom))) =
        H (I (M.whiskerR (Raw.R r a (M.tensor c d₀)) b₁))
          (I (M.whiskerL a (Raw.R r b₁ (M.tensor c d₀)))) := by
      rw [← pr, ← pl, ← H_V_distrib_any, pr, pr, pl, pl, R_vcomp_inv_hom, L_vcomp_inv_hom]
    rw [← pv_assoc (H (pack (M.whiskerR2 (e a (M.tensor c d₀)).inv b₁)) _), hcan]
    have hmid : V (H (pack (M.whiskerR2 (b.second a c d₀).hom b₁))
          (pack (M.whiskerL2 a (b.second b₁ c d₀).hom)))
        (H (I (M.whiskerR (Raw.R r a (M.tensor c d₀)) b₁))
          (I (M.whiskerL a (Raw.R r b₁ (M.tensor c d₀))))) =
        H (Rop b₁ (pack (b.second a c d₀).hom)) (L a (pack (b.second b₁ c d₀).hom)) := by
      rw [← H_V_distrib_any, V_I_right, V_I_right, pr, pl]
    rw [← pv_assoc (H (pack (M.whiskerR2 (b.second a c d₀).hom b₁)) _), hmid, pv_assoc, pr, pl, pr, pl]
  -- Step 2: Slide `inter (R' a c) (R' b₁ d₀)` down past `H (Rop b₁ (pack csA)) (L a (pack csB))`!
  have hLHS_top :
      V (H (I (M.whiskerR (M.whiskerL c (Raw.R (normal d r u) a d₀)) b₁))
          (H (pack (M.inter (Raw.R (normal d r u) a c) (Raw.R (normal d r u) b₁ d₀)))
            (I (M.whiskerL a (M.whiskerR (Raw.R (normal d r u) b₁ c) d₀)))))
        (H (Rop b₁ (pack csA)) (L a (pack csB))) =
      V (H (L c (pack cfD)) (Rop d₀ (pack cfC)))
        (H (I (M.whiskerR (M.whiskerL c (Raw.R r a d₀)) b₁))
          (H (pack (M.inter (Raw.R r a c) (Raw.R r b₁ d₀)))
            (I (M.whiskerL a (M.whiskerR (Raw.R r b₁ c) d₀))))) := by
    rw [R_changeSecond, L_changeSecond, L_changeFirst, R_changeFirst]
    -- Reassociate both H-chains of length 4 into `H _ (H (H _ _) _)`!
    have hbot4 : H (H (L c (Rop b₁ (pack (e a d₀).hom))) (Rop (M.tensor d₀ b₁) (pack (e a c).hom)))
        (H (L (M.tensor a c) (pack (e b₁ d₀).hom)) (L a (Rop d₀ (pack (e b₁ c).hom)))) =
        H (L c (Rop b₁ (pack (e a d₀).hom)))
          (H (H (Rop (M.tensor d₀ b₁) (pack (e a c).hom)) (L (M.tensor a c) (pack (e b₁ d₀).hom)))
            (L a (Rop d₀ (pack (e b₁ c).hom)))) := by
      rw [ph_assoc, ← ph_assoc (Rop (M.tensor d₀ b₁) _)]
    have htop4 : H (H (L c (Rop b₁ (pack (e a d₀).hom))) (L (M.tensor c a) (pack (e b₁ d₀).hom)))
        (H (Rop (M.tensor b₁ d₀) (pack (e a c).hom)) (L a (Rop d₀ (pack (e b₁ c).hom)))) =
        H (L c (Rop b₁ (pack (e a d₀).hom)))
          (H (H (L (M.tensor c a) (pack (e b₁ d₀).hom)) (Rop (M.tensor b₁ d₀) (pack (e a c).hom)))
            (L a (Rop d₀ (pack (e b₁ c).hom)))) := by
      rw [ph_assoc, ← ph_assoc (L (M.tensor c a) _)]
    rw [hbot4, htop4]
    -- The middle square is literally `pack_inter_nat (e a c).hom (e b₁ d₀).hom`!
    have hmid_inter :
        V (pack (M.inter (Raw.R (normal d r u) a c) (Raw.R (normal d r u) b₁ d₀)))
          (H (Rop (M.tensor d₀ b₁) (pack (e a c).hom)) (L (M.tensor a c) (pack (e b₁ d₀).hom))) =
        V (H (L (M.tensor c a) (pack (e b₁ d₀).hom)) (Rop (M.tensor b₁ d₀) (pack (e a c).hom)))
          (pack (M.inter (Raw.R r a c) (Raw.R r b₁ d₀))) :=
      (pack_inter_nat (e a c).hom (e b₁ d₀).hom).symm
    -- Now pack the outer whiskerings with `H_V_distrib_any`!
    -- Wait: `L c (Rop b₁ (e a d₀))` has `pack (M.whiskerL2 c (M.whiskerR2 (e a d₀).hom b₁))`,
    -- and `L a (Rop d₀ (e b₁ c))` has `pack (M.whiskerL2 a (M.whiskerR2 (e b₁ c).hom d₀))`!
    -- Note `I (M.whiskerR (M.whiskerL c f) b₁) = I (M.whiskerL c (M.whiskerR f b₁))` by `I_whisker_mid`!
    rw [I_whisker_mid c (Raw.R (normal d r u) a d₀) b₁, I_whisker_mid c (Raw.R r a d₀) b₁]
    let uL := M.whiskerL2 c (M.whiskerR2 (e a d₀).hom b₁)
    let uR := M.whiskerL2 a (M.whiskerR2 (e b₁ c).hom d₀)
    have huL : L c (Rop b₁ (pack (e a d₀).hom)) = pack uL := by rw [← pr, ← pl]
    have huR : L a (Rop d₀ (pack (e b₁ c).hom)) = pack uR := by rw [← pr, ← pl]
    rw [huL, huR]
    -- Pack the middle two-factor H's into single `pack`s using `H_V_distrib_any`!
    let mBot := M.hcomp (M.whiskerR2 (e a c).hom (M.tensor d₀ b₁)) (M.whiskerL2 (M.tensor a c) (e b₁ d₀).hom)
    let mTop := M.hcomp (M.whiskerL2 (M.tensor c a) (e b₁ d₀).hom) (M.whiskerR2 (e a c).hom (M.tensor b₁ d₀))
    have hmBot : H (Rop (M.tensor d₀ b₁) (pack (e a c).hom)) (L (M.tensor a c) (pack (e b₁ d₀).hom)) =
        pack mBot := by rw [← pr, ← pl, ← ph]
    have hmTop : H (L (M.tensor c a) (pack (e b₁ d₀).hom)) (Rop (M.tensor b₁ d₀) (pack (e a c).hom)) =
        pack mTop := by rw [← pl, ← pr, ← ph]
    rw [hmBot, hmTop] at hmid_inter ⊢
    rw [← H_V_distrib3, V_I_left, V_I_left, hmid_inter, ← H_V_distrib3, V_I_right, V_I_right]
  -- Step 3: Simplify RHS (exact same as `hLHS_bot`!):
  have hRHS :
      V (H (L c (pack ((normalize d r u b).first a b₁ d₀).hom))
          (Rop d₀ (pack ((normalize d r u b).first a b₁ c).hom)))
        (pack ((normalize d r u b).second (M.tensor a b₁) c d₀).hom) =
      V (H (L c (pack cfD)) (Rop d₀ (pack cfC)))
        (V (V (H (L c (pack (b.first a b₁ d₀).hom)) (Rop d₀ (pack (b.first a b₁ c).hom)))
              (pack (b.second (M.tensor a b₁) c d₀).hom))
          (pack (e (M.tensor a b₁) (M.tensor c d₀)).inv)) := by
    rw [pack_normal_hex₁, pack_normal_hex₁, pack_normal_hex₂, ← hcfD, ← hcfC,
      ← pv (b.first a b₁ d₀).hom, ← pv (b.first a b₁ c).hom, L_vcomp, R_vcomp,
      ← pl c cfD, ← pl c (M.vcomp (b.first a b₁ d₀).hom (e (M.tensor a b₁) d₀).inv),
      ← pr cfC d₀, ← pr (M.vcomp (b.first a b₁ c).hom (e (M.tensor a b₁) c).inv) d₀,
      H_V_distrib_any, pl c (M.vcomp _ _), pr (M.vcomp _ _) d₀, pv, pv, L_vcomp, R_vcomp,
      ← pl c (b.first a b₁ d₀).hom, ← pl c (e (M.tensor a b₁) d₀).inv,
      ← pr (b.first a b₁ c).hom d₀, ← pr (e (M.tensor a b₁) c).inv d₀,
      H_V_distrib_any, pv_assoc, pv_assoc]
    have hcan : V (H (pack (M.whiskerL2 c (e (M.tensor a b₁) d₀).inv))
          (pack (M.whiskerR2 (e (M.tensor a b₁) c).inv d₀)))
        (H (L c (pack (e (M.tensor a b₁) d₀).hom)) (Rop d₀ (pack (e (M.tensor a b₁) c).hom))) =
        H (I (M.whiskerL c (Raw.R r (M.tensor a b₁) d₀)))
          (I (M.whiskerR (Raw.R r (M.tensor a b₁) c) d₀)) := by
      rw [← pl, ← pr, ← H_V_distrib_any, pl, pl, pr, pr, L_vcomp_inv_hom, R_vcomp_inv_hom]
    rw [← pv_assoc (H (pack (M.whiskerL2 c (e (M.tensor a b₁) d₀).inv)) _), hcan]
    have hmid : V (H (pack (M.whiskerL2 c (b.first a b₁ d₀).hom))
          (pack (M.whiskerR2 (b.first a b₁ c).hom d₀)))
        (H (I (M.whiskerL c (Raw.R r (M.tensor a b₁) d₀)))
          (I (M.whiskerR (Raw.R r (M.tensor a b₁) c) d₀))) =
        H (L c (pack (b.first a b₁ d₀).hom)) (Rop d₀ (pack (b.first a b₁ c).hom)) := by
      rw [← H_V_distrib_any, V_I_right, V_I_right, pl, pr]
    rw [← pv_assoc (H (pack (M.whiskerL2 c (b.first a b₁ d₀).hom)) _), hmid, pv_assoc, pl, pr, pl, pr]
  rw [hLHS_bot, ← pv_assoc, hLHS_top, pv_assoc, ← pv_assoc (H (I _) _), h.hex_mixed a b₁ c d₀, hRHS]

/-- **Transport of B4 (`yang_baxter`)** across unit normalization. -/
theorem norm_yang_baxter {b : SplitCells r} (h : CoherentSplits r b) (a b₁ c : M.Obj) :
    V (H (I (M.whiskerL c (Raw.R (normal d r u) a b₁)))
        (pack ((normalize d r u b).first a b₁ c).hom))
      (V (pack (Raw.m₁ (normal d r u) (Raw.R (normal d r u) a b₁) c).hom)
        (H (pack ((normalize d r u b).first b₁ a c).inv)
          (I (M.whiskerR (Raw.R (normal d r u) a b₁) c)))) =
    V (H (pack ((normalize d r u b).second a c b₁).hom)
        (I (M.whiskerL a (Raw.R (normal d r u) b₁ c))))
      (V (pack (Raw.m₂ (normal d r u) a (Raw.R (normal d r u) b₁ c)).inv)
        (H (I (M.whiskerR (Raw.R (normal d r u) b₁ c) a))
          (pack ((normalize d r u b).second a b₁ c).inv))) := by
  let e := ePick d r u
  let cf1 := (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e a b₁ c).hom
  let cf2i := (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e b₁ a c).inv
  let cs1 := (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e a c b₁).hom
  let cs2i := (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e a b₁ c).inv
  have hcf1 : pack cf1 = H (Rop b₁ (pack (e a c).hom)) (L a (pack (e b₁ c).hom)) :=
    pack_changeFirst d r u a b₁ c
  have hcf2i : pack cf2i = H (Rop a (pack (e b₁ c).inv)) (L b₁ (pack (e a c).inv)) := by
    unfold cf2i changeFirst; dsimp only [horizontal, ident, whiskerL, whiskerR]
    erw [ph, ph, ph, ph, H_eq_right, H_eq_left, ← ph_assoc, H_eq_left, pr, pl]
  have hcs1 : pack cs1 = H (L c (pack (e a b₁).hom)) (Rop b₁ (pack (e a c).hom)) :=
    pack_changeSecond d r u a c b₁
  have hcs2i : pack cs2i = H (L b₁ (pack (e a c).inv)) (Rop c (pack (e a b₁).inv)) := by
    unfold cs2i changeSecond; dsimp only [horizontal, ident, whiskerL, whiskerR]
    erw [ph, ph, ph, ph, H_eq_right, H_eq_left, ← ph_assoc, H_eq_left, pl, pr]
  -- Naturality of `Raw.m₁ r` on `(e a b₁).hom`:
  have hnat1 : pack (Raw.m₁ r (Raw.R (normal d r u) a b₁) c).hom =
      V (H (L c (pack (e a b₁).hom)) (I (Raw.R r (M.tensor a b₁) c)))
        (V (pack (Raw.m₁ r (Raw.R r a b₁) c).hom)
          (H (I (Raw.R r (M.tensor b₁ a) c)) (Rop c (pack (e a b₁).inv)))) := by
    have hn := congrArg (pack (A := M)) (Raw.move₁_nat2 r (e a b₁).hom c)
    erw [pv, pv, ph, ph, pl, pr] at hn
    have hR : V (pack (Raw.m₁ r (Raw.R (normal d r u) a b₁) c).hom)
        (H (I (Raw.R r (M.tensor b₁ a) c)) (I (M.whiskerR (Raw.R (normal d r u) a b₁) c))) =
        pack (Raw.m₁ r (Raw.R (normal d r u) a b₁) c).hom := by
      rw [hh, V_I_right]
    have h2 := congrArg (fun P => V P (H (I (Raw.R r (M.tensor b₁ a) c)) (Rop c (pack (e a b₁).inv)))) hn
    rw [pv_assoc, pv_assoc] at h2
    erw [← pr, ← pr, ← H_V_right_any, pr, pr, R_vcomp_hom_inv, hR] at h2
    exact h2.symm
  -- Naturality of `(Raw.m₂ r).inv` on `(e b₁ c).hom`:
  have hnat2 : pack (Raw.m₂ r a (Raw.R (normal d r u) b₁ c)).inv =
      V (H (I (Raw.R r a (M.tensor c b₁))) (L a (pack (e b₁ c).hom)))
        (V (pack (Raw.m₂ r a (Raw.R r b₁ c)).inv)
          (H (Rop a (pack (e b₁ c).inv)) (I (Raw.R r a (M.tensor b₁ c))))) := by
    have hn := congrArg (pack (A := M)) (Raw.move₂_nat2 r a (e b₁ c).hom)
    erw [pv, pv, ph, ph, pr, pl] at hn
    have h1 := congrArg (fun P => V (pack (Raw.m₂ r a (Raw.R (normal d r u) b₁ c)).inv) P) hn
    rw [← pv_assoc (pack (Raw.m₂ r a (Raw.R (normal d r u) b₁ c)).inv) (pack (Raw.m₂ r a (Raw.R (normal d r u) b₁ c)).hom),
      pack_iso_inv_hom] at h1
    erw [← pl, H_I_vcomp_left, pl] at h1
    have h2 := congrArg (fun P => V P (pack (Raw.m₂ r a (Raw.R r b₁ c)).inv)) h1
    rw [pv_assoc, pv_assoc, pack_iso_hom_inv] at h2
    have hL : V (H (Rop a (pack (e b₁ c).hom)) (I (Raw.R r a (M.tensor b₁ c))))
        (I (M.comp₁ (M.whiskerR (Raw.R r b₁ c) a) (Raw.R r a (M.tensor b₁ c)))) =
        H (Rop a (pack (e b₁ c).hom)) (I (Raw.R r a (M.tensor b₁ c))) := by
      rw [← pr, H_vcomp_I_right, pr]
    erw [hL] at h2
    have h3 := congrArg (fun P => V P (H (Rop a (pack (e b₁ c).inv)) (I (Raw.R r a (M.tensor b₁ c))))) h2
    rw [pv_assoc, pv_assoc] at h3
    erw [← pr, ← pr, ← H_V_left_any, pr, pr, R_vcomp_hom_inv, hh, V_I_right] at h3
    exact h3
  -- Simplify LHS of B4:
  have hLHS :
      V (H (I (M.whiskerL c (Raw.R (normal d r u) a b₁)))
          (pack ((normalize d r u b).first a b₁ c).hom))
        (V (pack (Raw.m₁ (normal d r u) (Raw.R (normal d r u) a b₁) c).hom)
          (H (pack ((normalize d r u b).first b₁ a c).inv)
            (I (M.whiskerR (Raw.R (normal d r u) a b₁) c)))) =
      V (H (L c (pack (e a b₁).hom)) (pack cf1))
        (V (V (H (I (M.whiskerL c (Raw.R r a b₁))) (pack (b.first a b₁ c).hom))
              (V (pack (Raw.m₁ r (Raw.R r a b₁) c).hom)
                (H (pack (b.first b₁ a c).inv) (I (M.whiskerR (Raw.R r a b₁) c)))))
          (H (pack cf2i) (Rop c (pack (e a b₁).inv)))) := by
    rw [pack_normal_hex₁, pack_normal_m₁, pack_normal_hex₁_inv, ← hcf1, ← hcf2i]
    rw [← pv (b.first a b₁ c).hom, H_V_right_any, pv, H_V_right_any,
      ← pv (b.first b₁ a c).inv, H_V_left_any, pv, H_V_left_any]
    simp only [pv_assoc]
    -- Cancel `(e (a ⊗ b₁) c).inv` with `(e (a ⊗ b₁) c).hom`:
    have hc1 : V (H (I (M.whiskerL c (Raw.R (normal d r u) a b₁))) (pack (e (M.tensor a b₁) c).inv))
        (H (I (M.whiskerL c (Raw.R (normal d r u) a b₁))) (pack (e (M.tensor a b₁) c).hom)) =
        I (M.comp₁ (M.whiskerL c (Raw.R (normal d r u) a b₁)) (Raw.R r (M.tensor a b₁) c)) := by
      rw [← H_V_right_any, pack_iso_inv_hom, hh]
    rw [← pv_assoc (H (I _) (pack (e (M.tensor a b₁) c).inv)), hc1]
    -- Cancel `(e (b₁ ⊗ a) c).inv` with `(e (b₁ ⊗ a) c).hom`:
    have hc2 : V (H (pack (e (M.tensor b₁ a) c).inv) (I (M.whiskerR (Raw.R (normal d r u) a b₁) c)))
        (H (pack (e (M.tensor b₁ a) c).hom) (I (M.whiskerR (Raw.R (normal d r u) a b₁) c))) =
        I (M.comp₁ (Raw.R r (M.tensor b₁ a) c) (M.whiskerR (Raw.R (normal d r u) a b₁) c)) := by
      rw [← H_V_left_any, pack_iso_inv_hom, hh]
    rw [← pv_assoc (H (pack (e (M.tensor b₁ a) c).inv) _), hc2,
      ← pv_assoc (I (M.comp₁ (M.whiskerL c (Raw.R (normal d r u) a b₁)) (Raw.R r (M.tensor a b₁) c))),
      V_I_left,
      ← pv_assoc (I (M.comp₁ (Raw.R r (M.tensor b₁ a) c) (M.whiskerR (Raw.R (normal d r u) a b₁) c))),
      H_vcomp_I_left]
    -- Substitute `hnat1` and slide `L c (e a b₁).hom` up and `Rop c (e a b₁).inv` down!
    rw [hnat1]; simp only [pv_assoc]
    have hup1 : V (H (I (M.whiskerL c (Raw.R (normal d r u) a b₁))) (pack (b.first a b₁ c).hom))
        (H (L c (pack (e a b₁).hom)) (I (Raw.R r (M.tensor a b₁) c))) =
        V (H (L c (pack (e a b₁).hom)) (I (M.splitFirst (Raw.R r) a b₁ c)))
          (H (I (M.whiskerL c (Raw.R r a b₁))) (pack (b.first a b₁ c).hom)) := by
      rw [← pl, ← H_V_swap'_any, H_V_swap_any, pl]
    rw [← pv_assoc (H (I _) (pack (b.first a b₁ c).hom)), hup1, pv_assoc]
    have hup2 : V (H (I (M.whiskerL c (Raw.R (normal d r u) a b₁))) (pack cf1))
        (H (L c (pack (e a b₁).hom)) (I (M.splitFirst (Raw.R r) a b₁ c))) =
        H (L c (pack (e a b₁).hom)) (pack cf1) := by
      rw [← pl, ← H_V_swap'_any, pl]
    rw [← pv_assoc (H (I _) (pack cf1)), hup2]
    have hdn1 : V (H (I (Raw.R r (M.tensor b₁ a) c)) (Rop c (pack (e a b₁).inv)))
        (H (pack (b.first b₁ a c).inv) (I (M.whiskerR (Raw.R (normal d r u) a b₁) c))) =
        V (H (pack (b.first b₁ a c).inv) (I (M.whiskerR (Raw.R r a b₁) c)))
          (H (I (M.splitFirst (Raw.R r) b₁ a c)) (Rop c (pack (e a b₁).inv))) := by
      rw [← pr, ← H_V_swap'_any, H_V_swap_any, pr]
    have hdn2 : V (H (I (M.splitFirst (Raw.R r) b₁ a c)) (Rop c (pack (e a b₁).inv)))
        (H (pack cf2i) (I (M.whiskerR (Raw.R (normal d r u) a b₁) c))) =
        H (pack cf2i) (Rop c (pack (e a b₁).inv)) := by
      rw [← pr, ← H_V_swap'_any, pr]
    rw [← pv_assoc (H (I (Raw.R r (M.tensor b₁ a) c)) (Rop c (pack (e a b₁).inv))),
      hdn1, pv_assoc, hdn2]
  -- Simplify RHS of B4 symmetrically:
  have hRHS :
      V (H (pack ((normalize d r u b).second a c b₁).hom)
          (I (M.whiskerL a (Raw.R (normal d r u) b₁ c))))
        (V (pack (Raw.m₂ (normal d r u) a (Raw.R (normal d r u) b₁ c)).inv)
          (H (I (M.whiskerR (Raw.R (normal d r u) b₁ c) a))
            (pack ((normalize d r u b).second a b₁ c).inv))) =
      V (H (pack cs1) (L a (pack (e b₁ c).hom)))
        (V (V (H (pack (b.second a c b₁).hom) (I (M.whiskerL a (Raw.R r b₁ c))))
              (V (pack (Raw.m₂ r a (Raw.R r b₁ c)).inv)
                (H (I (M.whiskerR (Raw.R r b₁ c) a)) (pack (b.second a b₁ c).inv))))
          (H (Rop a (pack (e b₁ c).inv)) (pack cs2i))) := by
    rw [pack_normal_hex₂, pack_normal_m₂_inv, pack_normal_hex₂_inv, ← hcs1, ← hcs2i]
    rw [← pv (b.second a c b₁).hom, H_V_left_any, pv, H_V_left_any,
      ← pv (b.second a b₁ c).inv, H_V_right_any, pv, H_V_right_any]
    simp only [pv_assoc]
    have hc1 : V (H (pack (e a (M.tensor c b₁)).inv) (I (M.whiskerL a (Raw.R (normal d r u) b₁ c))))
        (H (pack (e a (M.tensor c b₁)).hom) (I (M.whiskerL a (Raw.R (normal d r u) b₁ c)))) =
        I (M.comp₁ (Raw.R r a (M.tensor c b₁)) (M.whiskerL a (Raw.R (normal d r u) b₁ c))) := by
      rw [← H_V_left_any, pack_iso_inv_hom, hh]
    rw [← pv_assoc (H (pack (e a (M.tensor c b₁)).inv) _), hc1]
    have hc2 : V (H (I (M.whiskerR (Raw.R (normal d r u) b₁ c) a)) (pack (e a (M.tensor b₁ c)).inv))
        (H (I (M.whiskerR (Raw.R (normal d r u) b₁ c) a)) (pack (e a (M.tensor b₁ c)).hom)) =
        I (M.comp₁ (M.whiskerR (Raw.R (normal d r u) b₁ c) a) (Raw.R r a (M.tensor b₁ c))) := by
      rw [← H_V_right_any, pack_iso_inv_hom, hh]
    rw [← pv_assoc (H (I _) (pack (e a (M.tensor b₁ c)).inv)), hc2,
      ← pv_assoc (I (M.comp₁ (Raw.R r a (M.tensor c b₁)) (M.whiskerL a (Raw.R (normal d r u) b₁ c)))),
      V_I_left,
      ← pv_assoc (I (M.comp₁ (M.whiskerR (Raw.R (normal d r u) b₁ c) a) (Raw.R r a (M.tensor b₁ c)))),
      H_I_vcomp_left]
    rw [hnat2]; simp only [pv_assoc]
    have hup1 : V (H (pack (b.second a c b₁).hom) (I (M.whiskerL a (Raw.R (normal d r u) b₁ c))))
        (H (I (Raw.R r a (M.tensor c b₁))) (L a (pack (e b₁ c).hom))) =
        V (H (I (M.splitSecond (Raw.R r) a c b₁)) (L a (pack (e b₁ c).hom)))
          (H (pack (b.second a c b₁).hom) (I (M.whiskerL a (Raw.R r b₁ c)))) := by
      rw [← pl, ← H_V_swap_any, H_V_swap'_any, pl]
    rw [← pv_assoc (H (pack (b.second a c b₁).hom) _), hup1, pv_assoc]
    have hup2 : V (H (pack cs1) (I (M.whiskerL a (Raw.R (normal d r u) b₁ c))))
        (H (I (M.splitSecond (Raw.R r) a c b₁)) (L a (pack (e b₁ c).hom))) =
        H (pack cs1) (L a (pack (e b₁ c).hom)) := by
      rw [← pl, ← H_V_swap_any, pl]
    rw [← pv_assoc (H (pack cs1) _), hup2]
    have hdn1 : V (H (Rop a (pack (e b₁ c).inv)) (I (Raw.R r a (M.tensor b₁ c))))
        (H (I (M.whiskerR (Raw.R (normal d r u) b₁ c) a)) (pack (b.second a b₁ c).inv)) =
        V (H (I (M.whiskerR (Raw.R r b₁ c) a)) (pack (b.second a b₁ c).inv))
          (H (Rop a (pack (e b₁ c).inv)) (I (M.splitSecond (Raw.R r) a b₁ c))) := by
      rw [← pr, ← H_V_swap_any, H_V_swap'_any, pr]
    have hdn2 : V (H (Rop a (pack (e b₁ c).inv)) (I (M.splitSecond (Raw.R r) a b₁ c)))
        (H (I (M.whiskerR (Raw.R (normal d r u) b₁ c) a)) (pack cs2i)) =
        H (Rop a (pack (e b₁ c).inv)) (pack cs2i) := by
      rw [← pr, ← H_V_swap_any, pr]
    rw [← pv_assoc (H (Rop a (pack (e b₁ c).inv)) (I (Raw.R r a (M.tensor b₁ c)))),
      hdn1, pv_assoc, hdn2]
  rw [hLHS, hRHS, h.yang_baxter a b₁ c, hcf1, hcs1, hcf2i, hcs2i, ph_assoc, ph_assoc]

/-- **Transport of `hex₁_nat₁`** across unit normalization. -/
theorem norm_hex₁_nat₁ {b : SplitCells r} (h : CoherentSplits r b)
    {x x' : M.Obj} (f : M.Hom x x') (y z : M.Obj) :
    V (H (I (M.whiskerL z (M.whiskerR f y))) (pack ((normalize d r u b).first x y z).hom))
      (pack (Raw.m₁ (normal d r u) (M.whiskerR f y) z).hom) =
    V (H (Rop y (pack (Raw.m₁ (normal d r u) f z).hom)) (I (M.whiskerL x (Raw.R (normal d r u) y z))))
      (V (H (I (M.whiskerR (Raw.R (normal d r u) x' z) y))
          (pack (M.G.interInv f (Raw.R (normal d r u) y z))))
        (H (pack ((normalize d r u b).first x' y z).hom) (I (M.whiskerR (M.whiskerR f y) z)))) := by
  let e := ePick d r u
  let cf1 := (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e x y z).hom
  let cf2 := (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e x' y z).hom
  have hcf1 : pack cf1 = H (Rop y (pack (e x z).hom)) (L x (pack (e y z).hom)) :=
    pack_changeFirst d r u x y z
  have hcf2 : pack cf2 = H (Rop y (pack (e x' z).hom)) (L x' (pack (e y z).hom)) :=
    pack_changeFirst d r u x' y z
  have hLHS :
      V (H (I (M.whiskerL z (M.whiskerR f y))) (pack ((normalize d r u b).first x y z).hom))
        (pack (Raw.m₁ (normal d r u) (M.whiskerR f y) z).hom) =
      V (H (I (M.whiskerL z (M.whiskerR f y))) (pack cf1))
        (V (V (H (I (M.whiskerL z (M.whiskerR f y))) (pack (b.first x y z).hom))
              (pack (Raw.m₁ r (M.whiskerR f y) z).hom))
          (H (pack (e (M.tensor x' y) z).inv) (I (M.whiskerR (M.whiskerR f y) z)))) := by
    rw [pack_normal_hex₁, pack_normal_m₁, ← hcf1, ← pv (b.first x y z).hom,
      H_V_right_any, pv, H_V_right_any]
    simp only [pv_assoc]
    have hc : V (H (I (M.whiskerL z (M.whiskerR f y))) (pack (e (M.tensor x y) z).inv))
        (H (I (M.whiskerL z (M.whiskerR f y))) (pack (e (M.tensor x y) z).hom)) =
        I (M.comp₁ (M.whiskerL z (M.whiskerR f y)) (Raw.R r (M.tensor x y) z)) := by
      rw [← H_V_right_any, pack_iso_inv_hom, hh]
    rw [← pv_assoc (H (I _) (pack (e (M.tensor x y) z).inv)), hc,
      ← pv_assoc (I _), V_I_left]
  have hRHS :
      V (H (Rop y (pack (Raw.m₁ (normal d r u) f z).hom)) (I (M.whiskerL x (Raw.R (normal d r u) y z))))
        (V (H (I (M.whiskerR (Raw.R (normal d r u) x' z) y))
            (pack (M.G.interInv f (Raw.R (normal d r u) y z))))
          (H (pack ((normalize d r u b).first x' y z).hom) (I (M.whiskerR (M.whiskerR f y) z)))) =
      V (H (I (M.whiskerL z (M.whiskerR f y))) (pack cf1))
        (V (V (H (Rop y (pack (Raw.m₁ r f z).hom)) (I (M.whiskerL x (Raw.R r y z))))
              (V (H (I (M.whiskerR (Raw.R r x' z) y)) (pack (M.G.interInv f (Raw.R r y z))))
                (H (pack (b.first x' y z).hom) (I (M.whiskerR (M.whiskerR f y) z)))))
          (H (pack (e (M.tensor x' y) z).inv) (I (M.whiskerR (M.whiskerR f y) z)))) := by
    rw [pack_normal_m₁, pack_normal_hex₁, ← hcf2]
    -- Unpack `Rop y` over `pack_normal_m₁`:
    have hm1R : Rop y (V (H (I (M.whiskerL z f)) (pack (e x z).hom))
        (V (pack (Raw.m₁ r f z).hom) (H (pack (e x' z).inv) (I (M.whiskerR f z))))) =
        V (H (I (M.whiskerR (M.whiskerL z f) y)) (Rop y (pack (e x z).hom)))
          (V (Rop y (pack (Raw.m₁ r f z).hom)) (H (Rop y (pack (e x' z).inv)) (I (M.whiskerR (M.whiskerR f z) y)))) := by
      rw [← ph (M.id₂ (M.whiskerL z f)) (e x z).hom, ← ph (e x' z).inv (M.id₂ (M.whiskerR f z)),
        ← pv (Raw.m₁ r f z).hom, R_vcomp, pv, R_vcomp, ph, ph, R_hcomp, R_hcomp, R_I, R_I]
    rw [hm1R]
    -- Distribute `H _ (I (x ◁ R' y z))` over `V`:
    have hDist1 : H (V (H (I (M.whiskerR (M.whiskerL z f) y)) (Rop y (pack (e x z).hom)))
          (V (Rop y (pack (Raw.m₁ r f z).hom)) (H (Rop y (pack (e x' z).inv)) (I (M.whiskerR (M.whiskerR f z) y)))))
        (I (M.whiskerL x (Raw.R (normal d r u) y z))) =
        V (H (H (I (M.whiskerR (M.whiskerL z f) y)) (Rop y (pack (e x z).hom)))
            (I (M.whiskerL x (Raw.R (normal d r u) y z))))
          (V (H (Rop y (pack (Raw.m₁ r f z).hom)) (I (M.whiskerL x (Raw.R (normal d r u) y z))))
            (H (H (Rop y (pack (e x' z).inv)) (I (M.whiskerR (M.whiskerR f z) y)))
              (I (M.whiskerL x (Raw.R (normal d r u) y z))))) := by
      have ha : H (I (M.whiskerR (M.whiskerL z f) y)) (Rop y (pack (e x z).hom)) =
          pack (M.whiskerR2 (M.hcomp (M.id₂ (M.whiskerL z f)) (e x z).hom) y) := by
        rw [pr, ph, R_hcomp, R_I]
      have hb : V (Rop y (pack (Raw.m₁ r f z).hom))
          (H (Rop y (pack (e x' z).inv)) (I (M.whiskerR (M.whiskerR f z) y))) =
          pack (M.whiskerR2 (M.vcomp (Raw.m₁ r f z).hom (M.hcomp (e x' z).inv (M.id₂ (M.whiskerR f z)))) y) := by
        rw [pr, pv, R_vcomp, ph, R_hcomp, R_I]
      have hc : H (Rop y (pack (e x' z).inv)) (I (M.whiskerR (M.whiskerR f z) y)) =
          pack (M.whiskerR2 (M.hcomp (e x' z).inv (M.id₂ (M.whiskerR f z))) y) := by
        rw [pr, ph, R_hcomp, R_I]
      rw [ha, hb, H_V_left_any, ← ha, ← hb, ← pr (Raw.m₁ r f z).hom y, hc, H_V_left_any, pr, ← hc]
    rw [hDist1, ← pv (b.first x' y z).hom, H_V_left_any, pv, H_V_left_any]
    simp only [pv_assoc]
    -- Slide `cf2 = H (Rop y (e x' z)) (L x' (e y z))` UP past `interInv f (R' y z)`!
    have hslide_inter :
        V (H (I (M.whiskerR (Raw.R (normal d r u) x' z) y)) (pack (M.G.interInv f (Raw.R (normal d r u) y z))))
          (H (pack cf2) (I (M.whiskerR (M.whiskerR f y) z))) =
        V (H (Rop y (pack (e x' z).hom)) (H (I (M.whiskerR f (M.tensor z y))) (L x (pack (e y z).hom))))
          (H (I (M.whiskerR (Raw.R r x' z) y)) (pack (M.G.interInv f (Raw.R r y z)))) := by
      rw [hcf2, ph_assoc, I_whiskerR_comp f y z]
      have hint : V (pack (M.G.interInv f (Raw.R (normal d r u) y z)))
          (H (L x' (pack (e y z).hom)) (I (M.whiskerR f (M.tensor y z)))) =
          V (H (I (M.whiskerR f (M.tensor z y))) (L x (pack (e y z).hom)))
            (pack (M.G.interInv f (Raw.R r y z))) := by
        have hn := (pack_interInv_nat (M.id₂ f) (e y z).hom).symm
        rw [R_I, R_I] at hn; exact hn
      rw [← pl x' (e y z).hom, ← pl x (e y z).hom] at hint ⊢
      rw [← ph (M.whiskerL2 x' (e y z).hom) (M.id₂ (M.whiskerR f (M.tensor y z))),
        ← ph (M.id₂ (M.whiskerR f (M.tensor z y))) (M.whiskerL2 x (e y z).hom)] at hint ⊢
      rw [← pr (e x' z).hom y, ← H_V_distrib_any, V_I_left, hint, ← H_V_distrib_any, V_I_right]
    rw [← pv_assoc (H (I (M.whiskerR (Raw.R (normal d r u) x' z) y)) _), hslide_inter, pv_assoc]
    -- Now cancel `Rop y (e x' z).inv` with `Rop y (e x' z).hom`!
    have hcan_x' :
        V (H (H (Rop y (pack (e x' z).inv)) (I (M.whiskerR (M.whiskerR f z) y)))
            (I (M.whiskerL x (Raw.R (normal d r u) y z))))
          (H (Rop y (pack (e x' z).hom)) (H (I (M.whiskerR f (M.tensor z y))) (L x (pack (e y z).hom)))) =
        H (I (M.whiskerR (Raw.R r x' z) y)) (H (I (M.whiskerR f (M.tensor z y))) (L x (pack (e y z).hom))) := by
      rw [ph_assoc, I_whiskerR_comp f z y, ← pr (e x' z).inv y, ← pr (e x' z).hom y,
        ← pl x (e y z).hom, ← H_V_distrib3, pr, pr, R_vcomp_inv_hom, V_I_left, V_I_left]
    rw [← pv_assoc (H (H (Rop y (pack (e x' z).inv)) _) _), hcan_x']
    -- Slide `L x (e y z).hom` up past `Rop y (m₁ r f z)` and `H (I ((z ◁ f) ▷ y)) (Rop y (e x z))`!
    have hup1 :
        V (H (Rop y (pack (Raw.m₁ r f z).hom)) (I (M.whiskerL x (Raw.R (normal d r u) y z))))
          (H (I (M.whiskerR (Raw.R r x' z) y)) (H (I (M.whiskerR f (M.tensor z y))) (L x (pack (e y z).hom)))) =
        V (H (I (M.whiskerR (M.comp₁ (M.whiskerL z f) (Raw.R r x z)) y)) (L x (pack (e y z).hom)))
          (H (Rop y (pack (Raw.m₁ r f z).hom)) (I (M.whiskerL x (Raw.R r y z)))) := by
      rw [← ph_assoc, ← I_whiskerR_comp f z y, ← R_I (Raw.R r x' z) y, ← R_I (M.whiskerR f z) y,
        ← R_hcomp, hh, R_I, ← pl, ← pr, ← H_V_swap_any, H_V_swap'_any, pr, pl]
    rw [← pv_assoc (H (Rop y (pack (Raw.m₁ r f z).hom)) _), hup1, pv_assoc]
    have hup2 :
        V (H (H (I (M.whiskerR (M.whiskerL z f) y)) (Rop y (pack (e x z).hom)))
            (I (M.whiskerL x (Raw.R (normal d r u) y z))))
          (H (I (M.whiskerR (M.comp₁ (M.whiskerL z f) (Raw.R r x z)) y)) (L x (pack (e y z).hom))) =
        H (I (M.whiskerL z (M.whiskerR f y))) (pack cf1) := by
      rw [hcf1, ph_assoc, I_whisker_mid z f y, ← pr (e x z).hom y, ← pl x (e y z).hom]
      have hcomp : I (M.whiskerR (M.comp₁ (M.whiskerL z f) (Raw.R r x z)) y) =
          H (I (M.whiskerL z (M.whiskerR f y))) (I (M.whiskerR (Raw.R r x z) y)) := by
        rw [← I_whisker_mid z f y, ← R_I (M.comp₁ _ _) y, ← hh, R_hcomp, R_I, R_I]
      rw [hcomp, ph_assoc, ← H_V_distrib3, V_I_left, V_I_right, V_I_left, pr, pl]
    rw [← pv_assoc (H (H (I (M.whiskerR (M.whiskerL z f) y)) _) _), hup2]
  rw [hLHS, hRHS, h.hex₁_nat₁ f y z]

/-- **Transport of `hex₁_nat₂`** across unit normalization. -/
theorem norm_hex₁_nat₂ {b : SplitCells r} (h : CoherentSplits r b)
    (x : M.Obj) {y y' : M.Obj} (g : M.Hom y y') (z : M.Obj) :
    V (H (I (M.whiskerL z (M.whiskerL x g))) (pack ((normalize d r u b).first x y z).hom))
      (pack (Raw.m₁ (normal d r u) (M.whiskerL x g) z).hom) =
    V (H (pack (M.inter (Raw.R (normal d r u) x z) g)) (I (M.whiskerL x (Raw.R (normal d r u) y z))))
      (V (H (I (M.whiskerR (Raw.R (normal d r u) x z) y')) (L x (pack (Raw.m₁ (normal d r u) g z).hom)))
        (H (pack ((normalize d r u b).first x y' z).hom) (I (M.whiskerR (M.whiskerL x g) z)))) := by
  let e := ePick d r u
  let cf1 := (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e x y z).hom
  let cf2 := (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e x y' z).hom
  have hcf1 : pack cf1 = H (Rop y (pack (e x z).hom)) (L x (pack (e y z).hom)) :=
    pack_changeFirst d r u x y z
  have hcf2 : pack cf2 = H (Rop y' (pack (e x z).hom)) (L x (pack (e y' z).hom)) :=
    pack_changeFirst d r u x y' z
  have hLHS :
      V (H (I (M.whiskerL z (M.whiskerL x g))) (pack ((normalize d r u b).first x y z).hom))
        (pack (Raw.m₁ (normal d r u) (M.whiskerL x g) z).hom) =
      V (H (I (M.whiskerL z (M.whiskerL x g))) (pack cf1))
        (V (V (H (I (M.whiskerL z (M.whiskerL x g))) (pack (b.first x y z).hom))
              (pack (Raw.m₁ r (M.whiskerL x g) z).hom))
          (H (pack (e (M.tensor x y') z).inv) (I (M.whiskerR (M.whiskerL x g) z)))) := by
    rw [pack_normal_hex₁, pack_normal_m₁, ← hcf1, ← pv (b.first x y z).hom,
      H_V_right_any, pv, H_V_right_any]
    simp only [pv_assoc]
    have hc : V (H (I (M.whiskerL z (M.whiskerL x g))) (pack (e (M.tensor x y) z).inv))
        (H (I (M.whiskerL z (M.whiskerL x g))) (pack (e (M.tensor x y) z).hom)) =
        I (M.comp₁ (M.whiskerL z (M.whiskerL x g)) (Raw.R r (M.tensor x y) z)) := by
      rw [← H_V_right_any, pack_iso_inv_hom, hh]
    rw [← pv_assoc (H (I _) (pack (e (M.tensor x y) z).inv)), hc,
      ← pv_assoc (I _), V_I_left]
  have hRHS :
      V (H (pack (M.inter (Raw.R (normal d r u) x z) g)) (I (M.whiskerL x (Raw.R (normal d r u) y z))))
        (V (H (I (M.whiskerR (Raw.R (normal d r u) x z) y')) (L x (pack (Raw.m₁ (normal d r u) g z).hom)))
          (H (pack ((normalize d r u b).first x y' z).hom) (I (M.whiskerR (M.whiskerL x g) z)))) =
      V (H (I (M.whiskerL z (M.whiskerL x g))) (pack cf1))
        (V (V (H (pack (M.inter (Raw.R r x z) g)) (I (M.whiskerL x (Raw.R r y z))))
              (V (H (I (M.whiskerR (Raw.R r x z) y')) (L x (pack (Raw.m₁ r g z).hom)))
                (H (pack (b.first x y' z).hom) (I (M.whiskerR (M.whiskerL x g) z)))))
          (H (pack (e (M.tensor x y') z).inv) (I (M.whiskerR (M.whiskerL x g) z)))) := by
    rw [pack_normal_m₁, pack_normal_hex₁, ← hcf2]
    have hm1L : L x (V (H (I (M.whiskerL z g)) (pack (e y z).hom))
        (V (pack (Raw.m₁ r g z).hom) (H (pack (e y' z).inv) (I (M.whiskerR g z))))) =
        V (H (I (M.whiskerL x (M.whiskerL z g))) (L x (pack (e y z).hom)))
          (V (L x (pack (Raw.m₁ r g z).hom)) (H (L x (pack (e y' z).inv)) (I (M.whiskerL x (M.whiskerR g z))))) := by
      rw [← ph (M.id₂ (M.whiskerL z g)) (e y z).hom, ← ph (e y' z).inv (M.id₂ (M.whiskerR g z)),
        ← pv (Raw.m₁ r g z).hom, L_vcomp, pv, L_vcomp, ph, ph, L_hcomp, L_hcomp, L_I, L_I]
    rw [hm1L]
    have hDist1 : H (I (M.whiskerR (Raw.R (normal d r u) x z) y'))
        (V (H (I (M.whiskerL x (M.whiskerL z g))) (L x (pack (e y z).hom)))
          (V (L x (pack (Raw.m₁ r g z).hom)) (H (L x (pack (e y' z).inv)) (I (M.whiskerL x (M.whiskerR g z)))))) =
        V (H (I (M.whiskerR (Raw.R (normal d r u) x z) y'))
            (H (I (M.whiskerL x (M.whiskerL z g))) (L x (pack (e y z).hom))))
          (V (H (I (M.whiskerR (Raw.R (normal d r u) x z) y')) (L x (pack (Raw.m₁ r g z).hom)))
            (H (I (M.whiskerR (Raw.R (normal d r u) x z) y'))
              (H (L x (pack (e y' z).inv)) (I (M.whiskerL x (M.whiskerR g z)))))) := by
      have ha : H (I (M.whiskerL x (M.whiskerL z g))) (L x (pack (e y z).hom)) =
          pack (M.whiskerL2 x (M.hcomp (M.id₂ (M.whiskerL z g)) (e y z).hom)) := by
        rw [pl, ph, L_hcomp, L_I]
      have hb : V (L x (pack (Raw.m₁ r g z).hom))
          (H (L x (pack (e y' z).inv)) (I (M.whiskerL x (M.whiskerR g z)))) =
          pack (M.whiskerL2 x (M.vcomp (Raw.m₁ r g z).hom (M.hcomp (e y' z).inv (M.id₂ (M.whiskerR g z))))) := by
        rw [pl, pv, L_vcomp, ph, L_hcomp, L_I]
      have hc : H (L x (pack (e y' z).inv)) (I (M.whiskerL x (M.whiskerR g z))) =
          pack (M.whiskerL2 x (M.hcomp (e y' z).inv (M.id₂ (M.whiskerR g z)))) := by
        rw [pl, ph, L_hcomp, L_I]
      rw [ha, hb, H_V_right_any, ← ha, ← hb, ← pl x (Raw.m₁ r g z).hom, hc, H_V_right_any, pl, ← hc]
    rw [hDist1, ← pv (b.first x y' z).hom, H_V_left_any, pv, H_V_left_any]
    simp only [pv_assoc]
    -- Cancel `L x (e y' z).inv` with `cf2 = H (Rop y' (e x z)) (L x (e y' z))`!
    have hcan_y' :
        V (H (I (M.whiskerR (Raw.R (normal d r u) x z) y'))
            (H (L x (pack (e y' z).inv)) (I (M.whiskerL x (M.whiskerR g z)))))
          (H (pack cf2) (I (M.whiskerR (M.whiskerL x g) z))) =
        H (Rop y' (pack (e x z).hom))
          (H (I (M.whiskerL x (Raw.R r y' z))) (I (M.whiskerL x (M.whiskerR g z)))) := by
      rw [hcf2, ph_assoc, I_whisker_mid x g z, ← pr (e x z).hom y', ← pl x (e y' z).inv,
        ← pl x (e y' z).hom, ← H_V_distrib3, V_I_left, pl, pl, L_vcomp_inv_hom, V_I_left, pr]
    rw [← pv_assoc (H (I (M.whiskerR (Raw.R (normal d r u) x z) y'))
        (H (L x (pack (e y' z).inv)) _)), hcan_y']
    -- Slide `Rop y' (e x z).hom` up past `L x (m₁ r g z)` and `H (I (x ◁ (z ◁ g))) (L x (e y z))`:
    have hup1 :
        V (H (I (M.whiskerR (Raw.R (normal d r u) x z) y')) (L x (pack (Raw.m₁ r g z).hom)))
          (H (Rop y' (pack (e x z).hom))
            (H (I (M.whiskerL x (Raw.R r y' z))) (I (M.whiskerL x (M.whiskerR g z))))) =
        V (H (Rop y' (pack (e x z).hom)) (I (M.whiskerL x (M.comp₁ (M.whiskerL z g) (Raw.R r y z)))))
          (H (I (M.whiskerR (Raw.R r x z) y')) (L x (pack (Raw.m₁ r g z).hom))) := by
      have hcomp : H (I (M.whiskerL x (Raw.R r y' z))) (I (M.whiskerL x (M.whiskerR g z))) =
          I (M.whiskerL x (M.comp₁ (Raw.R r y' z) (M.whiskerR g z))) := by
        rw [← L_I, ← L_I, ← L_I, ← hh, L_hcomp]
      rw [hcomp, ← pr, ← pl, ← H_V_swap'_any, H_V_swap_any, pr, pl]
    rw [← pv_assoc (H (I (M.whiskerR (Raw.R (normal d r u) x z) y')) (L x (pack (Raw.m₁ r g z).hom))),
      hup1, pv_assoc]
    have hup2 :
        V (H (I (M.whiskerR (Raw.R (normal d r u) x z) y'))
            (H (I (M.whiskerL x (M.whiskerL z g))) (L x (pack (e y z).hom))))
          (H (Rop y' (pack (e x z).hom)) (I (M.whiskerL x (M.comp₁ (M.whiskerL z g) (Raw.R r y z))))) =
        H (Rop y' (pack (e x z).hom))
          (H (I (M.whiskerL x (M.whiskerL z g))) (L x (pack (e y z).hom))) := by
      have hcomp : I (M.whiskerL x (M.comp₁ (M.whiskerL z g) (Raw.R r y z))) =
          H (I (M.whiskerL x (M.whiskerL z g))) (I (M.whiskerL x (Raw.R r y z))) := by
        rw [← L_I x (M.comp₁ _ _), ← hh, L_hcomp, L_I, L_I]
      rw [hcomp, ← pr (e x z).hom y', ← pl x (e y z).hom, ← H_V_distrib3, V_I_left, V_I_left, V_I_right, pr, pl]
    rw [← pv_assoc (H (I (M.whiskerR (Raw.R (normal d r u) x z) y'))
        (H (I (M.whiskerL x (M.whiskerL z g))) _)), hup2]
    -- Finally slide `Rop y' (e x z)` and `L x (e y z)` through `inter (R' x z) g`!
    have htop :
        V (H (pack (M.inter (Raw.R (normal d r u) x z) g)) (I (M.whiskerL x (Raw.R (normal d r u) y z))))
          (H (Rop y' (pack (e x z).hom))
            (H (I (M.whiskerL x (M.whiskerL z g))) (L x (pack (e y z).hom)))) =
        V (H (I (M.whiskerL z (M.whiskerL x g))) (pack cf1))
          (H (pack (M.inter (Raw.R r x z) g)) (I (M.whiskerL x (Raw.R r y z)))) := by
      have hint : V (pack (M.inter (Raw.R (normal d r u) x z) g))
          (H (Rop y' (pack (e x z).hom)) (I (M.whiskerL (M.tensor x z) g))) =
          V (H (I (M.whiskerL (M.tensor z x) g)) (Rop y (pack (e x z).hom)))
            (pack (M.inter (Raw.R r x z) g)) := by
        have hn := (pack_inter_nat (e x z).hom (M.id₂ g)).symm
        rw [L_I, L_I] at hn; exact hn
      rw [hcf1, ← ph_assoc, ← ph_assoc, I_whiskerL_comp z x g, I_whiskerL_comp x z g]
      rw [← pr (e x z).hom y', ← pr (e x z).hom y] at hint ⊢
      rw [← ph (M.whiskerR2 (e x z).hom y') (M.id₂ (M.whiskerL (M.tensor x z) g)),
        ← ph (M.id₂ (M.whiskerL (M.tensor z x) g)) (M.whiskerR2 (e x z).hom y)] at hint ⊢
      rw [← pl x (e y z).hom, ← H_V_distrib_any, V_I_left, hint, ← H_V_distrib_any, V_I_right]
    rw [← pv_assoc (H (pack (M.inter _ g)) _), htop, pv_assoc]
  rw [hLHS, hRHS, h.hex₁_nat₂ x g z]

/-- **Transport of `hex₁_nat₃`** across unit normalization. -/
theorem norm_hex₁_nat₃ {b : SplitCells r} (h : CoherentSplits r b)
    (x y : M.Obj) {z z' : M.Obj} (k : M.Hom z z') :
    V (H (I (M.whiskerR k (M.tensor x y))) (pack ((normalize d r u b).first x y z).hom))
      (pack (Raw.m₂ (normal d r u) (M.tensor x y) k).hom) =
    V (H (Rop y (pack (Raw.m₂ (normal d r u) x k).hom)) (I (M.whiskerL x (Raw.R (normal d r u) y z))))
      (V (H (I (M.whiskerR (Raw.R (normal d r u) x z') y)) (L x (pack (Raw.m₂ (normal d r u) y k).hom)))
        (H (pack ((normalize d r u b).first x y z').hom) (I (M.whiskerL (M.tensor x y) k)))) := by
  let e := ePick d r u
  let cf1 := (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e x y z).hom
  let cf2 := (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e x y z').hom
  have hcf1 : pack cf1 = H (Rop y (pack (e x z).hom)) (L x (pack (e y z).hom)) :=
    pack_changeFirst d r u x y z
  have hcf2 : pack cf2 = H (Rop y (pack (e x z').hom)) (L x (pack (e y z').hom)) :=
    pack_changeFirst d r u x y z'
  have hLHS :
      V (H (I (M.whiskerR k (M.tensor x y))) (pack ((normalize d r u b).first x y z).hom))
        (pack (Raw.m₂ (normal d r u) (M.tensor x y) k).hom) =
      V (H (I (M.whiskerR k (M.tensor x y))) (pack cf1))
        (V (V (H (I (M.whiskerR k (M.tensor x y))) (pack (b.first x y z).hom))
              (pack (Raw.m₂ r (M.tensor x y) k).hom))
          (H (pack (e (M.tensor x y) z').inv) (I (M.whiskerL (M.tensor x y) k)))) := by
    rw [pack_normal_hex₁, pack_normal_m₂, ← hcf1, ← pv (b.first x y z).hom,
      H_V_right_any, pv, H_V_right_any]
    simp only [pv_assoc]
    have hc : V (H (I (M.whiskerR k (M.tensor x y))) (pack (e (M.tensor x y) z).inv))
        (H (I (M.whiskerR k (M.tensor x y))) (pack (e (M.tensor x y) z).hom)) =
        I (M.comp₁ (M.whiskerR k (M.tensor x y)) (Raw.R r (M.tensor x y) z)) := by
      rw [← H_V_right_any, pack_iso_inv_hom, hh]
    rw [← pv_assoc (H (I _) (pack (e (M.tensor x y) z).inv)), hc,
      ← pv_assoc (I _), V_I_left]
  have hRHS :
      V (H (Rop y (pack (Raw.m₂ (normal d r u) x k).hom)) (I (M.whiskerL x (Raw.R (normal d r u) y z))))
        (V (H (I (M.whiskerR (Raw.R (normal d r u) x z') y)) (L x (pack (Raw.m₂ (normal d r u) y k).hom)))
          (H (pack ((normalize d r u b).first x y z').hom) (I (M.whiskerL (M.tensor x y) k)))) =
      V (H (I (M.whiskerR k (M.tensor x y))) (pack cf1))
        (V (V (H (Rop y (pack (Raw.m₂ r x k).hom)) (I (M.whiskerL x (Raw.R r y z))))
              (V (H (I (M.whiskerR (Raw.R r x z') y)) (L x (pack (Raw.m₂ r y k).hom)))
                (H (pack (b.first x y z').hom) (I (M.whiskerL (M.tensor x y) k)))))
          (H (pack (e (M.tensor x y) z').inv) (I (M.whiskerL (M.tensor x y) k)))) := by
    rw [pack_normal_m₂, pack_normal_m₂, pack_normal_hex₁, ← hcf2]
    have hmR : Rop y (V (H (I (M.whiskerR k x)) (pack (e x z).hom))
        (V (pack (Raw.m₂ r x k).hom) (H (pack (e x z').inv) (I (M.whiskerL x k))))) =
        V (H (I (M.whiskerR (M.whiskerR k x) y)) (Rop y (pack (e x z).hom)))
          (V (Rop y (pack (Raw.m₂ r x k).hom)) (H (Rop y (pack (e x z').inv)) (I (M.whiskerR (M.whiskerL x k) y)))) := by
      rw [← ph (M.id₂ (M.whiskerR k x)) (e x z).hom, ← ph (e x z').inv (M.id₂ (M.whiskerL x k)),
        ← pv (Raw.m₂ r x k).hom, R_vcomp, pv, R_vcomp, ph, ph, R_hcomp, R_hcomp, R_I, R_I]
    have hmL : L x (V (H (I (M.whiskerR k y)) (pack (e y z).hom))
        (V (pack (Raw.m₂ r y k).hom) (H (pack (e y z').inv) (I (M.whiskerL y k))))) =
        V (H (I (M.whiskerL x (M.whiskerR k y))) (L x (pack (e y z).hom)))
          (V (L x (pack (Raw.m₂ r y k).hom)) (H (L x (pack (e y z').inv)) (I (M.whiskerL x (M.whiskerL y k))))) := by
      rw [← ph (M.id₂ (M.whiskerR k y)) (e y z).hom, ← ph (e y z').inv (M.id₂ (M.whiskerL y k)),
        ← pv (Raw.m₂ r y k).hom, L_vcomp, pv, L_vcomp, ph, ph, L_hcomp, L_hcomp, L_I, L_I]
    rw [hmR, hmL]
    have hDist1 : H (V (H (I (M.whiskerR (M.whiskerR k x) y)) (Rop y (pack (e x z).hom)))
          (V (Rop y (pack (Raw.m₂ r x k).hom)) (H (Rop y (pack (e x z').inv)) (I (M.whiskerR (M.whiskerL x k) y)))))
        (I (M.whiskerL x (Raw.R (normal d r u) y z))) =
        V (H (H (I (M.whiskerR (M.whiskerR k x) y)) (Rop y (pack (e x z).hom)))
            (I (M.whiskerL x (Raw.R (normal d r u) y z))))
          (V (H (Rop y (pack (Raw.m₂ r x k).hom)) (I (M.whiskerL x (Raw.R (normal d r u) y z))))
            (H (H (Rop y (pack (e x z').inv)) (I (M.whiskerR (M.whiskerL x k) y)))
              (I (M.whiskerL x (Raw.R (normal d r u) y z))))) := by
      have ha : H (I (M.whiskerR (M.whiskerR k x) y)) (Rop y (pack (e x z).hom)) =
          pack (M.whiskerR2 (M.hcomp (M.id₂ (M.whiskerR k x)) (e x z).hom) y) := by
        rw [pr, ph, R_hcomp, R_I]
      have hb : V (Rop y (pack (Raw.m₂ r x k).hom))
          (H (Rop y (pack (e x z').inv)) (I (M.whiskerR (M.whiskerL x k) y))) =
          pack (M.whiskerR2 (M.vcomp (Raw.m₂ r x k).hom (M.hcomp (e x z').inv (M.id₂ (M.whiskerL x k)))) y) := by
        rw [pr, pv, R_vcomp, ph, R_hcomp, R_I]
      have hc : H (Rop y (pack (e x z').inv)) (I (M.whiskerR (M.whiskerL x k) y)) =
          pack (M.whiskerR2 (M.hcomp (e x z').inv (M.id₂ (M.whiskerL x k))) y) := by
        rw [pr, ph, R_hcomp, R_I]
      rw [ha, hb, H_V_left_any, ← ha, ← hb, ← pr (Raw.m₂ r x k).hom y, hc, H_V_left_any, pr, ← hc]
    have hDist2 : H (I (M.whiskerR (Raw.R (normal d r u) x z') y))
        (V (H (I (M.whiskerL x (M.whiskerR k y))) (L x (pack (e y z).hom)))
          (V (L x (pack (Raw.m₂ r y k).hom)) (H (L x (pack (e y z').inv)) (I (M.whiskerL x (M.whiskerL y k)))))) =
        V (H (I (M.whiskerR (Raw.R (normal d r u) x z') y))
            (H (I (M.whiskerL x (M.whiskerR k y))) (L x (pack (e y z).hom))))
          (V (H (I (M.whiskerR (Raw.R (normal d r u) x z') y)) (L x (pack (Raw.m₂ r y k).hom)))
            (H (I (M.whiskerR (Raw.R (normal d r u) x z') y))
              (H (L x (pack (e y z').inv)) (I (M.whiskerL x (M.whiskerL y k)))))) := by
      have ha : H (I (M.whiskerL x (M.whiskerR k y))) (L x (pack (e y z).hom)) =
          pack (M.whiskerL2 x (M.hcomp (M.id₂ (M.whiskerR k y)) (e y z).hom)) := by
        rw [pl, ph, L_hcomp, L_I]
      have hb : V (L x (pack (Raw.m₂ r y k).hom))
          (H (L x (pack (e y z').inv)) (I (M.whiskerL x (M.whiskerL y k)))) =
          pack (M.whiskerL2 x (M.vcomp (Raw.m₂ r y k).hom (M.hcomp (e y z').inv (M.id₂ (M.whiskerL y k))))) := by
        rw [pl, pv, L_vcomp, ph, L_hcomp, L_I]
      have hc : H (L x (pack (e y z').inv)) (I (M.whiskerL x (M.whiskerL y k))) =
          pack (M.whiskerL2 x (M.hcomp (e y z').inv (M.id₂ (M.whiskerL y k)))) := by
        rw [pl, ph, L_hcomp, L_I]
      rw [ha, hb, H_V_right_any, ← ha, ← hb, ← pl x (Raw.m₂ r y k).hom, hc, H_V_right_any, pl, ← hc]
    rw [hDist1, hDist2, ← pv (b.first x y z').hom, H_V_left_any, pv, H_V_left_any]
    simp only [pv_assoc]
    -- Cancel `L x (e y z').inv` with `cf2` and slide `Rop y (e x z').hom` up to cancel `Rop y (e x z').inv`!
    have hc_bot :
        V (H (I (M.whiskerR (Raw.R (normal d r u) x z') y))
            (H (L x (pack (e y z').inv)) (I (M.whiskerL x (M.whiskerL y k)))))
          (H (pack cf2) (I (M.whiskerL (M.tensor x y) k))) =
        H (Rop y (pack (e x z').hom))
          (H (I (M.whiskerL x (Raw.R r y z'))) (I (M.whiskerL x (M.whiskerL y k)))) := by
      rw [hcf2, ph_assoc, ← I_whiskerL_comp x y k, ← pr (e x z').hom y, ← pl x (e y z').inv,
        ← pl x (e y z').hom, ← H_V_distrib3, V_I_left, pl, pl, L_vcomp_inv_hom, V_I_left, pr]
    rw [← pv_assoc (H (I (M.whiskerR (Raw.R (normal d r u) x z') y))
        (H (L x (pack (e y z').inv)) _)), hc_bot]
    have hup1 :
        V (H (I (M.whiskerR (Raw.R (normal d r u) x z') y)) (L x (pack (Raw.m₂ r y k).hom)))
          (H (Rop y (pack (e x z').hom))
            (H (I (M.whiskerL x (Raw.R r y z'))) (I (M.whiskerL x (M.whiskerL y k))))) =
        V (H (Rop y (pack (e x z').hom)) (I (M.whiskerL x (M.comp₁ (M.whiskerR k y) (Raw.R r y z)))))
          (H (I (M.whiskerR (Raw.R r x z') y)) (L x (pack (Raw.m₂ r y k).hom))) := by
      have hcomp : H (I (M.whiskerL x (Raw.R r y z'))) (I (M.whiskerL x (M.whiskerL y k))) =
          I (M.whiskerL x (M.comp₁ (Raw.R r y z') (M.whiskerL y k))) := by
        rw [← L_I x (M.comp₁ _ _), ← hh, L_hcomp, L_I, L_I]
      rw [hcomp, ← pr, ← pl, ← H_V_swap'_any, H_V_swap_any, pr, pl]
    rw [← pv_assoc (H (I (M.whiskerR (Raw.R (normal d r u) x z') y)) (L x (pack (Raw.m₂ r y k).hom))),
      hup1, pv_assoc]
    have hup2 :
        V (H (I (M.whiskerR (Raw.R (normal d r u) x z') y))
            (H (I (M.whiskerL x (M.whiskerR k y))) (L x (pack (e y z).hom))))
          (H (Rop y (pack (e x z').hom)) (I (M.whiskerL x (M.comp₁ (M.whiskerR k y) (Raw.R r y z))))) =
        H (Rop y (pack (e x z').hom))
          (H (I (M.whiskerL x (M.whiskerR k y))) (L x (pack (e y z).hom))) := by
      have hcomp : I (M.whiskerL x (M.comp₁ (M.whiskerR k y) (Raw.R r y z))) =
          H (I (M.whiskerL x (M.whiskerR k y))) (I (M.whiskerL x (Raw.R r y z))) := by
        rw [← L_I, ← L_I, ← L_I, ← hh, L_hcomp]
      rw [hcomp, ← pr (e x z').hom y, ← pl x (e y z).hom, ← H_V_distrib3, V_I_left, V_I_left, V_I_right, pr, pl]
    rw [← pv_assoc (H (I (M.whiskerR (Raw.R (normal d r u) x z') y))
        (H (I (M.whiskerL x (M.whiskerR k y))) _)), hup2]
    -- Now cancel `Rop y (e x z').inv` with `Rop y (e x z').hom`!
    have hc_mid :
        V (H (H (Rop y (pack (e x z').inv)) (I (M.whiskerR (M.whiskerL x k) y)))
            (I (M.whiskerL x (Raw.R (normal d r u) y z))))
          (H (Rop y (pack (e x z').hom))
            (H (I (M.whiskerL x (M.whiskerR k y))) (L x (pack (e y z).hom)))) =
        H (I (M.whiskerR (Raw.R r x z') y))
          (H (I (M.whiskerL x (M.whiskerR k y))) (L x (pack (e y z).hom))) := by
      rw [ph_assoc, I_whisker_mid x k y, ← pr (e x z').inv y, ← pr (e x z').hom y,
        ← pl x (e y z).hom, ← H_V_distrib3, pr, pr, R_vcomp_inv_hom, V_I_left, V_I_left]
    rw [← pv_assoc (H (H (Rop y (pack (e x z').inv)) _) _), hc_mid]
    -- Slide `L x (e y z).hom` up past `Rop y (m₂ r x k)` and `H (I ((k ▷ x) ▷ y)) (Rop y (e x z))`!
    have hup3 :
        V (H (Rop y (pack (Raw.m₂ r x k).hom)) (I (M.whiskerL x (Raw.R (normal d r u) y z))))
          (H (I (M.whiskerR (Raw.R r x z') y))
            (H (I (M.whiskerL x (M.whiskerR k y))) (L x (pack (e y z).hom)))) =
        V (H (I (M.whiskerR (M.comp₁ (M.whiskerR k x) (Raw.R r x z)) y)) (L x (pack (e y z).hom)))
          (H (Rop y (pack (Raw.m₂ r x k).hom)) (I (M.whiskerL x (Raw.R r y z)))) := by
      rw [← ph_assoc, ← I_whisker_mid x k y, ← R_I (Raw.R r x z') y, ← R_I (M.whiskerL x k) y,
        ← R_hcomp, hh, R_I, ← pl, ← pr, ← H_V_swap_any, H_V_swap'_any, pr, pl]
    rw [← pv_assoc (H (Rop y (pack (Raw.m₂ r x k).hom)) _), hup3, pv_assoc]
    have hup4 :
        V (H (H (I (M.whiskerR (M.whiskerR k x) y)) (Rop y (pack (e x z).hom)))
            (I (M.whiskerL x (Raw.R (normal d r u) y z))))
          (H (I (M.whiskerR (M.comp₁ (M.whiskerR k x) (Raw.R r x z)) y)) (L x (pack (e y z).hom))) =
        H (I (M.whiskerR k (M.tensor x y))) (pack cf1) := by
      rw [hcf1, ph_assoc, I_whiskerR_comp k x y, ← pr (e x z).hom y, ← pl x (e y z).hom]
      have hcomp : I (M.whiskerR (M.comp₁ (M.whiskerR k x) (Raw.R r x z)) y) =
          H (I (M.whiskerR k (M.tensor x y))) (I (M.whiskerR (Raw.R r x z) y)) := by
        rw [← I_whiskerR_comp k x y, ← R_I (M.comp₁ _ _) y, ← hh, R_hcomp, R_I, R_I]
      rw [hcomp, ph_assoc, ← H_V_distrib3, V_I_left, V_I_right, V_I_left, pr, pl]
    rw [← pv_assoc (H (H (I (M.whiskerR (M.whiskerR k x) y)) _) _), hup4]
  rw [hLHS, hRHS, h.hex₁_nat₃ x y k]

/-- **Transport of `hex₂_nat₁`** across unit normalization. -/
theorem norm_hex₂_nat₁ {b : SplitCells r} (h : CoherentSplits r b)
    {x x' : M.Obj} (f : M.Hom x x') (y z : M.Obj) :
    V (H (I (M.whiskerL (M.tensor y z) f)) (pack ((normalize d r u b).second x y z).hom))
      (pack (Raw.m₁ (normal d r u) f (M.tensor y z)).hom) =
    V (H (L y (pack (Raw.m₁ (normal d r u) f z).hom)) (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
      (V (H (I (M.whiskerL y (Raw.R (normal d r u) x' z))) (Rop z (pack (Raw.m₁ (normal d r u) f y).hom)))
        (H (pack ((normalize d r u b).second x' y z).hom) (I (M.whiskerR f (M.tensor y z))))) := by
  let e := ePick d r u
  let cs1 := (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e x y z).hom
  let cs2 := (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e x' y z).hom
  have hcs1 : pack cs1 = H (L y (pack (e x z).hom)) (Rop z (pack (e x y).hom)) :=
    pack_changeSecond d r u x y z
  have hcs2 : pack cs2 = H (L y (pack (e x' z).hom)) (Rop z (pack (e x' y).hom)) :=
    pack_changeSecond d r u x' y z
  have hLHS :
      V (H (I (M.whiskerL (M.tensor y z) f)) (pack ((normalize d r u b).second x y z).hom))
        (pack (Raw.m₁ (normal d r u) f (M.tensor y z)).hom) =
      V (H (I (M.whiskerL (M.tensor y z) f)) (pack cs1))
        (V (V (H (I (M.whiskerL (M.tensor y z) f)) (pack (b.second x y z).hom))
              (pack (Raw.m₁ r f (M.tensor y z)).hom))
          (H (pack (e x' (M.tensor y z)).inv) (I (M.whiskerR f (M.tensor y z))))) := by
    rw [pack_normal_hex₂, pack_normal_m₁, ← hcs1, ← pv (b.second x y z).hom,
      H_V_right_any, pv, H_V_right_any]
    simp only [pv_assoc]
    have hc : V (H (I (M.whiskerL (M.tensor y z) f)) (pack (e x (M.tensor y z)).inv))
        (H (I (M.whiskerL (M.tensor y z) f)) (pack (e x (M.tensor y z)).hom)) =
        I (M.comp₁ (M.whiskerL (M.tensor y z) f) (Raw.R r x (M.tensor y z))) := by
      rw [← H_V_right_any, pack_iso_inv_hom, hh]
    rw [← pv_assoc (H (I _) (pack (e x (M.tensor y z)).inv)), hc, ← pv_assoc (I _), V_I_left]
  have hRHS :
      V (H (L y (pack (Raw.m₁ (normal d r u) f z).hom)) (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
        (V (H (I (M.whiskerL y (Raw.R (normal d r u) x' z))) (Rop z (pack (Raw.m₁ (normal d r u) f y).hom)))
          (H (pack ((normalize d r u b).second x' y z).hom) (I (M.whiskerR f (M.tensor y z))))) =
      V (H (I (M.whiskerL (M.tensor y z) f)) (pack cs1))
        (V (V (H (L y (pack (Raw.m₁ r f z).hom)) (I (M.whiskerR (Raw.R r x y) z)))
              (V (H (I (M.whiskerL y (Raw.R r x' z))) (Rop z (pack (Raw.m₁ r f y).hom)))
                (H (pack (b.second x' y z).hom) (I (M.whiskerR f (M.tensor y z))))))
          (H (pack (e x' (M.tensor y z)).inv) (I (M.whiskerR f (M.tensor y z))))) := by
    rw [pack_normal_m₁, pack_normal_m₁, pack_normal_hex₂, ← hcs2]
    have hmL : L y (V (H (I (M.whiskerL z f)) (pack (e x z).hom))
        (V (pack (Raw.m₁ r f z).hom) (H (pack (e x' z).inv) (I (M.whiskerR f z))))) =
        V (H (I (M.whiskerL y (M.whiskerL z f))) (L y (pack (e x z).hom)))
          (V (L y (pack (Raw.m₁ r f z).hom)) (H (L y (pack (e x' z).inv)) (I (M.whiskerL y (M.whiskerR f z))))) := by
      rw [← ph (M.id₂ (M.whiskerL z f)) (e x z).hom, ← ph (e x' z).inv (M.id₂ (M.whiskerR f z)),
        ← pv (Raw.m₁ r f z).hom, L_vcomp, pv, L_vcomp, ph, ph, L_hcomp, L_hcomp, L_I, L_I]
    have hmR : Rop z (V (H (I (M.whiskerL y f)) (pack (e x y).hom))
        (V (pack (Raw.m₁ r f y).hom) (H (pack (e x' y).inv) (I (M.whiskerR f y))))) =
        V (H (I (M.whiskerR (M.whiskerL y f) z)) (Rop z (pack (e x y).hom)))
          (V (Rop z (pack (Raw.m₁ r f y).hom)) (H (Rop z (pack (e x' y).inv)) (I (M.whiskerR (M.whiskerR f y) z)))) := by
      rw [← ph (M.id₂ (M.whiskerL y f)) (e x y).hom, ← ph (e x' y).inv (M.id₂ (M.whiskerR f y)),
        ← pv (Raw.m₁ r f y).hom, R_vcomp, pv, R_vcomp, ph, ph, R_hcomp, R_hcomp, R_I, R_I]
    rw [hmL, hmR]
    have hDist1 : H (V (H (I (M.whiskerL y (M.whiskerL z f))) (L y (pack (e x z).hom)))
          (V (L y (pack (Raw.m₁ r f z).hom)) (H (L y (pack (e x' z).inv)) (I (M.whiskerL y (M.whiskerR f z))))))
        (I (M.whiskerR (Raw.R (normal d r u) x y) z)) =
        V (H (H (I (M.whiskerL y (M.whiskerL z f))) (L y (pack (e x z).hom)))
            (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
          (V (H (L y (pack (Raw.m₁ r f z).hom)) (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
            (H (H (L y (pack (e x' z).inv)) (I (M.whiskerL y (M.whiskerR f z))))
              (I (M.whiskerR (Raw.R (normal d r u) x y) z)))) := by
      have ha : H (I (M.whiskerL y (M.whiskerL z f))) (L y (pack (e x z).hom)) =
          pack (M.whiskerL2 y (M.hcomp (M.id₂ (M.whiskerL z f)) (e x z).hom)) := by
        rw [pl, ph, L_hcomp, L_I]
      have hb : V (L y (pack (Raw.m₁ r f z).hom))
          (H (L y (pack (e x' z).inv)) (I (M.whiskerL y (M.whiskerR f z)))) =
          pack (M.whiskerL2 y (M.vcomp (Raw.m₁ r f z).hom (M.hcomp (e x' z).inv (M.id₂ (M.whiskerR f z))))) := by
        rw [pl, pv, L_vcomp, ph, L_hcomp, L_I]
      have hc : H (L y (pack (e x' z).inv)) (I (M.whiskerL y (M.whiskerR f z))) =
          pack (M.whiskerL2 y (M.hcomp (e x' z).inv (M.id₂ (M.whiskerR f z)))) := by
        rw [pl, ph, L_hcomp, L_I]
      rw [ha, hb, H_V_left_any, ← ha, ← hb, ← pl y (Raw.m₁ r f z).hom, hc, H_V_left_any, pl, ← hc]
    have hDist2 : H (I (M.whiskerL y (Raw.R (normal d r u) x' z)))
        (V (H (I (M.whiskerR (M.whiskerL y f) z)) (Rop z (pack (e x y).hom)))
          (V (Rop z (pack (Raw.m₁ r f y).hom)) (H (Rop z (pack (e x' y).inv)) (I (M.whiskerR (M.whiskerR f y) z))))) =
        V (H (I (M.whiskerL y (Raw.R (normal d r u) x' z)))
            (H (I (M.whiskerR (M.whiskerL y f) z)) (Rop z (pack (e x y).hom))))
          (V (H (I (M.whiskerL y (Raw.R (normal d r u) x' z))) (Rop z (pack (Raw.m₁ r f y).hom)))
            (H (I (M.whiskerL y (Raw.R (normal d r u) x' z)))
              (H (Rop z (pack (e x' y).inv)) (I (M.whiskerR (M.whiskerR f y) z))))) := by
      have ha : H (I (M.whiskerR (M.whiskerL y f) z)) (Rop z (pack (e x y).hom)) =
          pack (M.whiskerR2 (M.hcomp (M.id₂ (M.whiskerL y f)) (e x y).hom) z) := by
        rw [pr, ph, R_hcomp, R_I]
      have hb : V (Rop z (pack (Raw.m₁ r f y).hom))
          (H (Rop z (pack (e x' y).inv)) (I (M.whiskerR (M.whiskerR f y) z))) =
          pack (M.whiskerR2 (M.vcomp (Raw.m₁ r f y).hom (M.hcomp (e x' y).inv (M.id₂ (M.whiskerR f y)))) z) := by
        rw [pr, pv, R_vcomp, ph, R_hcomp, R_I]
      have hc : H (Rop z (pack (e x' y).inv)) (I (M.whiskerR (M.whiskerR f y) z)) =
          pack (M.whiskerR2 (M.hcomp (e x' y).inv (M.id₂ (M.whiskerR f y))) z) := by
        rw [pr, ph, R_hcomp, R_I]
      rw [ha, hb, H_V_right_any, ← ha, ← hb, ← pr (Raw.m₁ r f y).hom z, hc, H_V_right_any, pr, ← hc]
    rw [hDist1, hDist2, ← pv (b.second x' y z).hom, H_V_left_any, pv, H_V_left_any]
    simp only [pv_assoc]
    have hc_bot :
        V (H (I (M.whiskerL y (Raw.R (normal d r u) x' z)))
            (H (Rop z (pack (e x' y).inv)) (I (M.whiskerR (M.whiskerR f y) z))))
          (H (pack cs2) (I (M.whiskerR f (M.tensor y z)))) =
        H (L y (pack (e x' z).hom))
          (H (I (M.whiskerR (Raw.R r x' y) z)) (I (M.whiskerR (M.whiskerR f y) z))) := by
      rw [hcs2, ph_assoc, ← I_whiskerR_comp f y z, ← pl y (e x' z).hom, ← pr (e x' y).inv z,
        ← pr (e x' y).hom z, ← H_V_distrib3, V_I_left, pr, pr, R_vcomp_inv_hom, V_I_left, pl]
    rw [← pv_assoc (H (I (M.whiskerL y (Raw.R (normal d r u) x' z)))
        (H (Rop z (pack (e x' y).inv)) _)), hc_bot]
    have hup1 :
        V (H (I (M.whiskerL y (Raw.R (normal d r u) x' z))) (Rop z (pack (Raw.m₁ r f y).hom)))
          (H (L y (pack (e x' z).hom))
            (H (I (M.whiskerR (Raw.R r x' y) z)) (I (M.whiskerR (M.whiskerR f y) z)))) =
        V (H (L y (pack (e x' z).hom)) (I (M.whiskerR (M.comp₁ (M.whiskerL y f) (Raw.R r x y)) z)))
          (H (I (M.whiskerL y (Raw.R r x' z))) (Rop z (pack (Raw.m₁ r f y).hom))) := by
      have hcomp : H (I (M.whiskerR (Raw.R r x' y) z)) (I (M.whiskerR (M.whiskerR f y) z)) =
          I (M.whiskerR (M.comp₁ (Raw.R r x' y) (M.whiskerR f y)) z) := by
        rw [← R_I (M.comp₁ _ _) z, ← hh, R_hcomp, R_I, R_I]
      rw [hcomp, ← pl, ← pr, ← H_V_swap'_any, H_V_swap_any, pl, pr]
    rw [← pv_assoc (H (I (M.whiskerL y (Raw.R (normal d r u) x' z))) (Rop z (pack (Raw.m₁ r f y).hom))),
      hup1, pv_assoc]
    have hup2 :
        V (H (I (M.whiskerL y (Raw.R (normal d r u) x' z)))
            (H (I (M.whiskerR (M.whiskerL y f) z)) (Rop z (pack (e x y).hom))))
          (H (L y (pack (e x' z).hom)) (I (M.whiskerR (M.comp₁ (M.whiskerL y f) (Raw.R r x y)) z))) =
        H (L y (pack (e x' z).hom))
          (H (I (M.whiskerR (M.whiskerL y f) z)) (Rop z (pack (e x y).hom))) := by
      have hcomp : I (M.whiskerR (M.comp₁ (M.whiskerL y f) (Raw.R r x y)) z) =
          H (I (M.whiskerR (M.whiskerL y f) z)) (I (M.whiskerR (Raw.R r x y) z)) := by
        rw [← R_I, ← R_I, ← R_I, ← hh, R_hcomp]
      rw [hcomp, ← pl y (e x' z).hom, ← pr (e x y).hom z, ← H_V_distrib3, V_I_left, V_I_left, V_I_right, pl, pr]
    rw [← pv_assoc (H (I (M.whiskerL y (Raw.R (normal d r u) x' z)))
        (H (I (M.whiskerR (M.whiskerL y f) z)) _)), hup2]
    have hc_mid :
        V (H (H (L y (pack (e x' z).inv)) (I (M.whiskerL y (M.whiskerR f z))))
            (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
          (H (L y (pack (e x' z).hom))
            (H (I (M.whiskerR (M.whiskerL y f) z)) (Rop z (pack (e x y).hom)))) =
        H (I (M.whiskerL y (Raw.R r x' z)))
          (H (I (M.whiskerR (M.whiskerL y f) z)) (Rop z (pack (e x y).hom))) := by
      rw [ph_assoc, ← I_whisker_mid y f z, ← pl y (e x' z).inv, ← pl y (e x' z).hom,
        ← pr (e x y).hom z, ← H_V_distrib3, pl, pl, L_vcomp_inv_hom, V_I_left, V_I_left]
    rw [← pv_assoc (H (H (L y (pack (e x' z).inv)) _) _), hc_mid]
    have hup3 :
        V (H (L y (pack (Raw.m₁ r f z).hom)) (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
          (H (I (M.whiskerL y (Raw.R r x' z)))
            (H (I (M.whiskerR (M.whiskerL y f) z)) (Rop z (pack (e x y).hom)))) =
        V (H (I (M.whiskerL y (M.comp₁ (M.whiskerL z f) (Raw.R r x z)))) (Rop z (pack (e x y).hom)))
          (H (L y (pack (Raw.m₁ r f z).hom)) (I (M.whiskerR (Raw.R r x y) z))) := by
      rw [← ph_assoc, I_whisker_mid y f z, ← L_I y (Raw.R r x' z), ← L_I y (M.whiskerR f z),
        ← L_hcomp, hh, L_I, ← pr, ← pl, ← H_V_swap_any, H_V_swap'_any, pl, pr]
    rw [← pv_assoc (H (L y (pack (Raw.m₁ r f z).hom)) _), hup3, pv_assoc]
    have hup4 :
        V (H (H (I (M.whiskerL y (M.whiskerL z f))) (L y (pack (e x z).hom)))
            (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
          (H (I (M.whiskerL y (M.comp₁ (M.whiskerL z f) (Raw.R r x z)))) (Rop z (pack (e x y).hom))) =
        H (I (M.whiskerL (M.tensor y z) f)) (pack cs1) := by
      rw [hcs1, ph_assoc, I_whiskerL_comp y z f, ← pl y (e x z).hom, ← pr (e x y).hom z]
      have hcomp : I (M.whiskerL y (M.comp₁ (M.whiskerL z f) (Raw.R r x z))) =
          H (I (M.whiskerL (M.tensor y z) f)) (I (M.whiskerL y (Raw.R r x z))) := by
        rw [← I_whiskerL_comp y z f, ← L_I y (M.comp₁ _ _), ← hh, L_hcomp, L_I, L_I]
      rw [hcomp, ph_assoc, ← H_V_distrib3, V_I_left, V_I_right, V_I_left, pl, pr]
    rw [← pv_assoc (H (H (I (M.whiskerL y (M.whiskerL z f))) _) _), hup4]
  rw [hLHS, hRHS, h.hex₂_nat₁ f y z]

/-- **Transport of `hex₂_nat₂`** across unit normalization. -/
theorem norm_hex₂_nat₂ {b : SplitCells r} (h : CoherentSplits r b)
    (x : M.Obj) {y y' : M.Obj} (g : M.Hom y y') (z : M.Obj) :
    V (H (I (M.whiskerR (M.whiskerR g z) x)) (pack ((normalize d r u b).second x y z).hom))
      (pack (Raw.m₂ (normal d r u) x (M.whiskerR g z)).hom) =
    V (H (pack (M.G.interInv g (Raw.R (normal d r u) x z))) (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
      (V (H (I (M.whiskerL y' (Raw.R (normal d r u) x z))) (Rop z (pack (Raw.m₂ (normal d r u) x g).hom)))
        (H (pack ((normalize d r u b).second x y' z).hom) (I (M.whiskerL x (M.whiskerR g z))))) := by
  let e := ePick d r u
  let cs1 := (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e x y z).hom
  let cs2 := (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e x y' z).hom
  have hcs1 : pack cs1 = H (L y (pack (e x z).hom)) (Rop z (pack (e x y).hom)) :=
    pack_changeSecond d r u x y z
  have hcs2 : pack cs2 = H (L y' (pack (e x z).hom)) (Rop z (pack (e x y').hom)) :=
    pack_changeSecond d r u x y' z
  have hLHS :
      V (H (I (M.whiskerR (M.whiskerR g z) x)) (pack ((normalize d r u b).second x y z).hom))
        (pack (Raw.m₂ (normal d r u) x (M.whiskerR g z)).hom) =
      V (H (I (M.whiskerR (M.whiskerR g z) x)) (pack cs1))
        (V (V (H (I (M.whiskerR (M.whiskerR g z) x)) (pack (b.second x y z).hom))
              (pack (Raw.m₂ r x (M.whiskerR g z)).hom))
          (H (pack (e x (M.tensor y' z)).inv) (I (M.whiskerL x (M.whiskerR g z))))) := by
    rw [pack_normal_hex₂, pack_normal_m₂, ← hcs1, ← pv (b.second x y z).hom,
      H_V_right_any, pv, H_V_right_any]
    simp only [pv_assoc]
    have hc : V (H (I (M.whiskerR (M.whiskerR g z) x)) (pack (e x (M.tensor y z)).inv))
        (H (I (M.whiskerR (M.whiskerR g z) x)) (pack (e x (M.tensor y z)).hom)) =
        I (M.comp₁ (M.whiskerR (M.whiskerR g z) x) (Raw.R r x (M.tensor y z))) := by
      rw [← H_V_right_any, pack_iso_inv_hom, hh]
    rw [← pv_assoc (H (I _) (pack (e x (M.tensor y z)).inv)), hc, ← pv_assoc (I _), V_I_left]
  have hRHS :
      V (H (pack (M.G.interInv g (Raw.R (normal d r u) x z))) (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
        (V (H (I (M.whiskerL y' (Raw.R (normal d r u) x z))) (Rop z (pack (Raw.m₂ (normal d r u) x g).hom)))
          (H (pack ((normalize d r u b).second x y' z).hom) (I (M.whiskerL x (M.whiskerR g z))))) =
      V (H (I (M.whiskerR (M.whiskerR g z) x)) (pack cs1))
        (V (V (H (pack (M.G.interInv g (Raw.R r x z))) (I (M.whiskerR (Raw.R r x y) z)))
              (V (H (I (M.whiskerL y' (Raw.R r x z))) (Rop z (pack (Raw.m₂ r x g).hom)))
                (H (pack (b.second x y' z).hom) (I (M.whiskerL x (M.whiskerR g z))))))
          (H (pack (e x (M.tensor y' z)).inv) (I (M.whiskerL x (M.whiskerR g z))))) := by
    rw [pack_normal_m₂, pack_normal_hex₂, ← hcs2]
    have hm2R : Rop z (V (H (I (M.whiskerR g x)) (pack (e x y).hom))
        (V (pack (Raw.m₂ r x g).hom) (H (pack (e x y').inv) (I (M.whiskerL x g))))) =
        V (H (I (M.whiskerR (M.whiskerR g x) z)) (Rop z (pack (e x y).hom)))
          (V (Rop z (pack (Raw.m₂ r x g).hom)) (H (Rop z (pack (e x y').inv)) (I (M.whiskerR (M.whiskerL x g) z)))) := by
      rw [← ph (M.id₂ (M.whiskerR g x)) (e x y).hom, ← ph (e x y').inv (M.id₂ (M.whiskerL x g)),
        ← pv (Raw.m₂ r x g).hom, R_vcomp, pv, R_vcomp, ph, ph, R_hcomp, R_hcomp, R_I, R_I]
    rw [hm2R]
    have hDist1 : H (I (M.whiskerL y' (Raw.R (normal d r u) x z)))
        (V (H (I (M.whiskerR (M.whiskerR g x) z)) (Rop z (pack (e x y).hom)))
          (V (Rop z (pack (Raw.m₂ r x g).hom)) (H (Rop z (pack (e x y').inv)) (I (M.whiskerR (M.whiskerL x g) z))))) =
        V (H (I (M.whiskerL y' (Raw.R (normal d r u) x z)))
            (H (I (M.whiskerR (M.whiskerR g x) z)) (Rop z (pack (e x y).hom))))
          (V (H (I (M.whiskerL y' (Raw.R (normal d r u) x z))) (Rop z (pack (Raw.m₂ r x g).hom)))
            (H (I (M.whiskerL y' (Raw.R (normal d r u) x z)))
              (H (Rop z (pack (e x y').inv)) (I (M.whiskerR (M.whiskerL x g) z))))) := by
      have ha : H (I (M.whiskerR (M.whiskerR g x) z)) (Rop z (pack (e x y).hom)) =
          pack (M.whiskerR2 (M.hcomp (M.id₂ (M.whiskerR g x)) (e x y).hom) z) := by
        rw [pr, ph, R_hcomp, R_I]
      have hb : V (Rop z (pack (Raw.m₂ r x g).hom))
          (H (Rop z (pack (e x y').inv)) (I (M.whiskerR (M.whiskerL x g) z))) =
          pack (M.whiskerR2 (M.vcomp (Raw.m₂ r x g).hom (M.hcomp (e x y').inv (M.id₂ (M.whiskerL x g)))) z) := by
        rw [pr, pv, R_vcomp, ph, R_hcomp, R_I]
      have hc : H (Rop z (pack (e x y').inv)) (I (M.whiskerR (M.whiskerL x g) z)) =
          pack (M.whiskerR2 (M.hcomp (e x y').inv (M.id₂ (M.whiskerL x g))) z) := by
        rw [pr, ph, R_hcomp, R_I]
      rw [ha, hb, H_V_right_any, ← ha, ← hb, ← pr (Raw.m₂ r x g).hom z, hc, H_V_right_any, pr, ← hc]
    rw [hDist1, ← pv (b.second x y' z).hom, H_V_left_any, pv, H_V_left_any]
    simp only [pv_assoc]
    have hc_bot :
        V (H (I (M.whiskerL y' (Raw.R (normal d r u) x z)))
            (H (Rop z (pack (e x y').inv)) (I (M.whiskerR (M.whiskerL x g) z))))
          (H (pack cs2) (I (M.whiskerL x (M.whiskerR g z)))) =
        H (L y' (pack (e x z).hom))
          (H (I (M.whiskerR (Raw.R r x y') z)) (I (M.whiskerR (M.whiskerL x g) z))) := by
      rw [hcs2, ph_assoc, ← I_whisker_mid x g z, ← pl y' (e x z).hom, ← pr (e x y').inv z,
        ← pr (e x y').hom z, ← H_V_distrib3, V_I_left, pr, pr, R_vcomp_inv_hom, V_I_left, pl]
    rw [← pv_assoc (H (I (M.whiskerL y' (Raw.R (normal d r u) x z)))
        (H (Rop z (pack (e x y').inv)) _)), hc_bot]
    have hup1 :
        V (H (I (M.whiskerL y' (Raw.R (normal d r u) x z))) (Rop z (pack (Raw.m₂ r x g).hom)))
          (H (L y' (pack (e x z).hom))
            (H (I (M.whiskerR (Raw.R r x y') z)) (I (M.whiskerR (M.whiskerL x g) z)))) =
        V (H (L y' (pack (e x z).hom)) (I (M.whiskerR (M.comp₁ (M.whiskerR g x) (Raw.R r x y)) z)))
          (H (I (M.whiskerL y' (Raw.R r x z))) (Rop z (pack (Raw.m₂ r x g).hom))) := by
      have hcomp : H (I (M.whiskerR (Raw.R r x y') z)) (I (M.whiskerR (M.whiskerL x g) z)) =
          I (M.whiskerR (M.comp₁ (Raw.R r x y') (M.whiskerL x g)) z) := by
        rw [← R_I, ← R_I, ← R_I, ← hh, R_hcomp]
      rw [hcomp, ← pl, ← pr, ← H_V_swap'_any, H_V_swap_any, pl, pr]
    rw [← pv_assoc (H (I (M.whiskerL y' (Raw.R (normal d r u) x z))) (Rop z (pack (Raw.m₂ r x g).hom))),
      hup1, pv_assoc]
    have hup2 :
        V (H (I (M.whiskerL y' (Raw.R (normal d r u) x z)))
            (H (I (M.whiskerR (M.whiskerR g x) z)) (Rop z (pack (e x y).hom))))
          (H (L y' (pack (e x z).hom)) (I (M.whiskerR (M.comp₁ (M.whiskerR g x) (Raw.R r x y)) z))) =
        H (L y' (pack (e x z).hom))
          (H (I (M.whiskerR (M.whiskerR g x) z)) (Rop z (pack (e x y).hom))) := by
      have hcomp : I (M.whiskerR (M.comp₁ (M.whiskerR g x) (Raw.R r x y)) z) =
          H (I (M.whiskerR (M.whiskerR g x) z)) (I (M.whiskerR (Raw.R r x y) z)) := by
        rw [← R_I (M.comp₁ _ _) z, ← hh, R_hcomp, R_I, R_I]
      rw [hcomp, ← pl y' (e x z).hom, ← pr (e x y).hom z, ← H_V_distrib3, V_I_left, V_I_left, V_I_right, pl, pr]
    rw [← pv_assoc (H (I (M.whiskerL y' (Raw.R (normal d r u) x z)))
        (H (I (M.whiskerR (M.whiskerR g x) z)) _)), hup2]
    have htop :
        V (H (pack (M.G.interInv g (Raw.R (normal d r u) x z))) (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
          (H (L y' (pack (e x z).hom))
            (H (I (M.whiskerR (M.whiskerR g x) z)) (Rop z (pack (e x y).hom)))) =
        V (H (I (M.whiskerR (M.whiskerR g z) x)) (pack cs1))
          (H (pack (M.G.interInv g (Raw.R r x z))) (I (M.whiskerR (Raw.R r x y) z))) := by
      have hint : V (pack (M.G.interInv g (Raw.R (normal d r u) x z)))
          (H (L y' (pack (e x z).hom)) (I (M.whiskerR g (M.tensor x z)))) =
          V (H (I (M.whiskerR g (M.tensor z x))) (L y (pack (e x z).hom)))
            (pack (M.G.interInv g (Raw.R r x z))) := by
        have hn := (pack_interInv_nat (M.id₂ g) (e x z).hom).symm
        rw [R_I, R_I] at hn; exact hn
      rw [hcs1, ← ph_assoc, ← ph_assoc, I_whiskerR_comp g z x, I_whiskerR_comp g x z]
      rw [← pl y' (e x z).hom, ← pl y (e x z).hom] at hint ⊢
      rw [← ph (M.whiskerL2 y' (e x z).hom) (M.id₂ (M.whiskerR g (M.tensor x z))),
        ← ph (M.id₂ (M.whiskerR g (M.tensor z x))) (M.whiskerL2 y (e x z).hom)] at hint ⊢
      rw [← pr (e x y).hom z, ← H_V_distrib_any, V_I_left, hint, ← H_V_distrib_any, V_I_right]
    rw [← pv_assoc (H (pack (M.G.interInv g _)) _), htop, pv_assoc]
  rw [hLHS, hRHS, h.hex₂_nat₂ x g z]

/-- **Transport of `hex₂_nat₃`** across unit normalization. -/
theorem norm_hex₂_nat₃ {b : SplitCells r} (h : CoherentSplits r b)
    (x y : M.Obj) {z z' : M.Obj} (k : M.Hom z z') :
    V (H (I (M.whiskerR (M.whiskerL y k) x)) (pack ((normalize d r u b).second x y z).hom))
      (pack (Raw.m₂ (normal d r u) x (M.whiskerL y k)).hom) =
    V (H (L y (pack (Raw.m₂ (normal d r u) x k).hom)) (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
      (V (H (I (M.whiskerL y (Raw.R (normal d r u) x z'))) (pack (M.inter (Raw.R (normal d r u) x y) k)))
        (H (pack ((normalize d r u b).second x y z').hom) (I (M.whiskerL x (M.whiskerL y k))))) := by
  let e := ePick d r u
  let cs1 := (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e x y z).hom
  let cs2 := (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u)) e x y z').hom
  have hcs1 : pack cs1 = H (L y (pack (e x z).hom)) (Rop z (pack (e x y).hom)) :=
    pack_changeSecond d r u x y z
  have hcs2 : pack cs2 = H (L y (pack (e x z').hom)) (Rop z' (pack (e x y).hom)) :=
    pack_changeSecond d r u x y z'
  have hLHS :
      V (H (I (M.whiskerR (M.whiskerL y k) x)) (pack ((normalize d r u b).second x y z).hom))
        (pack (Raw.m₂ (normal d r u) x (M.whiskerL y k)).hom) =
      V (H (I (M.whiskerR (M.whiskerL y k) x)) (pack cs1))
        (V (V (H (I (M.whiskerR (M.whiskerL y k) x)) (pack (b.second x y z).hom))
              (pack (Raw.m₂ r x (M.whiskerL y k)).hom))
          (H (pack (e x (M.tensor y z')).inv) (I (M.whiskerL x (M.whiskerL y k))))) := by
    rw [pack_normal_hex₂, pack_normal_m₂, ← hcs1, ← pv (b.second x y z).hom,
      H_V_right_any, pv, H_V_right_any]
    simp only [pv_assoc]
    have hc : V (H (I (M.whiskerR (M.whiskerL y k) x)) (pack (e x (M.tensor y z)).inv))
        (H (I (M.whiskerR (M.whiskerL y k) x)) (pack (e x (M.tensor y z)).hom)) =
        I (M.comp₁ (M.whiskerR (M.whiskerL y k) x) (Raw.R r x (M.tensor y z))) := by
      rw [← H_V_right_any, pack_iso_inv_hom, hh]
    rw [← pv_assoc (H (I _) (pack (e x (M.tensor y z)).inv)), hc, ← pv_assoc (I _), V_I_left]
  have hRHS :
      V (H (L y (pack (Raw.m₂ (normal d r u) x k).hom)) (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
        (V (H (I (M.whiskerL y (Raw.R (normal d r u) x z'))) (pack (M.inter (Raw.R (normal d r u) x y) k)))
          (H (pack ((normalize d r u b).second x y z').hom) (I (M.whiskerL x (M.whiskerL y k))))) =
      V (H (I (M.whiskerR (M.whiskerL y k) x)) (pack cs1))
        (V (V (H (L y (pack (Raw.m₂ r x k).hom)) (I (M.whiskerR (Raw.R r x y) z)))
              (V (H (I (M.whiskerL y (Raw.R r x z'))) (pack (M.inter (Raw.R r x y) k)))
                (H (pack (b.second x y z').hom) (I (M.whiskerL x (M.whiskerL y k))))))
          (H (pack (e x (M.tensor y z')).inv) (I (M.whiskerL x (M.whiskerL y k))))) := by
    rw [pack_normal_m₂, pack_normal_hex₂, ← hcs2]
    have hm2L : L y (V (H (I (M.whiskerR k x)) (pack (e x z).hom))
        (V (pack (Raw.m₂ r x k).hom) (H (pack (e x z').inv) (I (M.whiskerL x k))))) =
        V (H (I (M.whiskerL y (M.whiskerR k x))) (L y (pack (e x z).hom)))
          (V (L y (pack (Raw.m₂ r x k).hom)) (H (L y (pack (e x z').inv)) (I (M.whiskerL y (M.whiskerL x k))))) := by
      rw [← ph (M.id₂ (M.whiskerR k x)) (e x z).hom, ← ph (e x z').inv (M.id₂ (M.whiskerL x k)),
        ← pv (Raw.m₂ r x k).hom, L_vcomp, pv, L_vcomp, ph, ph, L_hcomp, L_hcomp, L_I, L_I]
    rw [hm2L]
    have hDist1 : H (V (H (I (M.whiskerL y (M.whiskerR k x))) (L y (pack (e x z).hom)))
          (V (L y (pack (Raw.m₂ r x k).hom)) (H (L y (pack (e x z').inv)) (I (M.whiskerL y (M.whiskerL x k))))))
        (I (M.whiskerR (Raw.R (normal d r u) x y) z)) =
        V (H (H (I (M.whiskerL y (M.whiskerR k x))) (L y (pack (e x z).hom)))
            (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
          (V (H (L y (pack (Raw.m₂ r x k).hom)) (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
            (H (H (L y (pack (e x z').inv)) (I (M.whiskerL y (M.whiskerL x k))))
              (I (M.whiskerR (Raw.R (normal d r u) x y) z)))) := by
      have ha : H (I (M.whiskerL y (M.whiskerR k x))) (L y (pack (e x z).hom)) =
          pack (M.whiskerL2 y (M.hcomp (M.id₂ (M.whiskerR k x)) (e x z).hom)) := by
        rw [pl, ph, L_hcomp, L_I]
      have hb : V (L y (pack (Raw.m₂ r x k).hom))
          (H (L y (pack (e x z').inv)) (I (M.whiskerL y (M.whiskerL x k)))) =
          pack (M.whiskerL2 y (M.vcomp (Raw.m₂ r x k).hom (M.hcomp (e x z').inv (M.id₂ (M.whiskerL x k))))) := by
        rw [pl, pv, L_vcomp, ph, L_hcomp, L_I]
      have hc : H (L y (pack (e x z').inv)) (I (M.whiskerL y (M.whiskerL x k))) =
          pack (M.whiskerL2 y (M.hcomp (e x z').inv (M.id₂ (M.whiskerL x k)))) := by
        rw [pl, ph, L_hcomp, L_I]
      rw [ha, hb, H_V_left_any, ← ha, ← hb, ← pl y (Raw.m₂ r x k).hom, hc, H_V_left_any, pl, ← hc]
    rw [hDist1, ← pv (b.second x y z').hom, H_V_left_any, pv, H_V_left_any]
    simp only [pv_assoc]
    have hslide_inter :
        V (H (I (M.whiskerL y (Raw.R (normal d r u) x z'))) (pack (M.inter (Raw.R (normal d r u) x y) k)))
          (H (pack cs2) (I (M.whiskerL x (M.whiskerL y k)))) =
        V (H (L y (pack (e x z').hom)) (H (I (M.whiskerL (M.tensor y x) k)) (Rop z (pack (e x y).hom))))
          (H (I (M.whiskerL y (Raw.R r x z'))) (pack (M.inter (Raw.R r x y) k))) := by
      rw [hcs2, ph_assoc, I_whiskerL_comp x y k]
      have hint : V (pack (M.inter (Raw.R (normal d r u) x y) k))
          (H (Rop z' (pack (e x y).hom)) (I (M.whiskerL (M.tensor x y) k))) =
          V (H (I (M.whiskerL (M.tensor y x) k)) (Rop z (pack (e x y).hom)))
            (pack (M.inter (Raw.R r x y) k)) := by
        have hn := (pack_inter_nat (e x y).hom (M.id₂ k)).symm
        rw [L_I, L_I] at hn; exact hn
      rw [← pr (e x y).hom z', ← pr (e x y).hom z] at hint ⊢
      rw [← ph (M.whiskerR2 (e x y).hom z') (M.id₂ (M.whiskerL (M.tensor x y) k)),
        ← ph (M.id₂ (M.whiskerL (M.tensor y x) k)) (M.whiskerR2 (e x y).hom z)] at hint ⊢
      rw [← pl y (e x z').hom, ← H_V_distrib_any, V_I_left, hint, ← H_V_distrib_any, V_I_right]
    rw [← pv_assoc (H (I (M.whiskerL y (Raw.R (normal d r u) x z'))) _), hslide_inter, pv_assoc]
    have hcan_z' :
        V (H (H (L y (pack (e x z').inv)) (I (M.whiskerL y (M.whiskerL x k))))
            (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
          (H (L y (pack (e x z').hom)) (H (I (M.whiskerL (M.tensor y x) k)) (Rop z (pack (e x y).hom)))) =
        H (I (M.whiskerL y (Raw.R r x z'))) (H (I (M.whiskerL (M.tensor y x) k)) (Rop z (pack (e x y).hom))) := by
      rw [ph_assoc, I_whiskerL_comp y x k, ← pl y (e x z').inv, ← pl y (e x z').hom,
        ← pr (e x y).hom z, ← H_V_distrib3, pl, pl, L_vcomp_inv_hom, V_I_left, V_I_left]
    rw [← pv_assoc (H (H (L y (pack (e x z').inv)) _) _), hcan_z']
    have hup1 :
        V (H (L y (pack (Raw.m₂ r x k).hom)) (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
          (H (I (M.whiskerL y (Raw.R r x z'))) (H (I (M.whiskerL (M.tensor y x) k)) (Rop z (pack (e x y).hom)))) =
        V (H (I (M.whiskerL y (M.comp₁ (M.whiskerR k x) (Raw.R r x z)))) (Rop z (pack (e x y).hom)))
          (H (L y (pack (Raw.m₂ r x k).hom)) (I (M.whiskerR (Raw.R r x y) z))) := by
      rw [← ph_assoc, ← I_whiskerL_comp y x k, ← L_I y (Raw.R r x z'), ← L_I y (M.whiskerL x k),
        ← L_hcomp, hh, L_I, ← pr, ← pl, ← H_V_swap_any, H_V_swap'_any, pl, pr]
    rw [← pv_assoc (H (L y (pack (Raw.m₂ r x k).hom)) _), hup1, pv_assoc]
    have hup2 :
        V (H (H (I (M.whiskerL y (M.whiskerR k x))) (L y (pack (e x z).hom)))
            (I (M.whiskerR (Raw.R (normal d r u) x y) z)))
          (H (I (M.whiskerL y (M.comp₁ (M.whiskerR k x) (Raw.R r x z)))) (Rop z (pack (e x y).hom))) =
        H (I (M.whiskerR (M.whiskerL y k) x)) (pack cs1) := by
      rw [hcs1, ph_assoc, I_whisker_mid y k x, ← pl y (e x z).hom, ← pr (e x y).hom z]
      have hcomp : I (M.whiskerL y (M.comp₁ (M.whiskerR k x) (Raw.R r x z))) =
          H (I (M.whiskerL y (M.whiskerR k x))) (I (M.whiskerL y (Raw.R r x z))) := by
        rw [← L_I y (M.comp₁ _ _), ← hh, L_hcomp, L_I, L_I]
      rw [hcomp, ph_assoc, ← H_V_distrib3, V_I_left, V_I_right, V_I_left, pl, pr]
    rw [← pv_assoc (H (H (I (M.whiskerL y (M.whiskerR k x))) _) _), hup2]
  rw [hLHS, hRHS, h.hex₂_nat₃ x y k]

end NormalizeTransport

/-! ## Automatic Derivation of All 6 Hexagon Unit Laws from B1, B2, B3 + `squash` -/
section HexUnitLaws
variable {M : GrayMonoid} (d : UnitTest M) (r : Crossing (tensor M)) {b : SplitCells r}

private theorem pack_eq_I_of_idemp {x y : M.Obj} {f g : M.Hom x y}
    (i : M.homBicat.Iso2 f g) (h : V (pack i.hom) (pack i.hom) = pack i.hom) :
    pack i.hom = I f := by
  have hmem : V (pack i.hom) (pack i.hom) (.of i.hom) := h.symm ▸ rfl
  rcases hmem with ⟨_,_,_,_,_,_,_,hp,hq,_⟩
  unfold pack at hp hq; cases hp; cases hq
  have h1 := congrArg (fun P => V P (pack i.inv)) h
  rw [pv_assoc, pack_iso_hom_inv, V_I_right] at h1
  exact h1

private theorem I_whiskerL_eq {x y : M.Obj} (a : M.Obj) (e : x = y) :
    I (M.whiskerL a (M.eqToHom₁ e)) = I (M.eqToHom₁ (congrArg (M.tensor a) e)) := by
  rw [← L_I, L_eqToHom₁]

private theorem I_whiskerR_eq {x y : M.Obj} (e : x = y) (b : M.Obj) :
    I (M.whiskerR (M.eqToHom₁ e) b) = I (M.eqToHom₁ (congrArg (fun t => M.tensor t b) e)) := by
  rw [← R_I, R_eqToHom₁]

private theorem I_whiskerR_whiskerL_eq {x y : M.Obj} (a : M.Obj) (e : x = y) (b : M.Obj) :
    I (M.whiskerR (M.whiskerL a (M.eqToHom₁ e)) b) =
      I (M.eqToHom₁ (congrArg (fun t => M.tensor t b) (congrArg (M.tensor a) e))) := by
  rw [← R_I, I_whiskerL_eq, R_eqToHom₁]

private theorem I_whiskerL_whiskerR_eq {x y : M.Obj} (a : M.Obj) (e : x = y) (b : M.Obj) :
    I (M.whiskerL a (M.whiskerR (M.eqToHom₁ e) b)) =
      I (M.eqToHom₁ (congrArg (M.tensor a) (congrArg (fun t => M.tensor t b) e))) := by
  rw [← L_I, I_whiskerR_eq, L_eqToHom₁]

private theorem I_of_box_eq {x y z w : M.Obj} {f : M.Hom x y} {g : M.Hom z w}
    (h : Arrow.box f = Arrow.box g) : I f = I g := by
  cases h; rfl

private theorem H_eq_left_any {x y y' z : M.Obj} {f g : M.Hom x y} (e : y' = z) (t : M.Hom2 f g)
    (he : y = y') : H (I (M.eqToHom₁ e)) (pack t) = pack t := by
  subst he; exact H_eq_left e t

private theorem H_eq_right_any {x x' y z : M.Obj} {f g : M.Hom x y} (t : M.Hom2 f g) (e : z = x')
    (he : x = x') : H (pack t) (I (M.eqToHom₁ e)) = pack t := by
  subst he; exact H_eq_right t e

private theorem H_self_eq_V_self {x y x' y' : M.Obj} {f g : M.Hom x y}
    (u : M.Hom2 f g) (e : x' = y')
    (hf : Arrow.box f = Arrow.box (M.eqToHom₁ e))
    (hg : Arrow.box g = Arrow.box (M.eqToHom₁ e)) :
    H (pack u) (pack u) = V (pack u) (pack u) := by
  cases hf; cases hg; cases e
  rw [H_V_swap_any u u, H_eq_right, H_eq_left]

private theorem pack_moveIso {x y z w : M.Obj} {f g : M.Hom x y} {p q : M.Hom z w}
    (u : M.homBicat.Iso2 f g) (h : Arrow.box f = Arrow.box p) (k : Arrow.box g = Arrow.box q) :
    pack (moveIso u h k).hom = pack u.hom := by
  cases h; cases k; rfl

private theorem pack_pickAt_unitL (u : UnitCells r) (z : M.Obj)
    (dx : Decidable (M.unit = M.unit)) (dz : Decidable (z = M.unit)) :
    pack (pickAt r u M.unit z dx dz).iso.hom = pack (u.left z).hom ∧
    pack (pickAt r u M.unit z dx dz).iso.inv = pack (u.left z).inv := by
  cases dx with
  | isFalse h => exact (h rfl).elim
  | isTrue _ => exact ⟨rfl, rfl⟩

private theorem pack_ePick_unitL (u : UnitCells r) (z : M.Obj) :
    pack (ePick d r u M.unit z).hom = pack (u.left z).hom ∧
    pack (ePick d r u M.unit z).inv = pack (u.left z).inv :=
  pack_pickAt_unitL r u z (d M.unit) (d z)

private theorem pack_pickAt_unitR (u : UnitCells r) (x : M.Obj) (hne : x ≠ M.unit)
    (dx : Decidable (x = M.unit)) (du : Decidable (M.unit = M.unit)) :
    pack (pickAt r u x M.unit dx du).iso.hom = pack (u.right x).hom ∧
    pack (pickAt r u x M.unit dx du).iso.inv = pack (u.right x).inv := by
  cases dx with
  | isTrue h => exact (hne h).elim
  | isFalse _ =>
    cases du with
    | isFalse h => exact (h rfl).elim
    | isTrue _ => exact ⟨rfl, rfl⟩

private theorem pack_ePick_unitR (u : UnitCells r) (x : M.Obj) (hne : x ≠ M.unit) :
    pack (ePick d r u x M.unit).hom = pack (u.right x).hom ∧
    pack (ePick d r u x M.unit).inv = pack (u.right x).inv :=
  pack_pickAt_unitR r u x hne (d x) (d M.unit)

private theorem norm_hex₁_II (h : CoherentSplits r b) (z : M.Obj) :
    pack ((normalize d r (derivedUnits b) b).first M.unit M.unit z).hom =
      I (Raw.R (normal d r (derivedUnits b)) (M.tensor M.unit M.unit) z) := by
  let u := derivedUnits b
  rw [pack_normal_hex₁, R_unit, L_unit]
  obtain ⟨hL1, hL2⟩ := pack_ePick_unitL d r u z
  have huu : M.tensor M.unit M.unit = M.unit := M.G.id_comp₁ M.unit
  have hL3 : pack (ePick d r u (M.tensor M.unit M.unit) z).inv = pack (u.left z).inv := by
    have aux : ∀ {x y : M.Obj} (eq : x = y),
        pack (ePick d r u x z).inv = pack (ePick d r u y z).inv := by
      intro x y eq; cases eq; rfl
    exact (aux huu).trans hL2
  rw [hL1, hL3]
  -- Now `u.left z = leftUnit b z = squash _ (point r (M.unit, z)) h₀`!
  let f := Raw.R r M.unit z
  let e_eq : M.tensor M.unit z = M.tensor z M.unit :=
    (M.G.id_comp₁ z).trans (M.G.comp₁_id z).symm
  let h₀ : M.homBicat.Iso2 f (M.comp₁ f (M.comp₁ (M.eqToHom₁ e_eq.symm) f)) :=
    moveIso (M := M) (b.first M.unit M.unit z)
      (congrArg (fun a => Arrow.box (M := M) (Raw.R r a z)) (M.G.id_comp₁ M.unit))
      (by
        unfold GrayMonoid.splitFirst
        refine (dropL _ _).trans ?_
        exact splice _ _ f f _ _ (dropWR f) ((dropR _ _).trans (dropWL f)))
  have hh₀ : pack h₀.hom = pack (b.first M.unit M.unit z).hom := pack_moveIso _ _ _
  have hassoc : V (H (pack h₀.hom) (I f)) (pack h₀.hom) = V (H (I f) (pack h₀.hom)) (pack h₀.hom) := by
    rw [hh₀]
    have hB1 := h.hex₁_assoc M.unit M.unit M.unit z
    rw [R_unit, L_unit] at hB1
    have h1 : I (M.whiskerL (M.tensor M.unit M.unit) (Raw.R r M.unit z)) = I f := by
      have aux : ∀ {x y : M.Obj} (eq : x = y), I (M.whiskerL x f) = I (M.whiskerL y f) := by
        intro x y eq; cases eq; rfl
      exact (aux huu).trans (I_whiskerL_unit f)
    have h2 : I (M.whiskerR (Raw.R r M.unit z) (M.tensor M.unit M.unit)) = I f := by
      have aux : ∀ {x y : M.Obj} (eq : x = y), I (M.whiskerR f x) = I (M.whiskerR f y) := by
        intro x y eq; cases eq; rfl
      exact (aux huu).trans (I_whiskerR_unit f)
    have h3 : pack (b.first (M.tensor M.unit M.unit) M.unit z).hom = pack (b.first M.unit M.unit z).hom := by
      have aux : ∀ {x y : M.Obj} (eq : x = y), pack (b.first x M.unit z).hom = pack (b.first y M.unit z).hom := by
        intro x y eq; cases eq; rfl
      exact aux huu
    have h4 : pack (b.first M.unit (M.tensor M.unit M.unit) z).hom = pack (b.first M.unit M.unit z).hom := by
      have aux : ∀ {x y : M.Obj} (eq : x = y), pack (b.first M.unit x z).hom = pack (b.first M.unit y z).hom := by
        intro x y eq; cases eq; rfl
      exact aux huu
    rw [h1, h2, h3, h4] at hB1
    exact hB1
  have hcan := squash_cancel_left e_eq (point r (M.unit, z)) h₀ hassoc
  change V (H (pack (u.left z).hom) (I f)) (pack h₀.hom) = I f at hcan
  rw [H_V_swap'_any (u.left z).hom (u.left z).hom,
    H_eq_left_any e_eq (u.left z).hom e_eq.symm, ← hh₀, pv_assoc,
    ← pv_assoc (H (pack (u.left z).hom) (I f)), hcan, V_I_left, pack_iso_hom_inv]
  have hR_eq : I (Raw.R (normal d r u) (M.tensor M.unit M.unit) z) = I (M.eqToHom₁ e_eq) := by
    have aux : ∀ {x y : M.Obj} (eq : x = y),
        Arrow.box (M := M) (Raw.R (normal d r u) x z) = Arrow.box (Raw.R (normal d r u) y z) := by
      intro x y eq; cases eq; rfl
    exact I_of_box_eq ((aux huu).trans (congrArg (Arrow.box (M := M)) (normalLeft d r u z)))
  rw [hR_eq]

private theorem norm_hex₂_II (h : CoherentSplits r b) (x : M.Obj) :
    pack ((normalize d r (derivedUnits b) b).second x M.unit M.unit).hom =
      I (Raw.R (normal d r (derivedUnits b)) x (M.tensor M.unit M.unit)) := by
  let u := derivedUnits b
  by_cases hx : x = M.unit
  · subst x
    let k := (normalize d r u b).second M.unit M.unit M.unit
    have hm := norm_hex_mixed d r u h M.unit M.unit M.unit M.unit
    have huu : M.tensor M.unit M.unit = M.unit := M.G.id_comp₁ M.unit
    have hR1 : Raw.R (normal d r u) M.unit M.unit = M.eqToHom₁ rfl := normalLeft d r u M.unit
    have hint : pack (M.inter (Raw.R (normal d r u) M.unit M.unit) (Raw.R (normal d r u) M.unit M.unit)) =
        I (M.whiskerL (M.tensor M.unit M.unit) (M.eqToHom₁ (rfl : M.tensor M.unit M.unit = M.tensor M.unit M.unit))) := by
      rw [hR1]; exact pack_inter_eq_left
    have hf1 : pack ((normalize d r u b).first M.unit M.unit M.unit).hom =
        I (Raw.R (normal d r u) (M.tensor M.unit M.unit) M.unit) := norm_hex₁_II d r h M.unit
    have hf2 : pack ((normalize d r u b).first M.unit M.unit (M.tensor M.unit M.unit)).hom =
        I (Raw.R (normal d r u) (M.tensor M.unit M.unit) (M.tensor M.unit M.unit)) :=
      norm_hex₁_II d r h (M.tensor M.unit M.unit)
    rw [R_unit, L_unit, L_unit, R_unit, hf1, hf2, hint] at hm
    have htopI : H (I (M.whiskerR (M.whiskerL M.unit (Raw.R (normal d r u) M.unit M.unit)) M.unit))
        (H (I (M.whiskerL (M.tensor M.unit M.unit) (M.eqToHom₁ (rfl : M.tensor M.unit M.unit = M.tensor M.unit M.unit))))
          (I (M.whiskerL M.unit (M.whiskerR (Raw.R (normal d r u) M.unit M.unit) M.unit)))) =
        I (M.eqToHom₁ (rfl : M.tensor M.unit M.unit = M.tensor M.unit M.unit)) := by
      rw [I_whiskerR_unit, I_whiskerL_unit, ← I_whiskerL_comp, I_whiskerL_unit, I_whiskerL_unit,
        I_whiskerL_unit, I_whiskerR_unit, hR1, H_eq_left, H_eq_left]
    rw [htopI] at hm
    have hsrc : Arrow.box (M := M) (Raw.R (normal d r u) M.unit (M.tensor M.unit M.unit)) =
        Arrow.box (M.eqToHom₁ (rfl : M.tensor M.unit M.unit = M.tensor M.unit M.unit)) := by
      rw [normalLeft d r u (M.tensor M.unit M.unit)]
      have aux : ∀ {a c : M.Obj} (ea : a = c),
          Arrow.box (M := M) (M.eqToHom₁ ((M.G.id_comp₁ a).trans (M.G.comp₁_id a).symm)) =
            Arrow.box (M.eqToHom₁ ((M.G.id_comp₁ c).trans (M.G.comp₁_id c).symm)) := by
        intro a c ea; cases ea; rfl
      exact aux huu
    have htgt : Arrow.box (M := M) (M.splitSecond (Raw.R (normal d r u)) M.unit M.unit M.unit) =
        Arrow.box (M.eqToHom₁ (rfl : M.tensor M.unit M.unit = M.tensor M.unit M.unit)) := by
      unfold GrayMonoid.splitSecond
      refine (dropL _ _).trans ?_
      refine (splice _ _ (Raw.R (normal d r u) M.unit M.unit) (Raw.R (normal d r u) M.unit M.unit)
        _ (rfl : M.tensor M.unit M.unit = M.tensor M.unit M.unit) (dropWL _) ((dropR _ _).trans (dropWR _))).trans ?_
      rw [hR1]; exact (dropL _ _).trans (dropL _ _)
    have hHV : H (pack k.hom) (pack k.hom) = V (pack k.hom) (pack k.hom) :=
      H_self_eq_V_self k.hom rfl hsrc htgt
    have hI_eq : ∀ {a c : M.Obj} (ea : a = M.unit) (ec : c = M.unit),
        I (Raw.R (normal d r u) a c) = I (M.eqToHom₁ (rfl : M.tensor M.unit M.unit = M.tensor M.unit M.unit)) := by
      rintro a c rfl rfl; rw [hR1]
    have hI_uu_u : I (Raw.R (normal d r u) (M.tensor M.unit M.unit) M.unit) =
        I (M.eqToHom₁ (rfl : M.tensor M.unit M.unit = M.tensor M.unit M.unit)) := hI_eq huu rfl
    have hI_uu_uu : I (Raw.R (normal d r u) (M.tensor M.unit M.unit) (M.tensor M.unit M.unit)) =
        I (M.eqToHom₁ (rfl : M.tensor M.unit M.unit = M.tensor M.unit M.unit)) := hI_eq huu huu
    have hk_eq : pack ((normalize d r u b).second (M.tensor M.unit M.unit) M.unit M.unit).hom = pack k.hom := by
      have aux : ∀ {a c : M.Obj} (eq : a = c),
          pack ((normalize d r u b).second a M.unit M.unit).hom =
            pack ((normalize d r u b).second c M.unit M.unit).hom := by
        intro a c eq; cases eq; rfl
      exact aux huu
    change V (I (M.eqToHom₁ (rfl : M.tensor M.unit M.unit = M.tensor M.unit M.unit)))
        (V (H (pack k.hom) (pack k.hom)) (I (Raw.R (normal d r u) (M.tensor M.unit M.unit) (M.tensor M.unit M.unit)))) =
      V (H (I (Raw.R (normal d r u) (M.tensor M.unit M.unit) M.unit))
          (I (Raw.R (normal d r u) (M.tensor M.unit M.unit) M.unit)))
        (pack ((normalize d r u b).second (M.tensor M.unit M.unit) M.unit M.unit).hom) at hm
    rw [hHV, hI_uu_u, hI_uu_uu, hk_eq, H_eq_left] at hm
    have hI_k : I (M.eqToHom₁ (rfl : M.tensor M.unit M.unit = M.tensor M.unit M.unit)) =
        I (Raw.R (normal d r u) M.unit (M.tensor M.unit M.unit)) := (I_of_box_eq hsrc).symm
    have hI_k' : I (M.eqToHom₁ (rfl : M.tensor M.unit M.unit = M.tensor M.unit M.unit)) =
        I (M.splitSecond (Raw.R (normal d r u)) M.unit M.unit M.unit) := (I_of_box_eq htgt).symm
    rw [pv_assoc, hI_k, V_I_right, ← hI_k, hI_k', ← pv_assoc, V_I_left] at hm
    change V (pack k.hom) (pack k.hom) = V (I (M.eqToHom₁ (rfl : M.tensor M.unit M.unit = M.tensor M.unit M.unit))) (pack k.hom) at hm
    rw [hI_k', V_I_left] at hm
    exact pack_eq_I_of_idemp k hm
  · -- `x ≠ M.unit`: `ePick x M.unit = u.right x = rightUnit b x`, exact dual of `norm_hex₁_II`!
    rw [pack_normal_hex₂, L_unit, R_unit]
    obtain ⟨hR1, hR2⟩ := pack_ePick_unitR d r u x hx
    have huu : M.tensor M.unit M.unit = M.unit := M.G.id_comp₁ M.unit
    have hR3 : pack (ePick d r u x (M.tensor M.unit M.unit)).inv = pack (u.right x).inv := by
      have aux : ∀ {y z : M.Obj} (eq : y = z),
          pack (ePick d r u x y).inv = pack (ePick d r u x z).inv := by
        intro y z eq; cases eq; rfl
      exact (aux huu).trans hR2
    rw [hR1, hR3]
    let f := Raw.R r x M.unit
    let e_eq : M.tensor x M.unit = M.tensor M.unit x :=
      (M.G.comp₁_id x).trans (M.G.id_comp₁ x).symm
    let h₀ : M.homBicat.Iso2 f (M.comp₁ f (M.comp₁ (M.eqToHom₁ e_eq.symm) f)) :=
      moveIso (M := M) (b.second x M.unit M.unit)
        (congrArg (fun a => Arrow.box (M := M) (Raw.R r x a)) (M.G.id_comp₁ M.unit))
        (by
          unfold GrayMonoid.splitSecond
          refine (dropL _ _).trans ?_
          exact splice _ _ f f _ _ (dropWL f) ((dropR _ _).trans (dropWR f)))
    have hh₀ : pack h₀.hom = pack (b.second x M.unit M.unit).hom := pack_moveIso _ _ _
    have hassoc : V (H (pack h₀.hom) (I f)) (pack h₀.hom) = V (H (I f) (pack h₀.hom)) (pack h₀.hom) := by
      rw [hh₀]
      have hB2 := h.hex₂_assoc x M.unit M.unit M.unit
      rw [R_unit, L_unit] at hB2
      have h1 : I (M.whiskerL (M.tensor M.unit M.unit) (Raw.R r x M.unit)) = I f := by
        have aux : ∀ {a c : M.Obj} (eq : a = c), I (M.whiskerL a f) = I (M.whiskerL c f) := by
          intro a c eq; cases eq; rfl
        exact (aux huu).trans (I_whiskerL_unit f)
      have h2 : I (M.whiskerR (Raw.R r x M.unit) (M.tensor M.unit M.unit)) = I f := by
        have aux : ∀ {a c : M.Obj} (eq : a = c), I (M.whiskerR f a) = I (M.whiskerR f c) := by
          intro a c eq; cases eq; rfl
        exact (aux huu).trans (I_whiskerR_unit f)
      have h3 : pack (b.second x (M.tensor M.unit M.unit) M.unit).hom = pack (b.second x M.unit M.unit).hom := by
        have aux : ∀ {a c : M.Obj} (eq : a = c), pack (b.second x a M.unit).hom = pack (b.second x c M.unit).hom := by
          intro a c eq; cases eq; rfl
        exact aux huu
      have h4 : pack (b.second x M.unit (M.tensor M.unit M.unit)).hom = pack (b.second x M.unit M.unit).hom := by
        have aux : ∀ {a c : M.Obj} (eq : a = c), pack (b.second x M.unit a).hom = pack (b.second x M.unit c).hom := by
          intro a c eq; cases eq; rfl
        exact aux huu
      rw [h1, h2, h3, h4] at hB2
      exact hB2.symm
    have hcan := squash_cancel_left e_eq (point r (x, M.unit)) h₀ hassoc
    change V (H (pack (u.right x).hom) (I f)) (pack h₀.hom) = I f at hcan
    rw [H_V_swap'_any (u.right x).hom (u.right x).hom,
      H_eq_left_any e_eq (u.right x).hom e_eq.symm, ← hh₀, pv_assoc,
      ← pv_assoc (H (pack (u.right x).hom) (I f)), hcan, V_I_left, pack_iso_hom_inv]
    have hR_eq : I (Raw.R (normal d r u) x (M.tensor M.unit M.unit)) = I (M.eqToHom₁ e_eq) := by
      have aux : ∀ {a c : M.Obj} (eq : a = c),
          Arrow.box (M := M) (Raw.R (normal d r u) x a) = Arrow.box (Raw.R (normal d r u) x c) := by
        intro a c eq; cases eq; rfl
      exact I_of_box_eq ((aux huu).trans (congrArg (Arrow.box (M := M)) (normalRight d r u x)))
    rw [hR_eq]

private theorem norm_hex₁_unitL (h : CoherentSplits r b) (y z : M.Obj) :
    M.hom2Cat.IsEqToHom₂ ((normalize d r (derivedUnits b) b).first M.unit y z).hom := by
  let u := derivedUnits b
  let k := (normalize d r u b).first M.unit y z
  have hB1 := norm_hex₁_assoc d r u h M.unit M.unit y z
  have huu : M.tensor M.unit M.unit = M.unit := M.G.id_comp₁ M.unit
  have huy : M.tensor M.unit y = y := M.G.id_comp₁ y
  have h1 : pack ((normalize d r u b).first M.unit M.unit z).hom =
      I (Raw.R (normal d r u) (M.tensor M.unit M.unit) z) := norm_hex₁_II d r h z
  have h2 : pack ((normalize d r u b).first (M.tensor M.unit M.unit) y z).hom = pack k.hom := by
    have aux : ∀ {a c : M.Obj} (eq : a = c),
        pack ((normalize d r u b).first a y z).hom = pack ((normalize d r u b).first c y z).hom := by
      intro a c eq; cases eq; rfl
    exact aux huu
  have h3 : pack ((normalize d r u b).first M.unit (M.tensor M.unit y) z).hom = pack k.hom := by
    have aux : ∀ {a c : M.Obj} (eq : a = c),
        pack ((normalize d r u b).first M.unit a z).hom = pack ((normalize d r u b).first M.unit c z).hom := by
      intro a c eq; cases eq; rfl
    exact aux huy
  rw [h1, h2, h3, L_unit, normalLeft d r u z, I_whiskerR_eq] at hB1
  rw [H_eq_left_any _ _ (by simp only [GrayMonoid.tensor, GrayMonoid.unit, M.G.id_comp₁])] at hB1
  have hL : H (Rop y (I (Raw.R (normal d r u) (M.tensor M.unit M.unit) z)))
      (I (M.whiskerL (M.tensor M.unit M.unit) (Raw.R (normal d r u) y z))) =
      I (Raw.R (normal d r u) y z) := by
    have hRu : I (Raw.R (normal d r u) (M.tensor M.unit M.unit) z) =
        I (M.eqToHom₁ ((M.G.id_comp₁ z).trans (M.G.comp₁_id z).symm)) := by
      have aux : ∀ {a : M.Obj} (eq : a = M.unit),
          Arrow.box (M := M) (Raw.R (normal d r u) a z) = Arrow.box (Raw.R (normal d r u) M.unit z) := by
        intro a eq; cases eq; rfl
      exact I_of_box_eq ((aux huu).trans (congrArg (Arrow.box (M := M)) (normalLeft d r u z)))
    have hI2 : I (M.whiskerL (M.tensor M.unit M.unit) (Raw.R (normal d r u) y z)) =
        I (Raw.R (normal d r u) y z) := by
      have aux : ∀ {a : M.Obj} (eq : a = M.unit),
          I (M.whiskerL a (Raw.R (normal d r u) y z)) = I (M.whiskerL M.unit (Raw.R (normal d r u) y z)) := by
        intro a eq; cases eq; rfl
      exact (aux huu).trans (I_whiskerL_unit _)
    rw [hRu, R_eqToHom₁, hI2]
    exact H_eq_left_any _ _ (by simp only [GrayMonoid.tensor, M.G.id_comp₁])
  rw [hL] at hB1
  have hI_k : I (Raw.R (normal d r u) y z) = I (M.splitFirst (Raw.R (normal d r u)) M.unit y z) := by
    apply (I_of_box_eq ?_).symm
    unfold GrayMonoid.splitFirst
    refine (dropL _ _).trans ?_
    rw [normalLeft d r u z]
    have hW : Arrow.box (M := M) (M.whiskerR (M.eqToHom₁ ((M.G.id_comp₁ z).trans (M.G.comp₁_id z).symm)) y) =
        Arrow.box (M.eqToHom₁ (congrArg (fun t => M.tensor t y) ((M.G.id_comp₁ z).trans (M.G.comp₁_id z).symm))) := by
      have aux : ∀ {a c : M.Obj} (eq : a = c),
          Arrow.box (M := M) (M.whiskerR (M.eqToHom₁ eq) y) =
            Arrow.box (M.eqToHom₁ (congrArg (fun t => M.tensor t y) eq)) := by
        intro a c eq; cases eq; exact congrArg (Arrow.box (M := M)) (M.G.whiskerR₂_id a y)
      exact aux _
    refine (splice _ _ _ _ _ (by simp only [GrayMonoid.tensor, M.G.id_comp₁]) hW ((dropR _ _).trans (dropWL _))).trans ?_
    exact (dropL _ _).trans (dropL _ _)
  rw [hI_k, V_I_left] at hB1
  exact Raw.pure (pack_eq_I_of_idemp k hB1.symm)

private theorem norm_hex₁_unitM (h : CoherentSplits r b) (x z : M.Obj) :
    M.hom2Cat.IsEqToHom₂ ((normalize d r (derivedUnits b) b).first x M.unit z).hom := by
  let u := derivedUnits b
  let k := (normalize d r u b).first x M.unit z
  have hB1 := norm_hex₁_assoc d r u h x M.unit M.unit z
  have hxu : M.tensor x M.unit = x := M.G.comp₁_id x
  have huu : M.tensor M.unit M.unit = M.unit := M.G.id_comp₁ M.unit
  have h1 : pack ((normalize d r u b).first M.unit M.unit z).hom =
      I (Raw.R (normal d r u) (M.tensor M.unit M.unit) z) := norm_hex₁_II d r h z
  have h2 : pack ((normalize d r u b).first (M.tensor x M.unit) M.unit z).hom = pack k.hom := by
    have aux : ∀ {a c : M.Obj} (eq : a = c),
        pack ((normalize d r u b).first a M.unit z).hom = pack ((normalize d r u b).first c M.unit z).hom := by
      intro a c eq; cases eq; rfl
    exact aux hxu
  have h3 : pack ((normalize d r u b).first x (M.tensor M.unit M.unit) z).hom = pack k.hom := by
    have aux : ∀ {a c : M.Obj} (eq : a = c),
        pack ((normalize d r u b).first x a z).hom = pack ((normalize d r u b).first x c z).hom := by
      intro a c eq; cases eq; rfl
    exact aux huu
  rw [h1, h2, h3, R_unit, normalLeft d r u z, I_whiskerL_eq] at hB1
  rw [H_eq_right_any _ _ (by simp only [GrayMonoid.tensor, GrayMonoid.unit, M.G.comp₁_id])] at hB1
  have hR : H (I (M.whiskerR (Raw.R (normal d r u) x z) (M.tensor M.unit M.unit)))
      (L x (I (Raw.R (normal d r u) (M.tensor M.unit M.unit) z))) =
      I (Raw.R (normal d r u) x z) := by
    have hRu : I (Raw.R (normal d r u) (M.tensor M.unit M.unit) z) =
        I (M.eqToHom₁ ((M.G.id_comp₁ z).trans (M.G.comp₁_id z).symm)) := by
      have aux : ∀ {a : M.Obj} (eq : a = M.unit),
          Arrow.box (M := M) (Raw.R (normal d r u) a z) = Arrow.box (Raw.R (normal d r u) M.unit z) := by
        intro a eq; cases eq; rfl
      exact I_of_box_eq ((aux huu).trans (congrArg (Arrow.box (M := M)) (normalLeft d r u z)))
    have hI1 : I (M.whiskerR (Raw.R (normal d r u) x z) (M.tensor M.unit M.unit)) =
        I (Raw.R (normal d r u) x z) := by
      have aux : ∀ {a : M.Obj} (eq : a = M.unit),
          I (M.whiskerR (Raw.R (normal d r u) x z) a) = I (M.whiskerR (Raw.R (normal d r u) x z) M.unit) := by
        intro a eq; cases eq; rfl
      exact (aux huu).trans (I_whiskerR_unit _)
    rw [hRu, L_eqToHom₁, hI1]
    exact H_eq_right_any _ _ (by simp only [GrayMonoid.tensor, M.G.comp₁_id])
  rw [hR] at hB1
  have hI_k : I (Raw.R (normal d r u) x z) = I (M.splitFirst (Raw.R (normal d r u)) x M.unit z) := by
    apply (I_of_box_eq ?_).symm
    unfold GrayMonoid.splitFirst
    refine (dropL _ _).trans ?_
    rw [normalLeft d r u z]
    have hW : Arrow.box (M := M) (M.whiskerL x (M.eqToHom₁ ((M.G.id_comp₁ z).trans (M.G.comp₁_id z).symm))) =
        Arrow.box (M.eqToHom₁ (congrArg (M.tensor x) ((M.G.id_comp₁ z).trans (M.G.comp₁_id z).symm))) := by
      have aux : ∀ {a c : M.Obj} (eq : a = c),
          Arrow.box (M := M) (M.whiskerL x (M.eqToHom₁ eq)) =
            Arrow.box (M.eqToHom₁ (congrArg (M.tensor x) eq)) := by
        intro a c eq; cases eq; exact congrArg (Arrow.box (M := M)) (M.G.whiskerL₂_id x a)
      exact aux _
    refine (splice _ _ _ _ _ (by simp only [GrayMonoid.tensor, M.G.comp₁_id]) (dropWR _) ((dropR _ _).trans hW)).trans ?_
    have hcomp_eq : ∀ {a₁ a₂ a₃ : M.Obj} (e₁ : a₂ = a₃) (e₂ : a₁ = a₂),
        M.comp₁ (M.eqToHom₁ e₁) (M.eqToHom₁ e₂) = M.eqToHom₁ (e₂.trans e₁) := by
      rintro a₁ a₂ a₃ rfl rfl; exact M.hom2Cat.id_comp₁ _
    rw [hcomp_eq]; exact dropR _ _
  rw [hI_k, V_I_left] at hB1
  exact Raw.pure (pack_eq_I_of_idemp k hB1)

private theorem norm_hex₂_unitM (h : CoherentSplits r b) (x z : M.Obj) :
    M.hom2Cat.IsEqToHom₂ ((normalize d r (derivedUnits b) b).second x M.unit z).hom := by
  let u := derivedUnits b
  let k := (normalize d r u b).second x M.unit z
  have hB2 := norm_hex₂_assoc d r u h x M.unit M.unit z
  have huu : M.tensor M.unit M.unit = M.unit := M.G.id_comp₁ M.unit
  have huz : M.tensor M.unit z = z := M.G.id_comp₁ z
  have h1 : pack ((normalize d r u b).second x M.unit M.unit).hom =
      I (Raw.R (normal d r u) x (M.tensor M.unit M.unit)) := norm_hex₂_II d r h x
  have h2 : pack ((normalize d r u b).second x (M.tensor M.unit M.unit) z).hom = pack k.hom := by
    have aux : ∀ {a c : M.Obj} (eq : a = c),
        pack ((normalize d r u b).second x a z).hom = pack ((normalize d r u b).second x c z).hom := by
      intro a c eq; cases eq; rfl
    exact aux huu
  have h3 : pack ((normalize d r u b).second x M.unit (M.tensor M.unit z)).hom = pack k.hom := by
    have aux : ∀ {a c : M.Obj} (eq : a = c),
        pack ((normalize d r u b).second x M.unit a).hom = pack ((normalize d r u b).second x M.unit c).hom := by
      intro a c eq; cases eq; rfl
    exact aux huz
  rw [h1, h2, h3, L_unit, normalRight d r u x, I_whiskerR_eq] at hB2
  rw [H_eq_right_any _ _ (by simp only [GrayMonoid.tensor, GrayMonoid.unit, M.G.id_comp₁])] at hB2
  have hL : H (I (M.whiskerL (M.tensor M.unit M.unit) (Raw.R (normal d r u) x z)))
      (Rop z (I (Raw.R (normal d r u) x (M.tensor M.unit M.unit)))) =
      I (Raw.R (normal d r u) x z) := by
    have hRu : I (Raw.R (normal d r u) x (M.tensor M.unit M.unit)) =
        I (M.eqToHom₁ ((M.G.comp₁_id x).trans (M.G.id_comp₁ x).symm)) := by
      have aux : ∀ {a : M.Obj} (eq : a = M.unit),
          Arrow.box (M := M) (Raw.R (normal d r u) x a) = Arrow.box (Raw.R (normal d r u) x M.unit) := by
        intro a eq; cases eq; rfl
      exact I_of_box_eq ((aux huu).trans (congrArg (Arrow.box (M := M)) (normalRight d r u x)))
    have hI1 : I (M.whiskerL (M.tensor M.unit M.unit) (Raw.R (normal d r u) x z)) =
        I (Raw.R (normal d r u) x z) := by
      have aux : ∀ {a : M.Obj} (eq : a = M.unit),
          I (M.whiskerL a (Raw.R (normal d r u) x z)) = I (M.whiskerL M.unit (Raw.R (normal d r u) x z)) := by
        intro a eq; cases eq; rfl
      exact (aux huu).trans (I_whiskerL_unit _)
    rw [hRu, R_eqToHom₁, hI1]
    exact H_eq_right_any _ _ (by simp only [GrayMonoid.tensor, M.G.id_comp₁])
  rw [hL] at hB2
  have hI_k : I (Raw.R (normal d r u) x z) = I (M.splitSecond (Raw.R (normal d r u)) x M.unit z) := by
    apply (I_of_box_eq ?_).symm
    unfold GrayMonoid.splitSecond
    refine (dropL _ _).trans ?_
    rw [normalRight d r u x]
    have hW : Arrow.box (M := M) (M.whiskerR (M.eqToHom₁ ((M.G.comp₁_id x).trans (M.G.id_comp₁ x).symm)) z) =
        Arrow.box (M.eqToHom₁ (congrArg (fun t => M.tensor t z) ((M.G.comp₁_id x).trans (M.G.id_comp₁ x).symm))) := by
      have aux : ∀ {a c : M.Obj} (eq : a = c),
          Arrow.box (M := M) (M.whiskerR (M.eqToHom₁ eq) z) =
            Arrow.box (M.eqToHom₁ (congrArg (fun t => M.tensor t z) eq)) := by
        intro a c eq; cases eq; exact congrArg (Arrow.box (M := M)) (M.G.whiskerR₂_id a z)
      exact aux _
    refine (splice _ _ _ _ _ (by simp only [GrayMonoid.tensor, M.G.id_comp₁]) (dropWL _) ((dropR _ _).trans hW)).trans ?_
    have hcomp_eq : ∀ {a₁ a₂ a₃ : M.Obj} (e₁ : a₂ = a₃) (e₂ : a₁ = a₂),
        M.comp₁ (M.eqToHom₁ e₁) (M.eqToHom₁ e₂) = M.eqToHom₁ (e₂.trans e₁) := by
      rintro a₁ a₂ a₃ rfl rfl; exact M.hom2Cat.id_comp₁ _
    rw [hcomp_eq]; exact dropR _ _
  rw [hI_k, V_I_left] at hB2
  exact Raw.pure (pack_eq_I_of_idemp k hB2.symm)

private theorem norm_hex₂_unitR (h : CoherentSplits r b) (x y : M.Obj) :
    M.hom2Cat.IsEqToHom₂ ((normalize d r (derivedUnits b) b).second x y M.unit).hom := by
  let u := derivedUnits b
  let k := (normalize d r u b).second x y M.unit
  have hB2 := norm_hex₂_assoc d r u h x y M.unit M.unit
  have hyu : M.tensor y M.unit = y := M.G.comp₁_id y
  have huu : M.tensor M.unit M.unit = M.unit := M.G.id_comp₁ M.unit
  have h1 : pack ((normalize d r u b).second x M.unit M.unit).hom =
      I (Raw.R (normal d r u) x (M.tensor M.unit M.unit)) := norm_hex₂_II d r h x
  have h2 : pack ((normalize d r u b).second x (M.tensor y M.unit) M.unit).hom = pack k.hom := by
    have aux : ∀ {a c : M.Obj} (eq : a = c),
        pack ((normalize d r u b).second x a M.unit).hom = pack ((normalize d r u b).second x c M.unit).hom := by
      intro a c eq; cases eq; rfl
    exact aux hyu
  have h3 : pack ((normalize d r u b).second x y (M.tensor M.unit M.unit)).hom = pack k.hom := by
    have aux : ∀ {a c : M.Obj} (eq : a = c),
        pack ((normalize d r u b).second x y a).hom = pack ((normalize d r u b).second x y c).hom := by
      intro a c eq; cases eq; rfl
    exact aux huu
  rw [h1, h2, h3, R_unit, normalRight d r u x, I_whiskerL_eq] at hB2
  rw [H_eq_left_any _ _ (by simp only [GrayMonoid.tensor, GrayMonoid.unit, M.G.comp₁_id])] at hB2
  have hR : H (L y (I (Raw.R (normal d r u) x (M.tensor M.unit M.unit))))
      (I (M.whiskerR (Raw.R (normal d r u) x y) (M.tensor M.unit M.unit))) =
      I (Raw.R (normal d r u) x y) := by
    have hRu : I (Raw.R (normal d r u) x (M.tensor M.unit M.unit)) =
        I (M.eqToHom₁ ((M.G.comp₁_id x).trans (M.G.id_comp₁ x).symm)) := by
      have aux : ∀ {a : M.Obj} (eq : a = M.unit),
          Arrow.box (M := M) (Raw.R (normal d r u) x a) = Arrow.box (Raw.R (normal d r u) x M.unit) := by
        intro a eq; cases eq; rfl
      exact I_of_box_eq ((aux huu).trans (congrArg (Arrow.box (M := M)) (normalRight d r u x)))
    have hI2 : I (M.whiskerR (Raw.R (normal d r u) x y) (M.tensor M.unit M.unit)) =
        I (Raw.R (normal d r u) x y) := by
      have aux : ∀ {a : M.Obj} (eq : a = M.unit),
          I (M.whiskerR (Raw.R (normal d r u) x y) a) = I (M.whiskerR (Raw.R (normal d r u) x y) M.unit) := by
        intro a eq; cases eq; rfl
      exact (aux huu).trans (I_whiskerR_unit _)
    rw [hRu, L_eqToHom₁, hI2]
    exact H_eq_left_any _ _ (by simp only [GrayMonoid.tensor, M.G.comp₁_id])
  rw [hR] at hB2
  have hI_k : I (Raw.R (normal d r u) x y) = I (M.splitSecond (Raw.R (normal d r u)) x y M.unit) := by
    apply (I_of_box_eq ?_).symm
    unfold GrayMonoid.splitSecond
    refine (dropL _ _).trans ?_
    rw [normalRight d r u x]
    have hW : Arrow.box (M := M) (M.whiskerL y (M.eqToHom₁ ((M.G.comp₁_id x).trans (M.G.id_comp₁ x).symm))) =
        Arrow.box (M.eqToHom₁ (congrArg (M.tensor y) ((M.G.comp₁_id x).trans (M.G.id_comp₁ x).symm))) := by
      have aux : ∀ {a c : M.Obj} (eq : a = c),
          Arrow.box (M := M) (M.whiskerL y (M.eqToHom₁ eq)) =
            Arrow.box (M.eqToHom₁ (congrArg (M.tensor y) eq)) := by
        intro a c eq; cases eq; exact congrArg (Arrow.box (M := M)) (M.G.whiskerL₂_id y a)
      exact aux _
    refine (splice _ _ _ _ _ (by simp only [GrayMonoid.tensor, M.G.comp₁_id]) hW ((dropR _ _).trans (dropWR _))).trans ?_
    exact (dropL _ _).trans (dropL _ _)
  rw [hI_k, V_I_left] at hB2
  exact Raw.pure (pack_eq_I_of_idemp k hB2)

private theorem norm_hex₁_unitR (h : CoherentSplits r b) (x y : M.Obj) :
    M.hom2Cat.IsEqToHom₂ ((normalize d r (derivedUnits b) b).first x y M.unit).hom := by
  let u := derivedUnits b
  let k := (normalize d r u b).first x y M.unit
  have hm := norm_hex_mixed d r u h x y M.unit M.unit
  have huu : M.tensor M.unit M.unit = M.unit := M.G.id_comp₁ M.unit
  have hs1 : pack ((normalize d r u b).second x M.unit M.unit).hom =
      I (Raw.R (normal d r u) x (M.tensor M.unit M.unit)) := norm_hex₂_II d r h x
  have hs2 : pack ((normalize d r u b).second y M.unit M.unit).hom =
      I (Raw.R (normal d r u) y (M.tensor M.unit M.unit)) := norm_hex₂_II d r h y
  have hs3 : pack ((normalize d r u b).second (M.tensor x y) M.unit M.unit).hom =
      I (Raw.R (normal d r u) (M.tensor x y) (M.tensor M.unit M.unit)) := norm_hex₂_II d r h (M.tensor x y)
  have hf_eq : pack ((normalize d r u b).first x y (M.tensor M.unit M.unit)).hom = pack k.hom := by
    have aux : ∀ {a c : M.Obj} (eq : a = c),
        pack ((normalize d r u b).first x y a).hom = pack ((normalize d r u b).first x y c).hom := by
      intro a c eq; cases eq; rfl
    exact aux huu
  rw [hs1, hs2, hs3, hf_eq, L_unit, R_unit] at hm
  have hRx : Raw.R (normal d r u) x M.unit = M.eqToHom₁ ((M.G.comp₁_id x).trans (M.G.id_comp₁ x).symm) :=
    normalRight d r u x
  have hRy : Raw.R (normal d r u) y M.unit = M.eqToHom₁ ((M.G.comp₁_id y).trans (M.G.id_comp₁ y).symm) :=
    normalRight d r u y
  have hRxu : I (Raw.R (normal d r u) x (M.tensor M.unit M.unit)) =
      I (M.eqToHom₁ ((M.G.comp₁_id x).trans (M.G.id_comp₁ x).symm)) := by
    have aux : ∀ {a : M.Obj} (eq : a = M.unit),
        Arrow.box (M := M) (Raw.R (normal d r u) x a) = Arrow.box (Raw.R (normal d r u) x M.unit) := by
      intro a eq; cases eq; rfl
    exact I_of_box_eq ((aux huu).trans (congrArg (Arrow.box (M := M)) hRx))
  have hRyu : I (Raw.R (normal d r u) y (M.tensor M.unit M.unit)) =
      I (M.eqToHom₁ ((M.G.comp₁_id y).trans (M.G.id_comp₁ y).symm)) := by
    have aux : ∀ {a : M.Obj} (eq : a = M.unit),
        Arrow.box (M := M) (Raw.R (normal d r u) y a) = Arrow.box (Raw.R (normal d r u) y M.unit) := by
      intro a eq; cases eq; rfl
    exact I_of_box_eq ((aux huu).trans (congrArg (Arrow.box (M := M)) hRy))
  have hRxyu : I (Raw.R (normal d r u) (M.tensor x y) (M.tensor M.unit M.unit)) =
      I (M.eqToHom₁ ((M.G.comp₁_id (M.tensor x y)).trans (M.G.id_comp₁ (M.tensor x y)).symm)) := by
    have aux : ∀ {a : M.Obj} (eq : a = M.unit),
        Arrow.box (M := M) (Raw.R (normal d r u) (M.tensor x y) a) =
          Arrow.box (Raw.R (normal d r u) (M.tensor x y) M.unit) := by
      intro a eq; cases eq; rfl
    exact I_of_box_eq ((aux huu).trans (congrArg (Arrow.box (M := M)) (normalRight d r u (M.tensor x y))))
  have hsrc : Arrow.box (M := M) (Raw.R (normal d r u) (M.tensor x y) M.unit) =
      Arrow.box (M.eqToHom₁ ((M.G.comp₁_id (M.tensor x y)).trans (M.G.id_comp₁ (M.tensor x y)).symm)) :=
    congrArg (Arrow.box (M := M)) (normalRight d r u (M.tensor x y))
  have htgt : Arrow.box (M := M) (M.splitFirst (Raw.R (normal d r u)) x y M.unit) =
      Arrow.box (M.eqToHom₁ ((M.G.comp₁_id (M.tensor x y)).trans (M.G.id_comp₁ (M.tensor x y)).symm)) := by
    unfold GrayMonoid.splitFirst
    refine (dropL _ _).trans ?_
    rw [hRx, hRy]
    have hW1 : Arrow.box (M := M) (M.whiskerR (M.eqToHom₁ ((M.G.comp₁_id x).trans (M.G.id_comp₁ x).symm)) y) =
        Arrow.box (M.eqToHom₁ (congrArg (fun t => M.tensor t y) ((M.G.comp₁_id x).trans (M.G.id_comp₁ x).symm))) := by
      have aux : ∀ {a c : M.Obj} (eq : a = c),
          Arrow.box (M := M) (M.whiskerR (M.eqToHom₁ eq) y) =
            Arrow.box (M.eqToHom₁ (congrArg (fun t => M.tensor t y) eq)) := by
        intro a c eq; cases eq; exact congrArg (Arrow.box (M := M)) (M.G.whiskerR₂_id a y)
      exact aux _
    have hW2 : Arrow.box (M := M) (M.whiskerL x (M.eqToHom₁ ((M.G.comp₁_id y).trans (M.G.id_comp₁ y).symm))) =
        Arrow.box (M.eqToHom₁ (congrArg (M.tensor x) ((M.G.comp₁_id y).trans (M.G.id_comp₁ y).symm))) := by
      have aux : ∀ {a c : M.Obj} (eq : a = c),
          Arrow.box (M := M) (M.whiskerL x (M.eqToHom₁ eq)) =
            Arrow.box (M.eqToHom₁ (congrArg (M.tensor x) eq)) := by
        intro a c eq; cases eq; exact congrArg (Arrow.box (M := M)) (M.G.whiskerL₂_id x a)
      exact aux _
    refine (splice _ _ _ _ _ (by simp only [GrayMonoid.tensor, M.G.id_comp₁, M.G.comp₁_id]) hW1 ((dropR _ _).trans hW2)).trans ?_
    refine (dropL _ _).trans ((dropL _ _).trans ?_)
    have aux : ∀ {a₁ a₂ c₁ c₂ : M.Obj} (e₁ : a₁ = a₂) (e₂ : c₁ = c₂), a₁ = c₁ → a₂ = c₂ →
        Arrow.box (M := M) (M.eqToHom₁ e₁) = Arrow.box (M.eqToHom₁ e₂) := by
      rintro a₁ _ _ _ rfl rfl rfl _; rfl
    exact aux _ _ (by simp only [GrayMonoid.tensor, M.G.comp₁_id])
      (by simp only [GrayMonoid.tensor, M.G.id_comp₁])
  have hHV : H (pack k.hom) (pack k.hom) = V (pack k.hom) (pack k.hom) :=
    H_self_eq_V_self k.hom ((M.G.comp₁_id (M.tensor x y)).trans (M.G.id_comp₁ (M.tensor x y)).symm) hsrc htgt
  rw [hRx, hRy, hRxu, hRyu, hRxyu, pack_inter_eq_left,
    R_eqToHom₁, L_eqToHom₁, I_whiskerR_whiskerL_eq, I_whiskerL_whiskerR_eq, I_whiskerL_eq] at hm
  rw [H_eq_left_any _ _ (by simp only [GrayMonoid.tensor, M.G.id_comp₁, M.G.comp₁_id]),
    H_eq_left_any _ _ (by simp only [GrayMonoid.tensor, M.G.id_comp₁, M.G.comp₁_id]),
    H_eq_left_any _ _ (by simp only [GrayMonoid.tensor, M.G.id_comp₁, M.G.comp₁_id])] at hm
  rw [hHV] at hm
  have hI_src : I (M.eqToHom₁ ((M.G.comp₁_id (M.tensor x y)).trans (M.G.id_comp₁ (M.tensor x y)).symm)) =
      I (Raw.R (normal d r u) (M.tensor x y) M.unit) := (I_of_box_eq hsrc).symm
  have hI1 : pack (M.id₂ (M.eqToHom₁ (congrArg (M.tensor x) (congrArg (fun t => M.tensor t M.unit) ((M.G.comp₁_id y).trans (M.G.id_comp₁ y).symm))))) =
      I (M.splitFirst (Raw.R (normal d r u)) x y M.unit) := by
    apply I_of_box_eq; rw [htgt]
    have aux : ∀ {a₁ a₂ c₁ c₂ : M.Obj} (e₁ : a₁ = a₂) (e₂ : c₁ = c₂), a₁ = c₁ → a₂ = c₂ →
        Arrow.box (M := M) (M.eqToHom₁ e₁) = Arrow.box (M.eqToHom₁ e₂) := by
      rintro a₁ _ _ _ rfl rfl rfl _; rfl
    exact aux _ _ (by simp only [GrayMonoid.tensor, M.G.comp₁_id])
      (by simp only [GrayMonoid.tensor, M.G.id_comp₁, M.G.comp₁_id])
  have hI2 : pack (M.id₂ (M.eqToHom₁ (congrArg (M.tensor x) ((M.G.comp₁_id y).trans (M.G.id_comp₁ y).symm)))) =
      I (M.splitFirst (Raw.R (normal d r u)) x y M.unit) := by
    apply I_of_box_eq; rw [htgt]
    have aux : ∀ {a₁ a₂ c₁ c₂ : M.Obj} (e₁ : a₁ = a₂) (e₂ : c₁ = c₂), a₁ = c₁ → a₂ = c₂ →
        Arrow.box (M := M) (M.eqToHom₁ e₁) = Arrow.box (M.eqToHom₁ e₂) := by
      rintro a₁ _ _ _ rfl rfl rfl _; rfl
    exact aux _ _ (by simp only [GrayMonoid.tensor, M.G.comp₁_id])
      (by simp only [GrayMonoid.tensor, M.G.id_comp₁])
  rw [hI1, hI2, hI_src, V_I_left, V_I_left, pv_assoc, V_I_right] at hm
  exact Raw.pure (pack_eq_I_of_idemp k hm.symm)

private theorem norm_hex₂_unitL (h : CoherentSplits r b) (y z : M.Obj) :
    M.hom2Cat.IsEqToHom₂ ((normalize d r (derivedUnits b) b).second M.unit y z).hom := by
  let u := derivedUnits b
  let k := (normalize d r u b).second M.unit y z
  have hm := norm_hex_mixed d r u h M.unit M.unit y z
  have huu : M.tensor M.unit M.unit = M.unit := M.G.id_comp₁ M.unit
  have hf1 : pack ((normalize d r u b).first M.unit M.unit z).hom =
      I (Raw.R (normal d r u) (M.tensor M.unit M.unit) z) := norm_hex₁_II d r h z
  have hf2 : pack ((normalize d r u b).first M.unit M.unit y).hom =
      I (Raw.R (normal d r u) (M.tensor M.unit M.unit) y) := norm_hex₁_II d r h y
  have hf3 : pack ((normalize d r u b).first M.unit M.unit (M.tensor y z)).hom =
      I (Raw.R (normal d r u) (M.tensor M.unit M.unit) (M.tensor y z)) := norm_hex₁_II d r h (M.tensor y z)
  have hs_eq : pack ((normalize d r u b).second (M.tensor M.unit M.unit) y z).hom = pack k.hom := by
    have aux : ∀ {a c : M.Obj} (eq : a = c),
        pack ((normalize d r u b).second a y z).hom = pack ((normalize d r u b).second c y z).hom := by
      intro a c eq; cases eq; rfl
    exact aux huu
  rw [hf1, hf2, hf3, hs_eq, R_unit, L_unit] at hm
  have hRy : Raw.R (normal d r u) M.unit y = M.eqToHom₁ ((M.G.id_comp₁ y).trans (M.G.comp₁_id y).symm) :=
    normalLeft d r u y
  have hRz : Raw.R (normal d r u) M.unit z = M.eqToHom₁ ((M.G.id_comp₁ z).trans (M.G.comp₁_id z).symm) :=
    normalLeft d r u z
  have hRuy : I (Raw.R (normal d r u) (M.tensor M.unit M.unit) y) =
      I (M.eqToHom₁ ((M.G.id_comp₁ y).trans (M.G.comp₁_id y).symm)) := by
    have aux : ∀ {a : M.Obj} (eq : a = M.unit),
        Arrow.box (M := M) (Raw.R (normal d r u) a y) = Arrow.box (Raw.R (normal d r u) M.unit y) := by
      intro a eq; cases eq; rfl
    exact I_of_box_eq ((aux huu).trans (congrArg (Arrow.box (M := M)) hRy))
  have hRuz : I (Raw.R (normal d r u) (M.tensor M.unit M.unit) z) =
      I (M.eqToHom₁ ((M.G.id_comp₁ z).trans (M.G.comp₁_id z).symm)) := by
    have aux : ∀ {a : M.Obj} (eq : a = M.unit),
        Arrow.box (M := M) (Raw.R (normal d r u) a z) = Arrow.box (Raw.R (normal d r u) M.unit z) := by
      intro a eq; cases eq; rfl
    exact I_of_box_eq ((aux huu).trans (congrArg (Arrow.box (M := M)) hRz))
  have hRuyz : I (Raw.R (normal d r u) (M.tensor M.unit M.unit) (M.tensor y z)) =
      I (M.eqToHom₁ ((M.G.id_comp₁ (M.tensor y z)).trans (M.G.comp₁_id (M.tensor y z)).symm)) := by
    have aux : ∀ {a : M.Obj} (eq : a = M.unit),
        Arrow.box (M := M) (Raw.R (normal d r u) a (M.tensor y z)) =
          Arrow.box (Raw.R (normal d r u) M.unit (M.tensor y z)) := by
      intro a eq; cases eq; rfl
    exact I_of_box_eq ((aux huu).trans (congrArg (Arrow.box (M := M)) (normalLeft d r u (M.tensor y z))))
  have hsrc : Arrow.box (M := M) (Raw.R (normal d r u) M.unit (M.tensor y z)) =
      Arrow.box (M.eqToHom₁ ((M.G.id_comp₁ (M.tensor y z)).trans (M.G.comp₁_id (M.tensor y z)).symm)) :=
    congrArg (Arrow.box (M := M)) (normalLeft d r u (M.tensor y z))
  have htgt : Arrow.box (M := M) (M.splitSecond (Raw.R (normal d r u)) M.unit y z) =
      Arrow.box (M.eqToHom₁ ((M.G.id_comp₁ (M.tensor y z)).trans (M.G.comp₁_id (M.tensor y z)).symm)) := by
    unfold GrayMonoid.splitSecond
    refine (dropL _ _).trans ?_
    rw [hRy, hRz]
    have hW1 : Arrow.box (M := M) (M.whiskerL y (M.eqToHom₁ ((M.G.id_comp₁ z).trans (M.G.comp₁_id z).symm))) =
        Arrow.box (M.eqToHom₁ (congrArg (M.tensor y) ((M.G.id_comp₁ z).trans (M.G.comp₁_id z).symm))) := by
      have aux : ∀ {a c : M.Obj} (eq : a = c),
          Arrow.box (M := M) (M.whiskerL y (M.eqToHom₁ eq)) =
            Arrow.box (M.eqToHom₁ (congrArg (M.tensor y) eq)) := by
        intro a c eq; cases eq; exact congrArg (Arrow.box (M := M)) (M.G.whiskerL₂_id y a)
      exact aux _
    have hW2 : Arrow.box (M := M) (M.whiskerR (M.eqToHom₁ ((M.G.id_comp₁ y).trans (M.G.comp₁_id y).symm)) z) =
        Arrow.box (M.eqToHom₁ (congrArg (fun t => M.tensor t z) ((M.G.id_comp₁ y).trans (M.G.comp₁_id y).symm))) := by
      have aux : ∀ {a c : M.Obj} (eq : a = c),
          Arrow.box (M := M) (M.whiskerR (M.eqToHom₁ eq) z) =
            Arrow.box (M.eqToHom₁ (congrArg (fun t => M.tensor t z) eq)) := by
        intro a c eq; cases eq; exact congrArg (Arrow.box (M := M)) (M.G.whiskerR₂_id a z)
      exact aux _
    refine (splice _ _ _ _ _ (by simp only [GrayMonoid.tensor, M.G.id_comp₁, M.G.comp₁_id]) hW1 ((dropR _ _).trans hW2)).trans ?_
    refine (dropL _ _).trans ((dropL _ _).trans ?_)
    have aux : ∀ {a₁ a₂ c₁ c₂ : M.Obj} (e₁ : a₁ = a₂) (e₂ : c₁ = c₂), a₁ = c₁ → a₂ = c₂ →
        Arrow.box (M := M) (M.eqToHom₁ e₁) = Arrow.box (M.eqToHom₁ e₂) := by
      rintro a₁ _ _ _ rfl rfl rfl _; rfl
    exact aux _ _ (by simp only [GrayMonoid.tensor, M.G.id_comp₁])
      (by simp only [GrayMonoid.tensor, M.G.comp₁_id])
  have hHV : H (pack k.hom) (pack k.hom) = V (pack k.hom) (pack k.hom) :=
    H_self_eq_V_self k.hom ((M.G.id_comp₁ (M.tensor y z)).trans (M.G.comp₁_id (M.tensor y z)).symm) hsrc htgt
  rw [hRy, hRz, hRuy, hRuz, hRuyz, pack_inter_eq_left,
    L_eqToHom₁, R_eqToHom₁, I_whiskerR_whiskerL_eq, I_whiskerL_whiskerR_eq, I_whiskerL_eq] at hm
  rw [H_eq_left_any _ _ (by simp only [GrayMonoid.tensor, M.G.id_comp₁, M.G.comp₁_id]),
    H_eq_left_any _ _ (by simp only [GrayMonoid.tensor, M.G.id_comp₁, M.G.comp₁_id]),
    H_eq_left_any _ _ (by simp only [GrayMonoid.tensor, M.G.id_comp₁, M.G.comp₁_id])] at hm
  rw [hHV] at hm
  have hI_src : I (M.eqToHom₁ ((M.G.id_comp₁ (M.tensor y z)).trans (M.G.comp₁_id (M.tensor y z)).symm)) =
      I (Raw.R (normal d r u) M.unit (M.tensor y z)) := (I_of_box_eq hsrc).symm
  have hI1 : pack (M.id₂ (M.eqToHom₁ (congrArg (M.tensor M.unit) (congrArg (fun t => M.tensor t z) ((M.G.id_comp₁ y).trans (M.G.comp₁_id y).symm))))) =
      I (M.splitSecond (Raw.R (normal d r u)) M.unit y z) := by
    apply I_of_box_eq; rw [htgt]
    have aux : ∀ {a₁ a₂ c₁ c₂ : M.Obj} (e₁ : a₁ = a₂) (e₂ : c₁ = c₂), a₁ = c₁ → a₂ = c₂ →
        Arrow.box (M := M) (M.eqToHom₁ e₁) = Arrow.box (M.eqToHom₁ e₂) := by
      rintro a₁ _ _ _ rfl rfl rfl _; rfl
    exact aux _ _ (by simp only [GrayMonoid.tensor, M.G.id_comp₁])
      (by simp only [GrayMonoid.tensor, M.G.id_comp₁, M.G.comp₁_id])
  have hI2 : pack (M.id₂ (M.eqToHom₁ (congrArg (fun t => M.tensor t z) ((M.G.id_comp₁ y).trans (M.G.comp₁_id y).symm)))) =
      I (M.splitSecond (Raw.R (normal d r u)) M.unit y z) := by
    apply I_of_box_eq; rw [htgt]
    have aux : ∀ {a₁ a₂ c₁ c₂ : M.Obj} (e₁ : a₁ = a₂) (e₂ : c₁ = c₂), a₁ = c₁ → a₂ = c₂ →
        Arrow.box (M := M) (M.eqToHom₁ e₁) = Arrow.box (M.eqToHom₁ e₂) := by
      rintro a₁ _ _ _ rfl rfl rfl _; rfl
    exact aux _ _ (by simp only [GrayMonoid.tensor, M.G.id_comp₁])
      (by simp only [GrayMonoid.tensor, M.G.comp₁_id])
  rw [hI1, hI2, hI_src, pv_assoc, V_I_right, ← pv_assoc, V_I_left] at hm
  exact Raw.pure (pack_eq_I_of_idemp k hm)

end HexUnitLaws

/-! ## Main Theorem: Upgrading `normalizedBraiding` to `FullBraided` -/
section FullNormalized
variable {M : GrayMonoid}

private def toWireNorm {r : Crossing (tensor M)} (b : SplitCells r) (d : UnitTest M)
    (P : Raw.SetC M) : Wire.Packed.SetC (normalizedBraiding b d) :=
  fun (.of u) => P (.of u)

private theorem toWireNorm_pack {r : Crossing (tensor M)} (b : SplitCells r) (d : UnitTest M)
    {x y : M.Obj} {f g : M.Hom x y} (u : M.Hom2 f g) :
    toWireNorm b d (Raw.pack u) = Wire.Packed.pack (A := normalizedBraiding b d) u := by
  funext ⟨v⟩; apply propext; constructor <;> (intro h; cases h; rfl)

private theorem toWireNorm_I {r : Crossing (tensor M)} (b : SplitCells r) (d : UnitTest M)
    {x y : M.Obj} (f : M.Hom x y) :
    toWireNorm b d (Raw.I f) = Wire.Packed.I (A := normalizedBraiding b d) f :=
  toWireNorm_pack b d (M.id₂ f)

private theorem toWireNorm_V {r : Crossing (tensor M)} (b : SplitCells r) (d : UnitTest M)
    (P Q : Raw.SetC M) :
    toWireNorm b d (Raw.V P Q) = Wire.Packed.V (toWireNorm b d P) (toWireNorm b d Q) := by
  funext ⟨v⟩; apply propext; constructor
  · rintro ⟨_,_,_,_,_,_,_,hp,hq,he⟩; cases he; exact ⟨_,_,_,_,_,_,_,hp,hq,rfl⟩
  · rintro ⟨_,_,_,_,_,_,_,hp,hq,he⟩; cases he; exact ⟨_,_,_,_,_,_,_,hp,hq,rfl⟩

private theorem toWireNorm_H {r : Crossing (tensor M)} (b : SplitCells r) (d : UnitTest M)
    (P Q : Raw.SetC M) :
    toWireNorm b d (Raw.H P Q) = Wire.Packed.H (toWireNorm b d P) (toWireNorm b d Q) := by
  funext ⟨v⟩; apply propext; constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,hp,hq,he⟩; cases he; exact ⟨_,_,_,_,_,_,_,_,_,hp,hq,rfl⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,hp,hq,he⟩; cases he; exact ⟨_,_,_,_,_,_,_,_,_,hp,hq,rfl⟩

private theorem toWireNorm_L {r : Crossing (tensor M)} (b : SplitCells r) (d : UnitTest M)
    (a : (normalizedBraiding b d).Obj) (P : Raw.SetC M) :
    toWireNorm b d (Raw.L a P) = Wire.Packed.L (A := normalizedBraiding b d) a (toWireNorm b d P) := by
  funext ⟨v⟩; apply propext; constructor
  · rintro ⟨_,_,_,_,_,hp,he⟩; cases he; exact ⟨_,_,_,_,_,hp,rfl⟩
  · rintro ⟨_,_,_,_,_,hp,he⟩; cases he; exact ⟨_,_,_,_,_,hp,rfl⟩

private theorem toWireNorm_Rop {r : Crossing (tensor M)} (b : SplitCells r) (d : UnitTest M)
    (a : (normalizedBraiding b d).Obj) (P : Raw.SetC M) :
    toWireNorm b d (Rop a P) = FreeAlt.Mixed.Full.Rop (A := normalizedBraiding b d) a (toWireNorm b d P) := by
  funext ⟨v⟩; apply propext; constructor
  · rintro ⟨_,_,_,_,_,hp,he⟩; cases he; exact ⟨_,_,_,_,_,hp,rfl⟩
  · rintro ⟨_,_,_,_,_,hp,he⟩; cases he; exact ⟨_,_,_,_,_,hp,rfl⟩

/-- Any pseudonatural adjoint braiding `r` and `b : SplitCells r` satisfying the
10 raw higher coherence laws (`CoherentSplits r b`) normalizes to a full
`FullBraided` Gray-monoid (all 16 textbook axioms, with all 6 hexagon unit laws
derived automatically). -/
def fullNormalizedBraiding {r : Crossing (tensor M)} {b : SplitCells r}
    (h : CoherentSplits r b) (d : UnitTest M) : FreeAlt.Mixed.Full.FullBraided where
  toBraided := normalizedBraiding b d
  hex₁_unitL := norm_hex₁_unitL d r h
  hex₁_unitM := norm_hex₁_unitM d r h
  hex₁_unitR := norm_hex₁_unitR d r h
  hex₂_unitL := norm_hex₂_unitL d r h
  hex₂_unitM := norm_hex₂_unitM d r h
  hex₂_unitR := norm_hex₂_unitR d r h
  hex₁_nat₁ := fun u y z => by
    have k := congrArg (toWireNorm b d) (norm_hex₁_nat₁ d r (derivedUnits b) h u y z)
    simp only [toWireNorm_V, toWireNorm_H, toWireNorm_Rop, toWireNorm_pack] at k
    exact k
  hex₁_nat₂ := fun x {_ _} v z => by
    have k := congrArg (toWireNorm b d) (norm_hex₁_nat₂ d r (derivedUnits b) h x v z)
    simp only [toWireNorm_V, toWireNorm_H, toWireNorm_L, toWireNorm_pack] at k
    exact k
  hex₁_nat₃ := fun x y {_ _} w => by
    have k := congrArg (toWireNorm b d) (norm_hex₁_nat₃ d r (derivedUnits b) h x y w)
    simp only [toWireNorm_V, toWireNorm_H, toWireNorm_L, toWireNorm_Rop, toWireNorm_pack] at k
    exact k
  hex₂_nat₁ := fun u y z => by
    have k := congrArg (toWireNorm b d) (norm_hex₂_nat₁ d r (derivedUnits b) h u y z)
    simp only [toWireNorm_V, toWireNorm_H, toWireNorm_L, toWireNorm_Rop, toWireNorm_pack] at k
    exact k
  hex₂_nat₂ := fun x {_ _} v z => by
    have k := congrArg (toWireNorm b d) (norm_hex₂_nat₂ d r (derivedUnits b) h x v z)
    simp only [toWireNorm_V, toWireNorm_H, toWireNorm_Rop, toWireNorm_pack] at k
    exact k
  hex₂_nat₃ := fun x y {_ _} w => by
    have k := congrArg (toWireNorm b d) (norm_hex₂_nat₃ d r (derivedUnits b) h x y w)
    simp only [toWireNorm_V, toWireNorm_H, toWireNorm_L, toWireNorm_pack] at k
    exact k
  hex₁_assoc := fun a b₁ c d₀ => by
    have k := congrArg (toWireNorm b d) (norm_hex₁_assoc d r (derivedUnits b) h a b₁ c d₀)
    simp only [toWireNorm_V, toWireNorm_H, toWireNorm_L, toWireNorm_Rop, toWireNorm_pack] at k
    exact k
  hex₂_assoc := fun a b₁ c d₀ => by
    have k := congrArg (toWireNorm b d) (norm_hex₂_assoc d r (derivedUnits b) h a b₁ c d₀)
    simp only [toWireNorm_V, toWireNorm_H, toWireNorm_L, toWireNorm_Rop, toWireNorm_pack] at k
    exact k
  hex_mixed := fun a b₁ c d₀ => by
    have k := congrArg (toWireNorm b d) (norm_hex_mixed d r (derivedUnits b) h a b₁ c d₀)
    simp only [toWireNorm_V, toWireNorm_H, toWireNorm_L, toWireNorm_Rop, toWireNorm_pack] at k
    exact k
  yang_baxter := fun a b₁ c => by
    have k := congrArg (toWireNorm b d) (norm_yang_baxter d r (derivedUnits b) h a b₁ c)
    simp only [toWireNorm_V, toWireNorm_H, toWireNorm_pack] at k
    exact k

end FullNormalized

#print axioms squash_cancel_left
#print axioms fullNormalizedBraiding

end TriDHTT.CransPowers.Adjoint.Transport.NormCoh
