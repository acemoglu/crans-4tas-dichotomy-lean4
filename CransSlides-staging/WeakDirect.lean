import WeakTrackedBraid
import WeakLegs

/-!
# The braiding comparison for the original tensor cells

`BraidMod.gpsBraidMod` compares the braidings along a tensor comparison that is rebuilt from
the counit. Here the comparison is made along the given tensor comparison `χ`. The cells are
`preservation E χ r x y`, and they form an invertible modification.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Compose
open Bridge Frames Pasting Replace Tracked
open Raw (SetC V H L pack I inj pv ph pl)
set_option autoImplicit false

/-! ### Cells that only transport an equation of 1-cells -/
section Still
variable {M : GrayMonoid} {x y z w : M.Obj}

/-- A cell that only transports an equation of 1-cells. -/
def Still {f g : M.Hom x y} (t : M.Hom2 f g) : Prop := ∃ e : f = g, t = M.eqToHom₂ e

namespace Still
theorem cast {f g : M.Hom x y} (e : f = g) : Still (M.eqToHom₂ e) := ⟨e, rfl⟩
theorem id (f : M.Hom x y) : Still (M.id₂ f) := ⟨rfl, rfl⟩
theorem vcomp {f g h : M.Hom x y} {t : M.Hom2 g h} {s : M.Hom2 f g} (p : Still t) (q : Still s) :
    Still (M.vcomp t s) := by
  obtain ⟨rfl, rfl⟩ := p; obtain ⟨rfl, rfl⟩ := q; exact ⟨rfl, M.hom2Cat.id_vcomp _⟩
theorem hcomp {f g : M.Hom y z} {h k : M.Hom x y} {t : M.Hom2 f g} {s : M.Hom2 h k}
    (p : Still t) (q : Still s) : Still (M.hcomp t s) := by
  obtain ⟨rfl, rfl⟩ := p; obtain ⟨rfl, rfl⟩ := q; exact ⟨rfl, M.hom2Cat.hcomp_id _ _⟩
theorem left (a : M.Obj) {f g : M.Hom x y} {t : M.Hom2 f g} (p : Still t) :
    Still (M.whiskerL2 a t) := by
  obtain ⟨rfl, rfl⟩ := p; exact ⟨rfl, M.G.whiskerL₃_id _ _⟩
theorem right {f g : M.Hom x y} {t : M.Hom2 f g} (p : Still t) (a : M.Obj) :
    Still (M.whiskerR2 t a) := by
  obtain ⟨rfl, rfl⟩ := p; exact ⟨rfl, M.G.whiskerR₃_id _ _⟩
theorem chain {f g h : M.Hom x y} {i : M.homBicat.Iso2 f g} {j : M.homBicat.Iso2 g h}
    (p : Still i.hom) (q : Still j.hom) : Still (M := M) (Transport.chain i j).hom := q.vcomp p
theorem inv {f g : M.Hom x y} (i : M.homBicat.Iso2 f g) (p : Still i.hom) : Still (M := M) i.inv := by
  obtain ⟨e, h⟩ := p
  subst e
  have t : M.vcomp i.inv i.hom = M.id₂ f := i.inv_hom
  rw [show i.hom = M.id₂ f from h] at t
  exact ⟨rfl, (M.hom2Cat.vcomp_id _).symm.trans t⟩
theorem ofPack {f g : M.Hom x y} {t : M.Hom2 f g} {a b : M.Obj} {k : M.Hom a b}
    (h : pack (A := M) t = I k) : Still t := by
  have e : I (A := M) k (.of t) := h ▸ (show pack (A := M) t (.of t) from rfl)
  change Raw.Box.of (A := M) t = Raw.Box.of (M.id₂ k) at e
  cases e; exact ⟨rfl, rfl⟩

theorem eraseL {f g h : M.Hom x y} {t : M.Hom2 g h} (p : Still t) (s : M.Hom2 f g) :
    pack (A := M) (M.vcomp t s) = pack s := by obtain ⟨e, rfl⟩ := p; exact Raw.vl e s
theorem eraseR {f g h : M.Hom x y} (t : M.Hom2 g h) {s : M.Hom2 f g} (p : Still s) :
    pack (A := M) (M.vcomp t s) = pack t := by obtain ⟨e, rfl⟩ := p; exact Raw.vr t e

theorem interInvL (a : M.Obj) (v : M.Hom x y) : Still (M.interInv (M.id₁ a) v) :=
  inv ⟨M.inter (M.id₁ a) v, M.interInv (M.id₁ a) v, M.G.inter_inv_comp _ _, M.G.inter_comp_inv _ _⟩
    (ofPack (Raw.unitL a v))
theorem interInvR (u : M.Hom x y) (a : M.Obj) : Still (M.interInv u (M.id₁ a)) :=
  inv ⟨M.inter u (M.id₁ a), M.interInv u (M.id₁ a), M.G.inter_inv_comp _ _, M.G.inter_comp_inv _ _⟩
    (ofPack (Raw.unitR u a))

/-- The compositor of the tensor, when its middle interchange cell is still. -/
theorem compositor {x' y' z' : M.Obj} {g : M.Hom y z} {f : M.Hom x y} {g' : M.Hom y' z'}
    {f' : M.Hom x' y'} (h : Still (M.interInv f g')) :
    Still (M.G.compMapCompHom g f g' f' :
      M.Hom2 (M.comp₁ (M.G.interSrc g g') (M.G.interSrc f f'))
        (M.G.interSrc (M.comp₁ g f) (M.comp₁ g' f'))) :=
  (cast _).vcomp (((id _).hcomp (h.hcomp (id _))).vcomp (cast _))
end Still
end Still

section Direct
variable {B : Bicategory} {M : GrayMonoid} {T : Bin B} (E : Biequivalence B M.homBicat)
  (χ : Compare T (tensor M) E.toFun) (r : Crossing T) {x x' y y' : B.Obj}

/-- An arrow of the source shows its own image, for the identity frames. -/
def own (f : B.Hom x x') : Shows (original E x) (original E x') f (E.toFun.mapHom f) :=
  chain (M.homBicat.leftUnitor _) (flip (M.homBicat.rightUnitor _))

theorem own_still (f : B.Hom x x') : Still (M := M) (own E f).hom :=
  (Still.cast _).vcomp (Still.cast _)

theorem idle_pair (x y : B.Obj) : M.G.interSrc (original E x).arr (original E y).arr =
    M.id₁ (M.tensor (E.toFun.mapObj x) (E.toFun.mapObj y)) :=
  (M.G.compMap_id_eq (a := M.o) (b := M.o) (c := M.o) _ _).symm

theorem fuse_arr_original (x y : B.Obj) :
    (fuse (S := M.hom2Cat) χ (original E x) (original E y)).arr = joiner χ x y :=
  (congrArg (M.comp₁ (joiner χ x y)) (idle_pair E x y)).trans (M.hom2Cat.comp₁_id _)

theorem originalTensor_still (x y : B.Obj) : Still (M := M) (originalTensor E χ x y).hom :=
  (Still.cast _).vcomp ((Still.id _).hcomp ⟨_, eqIso_hom (M := M) _⟩)

theorem preservation_hom (x y : B.Obj) :
    pack (A := M) (preservation E χ r x y).hom =
      pack (A := M) (Frames.onFrames (S := M.hom2Cat) E χ r (original E x) (original E y)).hom := by
  have h₁ : Still (M := M) (preI (flip (originalTensor E χ y x))
      (cross (transfer (S := M.hom2Cat) E χ r) (E.toFun.mapObj x) (E.toFun.mapObj y))).hom :=
    (Still.inv _ (originalTensor_still E χ y x)).hcomp (Still.id _)
  have h₂ : Still (M := M) (postI (E.toFun.mapHom (cross r x y)) (originalTensor E χ x y)).hom :=
    (Still.id _).hcomp (originalTensor_still E χ x y)
  exact (Still.eraseR (M := M) _ h₁).trans (Still.eraseL (M := M) h₂ _)

/-- The tensor cell between identity frames is the given naturality cell. -/
theorem fork_own (u : B.Hom x x') (v : B.Hom y y') :
    pack (A := M) (fork (S := M.hom2Cat) χ (own E u) (own E v)).hom =
      pack (A := M) (χ.toFun.natHom (a := (x, y)) (b := (x', y')) (u, v)) := by
  have p : Still (M := M) (parallel (tensor M) (own E u) (own E v)).hom :=
    ((own_still E u).right _).hcomp ((own_still E v).left _)
  have t : Still (M := M) (together (tensor M) (original E x').arr (E.toFun.mapHom u)
      (original E y').arr (E.toFun.mapHom v)).hom := Still.compositor (Still.interInvR _ _)
  have s : Still (M := M) (together (tensor M) (E.toFun.mapHom u) (original E x).arr
      (E.toFun.mapHom v) (original E y).arr).hom := Still.compositor (Still.interInvL _ _)
  refine (Still.eraseR (M := M) _ (Still.cast _)).trans ?_
  refine (Still.eraseR (M := M) _ ((Still.id _).hcomp (p.vcomp t))).trans ?_
  refine (Still.eraseL (M := M) (Still.cast _) _).trans ?_
  refine (Still.eraseR (M := M) _ ((Still.cast _).vcomp
    ((Still.id _).hcomp (Still.inv _ s)))).trans ?_
  refine (ph _ _).trans ((congrArg (fun k => H _ (I (A := M) k)) (idle_pair E x y)).trans ?_)
  exact Raw.pre_id _

/-- The relation between the two braidings for all frames, as layers. -/
theorem braid_layers {i i' j j' : M.Obj} {a : Frame E.toFun i} {a' : Frame E.toFun i'}
    {b : Frame E.toFun j} {b' : Frame E.toFun j'} {u : B.Hom a.obj a'.obj} {v : B.Hom b.obj b'.obj}
    {f : M.Hom i i'} {g : M.Hom j j'} (φ : Shows a a' u f) (ψ : Shows b b' v g) :
    V (W Ctx.one (pack (A := M) (E.toFun.mapHom2 (r.toFun.natHom (a := (a.obj, b.obj))
          (b := (a'.obj, b'.obj)) (u, v)))) (Ctx.arr (M := M) (fuse (S := M.hom2Cat) χ a b).arr))
        (V (W Ctx.one (pack (A := M) (E.toFun.mapCompHom (cross r a'.obj b'.obj) (Frames.act T u v)))
            (Ctx.arr (M := M) (fuse (S := M.hom2Cat) χ a b).arr))
          (V (W (Ctx.arr (M := M) (E.toFun.mapHom (cross r a'.obj b'.obj)))
              (pack (A := M) (fork (S := M.hom2Cat) χ φ ψ).hom) Ctx.one)
            (W Ctx.one (pack (A := M) (Frames.onFrames (S := M.hom2Cat) E χ r a' b').hom)
              (Ctx.arr (M := M) (M.G.interSrc f g))))) =
      V (V (W Ctx.one (pack (A := M) (E.toFun.mapCompHom (Frames.act T v u) (cross r a.obj b.obj)))
            (Ctx.arr (M := M) (fuse (S := M.hom2Cat) χ a b).arr))
          (V (W (Ctx.arr (M := M) (E.toFun.mapHom (Frames.act T v u)))
              (pack (A := M) (Frames.onFrames (S := M.hom2Cat) E χ r a b).hom) Ctx.one)
            (W Ctx.one (pack (A := M) (fork (S := M.hom2Cat) χ ψ φ).hom)
              (Ctx.arr (M := M) (Rh E χ r i j)))))
        (W (Ctx.arr (M := M) (fuse (S := M.hom2Cat) χ b' a').arr)
          (pack (A := M) (Rn E χ r f g)) Ctx.one) := by
  have h := (TrS.braid E χ r φ ψ).back
  unfold Tr at h
  slide [h] using seq, Frames.paste, fuse

/-- The original comparison cells are natural in both variables, as layers. -/
theorem direct_layers (u : B.Hom x x') (v : B.Hom y y') :
    V (W Ctx.one (pack (A := M) (E.toFun.mapHom2 (r.toFun.natHom (a := (x, y)) (b := (x', y'))
          (u, v)))) (Ctx.arr (M := M) (joiner χ x y)))
        (V (W Ctx.one (pack (A := M) (E.toFun.mapCompHom (cross r x' y') (Frames.act T u v)))
            (Ctx.arr (M := M) (joiner χ x y)))
          (V (W (Ctx.arr (M := M) (E.toFun.mapHom (cross r x' y')))
              (pack (A := M) (χ.toFun.natHom (a := (x, y)) (b := (x', y')) (u, v))) Ctx.one)
            (W Ctx.one (pack (A := M) (preservation E χ r x' y').hom)
              (Ctx.arr (M := M) (M.G.interSrc (E.toFun.mapHom u) (E.toFun.mapHom v)))))) =
      V (V (W Ctx.one (pack (A := M) (E.toFun.mapCompHom (Frames.act T v u) (cross r x y)))
            (Ctx.arr (M := M) (joiner χ x y)))
          (V (W (Ctx.arr (M := M) (E.toFun.mapHom (Frames.act T v u)))
              (pack (A := M) (preservation E χ r x y).hom) Ctx.one)
            (W Ctx.one (pack (A := M) (χ.toFun.natHom (a := (y, x)) (b := (y', x')) (v, u)))
              (Ctx.arr (M := M) (Rh E χ r (E.toFun.mapObj x) (E.toFun.mapObj y))))))
        (W (Ctx.arr (M := M) (joiner χ y' x'))
          (pack (A := M) (Rn E χ r (E.toFun.mapHom u) (E.toFun.mapHom v))) Ctx.one) := by
  have h := braid_layers E χ r (own E u) (own E v)
  rw [fork_own, fork_own, ← preservation_hom, ← preservation_hom, fuse_arr_original,
    fuse_arr_original] at h
  exact h

/-- Naturality of a braiding comparison, read from layers. -/
theorem braidFromLayers {s₀ s₂ w₀ w₂ p₀ p₂ q₀ q₂ : M.Obj} {σ : M.Hom s₀ s₂} {τ : M.Hom w₀ w₂}
    {ρ₀ : M.Hom s₀ w₀} {ρ₂ : M.Hom s₂ w₂} {t₀ : M.Hom s₀ p₀} {t₂ : M.Hom s₂ p₂}
    {z₀ : M.Hom w₀ q₀} {z₂ : M.Hom w₂ q₂} {R₀ : M.Hom p₀ q₀} {R₂ : M.Hom p₂ q₂}
    {U : M.Hom p₀ p₂} {Y : M.Hom q₀ q₂} {k l : M.Hom p₀ q₂}
    {B₀ : M.Hom2 (M.comp₁ z₀ ρ₀) (M.comp₁ R₀ t₀)} {B₂ : M.Hom2 (M.comp₁ z₂ ρ₂) (M.comp₁ R₂ t₂)}
    {N : M.Hom2 (M.comp₁ ρ₂ σ) (M.comp₁ τ ρ₀)} {K : M.Hom2 (M.comp₁ z₂ τ) (M.comp₁ Y z₀)}
    {S : M.Hom2 (M.comp₁ t₂ σ) (M.comp₁ U t₀)} (φ : M.homBicat.Iso2 (M.comp₁ Y R₀) l)
    {n : M.Hom2 k l} {ψ : M.Hom2 (M.comp₁ R₂ U) k}
    (h : V (W Ctx.one (pack (A := M) n) (Ctx.arr (M := M) t₀))
        (V (W Ctx.one (pack (A := M) ψ) (Ctx.arr (M := M) t₀))
          (V (W (Ctx.arr (M := M) R₂) (pack (A := M) S) Ctx.one)
            (W Ctx.one (pack (A := M) B₂) (Ctx.arr (M := M) σ)))) =
      V (V (W Ctx.one (pack (A := M) φ.hom) (Ctx.arr (M := M) t₀))
          (V (W (Ctx.arr (M := M) Y) (pack (A := M) B₀) Ctx.one)
            (W Ctx.one (pack (A := M) K) (Ctx.arr (M := M) ρ₀))))
        (W (Ctx.arr (M := M) z₂) (pack (A := M) N) Ctx.one)) :
    M.vcomp (M.hcomp (M.id₂ Y) B₀) (M.vcomp (M.eqToHom₂ (M.hom2Cat.assoc₁ _ _ _))
        (M.vcomp (M.hcomp K (M.id₂ ρ₀)) (M.vcomp (M.eqToHom₂ (M.hom2Cat.assoc₁ _ _ _).symm)
          (M.vcomp (M.hcomp (M.id₂ z₂) N) (M.eqToHom₂ (M.hom2Cat.assoc₁ _ _ _)))))) =
      M.vcomp (M.vcomp (M.eqToHom₂ (M.hom2Cat.assoc₁ _ _ _))
          (M.vcomp (M.hcomp (M.vcomp (M.vcomp φ.inv n) ψ) (M.id₂ t₀))
            (M.vcomp (M.eqToHom₂ (M.hom2Cat.assoc₁ _ _ _).symm)
              (M.vcomp (M.hcomp (M.id₂ R₂) S) (M.eqToHom₂ (M.hom2Cat.assoc₁ _ _ _))))))
        (M.hcomp B₂ (M.id₂ σ)) := by
  slide_rw [h]

/-- **The braiding comparison for the original tensor cells.** The cells `preservation` form
an invertible modification for `χ` itself. -/
def directBraid : Braiding r (transfer (S := M.hom2Cat) E χ r) χ :=
  ofIso (fun a => preservation E χ r a.1 a.2) (fun {a _} f =>
    braidFromLayers (M := M) (comp E.toFun (Frames.act T f.2 f.1) (cross r a.1 a.2))
      (direct_layers E χ r f.1 f.2))

/-- The same comparison after normalization of the braiding at the unit. -/
def normalBraid (d : UnitTest M) (h : UnitCells (transfer (S := M.hom2Cat) E χ r)) :
    Braiding r (normal d (transfer (S := M.hom2Cat) E χ r) h) χ :=
  BraidMod.modVcomp (directBraid E χ r)
    (BraidMod.modWhiskerLTrans (S := M.hom2Cat) (swapped χ.toFun)
      (BraidMod.modWhiskerR (BraidMod.modSymm (normalIso d (transfer (S := M.hom2Cat) E χ r) h))
        (E.toFun.prod E.toFun)))

/-- The components are the cells `normalizedPreservation`. -/
theorem normalBraid_app (d : UnitTest M) (h : SplitCells (M := M) (transfer (S := M.hom2Cat) E χ r))
    (x y : B.Obj) : (normalBraid E χ r d (derivedUnits h)).hom.app (x, y) =
      (normalizedPreservation E χ r d h x y).hom := rfl
end Direct
#print axioms directBraid
#print axioms normalBraid
end TriDHTT.CransPowers.Adjoint.Transport.Compose
