import SyllepticAxioms
import WeakImages
import WeakEquivalence

/-!
# Transport of the symmetry equation across a biequivalence

Let `F` be a braided monoidal comparison from `A` to `B` which carries a family of
cancellations `ν_A` to a family `ν_B`. The pasting below shows that the two ways of
cancelling in `R ∘ R ∘ R` correspond under `F` and the comparison cells `b`. Hence
the symmetry equation in `B` for `F x`, `F y` is equivalent to the symmetry equation
in `A` for `x`, `y`.
-/

namespace TriDHTT.CransPowers.Adjoint.Transport.Compose
open Bridge Frames Pasting Replace Tracked
open Raw (SetC V H L pack I inj pv ph pl)
set_option autoImplicit false

namespace Symmetry
variable {D A : GrayMonoid} (F : Pseudofunctor A.homBicat D.homBicat)
variable {p q : A.Obj} {s s' : D.Obj}
variable {r : A.Hom p q} {r' : A.Hom q p} {ρ : D.Hom s s'} {ρ' : D.Hom s' s}
variable {t : D.Hom s (F.mapObj p)} {t' : D.Hom s' (F.mapObj q)}
variable (b : D.Hom2 (D.comp₁ t' ρ) (D.comp₁ (F.mapHom r) t))
variable (b' : D.Hom2 (D.comp₁ t ρ') (D.comp₁ (F.mapHom r') t'))

/-- Carry one pair of crossings across the comparison, cancel it in the source. -/
abbrev Carries (ν : A.Hom2 (A.comp₁ r' r) (A.id₁ p)) (n : D.Hom2 (D.comp₁ ρ' ρ) (D.id₁ s)) : Prop :=
  V (W Ctx.one (pack (A := D) (F.mapHom2 ν)) (Ctx.arr t))
    (V (W Ctx.one (pack (A := D) (F.mapCompHom r' r)) (Ctx.arr t))
      (V (W (Ctx.arr (M := D) (F.mapHom r')) (pack b) Ctx.one)
        (W Ctx.one (pack b') (Ctx.arr ρ)))) =
  V (W Ctx.one (pack (A := D) (F.mapIdHom p)) (Ctx.arr t)) (W (Ctx.arr t) (pack n) Ctx.one)

/-- Carry three crossings across the comparison. -/
def three : SetC D :=
  V (W Ctx.one (pack (A := D) (F.mapCompHom r (A.comp₁ r' r))) (Ctx.arr t))
    (V (W (Ctx.arr (M := D) (F.mapHom r)) (pack (A := D) (F.mapCompHom r' r)) (Ctx.arr t))
      (V (W (Ctx.arr (M := D) (F.mapHom r) ⋄ Ctx.arr (M := D) (F.mapHom r')) (pack b) Ctx.one)
        (V (W (Ctx.arr (M := D) (F.mapHom r)) (pack b') (Ctx.arr ρ))
          (W Ctx.one (pack b) (Ctx.arr ρ' ⋄ Ctx.arr ρ)))))

theorem first_pair (ν : A.Hom2 (A.comp₁ r' r) (A.id₁ p)) (n : D.Hom2 (D.comp₁ ρ' ρ) (D.id₁ s))
    (h : Carries F b b' ν n) :
    V (W Ctx.one (pack (A := D) (F.mapHom2 (A.hcomp (A.id₂ r) ν))) (Ctx.arr t)) (three F b b') =
      V (pack b) (W (Ctx.arr t' ⋄ Ctx.arr ρ) (pack n) Ctx.one) := by
  unfold three
  slide [h, compositor_unitR F r] using W_mapH, W_mapId, arr_mapAssoc

theorem second_pair (ν' : A.Hom2 (A.comp₁ r r') (A.id₁ q))
    (n' : D.Hom2 (D.comp₁ ρ ρ') (D.id₁ s'))
    (h : Carries F b' b ν' n') :
    V (W Ctx.one (pack (A := D) (F.mapHom2 (A.hcomp ν' (A.id₂ r)))) (Ctx.arr t)) (three F b b') =
      V (pack b) (W (Ctx.arr t') (pack n') (Ctx.arr ρ)) := by
  have e : V (W Ctx.one (pack (A := D) (F.mapHom2 (A.hcomp ν' (A.id₂ r)))) (Ctx.arr t))
      (three F b b') =
      V (W Ctx.one (pack (A := D) (F.mapCompHom (A.id₁ q) r)) (Ctx.arr t))
        (V (W (Ctx.arr (M := D) (F.mapHom (A.id₁ q))) (pack b) Ctx.one)
          (V (W Ctx.one (pack (A := D) (F.mapHom2 ν')) (Ctx.arr t' ⋄ Ctx.arr ρ))
            (V (W Ctx.one (pack (A := D) (F.mapCompHom r r')) (Ctx.arr t' ⋄ Ctx.arr ρ))
              (V (W (Ctx.arr (M := D) (F.mapHom r)) (pack b') (Ctx.arr ρ))
                (W Ctx.one (pack b) (Ctx.arr ρ' ⋄ Ctx.arr ρ)))))) := by
    unfold three
    slide [(compositor_assoc F r r' r).symm] using W_mapH, W_mapId, arr_mapAssoc
  rw [e]
  slide [h, compositor_unitL F r] using W_mapId, arr_mapAssoc

/-- Crossing back. The cells `b`, `b'` are invertible, so `three` can be cancelled. -/
def threeInv (c : D.homBicat.Iso2 (D.comp₁ t' ρ) (D.comp₁ (F.mapHom r) t))
    (c' : D.homBicat.Iso2 (D.comp₁ t ρ') (D.comp₁ (F.mapHom r') t')) : SetC D :=
  V (W Ctx.one (pack (A := D) c.inv) (Ctx.arr ρ' ⋄ Ctx.arr ρ))
    (V (W (Ctx.arr (M := D) (F.mapHom r)) (pack (A := D) c'.inv) (Ctx.arr ρ))
      (V (W (Ctx.arr (M := D) (F.mapHom r) ⋄ Ctx.arr (M := D) (F.mapHom r')) (pack (A := D) c.inv) Ctx.one)
        (V (W (Ctx.arr (M := D) (F.mapHom r)) (pack (A := D) (F.mapCompInv r' r)) (Ctx.arr t))
          (W Ctx.one (pack (A := D) (F.mapCompInv r (A.comp₁ r' r))) (Ctx.arr t)))))

variable (c : D.homBicat.Iso2 (D.comp₁ t' ρ) (D.comp₁ (F.mapHom r) t))
  (c' : D.homBicat.Iso2 (D.comp₁ t ρ') (D.comp₁ (F.mapHom r') t'))

theorem three_cancel {g : A.Hom p q} (u : A.Hom2 (A.comp₁ r (A.comp₁ r' r)) g) :
    V (V (W Ctx.one (pack (A := D) (F.mapHom2 u)) (Ctx.arr t)) (three F (D := D) c.hom c'.hom))
      (threeInv F c c') = W Ctx.one (pack (A := D) (F.mapHom2 u)) (Ctx.arr t) := by
  unfold three threeInv
  slide

/-- A pseudofunctor ignores transports around a cell. -/
theorem image_cast {f f' g g' : A.Hom p q} (e : f' = f) (d : g = g') (x : A.Hom2 f g) :
    pack (A := D) (F.mapHom2 (A.vcomp (A.eqToHom₂ d) (A.vcomp x (A.eqToHom₂ e)))) =
      pack (A := D) (F.mapHom2 x) := by
  cases e; cases d
  exact congrArg (fun z => pack (A := D) (F.mapHom2 z))
    ((A.hom2Cat.id_vcomp _).trans (A.hom2Cat.vcomp_id _))
theorem pack_cast {x y : A.Obj} {f f' g g' : A.Hom x y} (e : f' = f) (d : g = g') (u : A.Hom2 f g) :
    pack (A.vcomp (A.eqToHom₂ d) (A.vcomp u (A.eqToHom₂ e))) = pack u :=
  (Raw.vl d _).trans (Raw.vr u e)

/-- Whiskering on the left with an equivalence is faithful. -/
theorem faithful_left {a x y : D.Obj} {m : D.Hom x y} {k : D.Hom y x}
    (η : D.homBicat.Iso2 (D.id₁ x) (D.comp₁ k m)) {f g : D.Hom a x} (u v : D.Hom2 f g)
    (h : W (Ctx.arr m) (pack u) Ctx.one = W (Ctx.arr m) (pack v) Ctx.one) : u = v := by
  have key : ∀ w : D.Hom2 f g,
      V (W Ctx.one (pack (A := D) η.inv) (Ctx.arr g))
        (V (W (Ctx.arr k) (W (Ctx.arr m) (pack w) Ctx.one) Ctx.one)
          (W Ctx.one (pack (A := D) η.hom) (Ctx.arr f))) = pack w := by
    intro w; slide
  apply inj
  rw [← key u, ← key v, h]

/-- The symmetry equation in the source, for cells given on `r ∘ r' ∘ r`. -/
abbrev SymCells {M : GrayMonoid} {p q : M.Obj} {r : M.Hom p q} {r' : M.Hom q p}
    (ν : M.Hom2 (M.comp₁ r' r) (M.id₁ p)) (ν' : M.Hom2 (M.comp₁ r r') (M.id₁ q)) : Prop :=
  W (Ctx.arr r) (pack ν) Ctx.one = W Ctx.one (pack ν') (Ctx.arr r)

section Typed
variable {M : GrayMonoid} {p q : M.Obj} {r : M.Hom p q} {r' : M.Hom q p}
/-- The second composite, on the boundary of the first. -/
def turned (ν' : M.Hom2 (M.comp₁ r r') (M.id₁ q)) :
    M.Hom2 (M.comp₁ r (M.comp₁ r' r)) (M.comp₁ r (M.id₁ p)) :=
  M.vcomp (M.eqToHom₂ ((M.hom2Cat.id_comp₁ r).trans (M.hom2Cat.comp₁_id r).symm))
    (M.vcomp (M.hcomp ν' (M.id₂ r)) (M.eqToHom₂ (M.hom2Cat.assoc₁ r r' r).symm))

theorem symCells_iff (ν : M.Hom2 (M.comp₁ r' r) (M.id₁ p))
    (ν' : M.Hom2 (M.comp₁ r r') (M.id₁ q)) :
    SymCells ν ν' ↔ M.hcomp (M.id₂ r) ν = turned ν' := by
  have l : pack (M.hcomp (M.id₂ r) ν) = W (Ctx.arr r) (pack ν) Ctx.one :=
    (ph _ _).trans (W_arrL r _)
  have k : pack (turned ν') = W Ctx.one (pack ν') (Ctx.arr r) :=
    (pack_cast _ _ _).trans ((ph _ _).trans (W_arrR _ r))
  constructor
  · intro h; exact inj (l.trans (h.trans k.symm))
  · intro h; exact l.symm.trans ((congrArg pack h).trans k)
end Typed

variable {c c'}
variable {ν : A.Hom2 (A.comp₁ r' r) (A.id₁ p)} {ν' : A.Hom2 (A.comp₁ r r') (A.id₁ q)}
variable {n : D.Hom2 (D.comp₁ ρ' ρ) (D.id₁ s)} {n' : D.Hom2 (D.comp₁ ρ ρ') (D.id₁ s')}

/-- The two ways of cancelling correspond under the comparison. -/
theorem correspond (h : Carries F (D := D) c.hom c'.hom ν n)
    (h' : Carries F (D := D) c'.hom c.hom ν' n') :
    (V (W Ctx.one (pack (A := D) (F.mapHom2 (A.hcomp (A.id₂ r) ν))) (Ctx.arr t))
        (three F (D := D) c.hom c'.hom) =
      V (pack (A := D) c.hom) (W (Ctx.arr t') (W (Ctx.arr ρ) (pack n) Ctx.one) Ctx.one)) ∧
    (V (W Ctx.one (pack (A := D) (F.mapHom2 (turned ν'))) (Ctx.arr t))
        (three F (D := D) c.hom c'.hom) =
      V (pack (A := D) c.hom) (W (Ctx.arr t') (W Ctx.one (pack n') (Ctx.arr ρ)) Ctx.one)) := by
  refine ⟨(first_pair F _ _ ν n h).trans ?_, ?_⟩
  · rw [W_W, Ctx.comp_one]
  · refine Eq.trans ?_ ((second_pair F _ _ ν' n' h').trans ?_)
    · exact congrArg (fun X => V (W Ctx.one X (Ctx.arr t)) _) (image_cast F _ _ _)
    · rw [W_W, Ctx.comp_one, Ctx.comp_one]

/-- A faithful comparison reflects the symmetry equation. -/
theorem reflect_sym (h : Carries F (D := D) c.hom c'.hom ν n)
    (h' : Carries F (D := D) c'.hom c.hom ν' n')
    (inF : ∀ u v : A.Hom2 (A.comp₁ r (A.comp₁ r' r)) (A.comp₁ r (A.id₁ p)),
      F.mapHom2 u = F.mapHom2 v → u = v)
    (et : Eqv D.homBicat t) (k : SymCells n n') : SymCells ν ν' := by
  obtain ⟨a, b⟩ := correspond F h h'
  rw [show W (Ctx.arr ρ) (pack n) Ctx.one = W Ctx.one (pack n') (Ctx.arr ρ) from k] at a
  have e := a.trans b.symm
  have e' := congrArg (fun X => V X (threeInv F c c')) e
  rw [three_cancel, three_cancel, ← W_arrR, ← W_arrR] at e'
  refine (symCells_iff ν ν').mpr (inF _ _ (Compose.faithful et (inj (A := D) ?_)))
  exact (ph (A := D) _ _).trans (e'.trans (ph (A := D) _ _).symm)

/-- Any comparison preserves the symmetry equation. -/
theorem preserve_sym (h : Carries F (D := D) c.hom c'.hom ν n)
    (h' : Carries F (D := D) c'.hom c.hom ν' n')
    (et : Eqv D.homBicat t') (k : SymCells ν ν') : SymCells n n' := by
  obtain ⟨a, b⟩ := correspond F h h'
  rw [(symCells_iff ν ν').mp k] at a
  have e := a.symm.trans b
  have cancel : ∀ X : D.Hom2 (D.comp₁ ρ (D.comp₁ ρ' ρ)) (D.comp₁ ρ (D.id₁ s)),
      V (pack (A := D) c.inv) (V (pack (A := D) c.hom) (W (Ctx.arr t') (pack X) Ctx.one)) =
        W (Ctx.arr t') (pack X) Ctx.one := by intro X; slide
  have l : W (Ctx.arr ρ) (pack n) Ctx.one = pack (D.hcomp (D.id₂ ρ) n) :=
    ((ph _ _).trans (W_arrL ρ _)).symm
  have m : W Ctx.one (pack n') (Ctx.arr ρ) = pack (turned n') :=
    ((pack_cast _ _ _).trans ((ph _ _).trans (W_arrR _ ρ))).symm
  rw [l, m] at e
  have e' := congrArg (fun X => V (pack (A := D) c.inv) X) e
  rw [cancel, cancel] at e'
  exact (symCells_iff n n').mpr (faithful_left et.unit _ _ e')

/-- The cancellation in the source forced by a cancellation in the target. -/
def pulled (c : D.homBicat.Iso2 (D.comp₁ t' ρ) (D.comp₁ (F.mapHom r) t))
    (c' : D.homBicat.Iso2 (D.comp₁ t ρ') (D.comp₁ (F.mapHom r') t'))
    (n : D.Hom2 (D.comp₁ ρ' ρ) (D.id₁ s)) :
    D.Hom2 (D.comp₁ (F.mapHom (A.comp₁ r' r)) t) (D.comp₁ (F.mapHom (A.id₁ p)) t) :=
  D.vcomp (D.hcomp (F.mapIdHom p) (D.id₂ t))
    (D.vcomp (D.eqToHom₂ ((D.hom2Cat.comp₁_id t).trans (D.hom2Cat.id_comp₁ t).symm))
      (D.vcomp (D.hcomp (D.id₂ t) n)
        (D.vcomp (D.eqToHom₂ (D.hom2Cat.assoc₁ t ρ' ρ))
          (D.vcomp (D.hcomp c'.inv (D.id₂ ρ))
            (D.vcomp (D.eqToHom₂ (D.hom2Cat.assoc₁ (F.mapHom r') t' ρ).symm)
              (D.vcomp (D.hcomp (D.id₂ (F.mapHom r')) c.inv)
                (D.vcomp (D.eqToHom₂ (D.hom2Cat.assoc₁ (F.mapHom r') (F.mapHom r) t))
                  (D.hcomp (F.mapCompInv r' r) (D.id₂ t)))))))))

/-- Every cancellation in the target comes from one in the source, when the
comparison is locally full. -/
theorem exists_carries (c : D.homBicat.Iso2 (D.comp₁ t' ρ) (D.comp₁ (F.mapHom r) t))
    (c' : D.homBicat.Iso2 (D.comp₁ t ρ') (D.comp₁ (F.mapHom r') t'))
    (full : ∀ w : D.Hom2 (F.mapHom (A.comp₁ r' r)) (F.mapHom (A.id₁ p)),
      ∃ u : A.Hom2 (A.comp₁ r' r) (A.id₁ p), F.mapHom2 u = w)
    (et : Eqv D.homBicat t) (n : D.Hom2 (D.comp₁ ρ' ρ) (D.id₁ s)) :
    ∃ ν, Carries F (D := D) c.hom c'.hom ν n := by
  obtain ⟨u, hu⟩ := full (cut et (pulled F c c' n))
  refine ⟨u, ?_⟩
  have h : D.hcomp (F.mapHom2 u) (D.id₂ t) = pulled F c c' n := by
    rw [hu]; exact cut_spec et _
  unfold Carries
  unfold pulled at h
  slide [h]
end Symmetry
end TriDHTT.CransPowers.Adjoint.Transport.Compose

/-! ## The two packed calculi

`Wire.Packed.SetC B` and `Raw.SetC B.toGrayMonoid` have the same members. -/
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
open Bridge Wire.Packed Transport.Compose Transport.Compose.Symmetry Transport.Pasting
open Transport (Raw.pack)
set_option autoImplicit false

section Forget
variable {B : Braided}
def raw (P : SetC B) : Transport.Raw.SetC B.toGrayMonoid := fun z => match z with
  | .of t => P (.of t)

theorem raw_pack {x y : B.Obj} {f g : B.Hom x y} (u : B.Hom2 f g) :
    raw (pack u) = Transport.Raw.pack u := by
  funext z; cases z with
  | of t =>
    apply propext; constructor
    · intro h; change Box.of t = Box.of u at h; cases h; rfl
    · intro h; change Transport.Raw.Box.of t = Transport.Raw.Box.of u at h; cases h; rfl
theorem raw_I {x y : B.Obj} (f : B.Hom x y) : raw (I f) = Transport.Raw.I f := raw_pack _
theorem raw_V (P Q : SetC B) : raw (V P Q) = Transport.Raw.V (raw P) (raw Q) := by
  funext z; cases z with
  | of t =>
    apply propext; constructor
    · rintro ⟨_, _, _, _, _, p, q, hp, hq, h⟩; cases h
      exact ⟨_, _, _, _, _, p, q, hp, hq, rfl⟩
    · rintro ⟨_, _, _, _, _, p, q, hp, hq, h⟩; cases h
      exact ⟨_, _, _, _, _, p, q, hp, hq, rfl⟩
theorem raw_H (P Q : SetC B) : raw (H P Q) = Transport.Raw.H (raw P) (raw Q) := by
  funext z; cases z with
  | of t =>
    apply propext; constructor
    · rintro ⟨_, _, _, _, _, _, _, p, q, hp, hq, h⟩; cases h
      exact ⟨_, _, _, _, _, _, _, p, q, hp, hq, rfl⟩
    · rintro ⟨_, _, _, _, _, _, _, p, q, hp, hq, h⟩; cases h
      exact ⟨_, _, _, _, _, _, _, p, q, hp, hq, rfl⟩
theorem raw_inj {P Q : SetC B} (h : raw P = raw Q) : P = Q := by
  funext z; cases z with
  | of t => exact congrFun h (.of t)
end Forget

theorem symAt_iff {B : Braided} (ν : SylFamily B) (x y : B.Obj) :
    Syl.SymAt ν x y ↔ SymCells (ν x y).hom (ν y x).hom := by
  have l : raw (Syl.symL ν x y) =
      W (Ctx.arr (B.R x y)) (Transport.Raw.pack (ν x y).hom) Ctx.one :=
    (raw_H _ _).trans ((congr (congrArg Transport.Raw.H (raw_I _)) (raw_pack _)).trans
      (W_arrL _ _))
  have r : raw (Syl.symR ν x y) =
      W Ctx.one (Transport.Raw.pack (ν y x).hom) (Ctx.arr (B.R x y)) :=
    (raw_H _ _).trans ((congr (congrArg Transport.Raw.H (raw_pack _)) (raw_I _)).trans
      (W_arrR _ _))
  constructor
  · intro h; exact l.symm.trans ((congrArg raw h).trans r)
  · intro h; exact raw_inj (l.trans (h.trans r.symm))

section Comparison
variable {A B : Braided} (E : Comparison A B) (νA : SylFamily A) (νB : SylFamily B)

theorem carries_of (x y : A.Obj) (h : Syl.mapL E νA x y = Syl.mapR E νB x y) :
    Carries E.F (D := B.toGrayMonoid) (E.b x y).hom (E.b y x).hom (νA x y).hom
      (νB (E.F.mapObj x) (E.F.mapObj y)).hom := by
  have k := congrArg raw h
  unfold Syl.mapL Syl.mapR at k
  simp only [raw_V, raw_H, raw_pack, W_arrL, W_arrR] at k
  exact k

def tensorEqv (x y : A.Obj) : Eqv B.homBicat (E.t x y) := ⟨E.tInv x y, E.tUnit x y, E.tCounit x y⟩

/-- **Reflection.** If `b` carries `ν_A` to `ν_B` on both orders of `x`, `y`, and the
symmetry equation holds in the target on the images, then it holds in the source. -/
theorem sym_reflect (x y : A.Obj) (h : Syl.mapL E νA x y = Syl.mapR E νB x y)
    (h' : Syl.mapL E νA y x = Syl.mapR E νB y x)
    (k : Syl.SymAt νB (E.F.mapObj x) (E.F.mapObj y)) : Syl.SymAt νA x y :=
  (symAt_iff νA x y).mpr (reflect_sym E.F (carries_of E νA νB x y h) (carries_of E νA νB y x h')
    (fun _ _ e => mapHom2_injective_of_unit E.homEquiv.unit
      (congrArg (fun v => E.homEquiv.invFun.mapHom2 v) e))
    (tensorEqv E x y) ((symAt_iff νB _ _).mp k))

/-- **Preservation.** Under the same hypotheses on `b`, a symmetry equation in the
source gives one in the target. -/
theorem sym_preserve (x y : A.Obj) (h : Syl.mapL E νA x y = Syl.mapR E νB x y)
    (h' : Syl.mapL E νA y x = Syl.mapR E νB y x)
    (k : Syl.SymAt νA x y) : Syl.SymAt νB (E.F.mapObj x) (E.F.mapObj y) :=
  (symAt_iff νB _ _).mpr (preserve_sym E.F (carries_of E νA νB x y h) (carries_of E νA νB y x h')
    (tensorEqv E y x) ((symAt_iff νA x y).mp k))
end Comparison

/-- A sylleptic biequivalence detects symmetry on every pair of objects. -/
theorem sylleptic_biequiv_sym_iff {A B : FullSylleptic} (E : SyllepticFullBiequiv A B)
    (x y : A.Obj) :
    Syl.SymAt B.ν (E.toComparison.F.mapObj x) (E.toComparison.F.mapObj y) ↔
      Syl.SymAt A.ν x y :=
  ⟨sym_reflect E.toComparison A.ν B.ν x y (E.b_syl x y) (E.b_syl y x),
   sym_preserve E.toComparison A.ν B.ν x y (E.b_syl x y) (E.b_syl y x)⟩

/-- Anything sylleptically biequivalent to a symmetric object is symmetric. -/
theorem symmetric_of_biequiv {A : FullSylleptic} {B : FullSymmetric}
    (E : SyllepticFullBiequiv A B.toFullSylleptic) : ∀ x y, Syl.SymAt A.ν x y :=
  fun x y => (sylleptic_biequiv_sym_iff E x y).mp (B.sym_law _ _)

/-! ## Strict symmetry on 1-cells

`R y x ∘ R x y = 1` is an equation between 1-cells. It does not mention a syllepsis,
but its identity 2-cell cancels equally well on both sides, and this can be pulled
back along any comparison. -/

theorem strict_symCells {M : GrayMonoid} {p q : M.Obj} {r : M.Hom p q} {r' : M.Hom q p}
    (e : M.comp₁ r' r = M.id₁ p) (e' : M.comp₁ r r' = M.id₁ q) :
    SymCells (M.eqToHom₂ e) (M.eqToHom₂ e') := by
  unfold SymCells
  rw [W_cast, W_cast, Ctx.comp_one, Ctx.one_comp, ← Ctx.arr_comp, ← Ctx.arr_comp]
  exact congrArg (fun f => Transport.Pasting.J (Ctx.arr f)) (M.hom2Cat.assoc₁ r r' r).symm

/-- A comparison is locally faithful, constructively. -/
theorem comparison_faithful {A B : Braided} (E : Comparison A B) {a b : A.Obj}
    {f g : A.Hom a b} {u v : A.Hom2 f g} (h : E.F.mapHom2 u = E.F.mapHom2 v) : u = v :=
  mapHom2_injective_of_unit E.homEquiv.unit
    (congrArg (fun w => E.homEquiv.invFun.mapHom2 w) h)

/-- A comparison is locally full, constructively. -/
theorem comparison_full {A B : Braided} (E : Comparison A B) {a b : A.Obj} {f g : A.Hom a b}
    (w : B.Hom2 (E.F.mapHom f) (E.F.mapHom g)) : ∃ u : A.Hom2 f g, E.F.mapHom2 u = w := by
  refine ⟨retractHom2 E.homEquiv.unit (E.homEquiv.invFun.mapHom2 w), ?_⟩
  refine mapHom2_injective_of_unit E.homEquiv.counit.symm ?_
  exact congrArg (fun v => E.homEquiv.toFun.mapHom2 v)
    (map_retractHom2 E.homEquiv.unit (E.homEquiv.invFun.mapHom2 w))

/-- **The obstruction to strict 1-cell symmetry.** Suppose `A` has a comparison to
some `B` in which the square of the self-crossing of the image of `x` is the identity
on the nose. Then `A` has a 2-cell `c : R x x ∘ R x x ⟹ 1` with
`R x x ∗ c = c ∗ R x x`. No syllepsis is assumed on either side.

Only self-crossings give a condition. For two different objects the analogous
statement concerns two unrelated cells `R y x ∘ R x y ⟹ 1` and `R x y ∘ R y x ⟹ 1`,
and the second can be adjusted to the first. -/
theorem strict_forces_self_dual {A B : Braided} (E : Comparison A B) (x : A.Obj)
    (e : B.comp₁ (B.R (E.F.mapObj x) (E.F.mapObj x)) (B.R (E.F.mapObj x) (E.F.mapObj x)) =
      B.id₁ (B.tensor (E.F.mapObj x) (E.F.mapObj x))) :
    ∃ c : A.Hom2 (A.comp₁ (A.R x x) (A.R x x)) (A.id₁ (A.tensor x x)),
      H (I (A.R x x)) (pack c) = H (pack c) (I (A.R x x)) := by
  obtain ⟨c, h⟩ := exists_carries E.F (D := B.toGrayMonoid) (E.b x x) (E.b x x)
    (comparison_full E) (tensorEqv E x x) (B.eqToHom₂ e)
  have k : SymCells c c := reflect_sym E.F h h
    (fun _ _ q => comparison_faithful E q)
    (tensorEqv E x x) (strict_symCells e e)
  refine ⟨c, raw_inj ?_⟩
  rw [raw_H, raw_H, raw_pack, raw_pack, W_arrL, W_arrR]
  exact k

#print axioms comparison_full
#print axioms strict_forces_self_dual
#print axioms sym_reflect
#print axioms sym_preserve
#print axioms sylleptic_biequiv_sym_iff
#print axioms symmetric_of_biequiv

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
