import WeakTrackedMate
import WeakLocal

/-!
# Representation up to boundaries

`TrS i j k X` says that the source cell `k` represents the cell whose packed form is `X`.
Casts are invisible in a packed form, so structural cells are represented by identities.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Tracked
open Bridge Pasting Frames Replace
open Raw (SetC Box V H L pack I inj pv ph pl)
set_option autoImplicit false

section Basic
variable {B : Bicategory} {M : GrayMonoid} {F : Pseudofunctor B M.homBicat} {x y z w : M.Obj}
  {a : Frame F x} {b : Frame F y} {c : Frame F z} {d : Frame F w}

/-- The source cell `k` represents the cell whose packed form is `X`. -/
def TrS {u v : B.Hom a.obj b.obj} {f g : M.Hom x y} (i : Shows a b u f) (j : Shows a b v g)
    (k : B.Hom2 u v) (X : SetC M) : Prop := ∃ t : M.Hom2 f g, pack t = X ∧ Tr i j k t

/-- The packed identity cell on a 1-cell. -/
abbrev Id₂ {M : GrayMonoid} {x y : M.Obj} (f : M.Hom x y) : SetC M := pack (M.id₂ f)

theorem pack_cast {f g : M.Hom x y} (e : f = g) : pack (M.eqToHom₂ e) = Id₂ f := by cases e; rfl
theorem Id₂_eq {f g : M.Hom x y} (e : f = g) : Id₂ f = Id₂ g := by rw [e]

/-- A cell whose packed form is an identity is a cast. -/
theorem flat_cell {f g : M.Hom x y} (t : M.Hom2 f g) {x' y' : M.Obj} {h : M.Hom x' y'}
    (e : pack t = Id₂ h) : ∃ q : f = g, t = M.eqToHom₂ q := by
  have k : pack (M.id₂ h) (.of t) := (congrFun e (.of t)).mp rfl
  change Box.of (A := M) t = Box.of (M.id₂ h) at k
  cases k; exact ⟨rfl, rfl⟩

namespace TrS
variable {u v u' v' : B.Hom a.obj b.obj} {f g h : M.Hom x y}

theorem of {i : Shows a b u f} {j : Shows a b v g} {k : B.Hom2 u v} {t : M.Hom2 f g}
    (p : Tr i j k t) : TrS i j k (pack t) := ⟨t, rfl, p⟩
theorem congr {i : Shows a b u f} {j : Shows a b v g} {k : B.Hom2 u v} {X Y : SetC M}
    (p : TrS i j k X) (e : X = Y) : TrS i j k Y := e ▸ p
theorem cell {i : Shows a b u f} {j : Shows a b v g} {k l : B.Hom2 u v} {X : SetC M}
    (p : TrS i j k X) (e : k = l) : TrS i j l X := e ▸ p
theorem flat {i : Shows a b u f} {j : Shows a b v g} {k : B.Hom2 u v} (e : f = g)
    (p : Tr i j k (M.eqToHom₂ e)) : TrS i j k (Id₂ f) := ⟨_, pack_cast e, p⟩

theorem unique {i : Shows a b u f} {j : Shows a b v g} {k : B.Hom2 u v} {X Y : SetC M}
    (p : TrS i j k X) (q : TrS i j k Y) : X = Y := by
  obtain ⟨s, rfl, hs⟩ := p
  obtain ⟨t, rfl, ht⟩ := q
  rw [hs.unique ht]
theorem back {i : Shows a b u f} {j : Shows a b v g} {k : B.Hom2 u v} {t : M.Hom2 f g}
    (p : TrS i j k (pack t)) : Tr i j k t := by
  obtain ⟨s, hs, h⟩ := p
  cases inj hs; exact h

theorem vcomp {i : Shows a b u f} {j : Shows a b v g} {l : Shows a b u' h} {k : B.Hom2 v u'}
    {k' : B.Hom2 u v} {X Y : SetC M} (p : TrS j l k X) (q : TrS i j k' Y) :
    TrS i l (B.vcomp k k') (V X Y) := by
  obtain ⟨s, rfl, hs⟩ := p
  obtain ⟨t, rfl, ht⟩ := q
  exact ⟨_, pv s t, hs.vcomp ht⟩

theorem hcomp {p p' : B.Hom b.obj c.obj} {q q' : M.Hom y z} {i : Shows b c p q}
    {i' : Shows b c p' q'} {j : Shows a b u f} {j' : Shows a b v g} {k : B.Hom2 p p'}
    {l : B.Hom2 u v} {X Y : SetC M} (r : TrS i i' k X) (s : TrS j j' l Y) :
    TrS (seq i j) (seq i' j') (B.hcomp k l) (H X Y) := by
  obtain ⟨s', rfl, hs⟩ := r
  obtain ⟨t, rfl, ht⟩ := s
  exact ⟨_, ph s' t, hs.hcomp ht⟩

theorem id (i : Shows a b u f) : TrS i i (B.id₂ u) (Id₂ f) := of (Tr.id i)

/-- Whisker on the left by a 1-cell. -/
theorem after {p : B.Hom b.obj c.obj} {q : M.Hom y z} (i : Shows b c p q) {j : Shows a b u f}
    {j' : Shows a b v g} {l : B.Hom2 u v} {X : SetC M} (s : TrS j j' l X) :
    TrS (seq i j) (seq i j') (B.hcomp (B.id₂ p) l) (W (Ctx.arr q) X Ctx.one) := by
  refine ((id i).hcomp s).congr ?_
  rw [W_left]
/-- Whisker on the right by a 1-cell. -/
theorem before {p p' : B.Hom b.obj c.obj} {q q' : M.Hom y z} {i : Shows b c p q}
    {i' : Shows b c p' q'} {k : B.Hom2 p p'} {X : SetC M} (r : TrS i i' k X) (j : Shows a b u f) :
    TrS (seq i j) (seq i' j) (B.hcomp k (B.id₂ u)) (W Ctx.one X (Ctx.arr f)) := by
  refine (r.hcomp (id j)).congr ?_
  rw [W_right]

/-- The inverse of a cell that is represented by an identity. -/
theorem inv {i : Shows a b u f} {j : Shows a b v g} (k : B.Iso2 u v) {x' y' : M.Obj}
    {r : M.Hom x' y'} (p : TrS i j k.hom (Id₂ r)) : TrS j i k.inv (Id₂ r) := by
  obtain ⟨t, ht, h⟩ := p
  obtain ⟨rfl, rfl⟩ := flat_cell t ht
  refine ⟨M.id₂ f, ht, ?_⟩
  exact Tr.inv k (ident (C := M.homBicat) f) h
/-- The inverse of a represented cell, for a given inverse in `M`. -/
theorem inv' {i : Shows a b u f} {j : Shows a b v g} (k : B.Iso2 u v) (t : M.homBicat.Iso2 f g)
    (p : TrS i j k.hom (pack (t.hom : M.Hom2 f g))) : TrS j i k.inv (pack (t.inv : M.Hom2 g f)) :=
  of (Tr.inv k t p.back)

theorem assoc {p : B.Hom c.obj d.obj} {u : B.Hom b.obj c.obj} {v : B.Hom a.obj b.obj}
    {h : M.Hom z w} {g : M.Hom y z} {f : M.Hom x y} (l : Shows c d p h) (i : Shows b c u g)
    (j : Shows a b v f) :
    TrS (seq (seq l i) j) (seq l (seq i j)) (B.assocHom p u v) (Id₂ (M.comp₁ h (M.comp₁ g f))) :=
  (flat _ (Tr.assoc l i j)).congr (Id₂_eq (M.hom2Cat.assoc₁ h g f))
theorem assocInv {p : B.Hom c.obj d.obj} {u : B.Hom b.obj c.obj} {v : B.Hom a.obj b.obj}
    {h : M.Hom z w} {g : M.Hom y z} {f : M.Hom x y} (l : Shows c d p h) (i : Shows b c u g)
    (j : Shows a b v f) :
    TrS (seq l (seq i j)) (seq (seq l i) j) (B.assocInv p u v) (Id₂ (M.comp₁ h (M.comp₁ g f))) :=
  inv (B.assoc p u v) (assoc l i j)
theorem unitL (i : Shows a b u f) : TrS (seq (idle b) i) i (B.leftUnitorHom u) (Id₂ f) :=
  (flat _ (Tr.unitL i)).congr (Id₂_eq (M.hom2Cat.id_comp₁ f))
theorem unitR (i : Shows a b u f) : TrS (seq i (idle a)) i (B.rightUnitorHom u) (Id₂ f) :=
  (flat _ (Tr.unitR i)).congr (Id₂_eq (M.hom2Cat.comp₁_id f))
theorem unitLInv (i : Shows a b u f) : TrS i (seq (idle b) i) (B.leftUnitorInv u) (Id₂ f) :=
  inv (B.leftUnitor u) (unitL i)
theorem unitRInv (i : Shows a b u f) : TrS i (seq i (idle a)) (B.rightUnitorInv u) (Id₂ f) :=
  inv (B.rightUnitor u) (unitR i)

/-- `reflect` builds the represented cell. -/
theorem reflect (i : Shows a b u f) (j : Shows a b v g) (k : B.Iso2 u v) :
    TrS i j k.hom (pack ((Frames.reflect i j k).hom : M.Hom2 f g)) := of (Tr.reflect i j k)
/-- Every invertible source cell represents some cell. -/
theorem some (i : Shows a b u f) (j : Shows a b v g) (k : B.Iso2 u v) :
    ∃ t : M.homBicat.Iso2 f g, TrS i j k.hom (pack (t.hom : M.Hom2 f g)) :=
  ⟨Frames.reflect i j k, reflect i j k⟩
end TrS
end Basic

section Tensor
variable {B : Bicategory} {T : Bin B} {M : GrayMonoid} {F : Pseudofunctor B M.homBicat}
  (χ : Compare T (tensor M) F) {x y z w x' y' z' : M.Obj}
  {a : Frame F x} {b : Frame F y} {c : Frame F z} {d : Frame F w}
  {a' : Frame F x'} {b' : Frame F y'} {c' : Frame F z'}

/-- The compositor of a tensor as an isomorphism. -/
def compIso (T : Bin B) {a b c a' b' c' : B.Obj} (g : B.Hom b c) (f : B.Hom a b)
    (g' : B.Hom b' c') (f' : B.Hom a' b') :
    B.Iso2 (B.comp₁ (Frames.act T g g') (Frames.act T f f'))
      (Frames.act T (B.comp₁ g f) (B.comp₁ g' f')) :=
  ⟨Tracked.actComp T g f g' f', Tracked.actCompInv T g f g' f',
    T.mapComp_inv_hom (a := (a, a')) (b := (b, b')) (c := (c, c')) (g, g') (f, f'),
    T.mapComp_hom_inv (a := (a, a')) (b := (b, b')) (c := (c, c')) (g, g') (f, f')⟩
def idIso (T : Bin B) (a b : B.Obj) :
    B.Iso2 (B.id₁ (mul T a b)) (Frames.act T (B.id₁ a) (B.id₁ b)) :=
  ⟨Tracked.actId T a b, Tracked.actIdInv T a b, T.mapId_inv_hom (a, b), T.mapId_hom_inv (a, b)⟩

/-- Cells side by side. -/
theorem TrS.act {u u' : B.Hom a.obj b.obj} {v v' : B.Hom c.obj d.obj} {f f' : M.Hom x y}
    {g g' : M.Hom z w} {i : Shows a b u f} {i' : Shows a b u' f'} {j : Shows c d v g}
    {j' : Shows c d v' g'} {k : B.Hom2 u u'} {l : B.Hom2 v v'} {X Y : SetC M}
    (h : TrS i i' k X) (h' : TrS j j' l Y) :
    TrS (fork (S := M.hom2Cat) χ i j) (fork (S := M.hom2Cat) χ i' j') (act₂ T k l)
      (H (NormCoh.Rop w X) (Raw.L x Y)) := by
  obtain ⟨s, rfl, hs⟩ := h
  obtain ⟨t, rfl, ht⟩ := h'
  refine (of (Tr.act χ hs ht)).congr ?_
  rw [← NormCoh.pr, ← Raw.pl, ← ph]

/-- Compositors of the two tensors. -/
theorem TrS.comp {p : B.Hom b.obj c.obj} {q : B.Hom a.obj b.obj} {p' : B.Hom b'.obj c'.obj}
    {q' : B.Hom a'.obj b'.obj} {g : M.Hom y z} {f : M.Hom x y} {g' : M.Hom y' z'}
    {f' : M.Hom x' y'} (i : Shows b c p g) (j : Shows a b q f) (i' : Shows b' c' p' g')
    (j' : Shows a' b' q' f') :
    TrS (seq (fork (S := M.hom2Cat) χ i i') (fork (S := M.hom2Cat) χ j j'))
      (fork (S := M.hom2Cat) χ (seq i j) (seq i' j'))
      (Tracked.actComp T p q p' q') (pack (parComp g f g' f')) := of (Tr.actComp χ i j i' j')
theorem TrS.compInv {p : B.Hom b.obj c.obj} {q : B.Hom a.obj b.obj} {p' : B.Hom b'.obj c'.obj}
    {q' : B.Hom a'.obj b'.obj} {g : M.Hom y z} {f : M.Hom x y} {g' : M.Hom y' z'}
    {f' : M.Hom x' y'} (i : Shows b c p g) (j : Shows a b q f) (i' : Shows b' c' p' g')
    (j' : Shows a' b' q' f') :
    TrS (fork (S := M.hom2Cat) χ (seq i j) (seq i' j'))
      (seq (fork (S := M.hom2Cat) χ i i') (fork (S := M.hom2Cat) χ j j'))
      (Tracked.actCompInv T p q p' q') (pack (M.G.compMapCompInv g f g' f' : M.Hom2 _ _)) := by
  exact inv' (i := seq (fork (S := M.hom2Cat) χ i i') (fork (S := M.hom2Cat) χ j j'))
    (j := fork (S := M.hom2Cat) χ (seq i j) (seq i' j'))
    (compIso T p q p' q') (compIso (tensor M) g f g' f') (TrS.comp χ i j i' j')
/-- Unitors of the two tensors. -/
theorem TrS.idPair (a : Frame F x) (a' : Frame F x') :
    TrS (idle (fuse (S := M.hom2Cat) χ a a')) (fork (S := M.hom2Cat) χ (idle a) (idle a'))
      (Tracked.actId T a.obj a'.obj) (Id₂ (M.id₁ (M.tensor x x'))) :=
  (of (Tr.actId χ a a')).congr (by slide)
theorem TrS.idPairInv (a : Frame F x) (a' : Frame F x') :
    TrS (fork (S := M.hom2Cat) χ (idle a) (idle a')) (idle (fuse (S := M.hom2Cat) χ a a'))
      (Tracked.actIdInv T a.obj a'.obj) (Id₂ (M.id₁ (M.tensor x x'))) := by
  exact inv (i := idle (fuse (S := M.hom2Cat) χ a a'))
    (j := fork (S := M.hom2Cat) χ (idle a) (idle a')) (idIso T a.obj a'.obj) (idPair χ a a')
end Tensor

section Full
variable {B : Bicategory} {M : GrayMonoid} (E : Biequivalence B M.homBicat) {x y : M.Obj}
  {a : Frame E.toFun x} {b : Frame E.toFun y}

/-- Every cell between represented 1-cells is represented. -/
theorem TrS.full {u v : B.Hom a.obj b.obj} {f g : M.Hom x y} (i : Shows a b u f)
    (j : Shows a b v g) (t : M.Hom2 f g) : ∃ k : B.Hom2 u v, TrS i j k (pack t) := by
  have ex : ∃ s : M.Hom2 (E.toFun.mapHom u) (E.toFun.mapHom v),
      M.hcomp s (M.id₂ a.arr) = M.vcomp j.hom (M.vcomp (M.hcomp (M.id₂ b.arr) t) i.inv) := by
    let U : M.Hom _ _ := E.toFun.mapHom u
    let V' : M.Hom _ _ := E.toFun.mapHom v
    let m : M.Hom2 (M.comp₁ U a.arr) (M.comp₁ V' a.arr) :=
      M.vcomp j.hom (M.vcomp (M.hcomp (M.id₂ b.arr) t) i.inv)
    refine ⟨M.vcomp (M.homBicat.rightUnitorHom V') (M.vcomp (M.hcomp (M.id₂ V') a.adj.counitHom)
      (M.vcomp (M.homBicat.assocHom V' a.arr a.adj.inv) (M.vcomp (M.hcomp m (M.id₂ a.adj.inv))
        (M.vcomp (M.homBicat.assocInv U a.arr a.adj.inv)
          (M.vcomp (M.hcomp (M.id₂ U) a.adj.counitInv) (M.homBicat.rightUnitorInv U)))))), ?_⟩
    apply inj
    have h₁ := W_unitInvOn a.adj (Ctx.arr V') Ctx.one
    have h₂ := W_unitOn a.adj (Ctx.arr U) Ctx.one
    rw [Ctx.comp_one] at h₁ h₂
    have n : V (W (Ctx.arr V') (pack (a.adj.counitHom : M.Hom2 _ _)) (Ctx.arr a.arr))
        (V (W Ctx.one (pack m) (Ctx.arr a.adj.inv ⋄ Ctx.arr a.arr))
          (W (Ctx.arr U) (pack (a.adj.counitInv : M.Hom2 _ _)) (Ctx.arr a.arr))) = pack m := by
      rw [← h₁, ← h₂]
      slide
    refine Eq.trans ?_ n
    slide
  obtain ⟨s, hs⟩ := ex
  refine ⟨readBack E s, TrS.of ?_⟩
  unfold Tr
  rw [map_readBack E s, hs]
  slide

/-- A source cell is determined by the cell that it represents. -/
theorem TrS.faithful {u v : B.Hom a.obj b.obj} {f g : M.Hom x y} {i : Shows a b u f}
    {j : Shows a b v g} {k l : B.Hom2 u v} {X : SetC M} (p : TrS i j k X) (q : TrS i j l X) :
    k = l := by
  obtain ⟨s, rfl, hs⟩ := p
  obtain ⟨t, ht, h⟩ := q
  cases inj ht
  have e : M.vcomp (M.hcomp (E.toFun.mapHom2 k) (M.id₂ a.arr)) i.hom =
      M.vcomp (M.hcomp (E.toFun.mapHom2 l) (M.id₂ a.arr)) i.hom := (hs : _ = _).trans (h : _ = _).symm
  have e' := congrArg (fun r => M.vcomp r (i.inv : M.Hom2 _ _)) e
  have m : E.toFun.mapHom2 k = E.toFun.mapHom2 l := cancelOnR (M := M) a.adj (by slide [e'])
  have n := congrArg (readBack E (f := u) (g := v)) m
  rwa [readBack_map, readBack_map] at n
end Full
end TriDHTT.CransPowers.Adjoint.Transport.Tracked
