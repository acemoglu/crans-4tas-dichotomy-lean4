import WeakPastingTactic
import WeakFullTransport

/-!
# Cells represented across a biequivalence

A frame identifies an object `x` of a Gray monoid `M` with `F a`. Relative to
frames, a 1-cell `f` of `M` is *shown* by a 1-cell `u` of the source, by an
invertible square. `Tr i j k t` says that the 2-cell `t` of `M` is represented by
the 2-cell `k` of the source. This file proves that the relation is closed under
all operations of a bicategory and under a tensor comparison.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Tracked
open Bridge Pasting Frames Replace
open Raw (SetC Box V H L pack I inj pv ph pl)
set_option autoImplicit false

section Basic
variable {B : Bicategory} {M : GrayMonoid} {F : Pseudofunctor B M.homBicat} {x y z w : M.Obj}

/-- The 2-cell `t` of `M` is represented by the source 2-cell `k`. -/
def Tr {a : Frame F x} {b : Frame F y} {u v : B.Hom a.obj b.obj} {f g : M.Hom x y}
    (i : Shows a b u f) (j : Shows a b v g) (k : B.Hom2 u v) (t : M.Hom2 f g) : Prop :=
  M.vcomp (M.hcomp (F.mapHom2 k) (M.id₂ a.arr)) i.hom =
    M.vcomp j.hom (M.hcomp (M.id₂ b.arr) t)

variable {a : Frame F x} {b : Frame F y} {c : Frame F z} {d : Frame F w}

theorem seq_hom {u : B.Hom b.obj c.obj} {v : B.Hom a.obj b.obj} {g : M.Hom y z} {f : M.Hom x y}
    (i : Shows b c u g) (j : Shows a b v f) :
    pack (A := M) (seq i j).hom =
      V (W Ctx.one (pack (A := M) (F.mapCompHom u v)) (Ctx.arr a.arr))
        (V (W (Ctx.arr (M := M) (F.mapHom u)) (pack (A := M) j.hom) Ctx.one)
          (W Ctx.one (pack (A := M) i.hom) (Ctx.arr f))) := by
  slide using seq, Frames.paste

theorem idle_hom (a : Frame F x) :
    pack (A := M) (idle a).hom =
      W Ctx.one (pack (A := M) (F.mapIdHom a.obj)) (Ctx.arr a.arr) := by
  slide using Frames.idle

/-- Use an equation of 2-cells on the left of a composite. -/
theorem onR {f g : M.Hom y z} {u v : M.Hom2 f g} (h : u = v) {q : M.Hom x y} {e : M.Hom x z}
    (i : M.Hom2 e (M.comp₁ f q)) :
    M.vcomp (M.hcomp u (M.id₂ q)) i = M.vcomp (M.hcomp v (M.id₂ q)) i := by rw [h]

namespace Tr
/-! ### Closure under the operations of a bicategory -/

theorem hcomp {u u' : B.Hom b.obj c.obj} {v v' : B.Hom a.obj b.obj} {g g' : M.Hom y z}
    {f f' : M.Hom x y} {i : Shows b c u g} {i' : Shows b c u' g'} {j : Shows a b v f}
    {j' : Shows a b v' f'} {k : B.Hom2 u u'} {l : B.Hom2 v v'} {s : M.Hom2 g g'}
    {t : M.Hom2 f f'} (h : Tr i i' k s) (h' : Tr j j' l t) :
    Tr (seq i j) (seq i' j') (B.hcomp k l) (M.hcomp s t) := by
  unfold Tr at *
  slide [F.mapComp_natural k l, h', h] using seq, Frames.paste

theorem vcomp {u v w : B.Hom a.obj b.obj} {f g h : M.Hom x y} {i : Shows a b u f}
    {j : Shows a b v g} {l : Shows a b w h} {k : B.Hom2 v w} {k' : B.Hom2 u v}
    {s : M.Hom2 g h} {t : M.Hom2 f g} (p : Tr j l k s) (q : Tr i j k' t) :
    Tr i l (B.vcomp k k') (M.vcomp s t) := by
  unfold Tr at *
  rw [F.map_vcomp]
  refine Eq.symm ?_
  slide [p.symm, q.symm]

theorem id {u : B.Hom a.obj b.obj} {f : M.Hom x y} (i : Shows a b u f) :
    Tr i i (B.id₂ u) (M.id₂ f) := by
  unfold Tr
  rw [F.map_id₂]
  slide

theorem inv {u v : B.Hom a.obj b.obj} {f g : M.Hom x y} {i : Shows a b u f}
    {j : Shows a b v g} (k : B.Iso2 u v) (t : M.homBicat.Iso2 f g) (h : Tr i j k.hom t.hom) :
    Tr j i k.inv t.inv := by
  unfold Tr at *
  have e := congrArg (fun r => M.vcomp (M.hcomp (F.mapHom2 k.inv) (M.id₂ a.arr))
    (M.vcomp r (M.hcomp (M.id₂ b.arr) t.inv))) h
  have e₁ : M.vcomp (F.mapHom2 k.inv) (F.mapHom2 k.hom) = M.id₂ (F.mapHom u) :=
    (F.map_vcomp _ _).symm.trans ((congrArg F.mapHom2 k.inv_hom).trans (F.map_id₂ _))
  have e₂ : M.vcomp t.hom t.inv = M.id₂ g := t.hom_inv
  have h₁ : M.vcomp (M.hcomp (M.vcomp (F.mapHom2 k.inv) (F.mapHom2 k.hom)) (M.id₂ a.arr)) i.hom =
      i.hom := by rw [e₁]; slide
  have h₂ : M.vcomp j.hom (M.hcomp (M.id₂ b.arr) (M.vcomp t.hom t.inv)) = j.hom := by
    rw [e₂]; slide
  calc M.vcomp (M.hcomp (F.mapHom2 k.inv) (M.id₂ a.arr)) j.hom
      = M.vcomp (M.hcomp (F.mapHom2 k.inv) (M.id₂ a.arr))
          (M.vcomp j.hom (M.hcomp (M.id₂ b.arr) (M.vcomp t.hom t.inv))) := by rw [h₂]
    _ = M.vcomp (M.hcomp (F.mapHom2 k.inv) (M.id₂ a.arr))
          (M.vcomp (M.vcomp j.hom (M.hcomp (M.id₂ b.arr) t.hom))
            (M.hcomp (M.id₂ b.arr) t.inv)) := by slide
    _ = M.vcomp (M.vcomp (M.hcomp (M.vcomp (F.mapHom2 k.inv) (F.mapHom2 k.hom)) (M.id₂ a.arr))
          i.hom) (M.hcomp (M.id₂ b.arr) t.inv) := by rw [← h]; slide
    _ = M.vcomp i.hom (M.hcomp (M.id₂ b.arr) t.inv) := by rw [h₁]

theorem assoc {p : B.Hom c.obj d.obj} {u : B.Hom b.obj c.obj} {v : B.Hom a.obj b.obj}
    {h : M.Hom z w} {g : M.Hom y z} {f : M.Hom x y} (l : Shows c d p h) (i : Shows b c u g)
    (j : Shows a b v f) :
    Tr (seq (seq l i) j) (seq l (seq i j)) (B.assocHom p u v) (M.homBicat.assocHom h g f) := by
  unfold Tr
  slide [F.map_assoc p u v] using seq, Frames.paste

theorem unitL {u : B.Hom a.obj b.obj} {f : M.Hom x y} (i : Shows a b u f) :
    Tr (seq (idle b) i) i (B.leftUnitorHom u) (M.homBicat.leftUnitorHom f) := by
  unfold Tr
  have k := onR (F.map_leftUnitor u)
    (M.vcomp (M.hcomp (M.homBicat.leftUnitorInv (F.mapHom u)) (M.id₂ a.arr)) i.hom)
  slide [k] using seq, Frames.paste, Frames.idle

theorem unitR {u : B.Hom a.obj b.obj} {f : M.Hom x y} (i : Shows a b u f) :
    Tr (seq i (idle a)) i (B.rightUnitorHom u) (M.homBicat.rightUnitorHom f) := by
  unfold Tr
  have k := onR (F.map_rightUnitor u)
    (M.vcomp (M.hcomp (M.homBicat.rightUnitorInv (F.mapHom u)) (M.id₂ a.arr)) i.hom)
  slide [k] using seq, Frames.paste, Frames.idle
end Tr
end Basic

section Tensor
variable {B : Bicategory} {T : Bin B} {M : GrayMonoid} {F : Pseudofunctor B M.homBicat}
  (χ : Compare T (tensor M) F) {x y z w x' y' z' : M.Obj}
  {a : Frame F x} {b : Frame F y} {c : Frame F z} {d : Frame F w}
  {a' : Frame F x'} {b' : Frame F y'} {c' : Frame F z'}

/-- Two 2-cells side by side in the source. -/
abbrev act₂ (T : Bin B) {a b c d : B.Obj} {u u' : B.Hom a b} {v v' : B.Hom c d}
    (k : B.Hom2 u u') (l : B.Hom2 v v') : B.Hom2 (Frames.act T u v) (Frames.act T u' v') :=
  T.mapHom2 (a := (a, c)) (b := (b, d)) (f := (u, v)) (g := (u', v')) (k, l)
/-- The compositor of a tensor, as a cell between composites of tensors. -/
abbrev actComp (T : Bin B) {a b c a' b' c' : B.Obj} (g : B.Hom b c) (f : B.Hom a b)
    (g' : B.Hom b' c') (f' : B.Hom a' b') :
    B.Hom2 (B.comp₁ (Frames.act T g g') (Frames.act T f f'))
      (Frames.act T (B.comp₁ g f) (B.comp₁ g' f')) :=
  T.mapCompHom (a := (a, a')) (b := (b, b')) (c := (c, c')) (g, g') (f, f')
abbrev actCompInv (T : Bin B) {a b c a' b' c' : B.Obj} (g : B.Hom b c) (f : B.Hom a b)
    (g' : B.Hom b' c') (f' : B.Hom a' b') :
    B.Hom2 (Frames.act T (B.comp₁ g f) (B.comp₁ g' f'))
      (B.comp₁ (Frames.act T g g') (Frames.act T f f')) :=
  T.mapCompInv (a := (a, a')) (b := (b, b')) (c := (c, c')) (g, g') (f, f')
abbrev actId (T : Bin B) (a b : B.Obj) :
    B.Hom2 (B.id₁ (mul T a b)) (Frames.act T (B.id₁ a) (B.id₁ b)) := T.mapIdHom (a, b)
abbrev actIdInv (T : Bin B) (a b : B.Obj) :
    B.Hom2 (Frames.act T (B.id₁ a) (B.id₁ b)) (B.id₁ (mul T a b)) := T.mapIdInv (a, b)

/-- Two 1-cells side by side in `M`. -/
abbrev par (f : M.Hom x y) (g : M.Hom z w) : M.Hom (M.tensor x z) (M.tensor y w) :=
  act (tensor M) f g
abbrev par₂ {f f' : M.Hom x y} {g g' : M.Hom z w} (s : M.Hom2 f f') (t : M.Hom2 g g') :
    M.Hom2 (par f g) (par f' g') := M.hcomp (M.whiskerR2 s w) (M.whiskerL2 x t)

/-- The compositor of the tensor pseudofunctor of `M`. -/
abbrev parComp (g : M.Hom y z) (f : M.Hom x y) (g' : M.Hom y' z') (f' : M.Hom x' y') :
    M.Hom2 (M.comp₁ (par g g') (par f f')) (par (M.comp₁ g f) (M.comp₁ g' f')) :=
  M.G.compMapCompHom g f g' f'

/-- Naturality of the interchanger. -/
theorem inter_nat {f f' : M.Hom x y} {g g' : M.Hom z w} (s : M.Hom2 f f') (t : M.Hom2 g g') :
    M.vcomp (M.hcomp (M.whiskerL2 y t) (M.whiskerR2 s z)) (M.inter f g) =
      M.vcomp (M.inter f' g') (M.hcomp (M.whiskerR2 s w) (M.whiskerL2 x t)) :=
  M.G.inter_natural s t
theorem interInv_nat {f f' : M.Hom x y} {g g' : M.Hom z w} (s : M.Hom2 f f') (t : M.Hom2 g g') :
    M.vcomp (M.hcomp (M.whiskerR2 s w) (M.whiskerL2 x t)) (M.interInv f g) =
      M.vcomp (M.interInv f' g') (M.hcomp (M.whiskerL2 y t) (M.whiskerR2 s z)) :=
  M.G.interInv_natural s t

theorem fork_hom {p : B.Hom a.obj b.obj} {q : B.Hom c.obj d.obj} {u : M.Hom x y} {v : M.Hom z w}
    (h : Shows a b p u) (m : Shows c d q v) :
    pack (A := M) (fork (S := M.hom2Cat) χ h m).hom =
      V (W Ctx.one (pack (A := M) (χ.toFun.natHom (a := (a.obj, c.obj)) (b := (b.obj, d.obj)) (p, q)))
          (Ctx.arr (par a.arr c.arr)))
        (V (W (Ctx.arr (M := M) (joiner χ b.obj d.obj) ⋄ Ctx.arr (M.whiskerR (F.mapHom p) (F.mapObj d.obj)))
            (pack (M.inter a.arr (F.mapHom q))) (Ctx.arr (M.whiskerL x c.arr)))
          (V (W (Ctx.arr (M := M) (joiner χ b.obj d.obj)) (pack (par₂ h.hom m.hom)) Ctx.one)
            (W (Ctx.arr (M := M) (joiner χ b.obj d.obj) ⋄ Ctx.arr (M.whiskerR b.arr (F.mapObj d.obj)))
              (pack (M.interInv u d.arr)) (Ctx.arr (M.whiskerL x v))))) := by
  slide using fork, fuse, together, parallel, comparisonAt, tensorNat, naturalIso

namespace Tr
/-- Related cells side by side are related. -/
theorem act {u u' : B.Hom a.obj b.obj} {v v' : B.Hom c.obj d.obj} {f f' : M.Hom x y}
    {g g' : M.Hom z w} {i : Shows a b u f} {i' : Shows a b u' f'} {j : Shows c d v g}
    {j' : Shows c d v' g'} {k : B.Hom2 u u'} {l : B.Hom2 v v'} {s : M.Hom2 f f'}
    {t : M.Hom2 g g'} (h : Tr i i' k s) (h' : Tr j j' l t) :
    Tr (fork (S := M.hom2Cat) χ i j) (fork (S := M.hom2Cat) χ i' j')
      (act₂ T k l) (par₂ s t) := by
  unfold Tr at *
  have n := χ.toFun.nat_naturality (a := (a.obj, c.obj)) (b := (b.obj, d.obj))
    (f₁ := (u, v)) (f₂ := (u', v')) (k, l)
  slide [n, inter_nat (M.id₂ a.arr) (F.mapHom2 l), h, h', interInv_nat s (M.id₂ d.arr)]
    using fork, fuse, together, parallel, comparisonAt, tensorNat, naturalIso

/-- Compositors of the two tensors are related. -/
theorem actComp {p : B.Hom b.obj c.obj} {q : B.Hom a.obj b.obj} {p' : B.Hom b'.obj c'.obj}
    {q' : B.Hom a'.obj b'.obj} {g : M.Hom y z} {f : M.Hom x y} {g' : M.Hom y' z'}
    {f' : M.Hom x' y'} (i : Shows b c p g) (j : Shows a b q f) (i' : Shows b' c' p' g')
    (j' : Shows a' b' q' f') :
    Tr (seq (fork (S := M.hom2Cat) χ i i') (fork (S := M.hom2Cat) χ j j'))
      (fork (S := M.hom2Cat) χ (seq i j) (seq i' j'))
      (Tracked.actComp T p q p' q') (parComp g f g' f') := by
  unfold Tr
  have n := χ.toFun.nat_comp (a := (a.obj, a'.obj)) (b := (b.obj, b'.obj)) (c := (c.obj, c'.obj))
    (p, p') (q, q')
  slide [n.symm, inter_nat (M.id₂ a.arr) (F.mapCompHom p' q'),
      interInv_nat j.hom (M.id₂ (F.mapHom p')),
      interInv_nat (M.id₂ f) i'.hom]
    using fork, fuse, together, parallel, comparisonAt, tensorNat, naturalIso, seq, Frames.paste

/-- Unitors of the two tensors are related. -/
theorem actId (a : Frame F x) (a' : Frame F x') :
    Tr (idle (fuse (S := M.hom2Cat) χ a a')) (fork (S := M.hom2Cat) χ (idle a) (idle a'))
      (Tracked.actId T a.obj a'.obj) ((tensor M).mapIdHom (x, x')) := by
  unfold Tr
  have n := χ.toFun.nat_id (a.obj, a'.obj)
  slide [n.symm, inter_nat (M.id₂ a.arr) (F.mapIdHom a'.obj)]
    using fork, fuse, together, parallel, comparisonAt, tensorNat, naturalIso, idle
end Tr
end Tensor
end TriDHTT.CransPowers.Adjoint.Transport.Tracked
