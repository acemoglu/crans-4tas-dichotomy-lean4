import WeakRawLaws
import WeakTrackedBraid

/-!
# Represented pastings

`Over a b p` shows every 1-cell of the route `p` over a 1-cell of the Gray monoid. A cell
between two shown routes represents a cell of the Gray monoid. This file proves that the
relation is preserved by the operations of `WeakRoutes`.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Weak
open Bridge Pasting Frames Replace Tracked
open Raw (SetC Box V H L pack I inj pv ph pl)
open Route (one cons append)
set_option autoImplicit false

section Flat
variable {B : Bicategory} {M : GrayMonoid} {F : Pseudofunctor B M.homBicat} {x y z w : M.Obj}
  {a : Frame F x} {b : Frame F y} {c : Frame F z} {d : Frame F w}

/-- The source cell `k` represents an identity cell. -/
abbrev Flat {u v : B.Hom a.obj b.obj} {f g : M.Hom x y} (i : Shows a b u f) (j : Shows a b v g)
    (k : B.Hom2 u v) : Prop := TrS i j k (Id₂ f)

namespace Flat
variable {u v u' : B.Hom a.obj b.obj} {f g h : M.Hom x y} {i : Shows a b u f} {j : Shows a b v g}
  {l : Shows a b u' h}

theorem eq {k : B.Hom2 u v} (p : Flat i j k) : f = g := by
  obtain ⟨t, ht, _⟩ := p
  exact (flat_cell t ht).1
theorem mk' {x' y' : M.Obj} {r : M.Hom x' y'} {k : B.Hom2 u v} (p : TrS i j k (Id₂ r)) :
    Flat i j k := by
  obtain ⟨t, ht, q⟩ := p
  obtain ⟨rfl, rfl⟩ := flat_cell t ht
  exact ⟨_, rfl, q⟩
theorem vcomp {k : B.Hom2 v u'} {k' : B.Hom2 u v} (p : Flat j l k) (q : Flat i j k') :
    Flat i l (B.vcomp k k') := by
  have e := q.eq
  subst e
  refine (TrS.vcomp p q).congr ?_
  rw [← pv]; exact congrArg pack (M.hom2Cat.id_vcomp _)
theorem hcomp {p p' : B.Hom b.obj c.obj} {q q' : M.Hom y z} {m : Shows b c p q}
    {m' : Shows b c p' q'} {k : B.Hom2 p p'} {k' : B.Hom2 u v} (r : Flat m m' k) (s : Flat i j k') :
    Flat (seq m i) (seq m' j) (B.hcomp k k') := by
  refine (TrS.hcomp r s).congr ?_
  rw [← ph]; exact congrArg pack (M.hom2Cat.hcomp_id _ _)
theorem id (i : Shows a b u f) : Flat i i (B.id₂ u) := TrS.id i
theorem inv (k : B.Iso2 u v) (p : Flat i j k.hom) : Flat j i k.inv := mk' (TrS.inv k p)
theorem assoc {p : B.Hom c.obj d.obj} {u : B.Hom b.obj c.obj} {v : B.Hom a.obj b.obj}
    {h : M.Hom z w} {g : M.Hom y z} {f : M.Hom x y} (l : Shows c d p h) (i : Shows b c u g)
    (j : Shows a b v f) : Flat (seq (seq l i) j) (seq l (seq i j)) (B.assocHom p u v) :=
  mk' (TrS.assoc l i j)
theorem assocInv {p : B.Hom c.obj d.obj} {u : B.Hom b.obj c.obj} {v : B.Hom a.obj b.obj}
    {h : M.Hom z w} {g : M.Hom y z} {f : M.Hom x y} (l : Shows c d p h) (i : Shows b c u g)
    (j : Shows a b v f) : Flat (seq l (seq i j)) (seq (seq l i) j) (B.assocInv p u v) :=
  mk' (TrS.assocInv l i j)
theorem unitL (i : Shows a b u f) : Flat (seq (idle b) i) i (B.leftUnitorHom u) := mk' (TrS.unitL i)
theorem unitR (i : Shows a b u f) : Flat (seq i (idle a)) i (B.rightUnitorHom u) := mk' (TrS.unitR i)
theorem unitLInv (i : Shows a b u f) : Flat i (seq (idle b) i) (B.leftUnitorInv u) := TrS.unitLInv i
theorem unitRInv (i : Shows a b u f) : Flat i (seq i (idle a)) (B.rightUnitorInv u) := TrS.unitRInv i

/-- Change the shows of a represented cell. -/
theorem change {e : M.Hom x y} {i' : Shows a b u e} {k : B.Hom2 u v} {X : SetC M}
    (p : TrS i j k X) (q : Flat i' i (B.id₂ u)) : TrS i' j k X := by
  obtain ⟨t, rfl, ht⟩ := p
  refine ((TrS.of ht).vcomp q).congr ?_ |>.cell (B.vcomp_id k)
  rw [Id₂_eq q.eq, ← pv]; exact congrArg pack (M.hom2Cat.vcomp_id _)
theorem change' {e : M.Hom x y} {j' : Shows a b v e} {k : B.Hom2 u v} {X : SetC M}
    (p : TrS i j k X) (q : Flat j j' (B.id₂ v)) : TrS i j' k X := by
  obtain ⟨t, rfl, ht⟩ := p
  refine (TrS.vcomp q (TrS.of ht)).congr ?_ |>.cell (B.id_vcomp k)
  rw [← pv]; exact congrArg pack (M.hom2Cat.id_vcomp _)
/-- Change the shows of a flat cell. -/
theorem moveL {e : M.Hom x y} {i' : Shows a b u e} {k : B.Hom2 u v}
    (p : Flat i j k) (q : Flat i' i (B.id₂ u)) : Flat i' j k := mk' (change p q)
theorem moveR {e : M.Hom x y} {j' : Shows a b v e} {k : B.Hom2 u v}
    (p : Flat i j k) (q : Flat j j' (B.id₂ v)) : Flat i j' k := change' p q
theorem symm {e : M.Hom x y} {i' : Shows a b u e} (q : Flat i' i (B.id₂ u)) :
    Flat i i' (B.id₂ u) := Flat.inv (i := i') (j := i) (ident u) q
end Flat
end Flat

section Over
variable {B : Bicategory} {M : GrayMonoid} {F : Pseudofunctor B M.homBicat}

/-- A show for every 1-cell of a route. -/
inductive Over {x : M.Obj} (a : Frame F x) :
    ∀ {y : M.Obj} (b : Frame F y), Route B a.obj b.obj → Type
  | one {y : M.Obj} {b : Frame F y} {u : B.Hom a.obj b.obj} {f : M.Hom x y} (i : Shows a b u f) :
      Over a b (Route.one u)
  | cons {y z : M.Obj} {b : Frame F y} {c : Frame F z} {u : B.Hom b.obj c.obj} {f : M.Hom y z}
      (i : Shows b c u f) {p : Route B a.obj b.obj} (P : Over a b p) : Over a c (Route.cons u p)

namespace Over
variable {x : M.Obj} {a : Frame F x}

/-- The composite of the shown 1-cells. -/
def img : {y : M.Obj} → {b : Frame F y} → {p : Route B a.obj b.obj} → Over a b p → M.Hom x y
  | _, _, _, one (f := f) _ => f
  | _, _, _, cons (f := f) _ P => M.comp₁ f P.img
/-- The composite of the shows. -/
def sh : {y : M.Obj} → {b : Frame F y} → {p : Route B a.obj b.obj} → (P : Over a b p) →
    Shows a b p.eval P.img
  | _, _, _, one i => i
  | _, _, _, cons i P => seq i P.sh
/-- Concatenation. -/
def app {y : M.Obj} {b : Frame F y} {q : Route B a.obj b.obj} (Q : Over a b q) :
    {z : M.Obj} → {c : Frame F z} → {p : Route B b.obj c.obj} → Over b c p → Over a c (append p q)
  | _, _, _, one i => cons i Q
  | _, _, _, cons i P => cons i (app Q P)
end Over

variable {x y z : M.Obj} {a : Frame F x} {b : Frame F y} {c : Frame F z}

/-- The cell `k` between shown routes represents the cell whose packed form is `X`. -/
abbrev Rep {p q : Route B a.obj b.obj} (P : Over a b p) (Q : Over a b q) (k : Cell p q)
    (X : SetC M) : Prop := TrS P.sh Q.sh k X
/-- The cell `k` between shown routes represents an identity. -/
abbrev Rep₀ {p q : Route B a.obj b.obj} (P : Over a b p) (Q : Over a b q) (k : Cell p q) : Prop :=
  Flat P.sh Q.sh k

theorem join_flat {q : Route B a.obj b.obj} (Q : Over a b q) : {z : M.Obj} → {c : Frame F z} →
    {p : Route B b.obj c.obj} → (P : Over b c p) →
    Flat (Over.app Q P).sh (seq P.sh Q.sh) (Route.join p q).hom
  | _, _, _, .one i => Flat.id (seq i Q.sh)
  | _, _, _, .cons i P =>
    (Flat.assocInv i P.sh Q.sh).vcomp ((Flat.id i).hcomp (join_flat Q P))
theorem join_flat' {q : Route B a.obj b.obj} (Q : Over a b q) {p : Route B b.obj c.obj}
    (P : Over b c p) : Flat (seq P.sh Q.sh) (Over.app Q P).sh (Route.join p q).inv :=
  Flat.inv _ (join_flat Q P)

section Ops
variable {p q r : Route B a.obj b.obj} {P : Over a b p} {Q : Over a b q} {R : Over a b r}
  {k : Cell p q} {l : Cell q r} {X Y : SetC M}

theorem Rep.then (h : Rep P Q k X) (h' : Rep Q R l Y) : Rep P R (k ≫ l) (V Y X) := h'.vcomp h
theorem Rep₀.then (h : Rep₀ P Q k) (h' : Rep₀ Q R l) : Rep₀ P R (k ≫ l) := h'.vcomp h
theorem Rep.after {u : B.Hom b.obj c.obj} {f : M.Hom y z} (i : Shows b c u f) (h : Rep P Q k X) :
    Rep (.cons i P) (.cons i Q) (u ◁ k) (W (Ctx.arr f) X Ctx.one) := TrS.after i h
theorem Rep₀.after {u : B.Hom b.obj c.obj} {f : M.Hom y z} (i : Shows b c u f) (h : Rep₀ P Q k) :
    Rep₀ (.cons i P) (.cons i Q) (u ◁ k) := (Flat.id i).hcomp h
/-- A context distributes over a composite of represented cells. -/
theorem Rep.after₂ {u : B.Hom b.obj c.obj} {f : M.Hom y z} (i : Shows b c u f) (h : Rep P Q k X)
    (h' : Rep Q R l Y) : Rep (.cons i P) (.cons i R) (u ◁ (k ≫ l))
      (V (W (Ctx.arr f) Y Ctx.one) (W (Ctx.arr f) X Ctx.one)) := by
  obtain ⟨s, rfl, hs⟩ := h
  obtain ⟨t, rfl, ht⟩ := h'
  exact ((Rep.then (TrS.of hs) (TrS.of ht)).after i).congr (by rw [← pv, W_vcomp])
/-- A flat cell may be absorbed on either side. -/
theorem Rep.flatL (h : Rep P Q k X) (h' : Rep₀ Q R l) : Rep P R (k ≫ l) X := by
  obtain ⟨t, rfl, ht⟩ := h
  refine (TrS.vcomp h' (TrS.of ht)).congr ?_
  rw [← pv]; exact congrArg pack (M.hom2Cat.id_vcomp _)
theorem Rep.flatR (h : Rep₀ P Q k) (h' : Rep Q R l X) : Rep P R (k ≫ l) X := by
  obtain ⟨t, rfl, ht⟩ := h'
  have e : P.img = Q.img := Flat.eq h
  refine (TrS.vcomp (TrS.of ht) h).congr ?_
  rw [Id₂_eq e, ← pv]; exact congrArg pack (M.hom2Cat.vcomp_id _)
end Ops

section Before
variable {p q : Route B b.obj c.obj} {P : Over b c p} {Q : Over b c q} {k : Cell p q} {X : SetC M}
  {r : Route B a.obj b.obj}

theorem Rep.before (h : Rep P Q k X) (R : Over a b r) :
    Rep (Over.app R P) (Over.app R Q) (k ▷ r) (W Ctx.one X (Ctx.arr R.img)) := by
  obtain ⟨t, rfl, ht⟩ := h
  have m := TrS.before (TrS.of ht) R.sh
  refine (TrS.vcomp (join_flat' R Q) (TrS.vcomp m (join_flat R P))).congr ?_
  have e : (Over.app R P).img = M.comp₁ P.img R.img := Flat.eq (join_flat R P)
  rw [Id₂_eq e]
  slide
theorem Rep.before₂ {q' : Route B b.obj c.obj} {Q' : Over b c q'} {l : Cell q q'} {Y : SetC M}
    (h : Rep P Q k X) (h' : Rep Q Q' l Y) (R : Over a b r) :
    Rep (Over.app R P) (Over.app R Q') ((k ≫ l) ▷ r)
      (V (W Ctx.one Y (Ctx.arr R.img)) (W Ctx.one X (Ctx.arr R.img))) := by
  obtain ⟨s, rfl, hs⟩ := h
  obtain ⟨t, rfl, ht⟩ := h'
  exact ((Rep.then (TrS.of hs) (TrS.of ht)).before R).congr (by rw [← pv, W_vcomp])
theorem Rep₀.before (h : Rep₀ P Q k) (R : Over a b r) :
    Rep₀ (Over.app R P) (Over.app R Q) (k ▷ r) :=
  (join_flat' R Q).vcomp ((h.hcomp (Flat.id R.sh)).vcomp (join_flat R P))
end Before

section Insert
variable {u : B.Hom a.obj b.obj} {f : M.Hom x y} (i : Shows a b u f)

theorem insL_flat {p : Route B b.obj b.obj} {P : Over b b p} {k : B.Hom2 (B.id₁ b.obj) p.eval}
    (h : Flat (idle b) P.sh k) : Rep₀ (.one i) (Over.app (.one i) P) (Cell.insL k u) :=
  (join_flat' (.one i) P).vcomp ((h.hcomp (Flat.id i)).vcomp (Flat.unitLInv i))
theorem insR_flat {p : Route B a.obj a.obj} {P : Over a a p} {k : B.Hom2 (B.id₁ a.obj) p.eval}
    (h : Flat (idle a) P.sh k) : Rep₀ (.one i) (.cons i P) (Cell.insR u k) :=
  ((Flat.id i).hcomp h).vcomp (Flat.unitRInv i)
theorem delL_flat {p : Route B b.obj b.obj} {P : Over b b p} {k : B.Hom2 p.eval (B.id₁ b.obj)}
    (h : Flat P.sh (idle b) k) : Rep₀ (Over.app (.one i) P) (.one i) (Cell.delL k u) :=
  (Flat.unitL i).vcomp ((h.hcomp (Flat.id i)).vcomp (join_flat (.one i) P))
theorem delR_flat {p : Route B a.obj a.obj} {P : Over a a p} {k : B.Hom2 p.eval (B.id₁ a.obj)}
    (h : Flat P.sh (idle a) k) : Rep₀ (.cons i P) (.one i) (Cell.delR u k) :=
  (Flat.unitR i).vcomp ((Flat.id i).hcomp h)
end Insert
end Over
end TriDHTT.CransPowers.Adjoint.Transport.Weak
