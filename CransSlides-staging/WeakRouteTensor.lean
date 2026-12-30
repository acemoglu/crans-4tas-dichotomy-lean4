import WeakRouteFrames

/-!
# Represented pastings under the tensor

Tensoring a represented pasting with an object of the source corresponds to whiskering by
the represented object in the Gray monoid.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Weak
open Bridge Pasting Frames Replace Tracked
open Raw (SetC Box V H L pack I inj pv ph pl)
open Route (one cons append)
set_option autoImplicit false

variable {B : Bicategory} {T : Bin B} {M : GrayMonoid} {F : Pseudofunctor B M.homBicat}
  (χ : Compare T (tensor M) F) {x y z w : M.Obj}

section Under
variable {b : Frame F y} {c : Frame F z} {d : Frame F w} {u : B.Hom b.obj c.obj} {f : M.Hom y z}

theorem Flat.act {x y z w : M.Obj} {a : Frame F x} {b : Frame F y} {c : Frame F z} {d : Frame F w}
    {u u' : B.Hom a.obj b.obj} {v v' : B.Hom c.obj d.obj}
    {f f' : M.Hom x y} {g g' : M.Hom z w} {i : Shows a b u f} {i' : Shows a b u' f'}
    {j : Shows c d v g} {j' : Shows c d v' g'} {k : B.Hom2 u u'} {l : B.Hom2 v v'}
    (h : Flat i i' k) (h' : Flat j j' l) :
    Flat (fork (S := M.hom2Cat) χ i j) (fork (S := M.hom2Cat) χ i' j') (act₂ T k l) :=
  (TrS.act χ h h').congr (by slide)

theorem toL (a : Frame F x) (i : Shows b c u f) :
    Flat (fork (S := M.hom2Cat) χ (idle a) i) (underL χ a i) (B.id₂ (wl T a.obj u)) := by
  have gen : ∀ (g : M.Hom (M.tensor x y) (M.tensor x z)) (_ : par (M.id₁ x) f = g)
      (e : Shows (fuse (S := M.hom2Cat) χ a b) (fuse (S := M.hom2Cat) χ a c) (wl T a.obj u)
        (par (M.id₁ x) f) = Shows (fuse (S := M.hom2Cat) χ a b) (fuse (S := M.hom2Cat) χ a c)
        (wl T a.obj u) g),
      Flat (fork (S := M.hom2Cat) χ (idle a) i) (Eq.mp e (fork (S := M.hom2Cat) χ (idle a) i))
        (B.id₂ (wl T a.obj u)) := by
    intro g k e; cases k; exact Flat.id _
  exact gen _ (M.G.interSrc_id_left x f) _
theorem fromL (a : Frame F x) (i : Shows b c u f) :
    Flat (underL χ a i) (fork (S := M.hom2Cat) χ (idle a) i) (B.id₂ (wl T a.obj u)) :=
  (toL χ a i).symm
theorem toR (i : Shows b c u f) (a : Frame F x) :
    Flat (fork (S := M.hom2Cat) χ i (idle a)) (underR χ i a) (B.id₂ (wr T u a.obj)) := by
  have gen : ∀ (g : M.Hom (M.tensor y x) (M.tensor z x)) (_ : par f (M.id₁ x) = g)
      (e : Shows (fuse (S := M.hom2Cat) χ b a) (fuse (S := M.hom2Cat) χ c a) (wr T u a.obj)
        (par f (M.id₁ x)) = Shows (fuse (S := M.hom2Cat) χ b a) (fuse (S := M.hom2Cat) χ c a)
        (wr T u a.obj) g),
      Flat (fork (S := M.hom2Cat) χ i (idle a)) (Eq.mp e (fork (S := M.hom2Cat) χ i (idle a)))
        (B.id₂ (wr T u a.obj)) := by
    intro g k e; cases k; exact Flat.id _
  exact gen _ (M.G.interSrc_id_right f x) _
theorem fromR (i : Shows b c u f) (a : Frame F x) :
    Flat (underR χ i a) (fork (S := M.hom2Cat) χ i (idle a)) (B.id₂ (wr T u a.obj)) :=
  (toR χ i a).symm

variable {u' : B.Hom b.obj c.obj} {f' : M.Hom y z} {i : Shows b c u f} {i' : Shows b c u' f'}
  {k : B.Hom2 u u'} {X : SetC M}
theorem TrS.underL (a : Frame F x) (h : TrS i i' k X) :
    TrS (Frames.underL χ a i) (Frames.underL χ a i') (act₂ T (B.id₂ (B.id₁ a.obj)) k) (Raw.L x X) := by
  obtain ⟨t, rfl, ht⟩ := h
  have m := TrS.act χ (Flat.id (idle a)) (TrS.of ht)
  refine (Flat.change (Flat.change' m (toL χ a i')) (fromL χ a i)).congr ?_
  slide
theorem TrS.underR (h : TrS i i' k X) (a : Frame F x) :
    TrS (Frames.underR χ i a) (Frames.underR χ i' a) (act₂ T k (B.id₂ (B.id₁ a.obj)))
      (NormCoh.Rop x X) := by
  obtain ⟨t, rfl, ht⟩ := h
  have m := TrS.act χ (TrS.of ht) (Flat.id (idle a))
  refine (Flat.change (Flat.change' m (toR χ i' a)) (fromR χ i a)).congr ?_
  slide
theorem Flat.underL (a : Frame F x) (h : Flat i i' k) :
    Flat (Frames.underL χ a i) (Frames.underL χ a i') (act₂ T (B.id₂ (B.id₁ a.obj)) k) :=
  Flat.mk' ((Weak.TrS.underL χ a h).congr (show _ = Id₂ (M.whiskerL x f) by slide))
theorem Flat.underR (h : Flat i i' k) (a : Frame F x) :
    Flat (Frames.underR χ i a) (Frames.underR χ i' a) (act₂ T k (B.id₂ (B.id₁ a.obj))) :=
  Flat.mk' ((Weak.TrS.underR χ h a).congr (show _ = Id₂ (M.whiskerR f x) by slide))
end Under

section Compose
variable {b : Frame F y} {c : Frame F z} {d : Frame F w} {u : B.Hom c.obj d.obj}
  {v : B.Hom b.obj c.obj} {g : M.Hom z w} {f : M.Hom y z}

theorem seq_change {x y z : M.Obj} {a : Frame F x} {b : Frame F y} {c : Frame F z}
    {u : B.Hom b.obj c.obj} {v : B.Hom a.obj b.obj} {g g' : M.Hom y z} {f f' : M.Hom x y}
    {i : Shows b c u g} {i' : Shows b c u g'} {j : Shows a b v f} {j' : Shows a b v f'}
    (h : Flat i i' (B.id₂ u)) (h' : Flat j j' (B.id₂ v)) :
    Flat (seq i j) (seq i' j') (B.id₂ (B.comp₁ u v)) := (h.hcomp h').cell (B.hcomp_id u v)

theorem wlComp_flat (a : Frame F x) (i : Shows c d u g) (j : Shows b c v f) :
    Flat (seq (underL χ a i) (underL χ a j)) (underL χ a (seq i j)) (wlComp T a.obj u v) := by
  have m : Flat (seq (fork (S := M.hom2Cat) χ (idle a) i) (fork (S := M.hom2Cat) χ (idle a) j))
      (fork (S := M.hom2Cat) χ (seq (idle a) (idle a)) (seq i j)) (actComp T _ _ u v) :=
    (TrS.comp χ (idle a) (idle a) i j).congr (by slide)
  have n := Flat.act χ (Flat.unitL (idle a)) (Flat.id (seq i j))
  exact ((n.vcomp m).moveR (toL χ a (seq i j))).moveL
    (seq_change (fromL χ a i) (fromL χ a j))
theorem wrComp_flat (i : Shows c d u g) (j : Shows b c v f) (a : Frame F x) :
    Flat (seq (underR χ i a) (underR χ j a)) (underR χ (seq i j) a) (wrComp T u v a.obj) := by
  have m : Flat (seq (fork (S := M.hom2Cat) χ i (idle a)) (fork (S := M.hom2Cat) χ j (idle a)))
      (fork (S := M.hom2Cat) χ (seq i j) (seq (idle a) (idle a))) (actComp T u v _ _) :=
    (TrS.comp χ i j (idle a) (idle a)).congr (by slide)
  have n := Flat.act χ (Flat.id (seq i j)) (Flat.unitL (idle a))
  exact ((n.vcomp m).moveR (toR χ (seq i j) a)).moveL
    (seq_change (fromR χ i a) (fromR χ j a))
theorem wlCompInv_flat (a : Frame F x) (i : Shows c d u g) (j : Shows b c v f) :
    Flat (underL χ a (seq i j)) (seq (underL χ a i) (underL χ a j)) (wlCompInv T a.obj u v) := by
  have m : Flat (fork (S := M.hom2Cat) χ (seq (idle a) (idle a)) (seq i j))
      (seq (fork (S := M.hom2Cat) χ (idle a) i) (fork (S := M.hom2Cat) χ (idle a) j))
      (actCompInv T _ _ u v) := (TrS.compInv χ (idle a) (idle a) i j).congr (by slide)
  have n := Flat.act χ (Flat.unitLInv (idle a)) (Flat.id (seq i j))
  exact ((m.vcomp n).moveR (seq_change (toL χ a i) (toL χ a j))).moveL
    (fromL χ a (seq i j))
theorem wrCompInv_flat (i : Shows c d u g) (j : Shows b c v f) (a : Frame F x) :
    Flat (underR χ (seq i j) a) (seq (underR χ i a) (underR χ j a)) (wrCompInv T u v a.obj) := by
  have m : Flat (fork (S := M.hom2Cat) χ (seq i j) (seq (idle a) (idle a)))
      (seq (fork (S := M.hom2Cat) χ i (idle a)) (fork (S := M.hom2Cat) χ j (idle a)))
      (actCompInv T u v _ _) := (TrS.compInv χ i j (idle a) (idle a)).congr (by slide)
  have n := Flat.act χ (Flat.id (seq i j)) (Flat.unitLInv (idle a))
  exact ((m.vcomp n).moveR (seq_change (toR χ i a) (toR χ j a))).moveL
    (fromR χ (seq i j) a)
end Compose

section Routes
variable {b : Frame F y}

/-- Tensor every show of a route with an object. -/
def Over.tenL (a : Frame F x) : {z : M.Obj} → {c : Frame F z} → {p : Route B b.obj c.obj} →
    Over b c p → Over (fuse (S := M.hom2Cat) χ a b) (fuse (S := M.hom2Cat) χ a c) (tenL T a.obj p)
  | _, _, _, .one i => .one (underL χ a i)
  | _, _, _, .cons i P => .cons (underL χ a i) (Over.tenL a P)
def Over.tenR (a : Frame F x) : {z : M.Obj} → {c : Frame F z} → {p : Route B b.obj c.obj} →
    Over b c p → Over (fuse (S := M.hom2Cat) χ b a) (fuse (S := M.hom2Cat) χ c a) (tenR T a.obj p)
  | _, _, _, .one i => .one (underR χ i a)
  | _, _, _, .cons i P => .cons (underR χ i a) (Over.tenR a P)

theorem packL_flat (a : Frame F x) : {z : M.Obj} → {c : Frame F z} → {p : Route B b.obj c.obj} →
    (P : Over b c p) → Flat (Over.tenL χ a P).sh (underL χ a P.sh) (packL T a.obj p)
  | _, _, _, .one i => Flat.id (underL χ a i)
  | _, _, _, .cons i P =>
    (wlComp_flat χ a i P.sh).vcomp ((Flat.id (underL χ a i)).hcomp (packL_flat a P))
theorem openL_flat (a : Frame F x) : {z : M.Obj} → {c : Frame F z} → {p : Route B b.obj c.obj} →
    (P : Over b c p) → Flat (underL χ a P.sh) (Over.tenL χ a P).sh (openL T a.obj p)
  | _, _, _, .one i => Flat.id (underL χ a i)
  | _, _, _, .cons i P =>
    ((Flat.id (underL χ a i)).hcomp (openL_flat a P)).vcomp (wlCompInv_flat χ a i P.sh)
theorem packR_flat (a : Frame F x) : {z : M.Obj} → {c : Frame F z} → {p : Route B b.obj c.obj} →
    (P : Over b c p) → Flat (Over.tenR χ a P).sh (underR χ P.sh a) (packR T a.obj p)
  | _, _, _, .one i => Flat.id (underR χ i a)
  | _, _, _, .cons i P =>
    (wrComp_flat χ i P.sh a).vcomp ((Flat.id (underR χ i a)).hcomp (packR_flat a P))
theorem openR_flat (a : Frame F x) : {z : M.Obj} → {c : Frame F z} → {p : Route B b.obj c.obj} →
    (P : Over b c p) → Flat (underR χ P.sh a) (Over.tenR χ a P).sh (openR T a.obj p)
  | _, _, _, .one i => Flat.id (underR χ i a)
  | _, _, _, .cons i P =>
    ((Flat.id (underR χ i a)).hcomp (openR_flat a P)).vcomp (wrCompInv_flat χ i P.sh a)

variable {c : Frame F z} {p q : Route B b.obj c.obj} {P : Over b c p} {Q : Over b c q}
  {k : Cell p q} {X : SetC M}

theorem Rep.tenL (a : Frame F x) (h : Rep P Q k X) :
    Rep (Over.tenL χ a P) (Over.tenL χ a Q) (Cell.tenL T a.obj k) (Raw.L x X) := by
  obtain ⟨t, rfl, ht⟩ := h
  have m := TrS.underL χ a (TrS.of ht)
  refine (TrS.vcomp (openL_flat χ a Q) (TrS.vcomp m (packL_flat χ a P))).congr ?_
  rw [Id₂_eq (Flat.eq (packL_flat χ a P))]
  slide
theorem Rep.tenR (h : Rep P Q k X) (a : Frame F x) :
    Rep (Over.tenR χ a P) (Over.tenR χ a Q) (Cell.tenR T k a.obj) (NormCoh.Rop x X) := by
  obtain ⟨t, rfl, ht⟩ := h
  have m := TrS.underR χ (TrS.of ht) a
  refine (TrS.vcomp (openR_flat χ a Q) (TrS.vcomp m (packR_flat χ a P))).congr ?_
  rw [Id₂_eq (Flat.eq (packR_flat χ a P))]
  slide
theorem Rep₀.tenL (a : Frame F x) (h : Rep₀ P Q k) :
    Rep₀ (Over.tenL χ a P) (Over.tenL χ a Q) (Cell.tenL T a.obj k) :=
  (openL_flat χ a Q).vcomp ((Flat.underL χ a h).vcomp (packL_flat χ a P))
theorem Rep₀.tenR (h : Rep₀ P Q k) (a : Frame F x) :
    Rep₀ (Over.tenR χ a P) (Over.tenR χ a Q) (Cell.tenR T k a.obj) :=
  (openR_flat χ a Q).vcomp ((Flat.underR χ h a).vcomp (packR_flat χ a P))
end Routes

section Units
variable {b : Frame F y} {p : Route B b.obj b.obj} {P : Over b b p}

theorem unitTenL_flat (a : Frame F x) {k : B.Hom2 (B.id₁ b.obj) p.eval} (h : Flat (idle b) P.sh k) :
    Flat (idle (fuse (S := M.hom2Cat) χ a b)) (Over.tenL χ a P).sh (unitTenL T a.obj k) :=
  (openL_flat χ a P).vcomp (((Flat.underL χ a h).moveL (toL χ a (idle b))).vcomp
    (Flat.mk' (TrS.idPair χ a b)))
theorem unitTenR_flat {k : B.Hom2 (B.id₁ b.obj) p.eval} (h : Flat (idle b) P.sh k) (a : Frame F x) :
    Flat (idle (fuse (S := M.hom2Cat) χ b a)) (Over.tenR χ a P).sh (unitTenR T k a.obj) :=
  (openR_flat χ a P).vcomp (((Flat.underR χ h a).moveL (toR χ (idle b) a)).vcomp
    (Flat.mk' (TrS.idPair χ b a)))
theorem counitTenL_flat (a : Frame F x) {k : B.Hom2 p.eval (B.id₁ b.obj)}
    (h : Flat P.sh (idle b) k) :
    Flat (Over.tenL χ a P).sh (idle (fuse (S := M.hom2Cat) χ a b)) (counitTenL T a.obj k) :=
  (Flat.mk' (TrS.idPairInv χ a b)).vcomp
    (((Flat.underL χ a h).moveR (fromL χ a (idle b))).vcomp (packL_flat χ a P))
theorem counitTenR_flat {k : B.Hom2 p.eval (B.id₁ b.obj)} (h : Flat P.sh (idle b) k)
    (a : Frame F x) :
    Flat (Over.tenR χ a P).sh (idle (fuse (S := M.hom2Cat) χ b a)) (counitTenR T k a.obj) :=
  (Flat.mk' (TrS.idPairInv χ b a)).vcomp
    (((Flat.underR χ h a).moveR (fromR χ (idle b) a)).vcomp (packR_flat χ a P))
end Units
end TriDHTT.CransPowers.Adjoint.Transport.Weak
