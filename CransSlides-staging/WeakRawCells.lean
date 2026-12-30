import WeakRouteTensor

/-!
# The generating cells of the raw laws are represented

Every structural cell of the weak tensor represents an identity cell of the Gray monoid. An
interchange cell represents the interchanger, and a naturality cell of the braiding
represents the corresponding cell of the transferred braiding.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Weak
open Bridge Pasting Frames Replace Tracked
open Raw (SetC Box V H L pack I inj pv ph pl)
open Route (one cons append)
set_option autoImplicit false

section Inverse
variable {B : Bicategory} {M : GrayMonoid} {F : Pseudofunctor B M.homBicat} {x y : M.Obj}
  {a : Frame F x} {b : Frame F y} {p : B.Hom a.obj b.obj} {f : M.Hom x y}

/-- The square of the chosen inverse, when the 1-cells below are casts. -/
abbrev backSq (d : BicatAdjEquiv B p) (e : x = y) (m : Shows a b p (M.eqToHom₁ e)) :
    Shows b a d.inv (M.eqToHom₁ e.symm) := backwards d (M.eqToHom₁ e.symm) (undo e) m

/-- The counit of an equivalence represents an identity for the square of its inverse. -/
theorem back_counit (d : BicatAdjEquiv B p) (e : x = y) (m : Shows a b p (M.eqToHom₁ e)) :
    Flat (seq m (backSq d e m)) (idle b) d.counitHom := by
  refine TrS.flat (undo e) ?_
  have s : M.hcomp (M.id₂ (F.mapHom p : M.Hom _ _)) ((backSq d e m).hom : M.Hom2 _ _) =
      ((chain (flip (M.homBicat.assoc _ _ _)) (chain (preI (flip m) (M.eqToHom₁ e.symm))
        (chain (M.homBicat.assoc _ _ _) (chain (postI _ (eqIso (C := M.homBicat) (undo e)))
          (chain (M.homBicat.rightUnitor _) (flip (contract (eps F d) b.arr))))))).hom :
        M.Hom2 _ _) := cancelL_spec (M := M) (mapAdj F d) _
  unfold Tr
  slide_rw [s] using W_seq, W_idle, Frames.contract, eps, Transport.unitor, Transport.send,
    Transport.comp

/-- The unit of an equivalence represents an identity for the square of its inverse. -/
theorem back_unit (d : BicatAdjEquiv B p) (e : x = y) (m : Shows a b p (M.eqToHom₁ e)) :
    Flat (idle a) (seq (backSq d e m) m) d.unitHom := by
  subst e
  let n := backSq d rfl m
  obtain ⟨t, ht⟩ := TrS.some (idle a) (seq n m) ⟨d.unitHom, d.unitInv, d.unit_inv_hom, d.unit_hom_inv⟩
  have k := TrS.vcomp (Flat.unitL m) (TrS.vcomp ((back_counit d rfl m).hcomp (Flat.id m))
    (TrS.vcomp (Flat.assocInv m n m) (TrS.vcomp (ht.after m) (Flat.unitRInv m))))
  have z := (k.cell d.triL).unique (TrS.id m)
  refine Flat.mk' (ht.congr (Y := Id₂ (M.id₁ x)) ?_)
  slide [z]
end Inverse

section Associator
variable {B : Bicategory} {T : Bin B} {M : GrayMonoid} {F : Pseudofunctor B M.homBicat}
  {χ : Compare T (tensor M) F} {A : Assoc3 T} {π : Pentagon A} {o : Omega χ A.fam}
  (L : Lawful χ A π o)
  {x y z w x' y' z' : M.Obj} {a : Frame F x} {b : Frame F y} {c : Frame F z} {d : Frame F w}
  {a' : Frame F x'} {b' : Frame F y'} {c' : Frame F z'}

/-- The square of the associator and the square of its inverse. -/
abbrev alS (χ : Compare T (tensor M) F) (o : Omega χ A.fam) (a : Frame F x) (b : Frame F y)
    (c : Frame F z) := reassoc χ A.fam o a b c
abbrev aiS (χ : Compare T (tensor M) F) (o : Omega χ A.fam) (a : Frame F x) (b : Frame F y)
    (c : Frame F z) := reassocInv χ A.fam o a b c

theorem act₂_id {p q s t : B.Obj} (u : B.Hom p q) (v : B.Hom s t) :
    act₂ T (B.id₂ u) (B.id₂ v) = B.id₂ (act T u v) := T.map_id₂ (a := (p, s)) (b := (q, t)) (u, v)

/-- Tensors of squares agree up to casts when the squares do. -/
theorem fork_change {u : B.Hom a.obj a'.obj} {v : B.Hom b.obj b'.obj} {f f' : M.Hom x x'}
    {g g' : M.Hom y y'} {i : Shows a a' u f} {i' : Shows a a' u f'} {j : Shows b b' v g}
    {j' : Shows b b' v g'} (h : Flat i i' (B.id₂ u)) (h' : Flat j j' (B.id₂ v)) :
    Flat (fork (S := M.hom2Cat) χ i j) (fork (S := M.hom2Cat) χ i' j') (B.id₂ (act T u v)) :=
  (Flat.act χ h h').cell (act₂_id u v)

section Natural
variable {u : B.Hom a.obj a'.obj} {v : B.Hom b.obj b'.obj} {t : B.Hom c.obj c'.obj}
  {f : M.Hom x x'} {g : M.Hom y y'} {k : M.Hom z z'} (φ : Shows a a' u f) (ψ : Shows b b' v g)
  (ξ : Shows c c' t k)

/-- `(f ⊗ b) ⊗ c` as a tensor of squares. -/
theorem fromRR (b : Frame F y) (c : Frame F z) :
    Flat (underR χ (underR χ φ b) c) (fork (S := M.hom2Cat) χ (fork (S := M.hom2Cat) χ φ (idle b))
      (idle c)) (B.id₂ (wr T (wr T u b.obj) c.obj)) :=
  Flat.moveL (fork_change (fromR χ φ b) (Flat.id (idle c))) (fromR χ (underR χ φ b) c)
theorem fromLR (a : Frame F x) (c : Frame F z) :
    Flat (underR χ (underL χ a ψ) c) (fork (S := M.hom2Cat) χ (fork (S := M.hom2Cat) χ (idle a) ψ)
      (idle c)) (B.id₂ (wr T (wl T a.obj v) c.obj)) :=
  Flat.moveL (fork_change (fromL χ a ψ) (Flat.id (idle c))) (fromR χ (underL χ a ψ) c)
theorem fromRL (a : Frame F x) (c : Frame F z) :
    Flat (underL χ a (underR χ ψ c)) (fork (S := M.hom2Cat) χ (idle a) (fork (S := M.hom2Cat) χ ψ
      (idle c))) (B.id₂ (wl T a.obj (wr T v c.obj))) :=
  Flat.moveL (fork_change (Flat.id (idle a)) (fromR χ ψ c)) (fromL χ a (underR χ ψ c))
theorem fromLL (a : Frame F x) (b : Frame F y) :
    Flat (underL χ a (underL χ b ξ)) (fork (S := M.hom2Cat) χ (idle a) (fork (S := M.hom2Cat) χ
      (idle b) ξ)) (B.id₂ (wl T a.obj (wl T b.obj t))) :=
  Flat.moveL (fork_change (Flat.id (idle a)) (fromL χ b ξ)) (fromL χ a (underL χ b ξ))

/-- An identity below two objects at once. -/
theorem openPairR (b : Frame F y) (c : Frame F z) :
    Flat (underR χ φ (fuse (S := M.hom2Cat) χ b c)) (fork (S := M.hom2Cat) χ φ
      (fork (S := M.hom2Cat) χ (idle b) (idle c))) (act₂ T (B.id₂ u) (actId T b.obj c.obj)) :=
  Flat.moveL (Flat.act χ (Flat.id φ) (Flat.mk' (TrS.idPair χ b c)))
    (fromR χ φ (fuse (S := M.hom2Cat) χ b c))
theorem closePairR (b : Frame F y) (c : Frame F z) :
    Flat (fork (S := M.hom2Cat) χ φ (fork (S := M.hom2Cat) χ (idle b) (idle c)))
      (underR χ φ (fuse (S := M.hom2Cat) χ b c)) (act₂ T (B.id₂ u) (actIdInv T b.obj c.obj)) :=
  Flat.moveR (Flat.act χ (Flat.id φ) (Flat.mk' (TrS.idPairInv χ b c)))
    (toR χ φ (fuse (S := M.hom2Cat) χ b c))
theorem openPairL (a : Frame F x) (b : Frame F y) :
    Flat (underL χ (fuse (S := M.hom2Cat) χ a b) ξ) (fork (S := M.hom2Cat) χ
      (fork (S := M.hom2Cat) χ (idle a) (idle b)) ξ) (act₂ T (actId T a.obj b.obj) (B.id₂ t)) :=
  Flat.moveL (Flat.act χ (Flat.mk' (TrS.idPair χ a b)) (Flat.id ξ))
    (fromL χ (fuse (S := M.hom2Cat) χ a b) ξ)
theorem closePairL (a : Frame F x) (b : Frame F y) :
    Flat (fork (S := M.hom2Cat) χ (fork (S := M.hom2Cat) χ (idle a) (idle b)) ξ)
      (underL χ (fuse (S := M.hom2Cat) χ a b) ξ) (act₂ T (actIdInv T a.obj b.obj) (B.id₂ t)) :=
  Flat.moveR (Flat.act χ (Flat.mk' (TrS.idPairInv χ a b)) (Flat.id ξ))
    (toL χ (fuse (S := M.hom2Cat) χ a b) ξ)

include L in
/-- Naturality of the associator represents an identity. -/
theorem assoc_flat : Flat (seq (alS χ o a' b' c') (fork (S := M.hom2Cat) χ
      (fork (S := M.hom2Cat) χ φ ψ) ξ))
    (seq (fork (S := M.hom2Cat) χ φ (fork (S := M.hom2Cat) χ ψ ξ)) (alS χ o a b c))
    (A.toFun.natHom (a := ((a.obj, b.obj), c.obj)) (b := ((a'.obj, b'.obj), c'.obj)) ((u, v), t)) :=
  TrS.flat (M.G.assoc_homEq f g k) (Tr.assocNat L φ ψ ξ)
include L in
theorem assoc_flat' : Flat (seq (fork (S := M.hom2Cat) χ φ (fork (S := M.hom2Cat) χ ψ ξ))
      (alS χ o a b c))
    (seq (alS χ o a' b' c') (fork (S := M.hom2Cat) χ (fork (S := M.hom2Cat) χ φ ψ) ξ))
    (A.toFun.natInv (a := ((a.obj, b.obj), c.obj)) (b := ((a'.obj, b'.obj), c'.obj)) ((u, v), t)) :=
  Flat.inv (i := seq (alS χ o a' b' c') (fork (S := M.hom2Cat) χ
      (fork (S := M.hom2Cat) χ φ ψ) ξ))
    (j := seq (fork (S := M.hom2Cat) χ φ (fork (S := M.hom2Cat) χ ψ ξ)) (alS χ o a b c))
    (naturalIso A.toFun (a := ((a.obj, b.obj), c.obj)) (b := ((a'.obj, b'.obj), c'.obj))
      ((u, v), t)) (assoc_flat L φ ψ ξ)
end Natural

section Units
variable (a b c)
theorem aiS_eq : aiS χ o a b c =
    backSq (A.fam.adj a.obj b.obj c.obj) (M.G.assoc₁ x y z) (alS χ o a b c) := rfl
/-- The counit and the unit of the associator represent identities. -/
theorem co_flat : Flat (seq (alS χ o a b c) (aiS χ o a b c))
    (idle (fuse (S := M.hom2Cat) χ a (fuse (S := M.hom2Cat) χ b c))) (co A a.obj b.obj c.obj) := by
  rw [aiS_eq]
  have k := back_counit (A.fam.adj a.obj b.obj c.obj) (M.G.assoc₁ x y z) (alS χ o a b c)
  exact k
theorem un_flat : Flat (idle (fuse (S := M.hom2Cat) χ (fuse (S := M.hom2Cat) χ a b) c))
    (seq (aiS χ o a b c) (alS χ o a b c)) (un A a.obj b.obj c.obj) := by
  rw [aiS_eq]
  have k := back_unit (A.fam.adj a.obj b.obj c.obj) (M.G.assoc₁ x y z) (alS χ o a b c)
  exact k
theorem co'_flat : Flat (idle (fuse (S := M.hom2Cat) χ a (fuse (S := M.hom2Cat) χ b c)))
    (seq (alS χ o a b c) (aiS χ o a b c)) (co' A a.obj b.obj c.obj) :=
  Flat.inv (i := seq (alS χ o a b c) (aiS χ o a b c))
    (j := idle (fuse (S := M.hom2Cat) χ a (fuse (S := M.hom2Cat) χ b c)))
    ⟨co A a.obj b.obj c.obj, co' A a.obj b.obj c.obj, A.counit.inv_hom _, A.counit.hom_inv _⟩
    (co_flat a b c)
theorem un'_flat : Flat (seq (aiS χ o a b c) (alS χ o a b c))
    (idle (fuse (S := M.hom2Cat) χ (fuse (S := M.hom2Cat) χ a b) c)) (un' A a.obj b.obj c.obj) :=
  Flat.inv (i := idle (fuse (S := M.hom2Cat) χ (fuse (S := M.hom2Cat) χ a b) c))
    (j := seq (aiS χ o a b c) (alS χ o a b c))
    ⟨un A a.obj b.obj c.obj, un' A a.obj b.obj c.obj, A.unit.inv_hom _, A.unit.hom_inv _⟩
    (un_flat a b c)
end Units

section Inverse
variable {u : B.Hom a.obj a'.obj} {v : B.Hom b.obj b'.obj} {t : B.Hom c.obj c'.obj}
  {f : M.Hom x x'} {g : M.Hom y y'} {k : M.Hom z z'} (φ : Shows a a' u f) (ψ : Shows b b' v g)
  (ξ : Shows c c' t k)

include L in
/-- Naturality of the inverse associator represents an identity. -/
theorem inv_flat : Flat (seq (aiS χ o a' b' c') (fork (S := M.hom2Cat) χ φ
      (fork (S := M.hom2Cat) χ ψ ξ)))
    (seq (fork (S := M.hom2Cat) χ (fork (S := M.hom2Cat) χ φ ψ) ξ) (aiS χ o a b c))
    (A.invFun.natHom (a := ((a.obj, b.obj), c.obj)) (b := ((a'.obj, b'.obj), c'.obj)) ((u, v), t)) := by
  obtain ⟨s, hs⟩ := TrS.some (seq (aiS χ o a' b' c') (fork (S := M.hom2Cat) χ φ
      (fork (S := M.hom2Cat) χ ψ ξ)))
    (seq (fork (S := M.hom2Cat) χ (fork (S := M.hom2Cat) χ φ ψ) ξ) (aiS χ o a b c))
    (naturalIso A.invFun (a := ((a.obj, b.obj), c.obj)) (b := ((a'.obj, b'.obj), c'.obj)) ((u, v), t))
  have N := A.counit.hom.naturality (a := ((a.obj, b.obj), c.obj)) (b := ((a'.obj, b'.obj), c'.obj))
    ((u, v), t)
  have q := TrS.vcomp ((Flat.id (fork (S := M.hom2Cat) χ φ (fork (S := M.hom2Cat) χ ψ ξ))).hcomp
      (co_flat a b c)) (TrS.vcomp (Flat.assoc _ _ _) (TrS.vcomp
    ((assoc_flat L φ ψ ξ).hcomp (Flat.id (aiS χ o a b c))) (TrS.vcomp (Flat.assocInv _ _ _)
      (TrS.vcomp (hs.after (alS χ o a' b' c')) (Flat.assoc _ _ _)))))
  have r := TrS.vcomp ((Flat.unitRInv (fork (S := M.hom2Cat) χ φ (fork (S := M.hom2Cat) χ ψ ξ))).vcomp
    (Flat.unitL _)) ((co_flat (χ := χ) (o := o) a' b' c').hcomp
      (Flat.id (fork (S := M.hom2Cat) χ φ (fork (S := M.hom2Cat) χ ψ ξ))))
  have w := (q.cell N).unique r
  refine Flat.mk' (hs.congr (Y := Id₂ (par (par f g) k)) ?_)
  slide [w]
end Inverse
section Generators
variable {u : B.Hom a.obj a'.obj} {v : B.Hom b.obj b'.obj} {t : B.Hom c.obj c'.obj}
  {f : M.Hom x x'} {g : M.Hom y y'} {k : M.Hom z z'}

include L
theorem nat₁_flat (φ : Shows a a' u f) (b : Frame F y) (c : Frame F z) :
    Rep₀ (.cons (alS χ o a' b c) (.one (underR χ (underR χ φ b) c)))
      (.cons (underR χ φ (fuse (S := M.hom2Cat) χ b c)) (.one (alS χ o a b c)))
      (nat₁ A u b.obj c.obj) :=
  ((closePairR φ b c).hcomp (Flat.id (alS χ o a b c))).vcomp
    ((assoc_flat L φ (idle b) (idle c)).moveL
      (seq_change (Flat.id (alS χ o a' b c)) (fromRR φ b c)))
theorem nat₁'_flat (φ : Shows a a' u f) (b : Frame F y) (c : Frame F z) :
    Rep₀ (.cons (underR χ φ (fuse (S := M.hom2Cat) χ b c)) (.one (alS χ o a b c)))
      (.cons (alS χ o a' b c) (.one (underR χ (underR χ φ b) c)))
      (nat₁' A u b.obj c.obj) :=
  ((assoc_flat' L φ (idle b) (idle c)).moveR
    (seq_change (Flat.id (alS χ o a' b c)) (fromRR φ b c).symm)).vcomp
      ((openPairR φ b c).hcomp (Flat.id (alS χ o a b c)))
theorem nat₂_flat (a : Frame F x) (ψ : Shows b b' v g) (c : Frame F z) :
    Rep₀ (.cons (alS χ o a b' c) (.one (underR χ (underL χ a ψ) c)))
      (.cons (underL χ a (underR χ ψ c)) (.one (alS χ o a b c)))
      (nat₂ A a.obj v c.obj) :=
  ((assoc_flat L (idle a) ψ (idle c)).moveL
    (seq_change (Flat.id (alS χ o a b' c)) (fromLR ψ a c))).moveR
      (seq_change (fromRL ψ a c).symm (Flat.id (alS χ o a b c)))
theorem nat₃_flat (a : Frame F x) (b : Frame F y) (ξ : Shows c c' t k) :
    Rep₀ (.cons (alS χ o a b c') (.one (underL χ (fuse (S := M.hom2Cat) χ a b) ξ)))
      (.cons (underL χ a (underL χ b ξ)) (.one (alS χ o a b c)))
      (nat₃ A a.obj b.obj t) :=
  ((assoc_flat L (idle a) (idle b) ξ).moveR
    (seq_change (fromLL ξ a b).symm (Flat.id (alS χ o a b c)))).vcomp
      ((Flat.id (alS χ o a b c')).hcomp (openPairL ξ a b))
theorem inv₁_flat (φ : Shows a a' u f) (b : Frame F y) (c : Frame F z) :
    Rep₀ (.cons (aiS χ o a' b c) (.one (underR χ φ (fuse (S := M.hom2Cat) χ b c))))
      (.cons (underR χ (underR χ φ b) c) (.one (aiS χ o a b c)))
      (inv₁ A u b.obj c.obj) :=
  ((inv_flat L φ (idle b) (idle c)).moveR
    (seq_change (fromRR φ b c).symm (Flat.id (aiS χ o a b c)))).vcomp
      ((Flat.id (aiS χ o a' b c)).hcomp (openPairR φ b c))
theorem inv₂_flat (a : Frame F x) (ψ : Shows b b' v g) (c : Frame F z) :
    Rep₀ (.cons (aiS χ o a b' c) (.one (underL χ a (underR χ ψ c))))
      (.cons (underR χ (underL χ a ψ) c) (.one (aiS χ o a b c)))
      (inv₂ A a.obj v c.obj) :=
  ((inv_flat L (idle a) ψ (idle c)).moveL
    (seq_change (Flat.id (aiS χ o a b' c)) (fromRL ψ a c))).moveR
      (seq_change (fromLR ψ a c).symm (Flat.id (aiS χ o a b c)))
theorem inv₃_flat (a : Frame F x) (b : Frame F y) (ξ : Shows c c' t k) :
    Rep₀ (.cons (aiS χ o a b c') (.one (underL χ a (underL χ b ξ))))
      (.cons (underL χ (fuse (S := M.hom2Cat) χ a b) ξ) (.one (aiS χ o a b c)))
      (inv₃ A a.obj b.obj t) :=
  ((closePairL ξ a b).hcomp (Flat.id (aiS χ o a b c))).vcomp
    ((inv_flat L (idle a) (idle b) ξ).moveL
      (seq_change (Flat.id (aiS χ o a b c')) (fromLL ξ a b)))

/-- The pentagonator represents an identity. -/
theorem pe_flat (a : Frame F x) (b : Frame F y) (c : Frame F z) (d : Frame F w) :
    Rep₀ (.cons (underL χ a (alS χ o b c d)) (.cons (alS χ o a (fuse (S := M.hom2Cat) χ b c) d)
        (.one (underR χ (alS χ o a b c) d))))
      (.cons (alS χ o a b (fuse (S := M.hom2Cat) χ c d))
        (.one (alS χ o (fuse (S := M.hom2Cat) χ a b) c d)))
      (pe A π a.obj b.obj c.obj d.obj) :=
  Flat.moveL (TrS.flat (pentEq M x y z w) (Tr.pent L a b c d))
    (seq_change (fromL χ a (alS χ o b c d)) (seq_change
      (Flat.id (alS χ o a (fuse (S := M.hom2Cat) χ b c) d)) (fromR χ (alS χ o a b c) d)))
theorem pe'_flat (a : Frame F x) (b : Frame F y) (c : Frame F z) (d : Frame F w) :
    Rep₀ (.cons (alS χ o a b (fuse (S := M.hom2Cat) χ c d))
        (.one (alS χ o (fuse (S := M.hom2Cat) χ a b) c d)))
      (.cons (underL χ a (alS χ o b c d)) (.cons (alS χ o a (fuse (S := M.hom2Cat) χ b c) d)
        (.one (underR χ (alS χ o a b c) d))))
      (pe' A π a.obj b.obj c.obj d.obj) :=
  Flat.inv (i := seq (underL χ a (alS χ o b c d)) (seq (alS χ o a (fuse (S := M.hom2Cat) χ b c) d)
      (underR χ (alS χ o a b c) d)))
    (j := seq (alS χ o a b (fuse (S := M.hom2Cat) χ c d))
      (alS χ o (fuse (S := M.hom2Cat) χ a b) c d))
    (π a.obj b.obj c.obj d.obj) (pe_flat L a b c d)
end Generators

section Interchange
variable {u : B.Hom a.obj a'.obj} {v : B.Hom b.obj b'.obj} {f : M.Hom x x'} {g : M.Hom y y'}

/-- Interchange cells represent the interchanger. -/
theorem ex_rep (φ : Shows a a' u f) (ψ : Shows b b' v g) :
    Rep (.cons (underR χ φ b') (.one (underL χ a ψ))) (.cons (underL χ a' ψ) (.one (underR χ φ b)))
      (ex T u v) (pack (M.inter f g)) := by
  have m := TrS.vcomp (TrS.compInv χ (idle a') φ ψ (idle b)) (TrS.vcomp
    (Flat.act χ ((Flat.unitLInv φ).vcomp (Flat.unitR φ)) ((Flat.unitRInv ψ).vcomp (Flat.unitL ψ)))
    (TrS.comp χ φ (idle a) (idle b') ψ))
  refine (Flat.change (Flat.change' m (seq_change (toL χ a' ψ) (toR χ φ b)))
    (seq_change (fromR χ φ b') (fromL χ a ψ))).congr ?_
  slide
theorem ex'_rep (φ : Shows a a' u f) (ψ : Shows b b' v g) :
    Rep (.cons (underL χ a' ψ) (.one (underR χ φ b))) (.cons (underR χ φ b') (.one (underL χ a ψ)))
      (ex' T u v) (pack (M.interInv f g)) := by
  have m := TrS.vcomp (TrS.compInv χ φ (idle a) (idle b') ψ) (TrS.vcomp
    (Flat.act χ ((Flat.unitRInv φ).vcomp (Flat.unitL φ)) ((Flat.unitLInv ψ).vcomp (Flat.unitR ψ)))
    (TrS.comp χ (idle a') φ ψ (idle b)))
  refine (Flat.change (Flat.change' m (seq_change (toR χ φ b') (toL χ a ψ)))
    (seq_change (fromL χ a' ψ) (fromR χ φ b))).congr ?_
  slide
end Interchange
end Associator
end TriDHTT.CransPowers.Adjoint.Transport.Weak
