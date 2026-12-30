import WeakTrackedCounit

/-!
# The conjugated braiding is represented by the original braiding

For frames `a`, `b` the square `onFrames a b` shows the source braiding over the conjugated
one. Its naturality cells are represented by the naturality cells of the source braiding.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Tracked
open Bridge Pasting Frames Replace BraidMod
open Raw (SetC Box V H L pack I inj pv ph pl)
set_option autoImplicit false

variable {B : Bicategory} {T : Bin B} {M : GrayMonoid} (E : Biequivalence B M.homBicat)
  (e : Compare T (tensor M) E.toFun) (r : Crossing T) {i i' j j' : M.Obj}

/-- The conjugated braiding, as a 1-cell of `M`. -/
abbrev Rh (i j : M.Obj) : M.Hom (M.tensor i j) (M.tensor j i) :=
  (transfer (S := M.hom2Cat) E e r).toFun.app (i, j)
/-- Its naturality cells. -/
abbrev Rn (f : M.Hom i i') (g : M.Hom j j') :
    M.Hom2 (M.comp₁ (Rh E e r i' j') (par f g)) (M.comp₁ (par g f) (Rh E e r i j)) :=
  (transfer (S := M.hom2Cat) E e r).toFun.natHom (a := (i, j)) (b := (i', j')) (f, g)

/-- The comparison used for conjugation. -/
abbrev Dc := join (S := M.hom2Cat) (capAdj (tensor M) E).symm (pre e (E.invFun.prod E.invFun))
abbrev da (i j : M.Obj) : M.Hom (M.tensor i j)
    (E.toFun.mapObj (mul T (E.invFun.mapObj i) (E.invFun.mapObj j))) :=
  M.comp₁ (jj e (E.invFun.mapObj i) (E.invFun.mapObj j)) (par (eb E i) (eb E j))
abbrev act' (T : Bin B) (E : Biequivalence B M.homBicat) (f : M.Hom i i') (g : M.Hom j j') :
    M.Hom (E.toFun.mapObj (mul T (E.invFun.mapObj i) (E.invFun.mapObj j)))
      (E.toFun.mapObj (mul T (E.invFun.mapObj i') (E.invFun.mapObj j'))) :=
  E.toFun.mapHom (act T (E.invFun.mapHom f) (E.invFun.mapHom g))
abbrev dn (f : M.Hom i i') (g : M.Hom j j') :
    M.Hom2 (M.comp₁ (da E e i' j') (par f g)) (M.comp₁ (act' T E f g) (da E e i j)) :=
  (Dc E e).toFun.natHom (a := (i, j)) (b := (i', j')) (f, g)

theorem dn_eq (f : M.Hom i i') (g : M.Hom j j') :
    dn E e f g = (fork (S := M.hom2Cat) e (baseSq E f) (baseSq E g)).hom := by
  have k : dn E e f g =
      M.vcomp (M.homBicat.assocHom (act' T E f g)
          (jj e (E.invFun.mapObj i) (E.invFun.mapObj j)) (par (eb E i) (eb E j)))
        (M.vcomp (M.hcomp (jn e (E.invFun.mapHom f) (E.invFun.mapHom g)) (M.id₂ (par (eb E i) (eb E j))))
          (M.vcomp (M.homBicat.assocInv (jj e (E.invFun.mapObj i') (E.invFun.mapObj j'))
              (par (fg E f) (fg E g)) (par (eb E i) (eb E j)))
            (M.vcomp (M.hcomp (M.id₂ (jj e (E.invFun.mapObj i') (E.invFun.mapObj j')))
                (capInvCell E f g))
              (M.homBicat.assocHom (jj e (E.invFun.mapObj i') (E.invFun.mapObj j'))
                (par (eb E i') (eb E j')) (par f g))))) := rfl
  rw [k, capInv_eq]
  slide using baseCell, W_fork, baseSq, naturalIso, base

theorem base_nat (f : M.Hom i i') (g : M.Hom j j') :
    M.vcomp (M.hcomp (M.id₂ (act' T E g f)) (onBase (S := M.hom2Cat) E e r i j).hom)
      (M.vcomp (M.homBicat.assocHom (act' T E g f) (da E e j i) (Rh E e r i j))
        (M.vcomp (M.hcomp (dn E e g f) (M.id₂ (Rh E e r i j)))
          (M.vcomp (M.homBicat.assocInv (da E e j' i') (par g f) (Rh E e r i j))
            (M.vcomp (M.hcomp (M.id₂ (da E e j' i')) (Rn E e r f g))
              (M.homBicat.assocHom (da E e j' i') (Rh E e r i' j') (par f g)))))) =
    M.vcomp (M.vcomp (M.homBicat.assocHom (act' T E g f)
          (E.toFun.mapHom (cross r (E.invFun.mapObj i) (E.invFun.mapObj j))) (da E e i j))
        (M.vcomp (M.hcomp (M.vcomp (M.vcomp
              (E.toFun.mapCompInv (act T (E.invFun.mapHom g) (E.invFun.mapHom f))
                (cross r (E.invFun.mapObj i) (E.invFun.mapObj j)))
              (E.toFun.mapHom2 (r.toFun.natHom (a := (E.invFun.mapObj i, E.invFun.mapObj j))
                (b := (E.invFun.mapObj i', E.invFun.mapObj j')) (E.invFun.mapHom f, E.invFun.mapHom g))))
              (E.toFun.mapCompHom (cross r (E.invFun.mapObj i') (E.invFun.mapObj j'))
                (act T (E.invFun.mapHom f) (E.invFun.mapHom g))))
            (M.id₂ (da E e i j)))
          (M.vcomp (M.homBicat.assocInv (E.toFun.mapHom (cross r (E.invFun.mapObj i') (E.invFun.mapObj j')))
              (act' T E f g) (da E e i j))
            (M.vcomp (M.hcomp (M.id₂ (E.toFun.mapHom (cross r (E.invFun.mapObj i') (E.invFun.mapObj j'))))
                (dn E e f g))
              (M.homBicat.assocHom (E.toFun.mapHom (cross r (E.invFun.mapObj i') (E.invFun.mapObj j')))
                (da E e i' j') (par f g))))))
      (M.hcomp (onBase (S := M.hom2Cat) E e r i' j').hom (M.id₂ (par f g))) := by
  have h : ∀ i j : M.Obj, (onBase (S := M.hom2Cat) E e r i j).hom =
      (counitMod (S := M.hom2Cat) T (tensor M) E e r).hom.app (i, j) := by
    intro i j
    exact (M.hom2Cat.vcomp_assoc _ _ _)
  rw [h, h]
  exact (counitMod (S := M.hom2Cat) T (tensor M) E e r).hom.naturality (a := (i, j)) (b := (i', j')) (f, g)

/-- On base frames the naturality cells of the two braidings are related. -/
theorem Tr.onBase (f : M.Hom i i') (g : M.Hom j j') :
    Tr (seq (Frames.onBase (S := M.hom2Cat) E e r i' j')
        (fork (S := M.hom2Cat) e (baseSq E f) (baseSq E g)))
      (seq (fork (S := M.hom2Cat) e (baseSq E g) (baseSq E f))
        (Frames.onBase (S := M.hom2Cat) E e r i j))
      (r.toFun.natHom (a := (E.invFun.mapObj i, E.invFun.mapObj j))
        (b := (E.invFun.mapObj i', E.invFun.mapObj j')) (E.invFun.mapHom f, E.invFun.mapHom g))
      (Rn E e r f g) := by
  unfold Tr
  have k := base_nat E e r f g
  rw [dn_eq, dn_eq] at k
  have k' := congrArg (fun q => M.vcomp (M.hcomp
    (fc E.toFun (Frames.act T (E.invFun.mapHom g) (E.invFun.mapHom f))
      (cross r (E.invFun.mapObj i) (E.invFun.mapObj j))) (M.id₂ (da E e i j)))
    (M.vcomp (M.homBicat.assocInv (act' T E g f)
      (E.toFun.mapHom (cross r (E.invFun.mapObj i) (E.invFun.mapObj j))) (da E e i j)) q)) k
  slide [k'] using W_seq, fuse_arr, fuse_obj, base

section Cover
variable {x y : M.Obj} (a : Frame E.toFun x) (b : Frame E.toFun y)

/-- Every frame is compared with the base frame over an identity. -/
def cov : Shows (base E x) a (lift E a) (M.id₁ x) :=
  chain (M.homBicat.rightUnitor a.arr) (flip (cover E a))

theorem cov_hom : ((cov E a).hom : M.Hom2 _ _) =
    M.vcomp (cover E a).inv (M.homBicat.rightUnitorHom a.arr) := rfl

theorem W_covFork (l r : Ctx M) :
    W l (pack (A := M) (fork (S := M.hom2Cat) e (cov E a) (cov E b)).hom) r =
      W l (pack (A := M) (upgrades (S := M.hom2Cat) E e a b).inv) r := by
  slide using W_fork, cov_hom, upgrades, together, parallel, comparisonAt, tensorNat, naturalIso

/-- `onFrames` is defined by the naturality of the braiding along the covers. -/
theorem Tr.onCover :
    Tr (seq (Frames.onFrames (S := M.hom2Cat) E e r a b)
        (fork (S := M.hom2Cat) e (cov E a) (cov E b)))
      (seq (fork (S := M.hom2Cat) e (cov E b) (cov E a))
        (Frames.onBase (S := M.hom2Cat) E e r x y))
      (r.toFun.natHom (a := ((base E x).obj, (base E y).obj)) (b := (a.obj, b.obj))
        (lift E a, lift E b))
      (M.eqToHom₂ (by path_eq)) := by
  unfold Tr
  slide using W_seq, W_covFork, Frames.onFrames, naturalIso
end Cover

/-- Naturality of a transformation at two factorizations of one 1-cell. -/
theorem nat_square {D C : Bicategory} {P Q : Pseudofunctor D C} (N : PseudonaturalTrans P Q)
    {a b b' c : D.Obj} (p' : D.Hom b' c) (q' : D.Hom a b') (p : D.Hom b c) (q : D.Hom a b)
    (k : D.Hom2 (D.comp₁ p' q') (D.comp₁ p q)) :
    C.vcomp (C.hcomp (Q.mapHom2 k) (C.id₂ (N.app a)))
      (C.vcomp (C.hcomp (Q.mapCompHom p' q') (C.id₂ (N.app a)))
        (C.vcomp (C.assocInv (Q.mapHom p') (Q.mapHom q') (N.app a))
          (C.vcomp (C.hcomp (C.id₂ (Q.mapHom p')) (N.natHom q'))
            (C.vcomp (C.assocHom (Q.mapHom p') (N.app b') (P.mapHom q'))
              (C.vcomp (C.hcomp (N.natHom p') (C.id₂ (P.mapHom q')))
                (C.assocInv (N.app c) (P.mapHom p') (P.mapHom q'))))))) =
    C.vcomp (C.vcomp (C.hcomp (Q.mapCompHom p q) (C.id₂ (N.app a)))
        (C.vcomp (C.assocInv (Q.mapHom p) (Q.mapHom q) (N.app a))
          (C.vcomp (C.hcomp (C.id₂ (Q.mapHom p)) (N.natHom q))
            (C.vcomp (C.assocHom (Q.mapHom p) (N.app b) (P.mapHom q))
              (C.vcomp (C.hcomp (N.natHom p) (C.id₂ (P.mapHom q)))
                (C.assocInv (N.app c) (P.mapHom p) (P.mapHom q)))))))
      (C.vcomp (C.hcomp (C.id₂ (N.app c)) (P.mapCompInv p q))
        (C.vcomp (C.hcomp (C.id₂ (N.app c)) (P.mapHom2 k))
          (C.hcomp (C.id₂ (N.app c)) (P.mapCompHom p' q')))) := by
  rw [← N.nat_comp p' q', ← N.nat_comp p q, ← C.vcomp_assoc, N.nat_naturality k, C.vcomp_assoc,
    C.vcomp_assoc]
  refine congrArg (C.vcomp _) ?_
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ (N.app c)) (P.mapCompHom p q)),
    C.interchange _ _ (P.mapCompHom p q) (P.mapCompInv p q),
    P.mapComp_hom_inv, C.id_vcomp, C.hcomp_id, C.id_vcomp]

section General
variable {a : Frame E.toFun i} {a' : Frame E.toFun i'} {b : Frame E.toFun j} {b' : Frame E.toFun j'}
  {u : B.Hom a.obj a'.obj} {v : B.Hom b.obj b'.obj} {f : M.Hom i i'} {g : M.Hom j j'}

/-- For all frames, the naturality cells of the two braidings are related. -/
theorem TrS.braid (φ : Shows a a' u f) (ψ : Shows b b' v g) :
    TrS (seq (Frames.onFrames (S := M.hom2Cat) E e r a' b') (fork (S := M.hom2Cat) e φ ψ))
      (seq (fork (S := M.hom2Cat) e ψ φ) (Frames.onFrames (S := M.hom2Cat) E e r a b))
      (r.toFun.natHom (a := (a.obj, b.obj)) (b := (a'.obj, b'.obj)) (u, v))
      (pack (Rn E e r f g)) := by
  obtain ⟨t, ht⟩ := TrS.some (seq (Frames.onFrames (S := M.hom2Cat) E e r a' b')
      (fork (S := M.hom2Cat) e φ ψ))
    (seq (fork (S := M.hom2Cat) e ψ φ) (Frames.onFrames (S := M.hom2Cat) E e r a b))
    (naturalIso r.toFun (a := (a.obj, b.obj)) (b := (a'.obj, b'.obj)) (u, v))
  refine ht.congr ?_
  obtain ⟨k, hk⟩ := TrS.full E (seq (cov E a') (baseSq E f)) (seq φ (cov E a))
    (M.eqToHom₂ ((M.hom2Cat.id_comp₁ f).trans (M.hom2Cat.comp₁_id f).symm))
  obtain ⟨l, hl⟩ := TrS.full E (seq (cov E b') (baseSq E g)) (seq ψ (cov E b))
    (M.eqToHom₂ ((M.hom2Cat.id_comp₁ g).trans (M.hom2Cat.comp₁_id g).symm))
  let R' := Frames.onFrames (S := M.hom2Cat) E e r a' b'
  let R₀ := Frames.onBase (S := M.hom2Cat) E e r i j
  have c' := TrS.of (Tr.onCover E e r a' b')
  have c := TrS.of (Tr.onCover E e r a b)
  have m := TrS.of (Tr.onBase E e r f g)
  have p := ((hl.act e hk).before R₀).vcomp (((TrS.comp e (cov E b') (baseSq E g) (cov E a')
    (baseSq E f)).before R₀).vcomp ((TrS.assocInv _ _ _).vcomp ((m.after _).vcomp
      ((TrS.assoc _ _ _).vcomp ((c'.before _).vcomp (TrS.assocInv _ _ _))))))
  have q := (((TrS.comp e ψ (cov E b) φ (cov E a)).before R₀).vcomp ((TrS.assocInv _ _ _).vcomp
    ((c.after _).vcomp ((TrS.assoc _ _ _).vcomp ((ht.before _).vcomp (TrS.assocInv _ _ _)))))).vcomp
    (((TrS.compInv e φ (cov E a) ψ (cov E b)).after R').vcomp (((hk.act e hl).after R').vcomp
      ((TrS.comp e (cov E a') (baseSq E f) (cov E b') (baseSq E g)).after R')))
  have n := nat_square r.toFun (a := ((base E i).obj, (base E j).obj)) (b := (a.obj, b.obj))
    (b' := ((base E i').obj, (base E j').obj)) (c := (a'.obj, b'.obj))
    (lift E a', lift E b') (E.invFun.mapHom f, E.invFun.mapHom g) (u, v) (lift E a, lift E b) (k, l)
  have z := p.unique (q.cell n.symm)
  slide [z]
end General
end TriDHTT.CransPowers.Adjoint.Transport.Tracked
