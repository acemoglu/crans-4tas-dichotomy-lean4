import WeakExpand

/-!
# The associator and the pentagonator across a tensor comparison

For frames `a`, `b`, `c` the square `reassoc a b c` shows the raw associator over the
identity of `x ⊗ (y ⊗ z)`. The naturality cells and the pentagonator of the source are
represented by identity cells of the Gray monoid.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Tracked
open Bridge Pasting Frames Replace
open Raw (SetC Box V H L pack I inj pv ph pl)
set_option autoImplicit false

variable {B : Bicategory} {T : Bin B} {M : GrayMonoid} {F : Pseudofunctor B M.homBicat}
  {χ : Compare T (tensor M) F} {A : Assoc3 T} {π : Pentagon A} {o : Omega χ A.fam}
  {x y z w x' y' z' w' : M.Obj}

theorem Lawful.nat' (L : Lawful χ A π o) {h₁ h₂ g₁ g₂ f₁ f₂ : B.Obj} (u : B.Hom h₁ h₂)
    (v : B.Hom g₁ g₂) (w : B.Hom f₁ f₂) :
    V (W Ctx.one (pack (Tracked.f₂ F (aNat A u v w)))
        (⟦jj χ (mul T h₁ g₁) f₁⟧ ⋄ ⟦M.whiskerR (jj χ h₁ g₁) (F.mapObj f₁)⟧))
      (V (W Ctx.one (pack (fc F (A.fam.to h₂ g₂ f₂) (act T (act T u v) w)))
          (⟦jj χ (mul T h₁ g₁) f₁⟧ ⋄ ⟦M.whiskerR (jj χ h₁ g₁) (F.mapObj f₁)⟧))
        (V (W ⟦(F.mapHom (A.fam.to h₂ g₂ f₂) : M.Hom _ _)⟧ (pack (jn χ (act T u v) w))
            ⟦M.whiskerR (jj χ h₁ g₁) (F.mapObj f₁)⟧)
          (V (W (⟦(F.mapHom (A.fam.to h₂ g₂ f₂) : M.Hom _ _)⟧ ⋄ ⟦jj χ (mul T h₂ g₂) f₂⟧ ⋄
                ⟦M.whiskerR (F.mapHom (act T u v)) (F.mapObj f₂)⟧)
              (pack (M.inter (jj χ h₁ g₁) (F.mapHom w))) Ctx.one)
            (V (W (⟦(F.mapHom (A.fam.to h₂ g₂ f₂) : M.Hom _ _)⟧ ⋄ ⟦jj χ (mul T h₂ g₂) f₂⟧)
                (pack (M.whiskerR2 (jn χ u v) (F.mapObj f₂)))
                ⟦M.whiskerL (F.mapObj h₁) (M.whiskerL (F.mapObj g₁) (F.mapHom w))⟧)
              (W Ctx.one (pack (omInv χ o h₂ g₂ f₂))
                ⟦act (tensor M) (act (tensor M) (F.mapHom u) (F.mapHom v)) (F.mapHom w)⟧))))) =
    V (W Ctx.one (pack (fc F (act T u (act T v w)) (A.fam.to h₁ g₁ f₁)))
        (⟦jj χ (mul T h₁ g₁) f₁⟧ ⋄ ⟦M.whiskerR (jj χ h₁ g₁) (F.mapObj f₁)⟧))
      (V (W ⟦(F.mapHom (act T u (act T v w)) : M.Hom _ _)⟧ (pack (omInv χ o h₁ g₁ f₁)) Ctx.one)
        (natT χ u v w)) := by
  have k := congrArg (fun r =>
    V (W Ctx.one (pack (fc F (act T u (act T v w)) (A.fam.to h₁ g₁ f₁)))
        (⟦jj χ (mul T h₁ g₁) f₁⟧ ⋄ ⟦M.whiskerR (jj χ h₁ g₁) (F.mapObj f₁)⟧))
      (V (W ⟦(F.mapHom (act T u (act T v w)) : M.Hom _ _)⟧ (pack (omInv χ o h₁ g₁ f₁)) Ctx.one)
        (V r (W Ctx.one (pack (omInv χ o h₂ g₂ f₂))
          ⟦act (tensor M) (act (tensor M) (F.mapHom u) (F.mapHom v)) (F.mapHom w)⟧)))) (L.nat u v w)
  slide [k] using natS, natT

/-- The inverse of the composite of the first side of the coherence law. -/
def pentP (A : Assoc3 T) (o : Omega χ A.fam) (k h g f : B.Obj) : SetC M :=
  V (W Ctx.one (pack (fc F (A.fam.to k h (mul T g f)) (A.fam.to (mul T k h) g f)))
      (⟦jj χ (mul T (mul T k h) g) f⟧ ⋄ ⟦M.whiskerR (jj χ (mul T k h) g) (F.mapObj f)⟧ ⋄
        ⟦M.whiskerR (M.whiskerR (jj χ k h) (F.mapObj g)) (F.mapObj f)⟧))
    (V (W ⟦(F.mapHom (A.fam.to k h (mul T g f)) : M.Hom _ _)⟧ (pack (omInv χ o (mul T k h) g f))
        ⟦M.whiskerR (M.whiskerR (jj χ k h) (F.mapObj g)) (F.mapObj f)⟧)
      (V (W (⟦(F.mapHom (A.fam.to k h (mul T g f)) : M.Hom _ _)⟧ ⋄ ⟦jj χ (mul T k h) (mul T g f)⟧)
          (pack (M.inter (jj χ k h) (jj χ g f))) Ctx.one)
        (W Ctx.one (pack (omInv χ o k h (mul T g f)))
          ⟦M.whiskerL (F.mapObj k) (M.whiskerL (F.mapObj h) (jj χ g f))⟧)))

/-- The inverse of the second side of the coherence law. -/
def pentQ (A : Assoc3 T) (o : Omega χ A.fam) (k h g f : B.Obj) : SetC M :=
  V (W Ctx.one
      (pack (fc F (act T (B.id₁ k) (A.fam.to h g f))
        (B.comp₁ (A.fam.to k (mul T h g) f) (act T (A.fam.to k h g) (B.id₁ f)))))
      (⟦jj χ (mul T (mul T k h) g) f⟧ ⋄ ⟦M.whiskerR (jj χ (mul T k h) g) (F.mapObj f)⟧ ⋄
        ⟦M.whiskerR (M.whiskerR (jj χ k h) (F.mapObj g)) (F.mapObj f)⟧))
    (V (W ⟦(F.mapHom (act T (B.id₁ k) (A.fam.to h g f)) : M.Hom _ _)⟧
        (pack (fc F (A.fam.to k (mul T h g) f) (act T (A.fam.to k h g) (B.id₁ f))))
        (⟦jj χ (mul T (mul T k h) g) f⟧ ⋄ ⟦M.whiskerR (jj χ (mul T k h) g) (F.mapObj f)⟧ ⋄
          ⟦M.whiskerR (M.whiskerR (jj χ k h) (F.mapObj g)) (F.mapObj f)⟧))
      (V (W (⟦(F.mapHom (act T (B.id₁ k) (A.fam.to h g f)) : M.Hom _ _)⟧ ⋄
            ⟦(F.mapHom (A.fam.to k (mul T h g) f) : M.Hom _ _)⟧)
          (pack (jn χ (A.fam.to k h g) (B.id₁ f)))
          (⟦M.whiskerR (jj χ (mul T k h) g) (F.mapObj f)⟧ ⋄
            ⟦M.whiskerR (M.whiskerR (jj χ k h) (F.mapObj g)) (F.mapObj f)⟧))
        (V (W (⟦(F.mapHom (act T (B.id₁ k) (A.fam.to h g f)) : M.Hom _ _)⟧ ⋄
              ⟦(F.mapHom (A.fam.to k (mul T h g) f) : M.Hom _ _)⟧ ⋄
              ⟦jj χ (mul T k (mul T h g)) f⟧ ⋄
              ⟦M.whiskerR (F.mapHom (A.fam.to k h g)) (F.mapObj f)⟧)
            (pack (M.whiskerL2 (F.mapObj (mul T (mul T k h) g)) (F.mapIdHom f : M.Hom2 _ _)))
            (⟦M.whiskerR (jj χ (mul T k h) g) (F.mapObj f)⟧ ⋄
              ⟦M.whiskerR (M.whiskerR (jj χ k h) (F.mapObj g)) (F.mapObj f)⟧))
          (V (W (⟦(F.mapHom (act T (B.id₁ k) (A.fam.to h g f)) : M.Hom _ _)⟧ ⋄
                ⟦(F.mapHom (A.fam.to k (mul T h g) f) : M.Hom _ _)⟧ ⋄
                ⟦jj χ (mul T k (mul T h g)) f⟧)
              (pack (M.whiskerR2 (omInv χ o k h g) (F.mapObj f))) Ctx.one)
            (V (W ⟦(F.mapHom (act T (B.id₁ k) (A.fam.to h g f)) : M.Hom _ _)⟧
                (pack (omInv χ o k (mul T h g) f))
                ⟦M.whiskerL (F.mapObj k) (M.whiskerR (jj χ h g) (F.mapObj f))⟧)
              (V (W Ctx.one (pack (jn χ (B.id₁ k) (A.fam.to h g f)))
                  (⟦M.whiskerL (F.mapObj k) (jj χ (mul T h g) f)⟧ ⋄
                    ⟦M.whiskerL (F.mapObj k) (M.whiskerR (jj χ h g) (F.mapObj f))⟧))
                (V (W ⟦jj χ k (mul T h (mul T g f))⟧
                    (pack (M.whiskerR2 (F.mapIdHom k : M.Hom2 _ _) (F.mapObj (mul T h (mul T g f)))))
                    (⟦M.whiskerL (F.mapObj k) (F.mapHom (A.fam.to h g f))⟧ ⋄
                      ⟦M.whiskerL (F.mapObj k) (jj χ (mul T h g) f)⟧ ⋄
                      ⟦M.whiskerL (F.mapObj k) (M.whiskerR (jj χ h g) (F.mapObj f))⟧))
                  (W ⟦jj χ k (mul T h (mul T g f))⟧
                    (pack (M.whiskerL2 (F.mapObj k) (omInv χ o h g f))) Ctx.one))))))))

theorem Lawful.pent' (L : Lawful χ A π o) (k h g f : B.Obj) :
    V (W Ctx.one (pack (Tracked.f₂ F (π k h g f).hom))
        (⟦jj χ (mul T (mul T k h) g) f⟧ ⋄ ⟦M.whiskerR (jj χ (mul T k h) g) (F.mapObj f)⟧ ⋄
          ⟦M.whiskerR (M.whiskerR (jj χ k h) (F.mapObj g)) (F.mapObj f)⟧))
      (pentQ A o k h g f) = pentP A o k h g f := by
  have e := congrArg (fun r => V (pentP A o k h g f) (V r (pentQ A o k h g f))) (L.pent k h g f)
  slide [e] using pentL, pentR, pentP, pentQ

theorem pentEq (M : GrayMonoid) (x y z w : M.Obj) :
    M.comp₁ (act (tensor M) (M.id₁ x) (assocM M y z w))
        (M.comp₁ (assocM M x (M.tensor y z) w) (act (tensor M) (assocM M x y z) (M.id₁ w))) =
      M.comp₁ (assocM M x y (M.tensor z w)) (assocM M (M.tensor x y) z w) := by path_eq

namespace Tr
variable {a : Frame F x} {a' : Frame F x'} {b : Frame F y} {b' : Frame F y'} {c : Frame F z}
  {c' : Frame F z'}

/-- The associator is natural, and its naturality cell is an identity in `M`. -/
theorem assocNat (L : Lawful χ A π o) {u : B.Hom a.obj a'.obj} {v : B.Hom b.obj b'.obj}
    {t : B.Hom c.obj c'.obj} {f : M.Hom x x'} {g : M.Hom y y'} {h : M.Hom z z'}
    (φ : Shows a a' u f) (ψ : Shows b b' v g) (ξ : Shows c c' t h) :
    Tr (seq (reassoc χ A.fam o a' b' c') (fork (S := M.hom2Cat) χ (fork (S := M.hom2Cat) χ φ ψ) ξ))
      (seq (fork (S := M.hom2Cat) χ φ (fork (S := M.hom2Cat) χ ψ ξ)) (reassoc χ A.fam o a b c))
      (aNat A u v t) (M.eqToHom₂ (M.G.assoc_homEq f g h)) := by
  unfold Tr
  slide [L.nat' u v t, inter_nat (M.id₂ a.arr) (jn χ v t),
      interInv_nat φ.hom (M.id₂ (jj χ b'.obj c'.obj))]
    using natT, W_seq, W_fork, W_forkL, W_forkR, W_reassoc, fuse_arr, fuse_obj

/-- The pentagonator is represented by an identity cell. -/
theorem pent (L : Lawful χ A π o) (a : Frame F x) (b : Frame F y) (c : Frame F z)
    (d : Frame F w) :
    Tr (seq (fork (S := M.hom2Cat) χ (idle a) (reassoc χ A.fam o b c d))
        (seq (reassoc χ A.fam o a (fuse (S := M.hom2Cat) χ b c) d)
          (fork (S := M.hom2Cat) χ (reassoc χ A.fam o a b c) (idle d))))
      (seq (reassoc χ A.fam o a b (fuse (S := M.hom2Cat) χ c d))
        (reassoc χ A.fam o (fuse (S := M.hom2Cat) χ a b) c d))
      (π a.obj b.obj c.obj d.obj).hom (M.eqToHom₂ (pentEq M x y z w)) := by
  unfold Tr
  slide [L.pent' a.obj b.obj c.obj d.obj, inter_nat (M.id₂ a.arr) (om χ o b.obj c.obj d.obj)] using pentP, pentQ, W_seq, W_forkIdL,
    W_forkIdR, W_reassoc, W_reassocL, W_reassocR, fuse_arr, fuse_obj
end Tr
end TriDHTT.CransPowers.Adjoint.Transport.Tracked
