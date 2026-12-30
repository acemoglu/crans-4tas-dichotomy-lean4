import WeakLawful

/-!
# One-step expansions of shown squares

Each square is expanded, inside an arbitrary context, into the whiskered cells that
occur in it. The versions with suffix `L` and `R` treat a square whiskered by an object.
These rules replace the definitions in later calculations.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Tracked
open Bridge Pasting Frames Replace
open Raw (SetC Box V H L pack I inj pv ph pl)
set_option autoImplicit false

variable {B : Bicategory} {T : Bin B} {M : GrayMonoid} {F : Pseudofunctor B M.homBicat}
  (χ : Compare T (tensor M) F) {x y z w : M.Obj}

theorem fuse_obj (a : Frame F x) (b : Frame F y) :
    (fuse (S := M.hom2Cat) χ a b).obj = mul T a.obj b.obj := rfl
theorem fuse_arr (a : Frame F x) (b : Frame F y) :
    (fuse (S := M.hom2Cat) χ a b).arr = M.comp₁ (jj χ a.obj b.obj) (act (tensor M) a.arr b.arr) :=
  rfl

section Basic
variable (l r : Ctx M) (o : M.Obj)

theorem W_idle (a : Frame F x) : W l (pack (A := M) (idle a).hom) r =
    W l (pack (F.mapIdHom a.obj : M.Hom2 _ _)) (⟦a.arr⟧ ⋄ r) := by slide using idle
theorem W_idleL (a : Frame F x) : W l (pack (M.whiskerL2 o (idle a).hom)) r =
    W l (pack (M.whiskerL2 o (F.mapIdHom a.obj : M.Hom2 _ _))) (⟦M.whiskerL o a.arr⟧ ⋄ r) := by
  slide using idle
theorem W_idleR (a : Frame F x) : W l (pack (M.whiskerR2 (idle a).hom o)) r =
    W l (pack (M.whiskerR2 (F.mapIdHom a.obj : M.Hom2 _ _) o)) (⟦M.whiskerR a.arr o⟧ ⋄ r) := by
  slide using idle

theorem W_idleLR (a : Frame F x) (o' : M.Obj) :
    W l (pack (M.whiskerL2 o (M.whiskerR2 (idle a).hom o'))) r =
      W l (pack (M.whiskerL2 o (M.whiskerR2 (F.mapIdHom a.obj : M.Hom2 _ _) o')))
        (⟦M.whiskerL o (M.whiskerR a.arr o')⟧ ⋄ r) := by
  slide using idle

variable {a : Frame F x} {b : Frame F y} {c : Frame F z} {d : Frame F w}
theorem W_seq {u : B.Hom b.obj c.obj} {v : B.Hom a.obj b.obj} {g : M.Hom y z} {f : M.Hom x y}
    (i : Shows b c u g) (j : Shows a b v f) :
    W l (pack (A := M) (seq i j).hom) r =
      V (W l (pack (fc F u v)) (⟦a.arr⟧ ⋄ r))
        (V (W (l ⋄ ⟦(F.mapHom u : M.Hom _ _)⟧) (pack (A := M) j.hom) r)
          (W l (pack (A := M) i.hom) (⟦f⟧ ⋄ r))) := by slide using seq, Frames.paste
theorem W_seqL {u : B.Hom b.obj c.obj} {v : B.Hom a.obj b.obj} {g : M.Hom y z} {f : M.Hom x y}
    (i : Shows b c u g) (j : Shows a b v f) :
    W l (pack (M.whiskerL2 o (seq i j).hom)) r =
      V (W l (pack (M.whiskerL2 o (fc F u v))) (⟦M.whiskerL o a.arr⟧ ⋄ r))
        (V (W (l ⋄ ⟦M.whiskerL o (F.mapHom u)⟧) (pack (M.whiskerL2 o j.hom)) r)
          (W l (pack (M.whiskerL2 o i.hom)) (⟦M.whiskerL o f⟧ ⋄ r))) := by
  slide using seq, Frames.paste
theorem W_seqR {u : B.Hom b.obj c.obj} {v : B.Hom a.obj b.obj} {g : M.Hom y z} {f : M.Hom x y}
    (i : Shows b c u g) (j : Shows a b v f) :
    W l (pack (M.whiskerR2 (seq i j).hom o)) r =
      V (W l (pack (M.whiskerR2 (fc F u v) o)) (⟦M.whiskerR a.arr o⟧ ⋄ r))
        (V (W (l ⋄ ⟦M.whiskerR (F.mapHom u) o⟧) (pack (M.whiskerR2 j.hom o)) r)
          (W l (pack (M.whiskerR2 i.hom o)) (⟦M.whiskerR f o⟧ ⋄ r))) := by
  slide using seq, Frames.paste

theorem W_seqLR (o' : M.Obj) {u : B.Hom b.obj c.obj} {v : B.Hom a.obj b.obj} {g : M.Hom y z}
    {f : M.Hom x y} (i : Shows b c u g) (j : Shows a b v f) :
    W l (pack (M.whiskerL2 o (M.whiskerR2 (seq i j).hom o'))) r =
      V (W l (pack (M.whiskerL2 o (M.whiskerR2 (fc F u v) o')))
          (⟦M.whiskerL o (M.whiskerR a.arr o')⟧ ⋄ r))
        (V (W (l ⋄ ⟦M.whiskerL o (M.whiskerR (F.mapHom u) o')⟧)
            (pack (M.whiskerL2 o (M.whiskerR2 j.hom o'))) r)
          (W l (pack (M.whiskerL2 o (M.whiskerR2 i.hom o')))
            (⟦M.whiskerL o (M.whiskerR f o')⟧ ⋄ r))) := by
  slide using seq, Frames.paste

theorem W_fork {p : B.Hom a.obj b.obj} {q : B.Hom c.obj d.obj} {u : M.Hom x y} {v : M.Hom z w}
    (h : Shows a b p u) (m : Shows c d q v) :
    W l (pack (A := M) (fork (S := M.hom2Cat) χ h m).hom) r =
      V (W l (pack (jn χ p q))
          (⟦M.whiskerR a.arr (F.mapObj c.obj)⟧ ⋄ ⟦M.whiskerL x c.arr⟧ ⋄ r))
        (V (W (l ⋄ ⟦jj χ b.obj d.obj⟧ ⋄ ⟦M.whiskerR (F.mapHom p) (F.mapObj d.obj)⟧)
            (pack (M.inter a.arr (F.mapHom q))) (⟦M.whiskerL x c.arr⟧ ⋄ r))
          (V (W (l ⋄ ⟦jj χ b.obj d.obj⟧) (pack (M.whiskerR2 h.hom (F.mapObj d.obj)))
              (⟦M.whiskerL x (F.mapHom q)⟧ ⋄ ⟦M.whiskerL x c.arr⟧ ⋄ r))
            (V (W (l ⋄ ⟦jj χ b.obj d.obj⟧ ⋄ ⟦M.whiskerR b.arr (F.mapObj d.obj)⟧ ⋄
                  ⟦M.whiskerR u (F.mapObj d.obj)⟧) (pack (M.whiskerL2 x m.hom)) r)
              (W (l ⋄ ⟦jj χ b.obj d.obj⟧ ⋄ ⟦M.whiskerR b.arr (F.mapObj d.obj)⟧)
                (pack (M.interInv u d.arr)) (⟦M.whiskerL x v⟧ ⋄ r))))) := by
  slide using fork, fuse, together, parallel, comparisonAt, tensorNat, naturalIso
theorem W_forkL {p : B.Hom a.obj b.obj} {q : B.Hom c.obj d.obj} {u : M.Hom x y} {v : M.Hom z w}
    (h : Shows a b p u) (m : Shows c d q v) :
    W l (pack (M.whiskerL2 o (fork (S := M.hom2Cat) χ h m).hom)) r =
      V (W l (pack (M.whiskerL2 o (jn χ p q)))
          (⟦M.whiskerL o (M.whiskerR a.arr (F.mapObj c.obj))⟧ ⋄
            ⟦M.whiskerL o (M.whiskerL x c.arr)⟧ ⋄ r))
        (V (W (l ⋄ ⟦M.whiskerL o (jj χ b.obj d.obj)⟧ ⋄
              ⟦M.whiskerL o (M.whiskerR (F.mapHom p) (F.mapObj d.obj))⟧)
            (pack (M.whiskerL2 o (M.inter a.arr (F.mapHom q)))) (⟦M.whiskerL o (M.whiskerL x c.arr)⟧ ⋄ r))
          (V (W (l ⋄ ⟦M.whiskerL o (jj χ b.obj d.obj)⟧)
              (pack (M.whiskerL2 o (M.whiskerR2 h.hom (F.mapObj d.obj))))
              (⟦M.whiskerL o (M.whiskerL x (F.mapHom q))⟧ ⋄ ⟦M.whiskerL o (M.whiskerL x c.arr)⟧ ⋄ r))
            (V (W (l ⋄ ⟦M.whiskerL o (jj χ b.obj d.obj)⟧ ⋄
                  ⟦M.whiskerL o (M.whiskerR b.arr (F.mapObj d.obj))⟧ ⋄
                  ⟦M.whiskerL o (M.whiskerR u (F.mapObj d.obj))⟧)
                (pack (M.whiskerL2 o (M.whiskerL2 x m.hom))) r)
              (W (l ⋄ ⟦M.whiskerL o (jj χ b.obj d.obj)⟧ ⋄
                  ⟦M.whiskerL o (M.whiskerR b.arr (F.mapObj d.obj))⟧)
                (pack (M.whiskerL2 o (M.interInv u d.arr)))
                (⟦M.whiskerL o (M.whiskerL x v)⟧ ⋄ r))))) := by
  slide using fork, fuse, together, parallel, comparisonAt, tensorNat, naturalIso
theorem W_forkR {p : B.Hom a.obj b.obj} {q : B.Hom c.obj d.obj} {u : M.Hom x y} {v : M.Hom z w}
    (h : Shows a b p u) (m : Shows c d q v) :
    W l (pack (M.whiskerR2 (fork (S := M.hom2Cat) χ h m).hom o)) r =
      V (W l (pack (M.whiskerR2 (jn χ p q) o))
          (⟦M.whiskerR (M.whiskerR a.arr (F.mapObj c.obj)) o⟧ ⋄
            ⟦M.whiskerR (M.whiskerL x c.arr) o⟧ ⋄ r))
        (V (W (l ⋄ ⟦M.whiskerR (jj χ b.obj d.obj) o⟧ ⋄
              ⟦M.whiskerR (M.whiskerR (F.mapHom p) (F.mapObj d.obj)) o⟧)
            (pack (M.whiskerR2 (M.inter a.arr (F.mapHom q)) o)) (⟦M.whiskerR (M.whiskerL x c.arr) o⟧ ⋄ r))
          (V (W (l ⋄ ⟦M.whiskerR (jj χ b.obj d.obj) o⟧)
              (pack (M.whiskerR2 (M.whiskerR2 h.hom (F.mapObj d.obj)) o))
              (⟦M.whiskerR (M.whiskerL x (F.mapHom q)) o⟧ ⋄ ⟦M.whiskerR (M.whiskerL x c.arr) o⟧ ⋄ r))
            (V (W (l ⋄ ⟦M.whiskerR (jj χ b.obj d.obj) o⟧ ⋄
                  ⟦M.whiskerR (M.whiskerR b.arr (F.mapObj d.obj)) o⟧ ⋄
                  ⟦M.whiskerR (M.whiskerR u (F.mapObj d.obj)) o⟧)
                (pack (M.whiskerR2 (M.whiskerL2 x m.hom) o)) r)
              (W (l ⋄ ⟦M.whiskerR (jj χ b.obj d.obj) o⟧ ⋄
                  ⟦M.whiskerR (M.whiskerR b.arr (F.mapObj d.obj)) o⟧)
                (pack (M.whiskerR2 (M.interInv u d.arr) o))
                (⟦M.whiskerR (M.whiskerL x v) o⟧ ⋄ r))))) := by
  slide using fork, fuse, together, parallel, comparisonAt, tensorNat, naturalIso

/-- Tensoring with an identity square on the right. -/
theorem W_forkIdR {p : B.Hom a.obj b.obj} {u : M.Hom x y} (h : Shows a b p u) (d : Frame F w) :
    W l (pack (A := M) (fork (S := M.hom2Cat) χ h (idle d)).hom) r =
      V (W l (pack (jn χ p (B.id₁ d.obj)))
          (⟦M.whiskerR a.arr (F.mapObj d.obj)⟧ ⋄ ⟦M.whiskerL x d.arr⟧ ⋄ r))
        (V (W (l ⋄ ⟦jj χ b.obj d.obj⟧ ⋄ ⟦M.whiskerR (F.mapHom p) (F.mapObj d.obj)⟧)
            (pack (M.whiskerL2 (F.mapObj a.obj) (F.mapIdHom d.obj : M.Hom2 _ _)))
            (⟦M.whiskerR a.arr (F.mapObj d.obj)⟧ ⋄ ⟦M.whiskerL x d.arr⟧ ⋄ r))
          (V (W (l ⋄ ⟦jj χ b.obj d.obj⟧) (pack (M.whiskerR2 h.hom (F.mapObj d.obj)))
              (⟦M.whiskerL x d.arr⟧ ⋄ r))
            (W (l ⋄ ⟦jj χ b.obj d.obj⟧ ⋄ ⟦M.whiskerR b.arr (F.mapObj d.obj)⟧)
                (pack (M.interInv u d.arr)) r))) := by
  slide [inter_nat (M.id₂ a.arr) (F.mapIdHom d.obj : M.Hom2 _ _)] using W_fork, W_idle, W_idleL

/-- Tensoring with an identity square on the left. -/
theorem W_forkIdL (a : Frame F x) {q : B.Hom c.obj d.obj} {v : M.Hom z w} (m : Shows c d q v) :
    W l (pack (A := M) (fork (S := M.hom2Cat) χ (idle a) m).hom) r =
      V (W l (pack (jn χ (B.id₁ a.obj) q))
          (⟦M.whiskerR a.arr (F.mapObj c.obj)⟧ ⋄ ⟦M.whiskerL x c.arr⟧ ⋄ r))
        (V (W (l ⋄ ⟦jj χ a.obj d.obj⟧)
            (pack (M.whiskerR2 (F.mapIdHom a.obj : M.Hom2 _ _) (F.mapObj d.obj)))
            (⟦M.whiskerL (F.mapObj a.obj) (F.mapHom q)⟧ ⋄
              ⟦M.whiskerR a.arr (F.mapObj c.obj)⟧ ⋄ ⟦M.whiskerL x c.arr⟧ ⋄ r))
          (V (W (l ⋄ ⟦jj χ a.obj d.obj⟧) (pack (M.inter a.arr (F.mapHom q)))
              (⟦M.whiskerL x c.arr⟧ ⋄ r))
            (W (l ⋄ ⟦jj χ a.obj d.obj⟧ ⋄ ⟦M.whiskerR a.arr (F.mapObj d.obj)⟧)
              (pack (M.whiskerL2 x m.hom)) r))) := by
  slide using W_fork, W_idle, W_idleR

variable {A : Assoc3 T} (s : Omega χ A.fam) (a : Frame F x) (b : Frame F y) (c : Frame F z)
/-- The inverse of `ω`. -/
abbrev omInv (h g f : B.Obj) :
    M.Hom2 (M.comp₁ (jj χ h (mul T g f)) (M.comp₁ (act (tensor M) (M.id₁ (F.mapObj h)) (jj χ g f))
        (assocM M (F.mapObj h) (F.mapObj g) (F.mapObj f))))
      (M.comp₁ (F.mapHom (A.fam.to h g f)) (stageL χ h g f)) := (s h g f).inv

theorem W_reassoc : W l (pack (A := M) (reassoc χ A.fam s a b c).hom) r =
    V (W l (pack (omInv χ s a.obj b.obj c.obj))
        (⟦act (tensor M) (act (tensor M) a.arr b.arr) c.arr⟧ ⋄ r))
      (W (l ⋄ ⟦jj χ a.obj (mul T b.obj c.obj)⟧) (pack (M.inter a.arr (jj χ b.obj c.obj)))
        (⟦M.whiskerL x (act (tensor M) b.arr c.arr)⟧ ⋄ r)) := by
  slide using reassoc, rightFace, leftFace, together, parallel, fuse
theorem W_reassocL : W l (pack (M.whiskerL2 o (reassoc χ A.fam s a b c).hom)) r =
    V (W l (pack (M.whiskerL2 o (omInv χ s a.obj b.obj c.obj)))
        (⟦M.whiskerL o (act (tensor M) (act (tensor M) a.arr b.arr) c.arr)⟧ ⋄ r))
      (W (l ⋄ ⟦M.whiskerL o (jj χ a.obj (mul T b.obj c.obj))⟧)
        (pack (M.whiskerL2 o (M.inter a.arr (jj χ b.obj c.obj))))
        (⟦M.whiskerL o (M.whiskerL x (act (tensor M) b.arr c.arr))⟧ ⋄ r)) := by
  slide using reassoc, rightFace, leftFace, together, parallel, fuse
theorem W_reassocR : W l (pack (M.whiskerR2 (reassoc χ A.fam s a b c).hom o)) r =
    V (W l (pack (M.whiskerR2 (omInv χ s a.obj b.obj c.obj) o))
        (⟦M.whiskerR (act (tensor M) (act (tensor M) a.arr b.arr) c.arr) o⟧ ⋄ r))
      (W (l ⋄ ⟦M.whiskerR (jj χ a.obj (mul T b.obj c.obj)) o⟧)
        (pack (M.whiskerR2 (M.inter a.arr (jj χ b.obj c.obj)) o))
        (⟦M.whiskerR (M.whiskerL x (act (tensor M) b.arr c.arr)) o⟧ ⋄ r)) := by
  slide using reassoc, rightFace, leftFace, together, parallel, fuse
end Basic
end TriDHTT.CransPowers.Adjoint.Transport.Tracked
