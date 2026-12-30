import WeakRawNatural

/-!
# The structural cells of B1, B2 and B3 are represented

The cells of B1 and B2 represent identities. The cell of B3 represents one interchanger of
two braidings.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Weak
open Bridge Pasting Frames Replace Tracked NormCoh
open Raw (SetC Box V H L pack I inj pv ph pl)
open Route (one cons append)
set_option autoImplicit false

variable {B : Bicategory} {T : Bin B} {M : GrayMonoid} (E : Biequivalence B M.homBicat)
  (χ : Compare T (tensor M) E.toFun) (r : Crossing T)
  {A : Assoc3 T} {π : Pentagon A} (o : Omega χ A.fam) (L : Lawful χ A π o)
  {x y z w : M.Obj}
  (a : Frame E.toFun x) (b : Frame E.toFun y) (c : Frame E.toFun z) (d : Frame E.toFun w)

include L
theorem shift₁_flat :
    Rep₀ (.cons (underL χ d (alS χ o a b c)) (.cons (alS χ o d (fz χ a b) c)
        (.cons (underR χ (alS χ o d a b) c) (.cons (underR χ (underR χ (brS E χ r a d) b) c)
        (.cons (underR χ (aiS χ o a d b) c) (.cons (underR χ (underL χ a (brS E χ r b d)) c)
        (.cons (underR χ (alS χ o a b d) c) (.cons (aiS χ o (fz χ a b) d c)
        (.cons (underL χ (fz χ a b) (brS E χ r c d)) (.one (alS χ o (fz χ a b) c d)))))))))))
      (.cons (alS χ o d a (fz χ b c)) (.cons (underR χ (brS E χ r a d) (fz χ b c))
        (.cons (aiS χ o a d (fz χ b c)) (.cons (underL χ a (alS χ o d b c))
        (.cons (underL χ a (underR χ (brS E χ r b d) c)) (.cons (underL χ a (aiS χ o b d c))
        (.cons (underL χ a (underL χ b (brS E χ r c d))) (.cons (underL χ a (alS χ o b c d))
        (.cons (alS χ o a (fz χ b c) d) (.one (underR χ (alS χ o a b c) d)))))))))))
      (shift₁ π r a.obj b.obj c.obj d.obj) :=
  ((((((pe_flat L d a b c).before _).then
    (((nat₁_flat L (brS E χ r a d) b c).before _).after _)).then
    ((((ma₃_flat L a d b c).before _).after _).after _)).then
    ((((((nat₂_flat L a (brS E χ r b d) c).before _).after _).after _).after _).after _)).then
    (((((((ma₄_flat L a b d c).before _).after _).after _).after _).after _).after _)).then
    ((((((((nat₃_flat L a b (brS E χ r c d)).before _).after _).after _).after _).after _).after _).after _)
    |>.then ((((((((pe'_flat L a b c d).after _).after _).after _).after _).after _).after _).after _)

theorem shift₂_flat :
    Rep₀ (.cons (underR χ (alS χ o b c d) a) (.cons (aiS χ o (fz χ b c) d a)
        (.cons (underL χ (fz χ b c) (brS E χ r a d)) (.cons (alS χ o (fz χ b c) a d)
        (.cons (underR χ (aiS χ o b c a) d) (.cons (underR χ (underL χ b (brS E χ r a c)) d)
        (.cons (underR χ (alS χ o b a c) d) (.cons (underR χ (underR χ (brS E χ r a b) c) d)
        (.cons (underR χ (aiS χ o a b c) d) (.one (aiS χ o a (fz χ b c) d)))))))))))
      (.cons (aiS χ o b (fz χ c d) a) (.cons (underL χ b (aiS χ o c d a))
        (.cons (underL χ b (underL χ c (brS E χ r a d))) (.cons (underL χ b (alS χ o c a d))
        (.cons (underL χ b (underR χ (brS E χ r a c) d)) (.cons (underL χ b (aiS χ o a c d))
        (.cons (alS χ o b a (fz χ c d)) (.cons (underR χ (brS E χ r a b) (fz χ c d))
        (.cons (aiS χ o a b (fz χ c d)) (.one (underL χ a (alS χ o b c d))))))))))))
      (shift₂ π r a.obj b.obj c.obj d.obj) :=
  ((((((ma₅_flat L b c d a).before _).then
    ((((nat₃_flat L b c (brS E χ r a d)).before _).after _).after _)).then
    (((((ma₁_flat L b c a d).before _).after _).after _).after _)).then
    ((((((nat₂_flat L b (brS E χ r a c) d).before _).after _).after _).after _).after _)).then
    (((((((ma₂_flat L b a c d).before _).after _).after _).after _).after _).after _)).then
    (((((((((nat₁_flat L (brS E χ r a b) c d).before _).after _).after _).after _).after _).after _).after
      _).after _)
    |>.then (((((((((ma₆_flat L a b c d).after _).after _).after _).after _).after _).after _).after _).after _)

/-- The cells of `shift₃` before the interchange. -/
theorem shift₃_head :
    Rep₀ (.cons (alS χ o (fz χ c d) a b) (.cons (underR χ (aiS χ o c d a) b)
        (.cons (underR χ (underL χ c (brS E χ r a d)) b) (.cons (underR χ (alS χ o c a d) b)
        (.cons (underR χ (underR χ (brS E χ r a c) d) b) (.cons (underR χ (aiS χ o a c d) b)
        (.cons (aiS χ o a (fz χ c d) b) (.cons (underL χ a (aiS χ o c d b))
        (.cons (underL χ a (underL χ c (brS E χ r b d))) (.cons (underL χ a (alS χ o c b d))
        (.cons (underL χ a (underR χ (brS E χ r b c) d)) (.cons (underL χ a (aiS χ o b c d))
        (.one (alS χ o a b (fz χ c d)))))))))))))))
      (.cons (aiS χ o c d (fz χ a b)) (.cons (underL χ c (alS χ o d a b))
        (.cons (underL χ c (underR χ (brS E χ r a d) b)) (.cons (underL χ c (aiS χ o a d b))
        (.cons (alS χ o c a (fz χ d b)) (.cons (underR χ (brS E χ r a c) (fz χ d b))
        (.cons (underL χ (fz χ a c) (brS E χ r b d)) (.cons (aiS χ o a c (fz χ b d))
        (.cons (underL χ a (alS χ o c b d)) (.cons (underL χ a (underR χ (brS E χ r b c) d))
        (.cons (underL χ a (aiS χ o b c d)) (.one (alS χ o a b (fz χ c d))))))))))))))
      ((ma₃ π c.obj d.obj a.obj b.obj ▷ _) ≫
        (_ ◁ _ ◁ (nat₂ A c.obj (br r a.obj d.obj) b.obj ▷ _)) ≫
        (_ ◁ _ ◁ _ ◁ (ma₂ π c.obj a.obj d.obj b.obj ▷ _)) ≫
        (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (nat₁ A (br r a.obj c.obj) d.obj b.obj ▷ _)) ≫
        (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (ma₇ π a.obj c.obj d.obj b.obj ▷ _)) ≫
        (_ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ (inv₃ A a.obj c.obj (br r b.obj d.obj) ▷ _))) :=
  ((((((ma₃_flat L c d a b).before _).then
    ((((nat₂_flat L c (brS E χ r a d) b).before _).after _).after _)).then
    (((((ma₂_flat L c a d b).before _).after _).after _).after _)).then
    (((((((nat₁_flat L (brS E χ r a c) d b).before _).after _).after _).after _).after _).after _)).then
    ((((((((ma₇_flat L a c d b).before _).after _).after _).after _).after _).after _).after _))
    |>.then ((((((((inv₃_flat L a c (brS E χ r b d)).before _).after _).after _).after _).after _).after
      _).after _)

/-- The structural cell of B3 represents one interchanger. -/
theorem shift₃_rep :
    Rep (.cons (alS χ o (fz χ c d) a b) (.cons (underR χ (aiS χ o c d a) b)
        (.cons (underR χ (underL χ c (brS E χ r a d)) b) (.cons (underR χ (alS χ o c a d) b)
        (.cons (underR χ (underR χ (brS E χ r a c) d) b) (.cons (underR χ (aiS χ o a c d) b)
        (.cons (aiS χ o a (fz χ c d) b) (.cons (underL χ a (aiS χ o c d b))
        (.cons (underL χ a (underL χ c (brS E χ r b d))) (.cons (underL χ a (alS χ o c b d))
        (.cons (underL χ a (underR χ (brS E χ r b c) d)) (.cons (underL χ a (aiS χ o b c d))
        (.one (alS χ o a b (fz χ c d)))))))))))))))
      (.cons (aiS χ o c d (fz χ a b)) (.cons (underL χ c (alS χ o d a b))
        (.cons (underL χ c (underR χ (brS E χ r a d) b)) (.cons (underL χ c (aiS χ o a d b))
        (.cons (underL χ c (underL χ a (brS E χ r b d))) (.cons (underL χ c (alS χ o a b d))
        (.cons (alS χ o c (fz χ a b) d) (.cons (underR χ (alS χ o c a b) d)
        (.cons (underR χ (underR χ (brS E χ r a c) b) d) (.cons (underR χ (aiS χ o a c b) d)
        (.cons (underR χ (underL χ a (brS E χ r b c)) d) (.cons (underR χ (alS χ o a b c) d)
        (.one (aiS χ o (fz χ a b) c d))))))))))))))
      (shift₃ π r a.obj b.obj c.obj d.obj)
      (H (I (M.whiskerR (M.whiskerL z (Raw.R (rc E χ r) x w)) y))
        (H (pack (M.inter (Raw.R (rc E χ r) x z) (Raw.R (rc E χ r) y w)))
          (I (M.whiskerL x (M.whiskerR (Raw.R (rc E χ r) y z) w))))) := by
  have p := Rep.flatR (shift₃_head E χ r o L a b c d)
    (((((((ex_rep (brS E χ r a c) (brS E χ r b d)).before (.cons (aiS χ o a c (fz χ b d))
      (.cons (underL χ a (alS χ o c b d)) (.cons (underL χ a (underR χ (brS E χ r b c) d))
      (.cons (underL χ a (aiS χ o b c d)) (.one (alS χ o a b (fz χ c d)))))))).after
      (alS χ o c a (fz χ d b))).after (underL χ c (aiS χ o a d b))).after
      (underL χ c (underR χ (brS E χ r a d) b))).after (underL χ c (alS χ o d a b))).after
      (aiS χ o c d (fz χ a b)))
  have q := ((((((p.flatL
      (((((nat₃_flat L c a (brS E χ r b d)).before _).after _).after _).after _ |>.after _)).flatL
      ((((((((ma₈_flat L a c b d).before _).after _).after _).after _).after _).after _).after _
        |>.after _)).flatL
      (((((((nat₁'_flat L (brS E χ r a c) b d).before _).after _).after _).after _).after _).after _
        |>.after _)).flatL
      ((((((pe'_flat L c a b d).before _).after _).after _).after _).after _ |>.after _)).flatL
      (((((((((((inv₂_flat L a (brS E χ r b c) d).before _).after _).after _).after _).after _).after
        _).after _).after _).after _).after _ |>.after _)).flatL
      (((((((((((ma₉_flat L a b c d).after _).after _).after _).after _).after _).after _).after
        _).after _).after _).after _ |>.after _))
  refine TrS.congr q ?_
  slide using Over.img, Over.app
end TriDHTT.CransPowers.Adjoint.Transport.Weak
