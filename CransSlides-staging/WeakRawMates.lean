import WeakRawCells

/-!
# The mates of the pentagonator are represented by identities
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Weak
open Bridge Pasting Frames Replace Tracked
open Raw (SetC Box V H L pack I inj pv ph pl)
open Route (one cons append)
set_option autoImplicit false

variable {B : Bicategory} {T : Bin B} {M : GrayMonoid} {F : Pseudofunctor B M.homBicat}
  {χ : Compare T (tensor M) F} {A : Assoc3 T} {π : Pentagon A} {o : Omega χ A.fam}
  (L : Lawful χ A π o) {x y z w : M.Obj}
  (a : Frame F x) (b : Frame F y) (c : Frame F z) (d : Frame F w)

/-- The frame of a tensor. -/
abbrev fz (χ : Compare T (tensor M) F) (a : Frame F x) (b : Frame F y) :
    Frame F (mul (tensor M) x y) := fuse (S := M.hom2Cat) χ a b

/-- The two composites of the associator with its inverse, as shown routes. -/
abbrev upS (χ : Compare T (tensor M) F) (o : Omega χ A.fam) :
    Over (fz χ a (fz χ b c)) (fz χ a (fz χ b c))
      (al A a.obj b.obj c.obj ∷ ⟨ai A a.obj b.obj c.obj⟩ₑ) :=
  .cons (alS χ o a b c) (.one (aiS χ o a b c))
abbrev dnS (χ : Compare T (tensor M) F) (o : Omega χ A.fam) :
    Over (fz χ (fz χ a b) c) (fz χ (fz χ a b) c)
      (ai A a.obj b.obj c.obj ∷ ⟨al A a.obj b.obj c.obj⟩ₑ) :=
  .cons (aiS χ o a b c) (.one (alS χ o a b c))
theorem upS_flat (o : Omega χ A.fam) : Flat (upS a b c χ o).sh (idle (fz χ a (fz χ b c)))
    (co A a.obj b.obj c.obj) := co_flat a b c
theorem upS_flat' (o : Omega χ A.fam) : Flat (idle (fz χ a (fz χ b c))) (upS a b c χ o).sh
    (co' A a.obj b.obj c.obj) := co'_flat a b c
theorem dnS_flat (o : Omega χ A.fam) : Flat (idle (fz χ (fz χ a b) c)) (dnS a b c χ o).sh
    (un A a.obj b.obj c.obj) := un_flat a b c
theorem dnS_flat' (o : Omega χ A.fam) : Flat (dnS a b c χ o).sh (idle (fz χ (fz χ a b) c))
    (un' A a.obj b.obj c.obj) := un'_flat a b c

include L
theorem ma₁_flat :
    Rep₀ (.cons (alS χ o a b (fz χ c d)) (.cons (alS χ o (fz χ a b) c d)
        (.one (underR χ (aiS χ o a b c) d))))
      (.cons (underL χ a (alS χ o b c d)) (.one (alS χ o a (fz χ b c) d)))
      (ma₁ π a.obj b.obj c.obj d.obj) :=
  ((pe'_flat L a b c d).before (.one (underR χ (aiS χ o a b c) d))).then
    ((delR_flat (alS χ o a (fz χ b c) d) (counitTenR_flat χ (upS_flat a b c o) d)).after
      (underL χ a (alS χ o b c d)))
theorem ma₂_flat :
    Rep₀ (.cons (alS χ o a (fz χ b c) d) (.one (underR χ (alS χ o a b c) d)))
      (.cons (underL χ a (aiS χ o b c d)) (.cons (alS χ o a b (fz χ c d))
        (.one (alS χ o (fz χ a b) c d))))
      (ma₂ π a.obj b.obj c.obj d.obj) :=
  ((insL_flat (alS χ o a (fz χ b c) d) (unitTenL_flat χ a (dnS_flat b c d o))).before
    (.one (underR χ (alS χ o a b c) d))).then
      ((pe_flat L a b c d).after (underL χ a (aiS χ o b c d)))
theorem ma₃_flat :
    Rep₀ (.cons (alS χ o (fz χ a b) c d) (.one (underR χ (aiS χ o a b c) d)))
      (.cons (aiS χ o a b (fz χ c d)) (.cons (underL χ a (alS χ o b c d))
        (.one (alS χ o a (fz χ b c) d))))
      (ma₃ π a.obj b.obj c.obj d.obj) :=
  ((insL_flat (alS χ o (fz χ a b) c d) (dnS_flat a b (fz χ c d) o)).before
    (.one (underR χ (aiS χ o a b c) d))).then
      ((ma₁_flat L a b c d).after (aiS χ o a b (fz χ c d)))
theorem ma₄_flat :
    Rep₀ (.cons (alS χ o a (fz χ b c) d) (.cons (underR χ (alS χ o a b c) d)
        (.one (aiS χ o (fz χ a b) c d))))
      (.cons (underL χ a (aiS χ o b c d)) (.one (alS χ o a b (fz χ c d))))
      (ma₄ π a.obj b.obj c.obj d.obj) :=
  ((ma₂_flat L a b c d).before (.one (aiS χ o (fz χ a b) c d))).then
    ((delR_flat (alS χ o a b (fz χ c d)) (upS_flat (fz χ a b) c d o)).after
      (underL χ a (aiS χ o b c d)))
theorem ma₅_flat :
    Rep₀ (.cons (underR χ (alS χ o a b c) d) (.one (aiS χ o (fz χ a b) c d)))
      (.cons (aiS χ o a (fz χ b c) d) (.cons (underL χ a (aiS χ o b c d))
        (.one (alS χ o a b (fz χ c d)))))
      (ma₅ π a.obj b.obj c.obj d.obj) :=
  ((insL_flat (underR χ (alS χ o a b c) d) (dnS_flat a (fz χ b c) d o)).before
    (.one (aiS χ o (fz χ a b) c d))).then
      ((ma₄_flat L a b c d).after (aiS χ o a (fz χ b c) d))
theorem ma₆_flat :
    Rep₀ (.cons (alS χ o (fz χ a b) c d) (.cons (underR χ (aiS χ o a b c) d)
        (.one (aiS χ o a (fz χ b c) d))))
      (.cons (aiS χ o a b (fz χ c d)) (.one (underL χ a (alS χ o b c d))))
      (ma₆ π a.obj b.obj c.obj d.obj) :=
  ((ma₃_flat L a b c d).before (.one (aiS χ o a (fz χ b c) d))).then
    ((delR_flat (underL χ a (alS χ o b c d)) (upS_flat a (fz χ b c) d o)).after
      (aiS χ o a b (fz χ c d)))
theorem ma₇_flat :
    Rep₀ (.cons (alS χ o (fz χ a b) c d) (.cons (underR χ (aiS χ o a b c) d)
        (.cons (aiS χ o a (fz χ b c) d) (.one (underL χ a (aiS χ o b c d))))))
      (.one (aiS χ o a b (fz χ c d)))
      (ma₇ π a.obj b.obj c.obj d.obj) :=
  ((ma₆_flat L a b c d).before (.one (underL χ a (aiS χ o b c d)))).then
    (delR_flat (aiS χ o a b (fz χ c d)) (counitTenL_flat χ a (upS_flat b c d o)))
theorem ma₈_flat :
    Rep₀ (.cons (aiS χ o a b (fz χ c d)) (.one (underL χ a (alS χ o b c d))))
      (.cons (alS χ o (fz χ a b) c d) (.cons (underR χ (aiS χ o a b c) d)
        (.one (aiS χ o a (fz χ b c) d))))
      (ma₈ π a.obj b.obj c.obj d.obj) :=
  ((((insR_flat (underL χ a (alS χ o b c d)) (upS_flat' a (fz χ b c) d o)).after
      (aiS χ o a b (fz χ c d))).then
    ((((insR_flat (alS χ o a (fz χ b c) d) (unitTenR_flat χ (upS_flat' a b c o) d)).before
        (.one (aiS χ o a (fz χ b c) d))).after (underL χ a (alS χ o b c d))).after
          (aiS χ o a b (fz χ c d)))).then
    (((pe_flat L a b c d).before (.cons (underR χ (aiS χ o a b c) d)
        (.one (aiS χ o a (fz χ b c) d)))).after (aiS χ o a b (fz χ c d)))).then
    ((delL_flat (alS χ o (fz χ a b) c d) (dnS_flat' a b (fz χ c d) o)).before
      (.cons (underR χ (aiS χ o a b c) d) (.one (aiS χ o a (fz χ b c) d))))
theorem ma₉_flat :
    Rep₀ (.cons (aiS χ o a (fz χ b c) d) (.cons (underL χ a (aiS χ o b c d))
        (.one (alS χ o a b (fz χ c d)))))
      (.cons (underR χ (alS χ o a b c) d) (.one (aiS χ o (fz χ a b) c d)))
      (ma₉ π a.obj b.obj c.obj d.obj) :=
  ((((insR_flat (alS χ o a b (fz χ c d)) (upS_flat' (fz χ a b) c d o)).after
      (underL χ a (aiS χ o b c d))).after (aiS χ o a (fz χ b c) d)).then
    ((((pe'_flat L a b c d).before (.one (aiS χ o (fz χ a b) c d))).after
      (underL χ a (aiS χ o b c d))).after (aiS χ o a (fz χ b c) d)) |>.then
    (((delL_flat (alS χ o a (fz χ b c) d) (counitTenL_flat χ a (dnS_flat' b c d o))).before
      (.cons (underR χ (alS χ o a b c) d) (.one (aiS χ o (fz χ a b) c d)))).after
        (aiS χ o a (fz χ b c) d))).then
    ((delL_flat (underR χ (alS χ o a b c) d) (dnS_flat' a (fz χ b c) d o)).before
      (.one (aiS χ o (fz χ a b) c d)))
end TriDHTT.CransPowers.Adjoint.Transport.Weak
