import WeakTracked

/-!
# Images of cells of a Gray monoid

A pseudofunctor between Gray monoids sends the strict equations between 1-cells of the source
to strict equations between the image 1-cells. The compositors stay explicit.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Compose
open Bridge Frames Pasting Replace Tracked
open Raw (SetC V H L pack I inj pv ph pl)
set_option autoImplicit false

variable {D A : GrayMonoid} (F : Pseudofunctor A.homBicat D.homBicat) {x y z w : A.Obj}

/-! ### Rules for the image 1-cells -/
theorem arr_mapAssoc (h : A.Hom z w) (g : A.Hom y z) (f : A.Hom x y) :
    Ctx.arr (M := D) (F.mapHom (A.comp₁ (A.comp₁ h g) f)) =
      Ctx.arr (F.mapHom (A.comp₁ h (A.comp₁ g f))) :=
  congrArg (fun k => Ctx.arr (M := D) (F.mapHom k)) (A.hom2Cat.assoc₁ h g f)

theorem arr_mapL_id (a x : A.Obj) :
    Ctx.arr (M := D) (F.mapHom (A.whiskerL a (A.id₁ x))) =
      Ctx.arr (F.mapHom (A.id₁ (A.tensor a x))) :=
  congrArg (fun k => Ctx.arr (M := D) (F.mapHom k)) (homL_id a x)
theorem arr_mapR_id (x a : A.Obj) :
    Ctx.arr (M := D) (F.mapHom (A.whiskerR (A.id₁ x) a)) =
      Ctx.arr (F.mapHom (A.id₁ (A.tensor x a))) :=
  congrArg (fun k => Ctx.arr (M := D) (F.mapHom k)) (homR_id x a)
theorem arr_mapL_comp (a : A.Obj) (g : A.Hom y z) (f : A.Hom x y) :
    Ctx.arr (M := D) (F.mapHom (A.whiskerL a (A.comp₁ g f))) =
      Ctx.arr (F.mapHom (A.comp₁ (A.whiskerL a g) (A.whiskerL a f))) :=
  congrArg (fun k => Ctx.arr (M := D) (F.mapHom k)) (homL_comp a g f)
theorem arr_mapR_comp (g : A.Hom y z) (f : A.Hom x y) (a : A.Obj) :
    Ctx.arr (M := D) (F.mapHom (A.whiskerR (A.comp₁ g f) a)) =
      Ctx.arr (F.mapHom (A.comp₁ (A.whiskerR g a) (A.whiskerR f a))) :=
  congrArg (fun k => Ctx.arr (M := D) (F.mapHom k)) (homR_comp g f a)

theorem compHom_congr {p p' : A.Hom y z} {q q' : A.Hom x y} (h : p = p') (k : q = q') :
    pack (A := D) (F.mapCompHom p q) = pack (A := D) (F.mapCompHom p' q') := by cases h; cases k; rfl
theorem compInv_congr {p p' : A.Hom y z} {q q' : A.Hom x y} (h : p = p') (k : q = q') :
    pack (A := D) (F.mapCompInv p q) = pack (A := D) (F.mapCompInv p' q') := by cases h; cases k; rfl

section
variable {v : A.Obj} (a : A.Hom z w) (b : A.Hom y z) (c : A.Hom x y) (d : A.Hom v x)
theorem compHom_assocR : pack (A := D) (F.mapCompHom a (A.comp₁ (A.comp₁ b c) d)) =
    pack (A := D) (F.mapCompHom a (A.comp₁ b (A.comp₁ c d))) :=
  compHom_congr F rfl (A.hom2Cat.assoc₁ b c d)
theorem compHom_assocL : pack (A := D) (F.mapCompHom (A.comp₁ (A.comp₁ a b) c) d) =
    pack (A := D) (F.mapCompHom (A.comp₁ a (A.comp₁ b c)) d) :=
  compHom_congr F (A.hom2Cat.assoc₁ a b c) rfl
theorem compInv_assocR : pack (A := D) (F.mapCompInv a (A.comp₁ (A.comp₁ b c) d)) =
    pack (A := D) (F.mapCompInv a (A.comp₁ b (A.comp₁ c d))) :=
  compInv_congr F rfl (A.hom2Cat.assoc₁ b c d)
theorem compInv_assocL : pack (A := D) (F.mapCompInv (A.comp₁ (A.comp₁ a b) c) d) =
    pack (A := D) (F.mapCompInv (A.comp₁ a (A.comp₁ b c)) d) :=
  compInv_congr F (A.hom2Cat.assoc₁ a b c) rfl
end

/-! ### Rules for the image 2-cells -/
section
variable (l r : Ctx D) {f g k : A.Hom x y}

theorem W_mapV (b : A.Hom2 g k) (a : A.Hom2 f g) :
    W l (pack (A := D) (F.mapHom2 (A.vcomp b a))) r =
      V (W l (pack (A := D) (F.mapHom2 b)) r) (W l (pack (A := D) (F.mapHom2 a)) r) :=
  (congrArg (fun t => W l (pack (A := D) t) r) (F.map_vcomp b a)).trans
    (W_vcomp l (F.mapHom2 b) (F.mapHom2 a) r)

theorem W_mapId (f : A.Hom x y) :
    W l (pack (A := D) (F.mapHom2 (A.id₂ f))) r = J (l ⋄ Ctx.arr (M := D) (F.mapHom f) ⋄ r) :=
  (congrArg (fun t => W l (pack (A := D) t) r) (F.map_id₂ f)).trans (W_id l (F.mapHom f) r)

theorem W_mapCast (e : f = g) :
    W l (pack (A := D) (F.mapHom2 (A.eqToHom₂ e))) r = J (l ⋄ Ctx.arr (M := D) (F.mapHom f) ⋄ r) := by
  cases e; exact W_mapId F l r f

theorem W_mapH {p q : A.Hom y z} {f g : A.Hom x y} (b : A.Hom2 p q) (a : A.Hom2 f g) :
    W l (pack (A := D) (F.mapHom2 (A.hcomp b a))) r =
      V (W l (pack (A := D) (F.mapCompHom q g)) r)
        (V (W l (pack (A := D) (D.hcomp (F.mapHom2 b) (F.mapHom2 a))) r)
          (W l (pack (A := D) (F.mapCompInv p f)) r)) := by
  have h : F.mapHom2 (A.hcomp b a) = D.vcomp (F.mapCompHom q g)
      (D.vcomp (D.hcomp (F.mapHom2 b) (F.mapHom2 a)) (F.mapCompInv p f)) := by
    have k := congrArg (fun t => D.vcomp t (F.mapCompInv p f)) (F.mapComp_natural b a)
    exact (D.hom2Cat.vcomp_id _).symm.trans ((congrArg (D.vcomp _) (F.mapComp_hom_inv p f).symm).trans
      ((D.hom2Cat.vcomp_assoc _ _ _).symm.trans (k.trans (D.hom2Cat.vcomp_assoc _ _ _))))
  exact (congrArg (fun t => W l (pack (A := D) t) r) h).trans ((W_vcomp l _ _ r).trans
    (congrArg (V _) (W_vcomp l _ _ r)))
end

/-- Associativity of the compositor for a strict source, as layers. -/
theorem compositor_assoc (h : A.Hom z w) (g : A.Hom y z) (f : A.Hom x y) :
    V (pack (A := D) (F.mapCompHom (A.comp₁ h g) f))
        (W Ctx.one (pack (A := D) (F.mapCompHom h g)) (Ctx.arr (M := D) (F.mapHom f))) =
      V (pack (A := D) (F.mapCompHom h (A.comp₁ g f)))
        (W (Ctx.arr (M := D) (F.mapHom h)) (pack (A := D) (F.mapCompHom g f)) Ctx.one) := by
  slide [F.map_assoc h g f] using arr_mapAssoc, W_mapCast

/-- The left unit law of the compositor for a strict source, as layers. -/
theorem compositor_unitL (f : A.Hom x y) :
    V (pack (A := D) (F.mapCompHom (A.id₁ y) f))
        (W Ctx.one (pack (A := D) (F.mapIdHom y)) (Ctx.arr (M := D) (F.mapHom f))) =
      J (Ctx.arr (M := D) (F.mapHom f)) := by
  slide [F.map_leftUnitor f] using arr_mapAssoc, W_mapCast

/-- The right unit law of the compositor for a strict source, as layers. -/
theorem compositor_unitR (f : A.Hom x y) :
    V (pack (A := D) (F.mapCompHom f (A.id₁ x)))
        (W (Ctx.arr (M := D) (F.mapHom f)) (pack (A := D) (F.mapIdHom x)) Ctx.one) =
      J (Ctx.arr (M := D) (F.mapHom f)) := by
  slide [F.map_rightUnitor f] using arr_mapAssoc, W_mapCast

/-- The image of a 2-cell in the middle of four 1-cells. -/
theorem compositor_middle {v v' : A.Obj} (a : A.Hom z w) {c' : A.Hom v z} {b' : A.Hom y v}
    {b : A.Hom v' z} {c : A.Hom y v'} (d : A.Hom x y)
    (i : A.Hom2 (A.comp₁ c' b') (A.comp₁ b c)) :
    V (pack (A := D) (F.mapHom2 (A.hcomp (A.id₂ a) (A.hcomp i (A.id₂ d)))))
        (V (pack (A := D) (F.mapCompHom a (A.comp₁ c' (A.comp₁ b' d))))
          (V (W (Ctx.arr (M := D) (F.mapHom a)) (pack (A := D) (F.mapCompHom c' (A.comp₁ b' d))) Ctx.one)
            (W (Ctx.arr (M := D) (F.mapHom a) ⋄ Ctx.arr (M := D) (F.mapHom c'))
              (pack (A := D) (F.mapCompHom b' d)) Ctx.one))) =
      V (pack (A := D) (F.mapCompHom a (A.comp₁ b (A.comp₁ c d))))
        (V (W (Ctx.arr (M := D) (F.mapHom a)) (pack (A := D) (F.mapCompHom b (A.comp₁ c d))) Ctx.one)
          (V (W (Ctx.arr (M := D) (F.mapHom a) ⋄ Ctx.arr (M := D) (F.mapHom b))
              (pack (A := D) (F.mapCompHom c d)) Ctx.one)
            (V (W (Ctx.arr (M := D) (F.mapHom a)) (pack (A := D) (F.mapCompInv b c))
                (Ctx.arr (M := D) (F.mapHom d)))
              (V (W (Ctx.arr (M := D) (F.mapHom a)) (pack (A := D) (F.mapHom2 i))
                  (Ctx.arr (M := D) (F.mapHom d)))
                (W (Ctx.arr (M := D) (F.mapHom a)) (pack (A := D) (F.mapCompHom c' b'))
                  (Ctx.arr (M := D) (F.mapHom d))))))) := by
  slide_rw [(compositor_assoc F b c d).symm, (compositor_assoc F c' b' d).symm]
    using arr_mapAssoc, W_mapCast, W_mapId, W_mapH, compHom_assocR, compInv_assocR

section Grid
variable {D A : GrayMonoid} (F : Pseudofunctor A.homBicat D.homBicat)
variable {p₀ p₁ p₂ q₂ p₃ p₄ : A.Obj} {s₀ s₁ s₂ r₂ s₃ s₄ : D.Obj}
variable {a : A.Hom p₃ p₄} {b : A.Hom p₂ p₃} {c : A.Hom p₁ p₂} {d : A.Hom p₀ p₁}
variable {c' : A.Hom q₂ p₃} {b' : A.Hom p₁ q₂}
variable {α : D.Hom s₃ s₄} {β : D.Hom s₂ s₃} {γ : D.Hom s₁ s₂} {δ : D.Hom s₀ s₁}
variable {γ' : D.Hom r₂ s₃} {β' : D.Hom s₁ r₂}
variable {t₀ : D.Hom s₀ (F.mapObj p₀)} {t₁ : D.Hom s₁ (F.mapObj p₁)}
variable {t₂ : D.Hom s₂ (F.mapObj p₂)} {u₂ : D.Hom r₂ (F.mapObj q₂)}
variable {t₃ : D.Hom s₃ (F.mapObj p₃)} {t₄ : D.Hom s₄ (F.mapObj p₄)}
variable {αβ : D.Hom s₂ s₄} {γδ : D.Hom s₀ s₂} {ab : A.Hom p₂ p₄} {cd : A.Hom p₀ p₂}

/-- The image of a 2-cell in the middle of four 1-cells, bracketed in pairs. -/
theorem compositor_pairs (a : A.Hom p₃ p₄) {b : A.Hom p₂ p₃} {c : A.Hom p₁ p₂} (d : A.Hom p₀ p₁)
    {c' : A.Hom q₂ p₃} {b' : A.Hom p₁ q₂} (i : A.Hom2 (A.comp₁ c' b') (A.comp₁ b c)) :
    V (pack (A := D) (F.mapHom2 (A.hcomp (A.id₂ a) (A.hcomp i (A.id₂ d)))))
        (V (pack (A := D) (F.mapCompHom (A.comp₁ a c') (A.comp₁ b' d)))
          (V (W Ctx.one (pack (A := D) (F.mapCompHom a c'))
              (Ctx.arr (M := D) (F.mapHom (A.comp₁ b' d))))
            (W (Ctx.arr (M := D) (F.mapHom a) ⋄ Ctx.arr (M := D) (F.mapHom c'))
              (pack (A := D) (F.mapCompHom b' d)) Ctx.one))) =
      V (pack (A := D) (F.mapCompHom (A.comp₁ a b) (A.comp₁ c d)))
        (V (W Ctx.one (pack (A := D) (F.mapCompHom a b)) (Ctx.arr (M := D) (F.mapHom (A.comp₁ c d))))
          (V (W (Ctx.arr (M := D) (F.mapHom a) ⋄ Ctx.arr (M := D) (F.mapHom b))
              (pack (A := D) (F.mapCompHom c d)) Ctx.one)
            (V (W (Ctx.arr (M := D) (F.mapHom a)) (pack (A := D) (F.mapCompInv b c))
                (Ctx.arr (M := D) (F.mapHom d)))
              (V (W (Ctx.arr (M := D) (F.mapHom a)) (pack (A := D) (F.mapHom2 i))
                  (Ctx.arr (M := D) (F.mapHom d)))
                (W (Ctx.arr (M := D) (F.mapHom a)) (pack (A := D) (F.mapCompHom c' b'))
                  (Ctx.arr (M := D) (F.mapHom d))))))) := by
  slide_rw [compositor_assoc F a c' (A.comp₁ b' d), compositor_assoc F a b (A.comp₁ c d),
    compositor_middle F a d i] using arr_mapAssoc, compHom_assocR, compInv_assocR

/-- Six squares over a composable pair, in the order that passes `i` through the source. -/
theorem grid (eab : ab = A.comp₁ a b) (ecd : cd = A.comp₁ c d)
    (Ld : D.Hom2 (D.comp₁ t₁ δ) (D.comp₁ (F.mapHom d) t₀))
    (Lc : D.Hom2 (D.comp₁ t₂ γ) (D.comp₁ (F.mapHom c) t₁))
    (Lc' : D.Hom2 (D.comp₁ t₃ γ') (D.comp₁ (F.mapHom c') u₂))
    (Ra : D.Hom2 (D.comp₁ t₄ α) (D.comp₁ (F.mapHom a) t₃))
    (Rb : D.Hom2 (D.comp₁ t₃ β) (D.comp₁ (F.mapHom b) t₂))
    (Rb' : D.Hom2 (D.comp₁ u₂ β') (D.comp₁ (F.mapHom b') t₁))
    (Lcd : D.Hom2 (D.comp₁ t₂ γδ) (D.comp₁ (F.mapHom cd) t₀))
    (Rab : D.Hom2 (D.comp₁ t₄ αβ) (D.comp₁ (F.mapHom ab) t₂))
    (φ : D.Hom2 (D.comp₁ α β) αβ) (ψ : D.Hom2 (D.comp₁ γ δ) γδ)
    (i : A.Hom2 (A.comp₁ c' b') (A.comp₁ b c)) (j : D.Hom2 (D.comp₁ γ' β') (D.comp₁ β γ))
    (hL : V (pack (A := D) Lcd) (W (Ctx.arr (M := D) t₂) (pack (A := D) ψ) Ctx.one) =
      V (W Ctx.one (pack (A := D) (F.mapCompHom c d)) (Ctx.arr (M := D) t₀))
        (V (W (Ctx.arr (M := D) (F.mapHom c)) (pack (A := D) Ld) Ctx.one)
          (W Ctx.one (pack (A := D) Lc) (Ctx.arr (M := D) δ))))
    (hR : V (pack (A := D) Rab) (W (Ctx.arr (M := D) t₄) (pack (A := D) φ) Ctx.one) =
      V (W Ctx.one (pack (A := D) (F.mapCompHom a b)) (Ctx.arr (M := D) t₂))
        (V (W (Ctx.arr (M := D) (F.mapHom a)) (pack (A := D) Rb) Ctx.one)
          (W Ctx.one (pack (A := D) Ra) (Ctx.arr (M := D) β))))
    (hS : V (W (Ctx.arr (M := D) (F.mapHom b)) (pack (A := D) Lc) Ctx.one)
        (V (W Ctx.one (pack (A := D) Rb) (Ctx.arr (M := D) γ))
          (W (Ctx.arr (M := D) t₃) (pack (A := D) j) Ctx.one)) =
      V (W Ctx.one (pack (A := D) (F.mapCompInv b c)) (Ctx.arr (M := D) t₁))
        (V (W Ctx.one (pack (A := D) (F.mapHom2 i)) (Ctx.arr (M := D) t₁))
          (V (W Ctx.one (pack (A := D) (F.mapCompHom c' b')) (Ctx.arr (M := D) t₁))
            (V (W (Ctx.arr (M := D) (F.mapHom c')) (pack (A := D) Rb') Ctx.one)
              (W Ctx.one (pack (A := D) Lc') (Ctx.arr (M := D) β')))))) :
    V (W Ctx.one (pack (A := D) (F.mapCompHom ab cd)) (Ctx.arr (M := D) t₀))
        (V (W (Ctx.arr (M := D) (F.mapHom ab)) (pack (A := D) Lcd) Ctx.one)
          (V (W Ctx.one (pack (A := D) Rab) (Ctx.arr (M := D) γδ))
            (V (W (Ctx.arr (M := D) t₄) (pack (A := D) (D.hcomp φ ψ)) Ctx.one)
              (W (Ctx.arr (M := D) t₄ ⋄ Ctx.arr (M := D) α) (pack (A := D) j)
                (Ctx.arr (M := D) δ))))) =
      V (W Ctx.one (pack (A := D) (F.mapHom2 (A.hcomp (A.id₂ a) (A.hcomp i (A.id₂ d)))))
          (Ctx.arr (M := D) t₀))
        (V (W Ctx.one (pack (A := D) (F.mapCompHom (A.comp₁ a c') (A.comp₁ b' d)))
            (Ctx.arr (M := D) t₀))
          (V (W (Ctx.arr (M := D) (F.mapHom (A.comp₁ a c'))) (pack (A := D) (F.mapCompHom b' d))
              (Ctx.arr (M := D) t₀))
            (V (W (Ctx.arr (M := D) (F.mapHom (A.comp₁ a c')) ⋄ Ctx.arr (M := D) (F.mapHom b'))
                (pack (A := D) Ld) Ctx.one)
              (V (W (Ctx.arr (M := D) (F.mapHom (A.comp₁ a c'))) (pack (A := D) Rb')
                  (Ctx.arr (M := D) δ))
                (V (W Ctx.one (pack (A := D) (F.mapCompHom a c'))
                    (Ctx.arr (M := D) u₂ ⋄ Ctx.arr (M := D) β' ⋄ Ctx.arr (M := D) δ))
                  (V (W (Ctx.arr (M := D) (F.mapHom a)) (pack (A := D) Lc')
                      (Ctx.arr (M := D) β' ⋄ Ctx.arr (M := D) δ))
                    (W Ctx.one (pack (A := D) Ra) (Ctx.arr (M := D) γ' ⋄ Ctx.arr (M := D) β' ⋄
                      Ctx.arr (M := D) δ)))))))) := by
  subst eab ecd
  refine Eq.trans (b :=
      V (W Ctx.one (pack (A := D) (F.mapCompHom (A.comp₁ a b) (A.comp₁ c d))) (Ctx.arr (M := D) t₀))
        (V (W Ctx.one (pack (A := D) (F.mapCompHom a b))
            (Ctx.arr (M := D) (F.mapHom (A.comp₁ c d)) ⋄ Ctx.arr (M := D) t₀))
          (V (W (Ctx.arr (M := D) (F.mapHom a) ⋄ Ctx.arr (M := D) (F.mapHom b))
              (pack (A := D) (F.mapCompHom c d)) (Ctx.arr (M := D) t₀))
            (V (W (Ctx.arr (M := D) (F.mapHom a) ⋄ Ctx.arr (M := D) (F.mapHom b) ⋄
                Ctx.arr (M := D) (F.mapHom c)) (pack (A := D) Ld) Ctx.one)
              (V (W (Ctx.arr (M := D) (F.mapHom a) ⋄ Ctx.arr (M := D) (F.mapHom b))
                  (pack (A := D) Lc) (Ctx.arr (M := D) δ))
                (V (W (Ctx.arr (M := D) (F.mapHom a)) (pack (A := D) Rb)
                    (Ctx.arr (M := D) γ ⋄ Ctx.arr (M := D) δ))
                  (V (W (Ctx.arr (M := D) (F.mapHom a) ⋄ Ctx.arr (M := D) t₃) (pack (A := D) j)
                      (Ctx.arr (M := D) δ))
                    (W Ctx.one (pack (A := D) Ra) (Ctx.arr (M := D) γ' ⋄ Ctx.arr (M := D) β' ⋄
                      Ctx.arr (M := D) δ))))))))) ?_ ?_
  · slide_rw [hR, hL]
  · slide_rw [hS, compositor_pairs F a d i]

/-- Solve an interchange law for the inverse interchange cell of the target. -/
theorem solve
    (Lc : D.Hom2 (D.comp₁ t₂ γ) (D.comp₁ (F.mapHom c) t₁))
    (Lc' : D.Hom2 (D.comp₁ t₃ γ') (D.comp₁ (F.mapHom c') u₂))
    (Rb : D.Hom2 (D.comp₁ t₃ β) (D.comp₁ (F.mapHom b) t₂))
    (Rb' : D.Hom2 (D.comp₁ u₂ β') (D.comp₁ (F.mapHom b') t₁))
    (k : A.homBicat.Iso2 (A.comp₁ b c) (A.comp₁ c' b'))
    (m : D.homBicat.Iso2 (D.comp₁ β γ) (D.comp₁ γ' β'))
    (h : V (W Ctx.one (pack (A := D) (F.mapHom2 k.hom)) (Ctx.arr (M := D) t₁))
        (V (W Ctx.one (pack (A := D) (F.mapCompHom b c)) (Ctx.arr (M := D) t₁))
          (V (W (Ctx.arr (M := D) (F.mapHom b)) (pack (A := D) Lc) Ctx.one)
            (W Ctx.one (pack (A := D) Rb) (Ctx.arr (M := D) γ)))) =
      V (W Ctx.one (pack (A := D) (F.mapCompHom c' b')) (Ctx.arr (M := D) t₁))
        (V (W (Ctx.arr (M := D) (F.mapHom c')) (pack (A := D) Rb') Ctx.one)
          (V (W Ctx.one (pack (A := D) Lc') (Ctx.arr (M := D) β'))
            (W (Ctx.arr (M := D) t₃) (pack (A := D) m.hom) Ctx.one)))) :
    V (W (Ctx.arr (M := D) (F.mapHom b)) (pack (A := D) Lc) Ctx.one)
        (V (W Ctx.one (pack (A := D) Rb) (Ctx.arr (M := D) γ))
          (W (Ctx.arr (M := D) t₃) (pack (A := D) m.inv) Ctx.one)) =
      V (W Ctx.one (pack (A := D) (F.mapCompInv b c)) (Ctx.arr (M := D) t₁))
        (V (W Ctx.one (pack (A := D) (F.mapHom2 k.inv)) (Ctx.arr (M := D) t₁))
          (V (W Ctx.one (pack (A := D) (F.mapCompHom c' b')) (Ctx.arr (M := D) t₁))
            (V (W (Ctx.arr (M := D) (F.mapHom c')) (pack (A := D) Rb') Ctx.one)
              (W Ctx.one (pack (A := D) Lc') (Ctx.arr (M := D) β'))))) := by
  slide_rw [h]
end Grid

section BraidGrid
variable {D A : GrayMonoid} (F : Pseudofunctor A.homBicat D.homBicat)
variable {p₀ p₁ e₁ p₂ q₀ q₁ q₂ : A.Obj}
variable {d : A.Hom p₀ p₁} {c : A.Hom p₁ p₂} {e : A.Hom p₀ e₁} {k : A.Hom e₁ p₂}
variable {m : A.Hom q₀ q₁} {n : A.Hom q₁ q₂}
variable {R₀ : A.Hom p₀ q₀} {R₁ : A.Hom e₁ q₁} {R₂ : A.Hom p₂ q₂}

/-- Images of three 2-cells pasted along a braiding. -/
theorem compositor_braid (i : A.Hom2 (A.comp₁ c d) (A.comp₁ k e))
    (m₂ : A.Hom2 (A.comp₁ R₂ k) (A.comp₁ n R₁)) (m₁ : A.Hom2 (A.comp₁ R₁ e) (A.comp₁ m R₀)) :
    V (W Ctx.one (pack (A := D) (F.mapCompHom n m)) (Ctx.arr (M := D) (F.mapHom R₀)))
        (V (W (Ctx.arr (M := D) (F.mapHom n)) (pack (A := D) (F.mapCompInv m R₀)) Ctx.one)
          (V (W (Ctx.arr (M := D) (F.mapHom n)) (pack (A := D) (F.mapHom2 m₁)) Ctx.one)
            (V (W (Ctx.arr (M := D) (F.mapHom n)) (pack (A := D) (F.mapCompHom R₁ e)) Ctx.one)
              (V (W Ctx.one (pack (A := D) (F.mapCompInv n R₁)) (Ctx.arr (M := D) (F.mapHom e)))
                (V (W Ctx.one (pack (A := D) (F.mapHom2 m₂)) (Ctx.arr (M := D) (F.mapHom e)))
                  (V (W Ctx.one (pack (A := D) (F.mapCompHom R₂ k)) (Ctx.arr (M := D) (F.mapHom e)))
                    (V (W (Ctx.arr (M := D) (F.mapHom R₂)) (pack (A := D) (F.mapCompInv k e)) Ctx.one)
                      (V (W (Ctx.arr (M := D) (F.mapHom R₂)) (pack (A := D) (F.mapHom2 i)) Ctx.one)
                        (W (Ctx.arr (M := D) (F.mapHom R₂)) (pack (A := D) (F.mapCompHom c d))
                          Ctx.one))))))))) =
      V (pack (A := D) (F.mapCompInv (A.comp₁ n m) R₀))
        (V (pack (A := D) (F.mapHom2 (A.hcomp (A.id₂ n) m₁)))
          (V (pack (A := D) (F.mapHom2 (A.hcomp m₂ (A.id₂ e))))
            (V (pack (A := D) (F.mapHom2 (A.hcomp (A.id₂ R₂) i)))
              (V (pack (A := D) (F.mapCompHom R₂ (A.comp₁ c d)))
                (W (Ctx.arr (M := D) (F.mapHom R₂)) (pack (A := D) (F.mapCompHom c d)) Ctx.one))))) := by
  slide_rw [compositor_assoc F n m R₀, compositor_assoc F n R₁ e, compositor_assoc F R₂ k e]
    using arr_mapAssoc, W_mapId, W_mapH

variable {s₀ s₁ r₁ s₂ w₀ w₁ w₂ : D.Obj}
variable {δ : D.Hom s₀ s₁} {γ : D.Hom s₁ s₂} {ε : D.Hom s₀ r₁} {κ : D.Hom r₁ s₂}
variable {μ : D.Hom w₀ w₁} {ν : D.Hom w₁ w₂}
variable {ρ₀ : D.Hom s₀ w₀} {ρ₁ : D.Hom r₁ w₁} {ρ₂ : D.Hom s₂ w₂}
variable {t₀ : D.Hom s₀ (F.mapObj p₀)} {t₁ : D.Hom s₁ (F.mapObj p₁)}
variable {u₁ : D.Hom r₁ (F.mapObj e₁)} {t₂ : D.Hom s₂ (F.mapObj p₂)}
variable {z₀ : D.Hom w₀ (F.mapObj q₀)} {z₁ : D.Hom w₁ (F.mapObj q₁)}
variable {z₂ : D.Hom w₂ (F.mapObj q₂)}

/-- The braiding cells `B` slide along a pair of arrows, one arrow at a time. -/
theorem braid_grid
    (i : A.Hom2 (A.comp₁ c d) (A.comp₁ k e)) (m₂ : A.Hom2 (A.comp₁ R₂ k) (A.comp₁ n R₁))
    (m₁ : A.Hom2 (A.comp₁ R₁ e) (A.comp₁ m R₀))
    (j : D.Hom2 (D.comp₁ γ δ) (D.comp₁ κ ε)) (n₂ : D.Hom2 (D.comp₁ ρ₂ κ) (D.comp₁ ν ρ₁))
    (n₁ : D.Hom2 (D.comp₁ ρ₁ ε) (D.comp₁ μ ρ₀))
    (Ld : D.Hom2 (D.comp₁ t₁ δ) (D.comp₁ (F.mapHom d) t₀))
    (Rc : D.Hom2 (D.comp₁ t₂ γ) (D.comp₁ (F.mapHom c) t₁))
    (Re : D.Hom2 (D.comp₁ u₁ ε) (D.comp₁ (F.mapHom e) t₀))
    (Lk : D.Hom2 (D.comp₁ t₂ κ) (D.comp₁ (F.mapHom k) u₁))
    (Lm : D.Hom2 (D.comp₁ z₁ μ) (D.comp₁ (F.mapHom m) z₀))
    (Rn : D.Hom2 (D.comp₁ z₂ ν) (D.comp₁ (F.mapHom n) z₁))
    (B₀ : D.Hom2 (D.comp₁ z₀ ρ₀) (D.comp₁ (F.mapHom R₀) t₀))
    (B₁ : D.Hom2 (D.comp₁ z₁ ρ₁) (D.comp₁ (F.mapHom R₁) u₁))
    (B₂ : D.Hom2 (D.comp₁ z₂ ρ₂) (D.comp₁ (F.mapHom R₂) t₂))
    (hI : V (W Ctx.one (pack (A := D) (F.mapHom2 i)) (Ctx.arr (M := D) t₀))
        (V (W Ctx.one (pack (A := D) (F.mapCompHom c d)) (Ctx.arr (M := D) t₀))
          (V (W (Ctx.arr (M := D) (F.mapHom c)) (pack (A := D) Ld) Ctx.one)
            (W Ctx.one (pack (A := D) Rc) (Ctx.arr (M := D) δ)))) =
      V (W Ctx.one (pack (A := D) (F.mapCompHom k e)) (Ctx.arr (M := D) t₀))
        (V (W (Ctx.arr (M := D) (F.mapHom k)) (pack (A := D) Re) Ctx.one)
          (V (W Ctx.one (pack (A := D) Lk) (Ctx.arr (M := D) ε))
            (W (Ctx.arr (M := D) t₂) (pack (A := D) j) Ctx.one))))
    (h₁ : V (W Ctx.one (pack (A := D) (F.mapHom2 m₁)) (Ctx.arr (M := D) t₀))
        (V (W Ctx.one (pack (A := D) (F.mapCompHom R₁ e)) (Ctx.arr (M := D) t₀))
          (V (W (Ctx.arr (M := D) (F.mapHom R₁)) (pack (A := D) Re) Ctx.one)
            (W Ctx.one (pack (A := D) B₁) (Ctx.arr (M := D) ε)))) =
      V (W Ctx.one (pack (A := D) (F.mapCompHom m R₀)) (Ctx.arr (M := D) t₀))
        (V (W (Ctx.arr (M := D) (F.mapHom m)) (pack (A := D) B₀) Ctx.one)
          (V (W Ctx.one (pack (A := D) Lm) (Ctx.arr (M := D) ρ₀))
            (W (Ctx.arr (M := D) z₁) (pack (A := D) n₁) Ctx.one))))
    (h₂ : V (W Ctx.one (pack (A := D) (F.mapHom2 m₂)) (Ctx.arr (M := D) u₁))
        (V (W Ctx.one (pack (A := D) (F.mapCompHom R₂ k)) (Ctx.arr (M := D) u₁))
          (V (W (Ctx.arr (M := D) (F.mapHom R₂)) (pack (A := D) Lk) Ctx.one)
            (W Ctx.one (pack (A := D) B₂) (Ctx.arr (M := D) κ)))) =
      V (W Ctx.one (pack (A := D) (F.mapCompHom n R₁)) (Ctx.arr (M := D) u₁))
        (V (W (Ctx.arr (M := D) (F.mapHom n)) (pack (A := D) B₁) Ctx.one)
          (V (W Ctx.one (pack (A := D) Rn) (Ctx.arr (M := D) ρ₁))
            (W (Ctx.arr (M := D) z₂) (pack (A := D) n₂) Ctx.one)))) :
    V (W (Ctx.arr (M := D) (F.mapHom (A.comp₁ n m))) (pack (A := D) B₀) Ctx.one)
        (V (W Ctx.one (pack (A := D) (F.mapCompHom n m)) (Ctx.arr (M := D) z₀ ⋄ Ctx.arr (M := D) ρ₀))
          (V (W (Ctx.arr (M := D) (F.mapHom n)) (pack (A := D) Lm) (Ctx.arr (M := D) ρ₀))
            (V (W Ctx.one (pack (A := D) Rn) (Ctx.arr (M := D) μ ⋄ Ctx.arr (M := D) ρ₀))
              (V (W (Ctx.arr (M := D) z₂ ⋄ Ctx.arr (M := D) ν) (pack (A := D) n₁) Ctx.one)
                (V (W (Ctx.arr (M := D) z₂) (pack (A := D) n₂) (Ctx.arr (M := D) ε))
                  (W (Ctx.arr (M := D) z₂ ⋄ Ctx.arr (M := D) ρ₂) (pack (A := D) j) Ctx.one)))))) =
      V (W Ctx.one (pack (A := D) (F.mapCompInv (A.comp₁ n m) R₀)) (Ctx.arr (M := D) t₀))
        (V (W Ctx.one (pack (A := D) (F.mapHom2 (A.hcomp (A.id₂ n) m₁))) (Ctx.arr (M := D) t₀))
          (V (W Ctx.one (pack (A := D) (F.mapHom2 (A.hcomp m₂ (A.id₂ e)))) (Ctx.arr (M := D) t₀))
            (V (W Ctx.one (pack (A := D) (F.mapHom2 (A.hcomp (A.id₂ R₂) i))) (Ctx.arr (M := D) t₀))
              (V (W Ctx.one (pack (A := D) (F.mapCompHom R₂ (A.comp₁ c d))) (Ctx.arr (M := D) t₀))
                (V (W (Ctx.arr (M := D) (F.mapHom R₂)) (pack (A := D) (F.mapCompHom c d))
                    (Ctx.arr (M := D) t₀))
                  (V (W (Ctx.arr (M := D) (F.mapHom R₂) ⋄ Ctx.arr (M := D) (F.mapHom c))
                      (pack (A := D) Ld) Ctx.one)
                    (V (W (Ctx.arr (M := D) (F.mapHom R₂)) (pack (A := D) Rc) (Ctx.arr (M := D) δ))
                      (W Ctx.one (pack (A := D) B₂) (Ctx.arr (M := D) γ ⋄ Ctx.arr (M := D) δ))))))))) := by
  refine Eq.trans (b :=
      V (W Ctx.one (pack (A := D) (F.mapCompHom n m))
          (Ctx.arr (M := D) (F.mapHom R₀) ⋄ Ctx.arr (M := D) t₀))
        (V (W (Ctx.arr (M := D) (F.mapHom n) ⋄ Ctx.arr (M := D) (F.mapHom m))
            (pack (A := D) B₀) Ctx.one)
          (V (W (Ctx.arr (M := D) (F.mapHom n)) (pack (A := D) Lm) (Ctx.arr (M := D) ρ₀))
            (V (W (Ctx.arr (M := D) (F.mapHom n) ⋄ Ctx.arr (M := D) z₁) (pack (A := D) n₁) Ctx.one)
              (V (W Ctx.one (pack (A := D) Rn) (Ctx.arr (M := D) ρ₁ ⋄ Ctx.arr (M := D) ε))
                (V (W (Ctx.arr (M := D) z₂) (pack (A := D) n₂) (Ctx.arr (M := D) ε))
                  (W (Ctx.arr (M := D) z₂ ⋄ Ctx.arr (M := D) ρ₂) (pack (A := D) j) Ctx.one))))))) ?_ ?_
  · slide
  refine Eq.trans (b :=
      V (W Ctx.one (pack (A := D) (F.mapCompHom n m))
          (Ctx.arr (M := D) (F.mapHom R₀) ⋄ Ctx.arr (M := D) t₀))
        (V (W (Ctx.arr (M := D) (F.mapHom n)) (pack (A := D) (F.mapCompInv m R₀))
            (Ctx.arr (M := D) t₀))
          (V (W (Ctx.arr (M := D) (F.mapHom n)) (pack (A := D) (F.mapHom2 m₁)) (Ctx.arr (M := D) t₀))
            (V (W (Ctx.arr (M := D) (F.mapHom n)) (pack (A := D) (F.mapCompHom R₁ e))
                (Ctx.arr (M := D) t₀))
              (V (W Ctx.one (pack (A := D) (F.mapCompInv n R₁))
                  (Ctx.arr (M := D) (F.mapHom e) ⋄ Ctx.arr (M := D) t₀))
                (V (W Ctx.one (pack (A := D) (F.mapHom2 m₂))
                    (Ctx.arr (M := D) (F.mapHom e) ⋄ Ctx.arr (M := D) t₀))
                  (V (W Ctx.one (pack (A := D) (F.mapCompHom R₂ k))
                      (Ctx.arr (M := D) (F.mapHom e) ⋄ Ctx.arr (M := D) t₀))
                    (V (W (Ctx.arr (M := D) (F.mapHom R₂) ⋄ Ctx.arr (M := D) (F.mapHom k))
                        (pack (A := D) Re) Ctx.one)
                      (V (W (Ctx.arr (M := D) (F.mapHom R₂)) (pack (A := D) Lk) (Ctx.arr (M := D) ε))
                        (V (W (Ctx.arr (M := D) (F.mapHom R₂) ⋄ Ctx.arr (M := D) t₂)
                            (pack (A := D) j) Ctx.one)
                          (W Ctx.one (pack (A := D) B₂)
                            (Ctx.arr (M := D) γ ⋄ Ctx.arr (M := D) δ)))))))))))) ?_ ?_
  · slide_rw [h₁.symm, h₂.symm]
  slide_rw [hI.symm, compositor_braid F i m₂ m₁] using arr_mapAssoc
end BraidGrid
end TriDHTT.CransPowers.Adjoint.Transport.Compose
