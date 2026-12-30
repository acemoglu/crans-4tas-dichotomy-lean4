import WeakCrossing

/-!
# The strictification leg

A comparison `H` between braided Gray monoids has the cells `l`, `r` and `b` for one
variable at a time. They assemble to an adjoint equivalence `tensorLeg H` between the
tensors, and to an invertible modification `braidLeg H` between the braidings.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Compose
open Bridge Frames Pasting Replace Tracked
open Raw (SetC V H L pack I inj pv ph pl)
set_option autoImplicit false

section Tensor
variable {A D : Braided} (H : Comparison A D) {x x' x'' y y' y'' : A.Obj}

/-- `r` of a composite, as layers. -/
theorem r_comp (g : A.Hom x' x'') (f : A.Hom x x') (y : A.Obj) :
    V (pack (A := D.toGrayMonoid) (H.r (A.comp₁ g f) y).hom)
        (W (Ctx.arr (M := D.toGrayMonoid) (H.t x'' y))
          (pack (A := D.toGrayMonoid) (D.whiskerR2 (H.F.mapCompHom g f) (H.F.mapObj y))) Ctx.one) =
      V (W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapCompHom (A.whiskerR g y) (A.whiskerR f y)))
          (Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
        (V (W (Ctx.arr (M := D.toGrayMonoid) (H.F.mapHom (A.whiskerR g y)))
            (pack (A := D.toGrayMonoid) (H.r f y).hom) Ctx.one)
          (W Ctx.one (pack (A := D.toGrayMonoid) (H.r g y).hom)
            (Ctx.arr (M := D.toGrayMonoid) (D.whiskerR (H.F.mapHom f) (H.F.mapObj y))))) := by
  slide [H.compR g f y] using arr_mapAssoc, W_mapCast

/-- `l` of a composite, as layers. -/
theorem l_comp (x : A.Obj) (g : A.Hom y' y'') (f : A.Hom y y') :
    V (pack (A := D.toGrayMonoid) (H.l x (A.comp₁ g f)).hom)
        (W (Ctx.arr (M := D.toGrayMonoid) (H.t x y''))
          (pack (A := D.toGrayMonoid) (D.whiskerL2 (H.F.mapObj x) (H.F.mapCompHom g f))) Ctx.one) =
      V (W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapCompHom (A.whiskerL x g) (A.whiskerL x f)))
          (Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
        (V (W (Ctx.arr (M := D.toGrayMonoid) (H.F.mapHom (A.whiskerL x g)))
            (pack (A := D.toGrayMonoid) (H.l x f).hom) Ctx.one)
          (W Ctx.one (pack (A := D.toGrayMonoid) (H.l x g).hom)
            (Ctx.arr (M := D.toGrayMonoid) (D.whiskerL (H.F.mapObj x) (H.F.mapHom f))))) := by
  slide [H.compL x g f] using arr_mapAssoc, W_mapCast

/-- `r` of an identity, as layers. -/
theorem r_id (x y : A.Obj) :
    V (pack (A := D.toGrayMonoid) (H.r (A.id₁ x) y).hom)
        (W (Ctx.arr (M := D.toGrayMonoid) (H.t x y))
          (pack (A := D.toGrayMonoid) (D.whiskerR2 (H.F.mapIdHom x) (H.F.mapObj y))) Ctx.one) =
      W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapIdHom (A.tensor x y)))
          (Ctx.arr (M := D.toGrayMonoid) (H.t x y)) := by
  slide [H.idR x y] using arr_mapAssoc, W_mapCast

/-- `l` of an identity, as layers. -/
theorem l_id (x y : A.Obj) :
    V (pack (A := D.toGrayMonoid) (H.l x (A.id₁ y)).hom)
        (W (Ctx.arr (M := D.toGrayMonoid) (H.t x y))
          (pack (A := D.toGrayMonoid) (D.whiskerL2 (H.F.mapObj x) (H.F.mapIdHom y))) Ctx.one) =
      W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapIdHom (A.tensor x y)))
          (Ctx.arr (M := D.toGrayMonoid) (H.t x y)) := by
  slide [H.idL x y] using arr_mapAssoc, W_mapCast

/-- The interchange law of `l` and `r`, as layers. -/
theorem lr_inter (u : A.Hom x x') (v : A.Hom y y') :
    V (W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapHom2 (A.inter u v)))
          (Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
        (V (W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapCompHom (A.whiskerR u y') (A.whiskerL x v)))
            (Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
          (V (W (Ctx.arr (M := D.toGrayMonoid) (H.F.mapHom (A.whiskerR u y')))
              (pack (A := D.toGrayMonoid) (H.l x v).hom) Ctx.one)
            (W Ctx.one (pack (A := D.toGrayMonoid) (H.r u y').hom)
              (Ctx.arr (M := D.toGrayMonoid) (D.whiskerL (H.F.mapObj x) (H.F.mapHom v)))))) =
      V (W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapCompHom (A.whiskerL x' v) (A.whiskerR u y)))
          (Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
        (V (W (Ctx.arr (M := D.toGrayMonoid) (H.F.mapHom (A.whiskerL x' v)))
            (pack (A := D.toGrayMonoid) (H.r u y).hom) Ctx.one)
          (V (W Ctx.one (pack (A := D.toGrayMonoid) (H.l x' v).hom)
              (Ctx.arr (M := D.toGrayMonoid) (D.whiskerR (H.F.mapHom u) (H.F.mapObj y))))
            (W (Ctx.arr (M := D.toGrayMonoid) (H.t x' y'))
              (pack (A := D.toGrayMonoid) (D.inter (H.F.mapHom u) (H.F.mapHom v))) Ctx.one))) := by
  slide [H.swap u v]

/-- The compositor at two whiskered identities, as layers. -/
theorem unit_whisker (x y : A.Obj) :
    V (pack (A := D.toGrayMonoid) (H.F.mapCompHom (A.whiskerR (A.id₁ x) y) (A.whiskerL x (A.id₁ y))))
        (W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapIdHom (A.tensor x y)))
          (Ctx.arr (M := D.toGrayMonoid) (H.F.mapHom (A.whiskerL x (A.id₁ y))))) =
      J (Ctx.arr (M := D.toGrayMonoid) (H.F.mapHom (A.id₁ (A.tensor x y)))) := by
  have h := compositor_unitL (D := D.toGrayMonoid) H.F (A.whiskerL x (A.id₁ y))
  rw [compHom_congr (D := D.toGrayMonoid) H.F (homR_id x y) (rfl : A.whiskerL x (A.id₁ y) = _)]
  slide [h] using arr_mapL_id

/-- The identity law of the tensor cells, as layers. -/
theorem tensor_id (x y : A.Obj) :
    V (pack (A := D.toGrayMonoid) (pairSquare H (A.id₁ x) (A.id₁ y)).hom)
        (W (Ctx.arr (M := D.toGrayMonoid) (H.t x y))
          (pack (A := D.toGrayMonoid) (D.hcomp (D.whiskerR2 (H.F.mapIdHom x) (H.F.mapObj y))
            (D.whiskerL2 (H.F.mapObj x) (H.F.mapIdHom y)))) Ctx.one) =
      W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapIdHom (A.tensor x y)))
          (Ctx.arr (M := D.toGrayMonoid) (H.t x y)) := by
  refine Eq.trans (b := V (W Ctx.one (pack (A := D.toGrayMonoid)
        (H.F.mapCompHom (A.whiskerR (A.id₁ x) y) (A.whiskerL x (A.id₁ y))))
        (Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
      (V (W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapIdHom (A.tensor x y)))
          (Ctx.arr (M := D.toGrayMonoid) (H.F.mapHom (A.whiskerL x (A.id₁ y))) ⋄
            Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
        (V (pack (A := D.toGrayMonoid) (H.l x (A.id₁ y)).hom)
          (W (Ctx.arr (M := D.toGrayMonoid) (H.t x y))
            (pack (A := D.toGrayMonoid) (D.whiskerL2 (H.F.mapObj x) (H.F.mapIdHom y))) Ctx.one)))) ?_ ?_
  · slide_rw [r_id H x y] using pairSquare, Frames.paste, arr_mapL_id, arr_mapR_id
  · rw [l_id H x y]
    slide_rw [unit_whisker H x y] using arr_mapL_id, arr_mapR_id

/-- `r` of a composite, with the bracketing of a composite 1-cell. -/
theorem split_r (g : A.Hom x' x'') (f : A.Hom x x') (y : A.Obj) :
    V (pack (A := D.toGrayMonoid) (H.r (A.comp₁ g f) y).hom)
        (W (Ctx.arr (M := D.toGrayMonoid) (H.t x'' y))
          (pack (A := D.toGrayMonoid) (D.vcomp (D.whiskerR2 (H.F.mapCompHom g f) (H.F.mapObj y))
            (D.eqToHom₂ (homR_comp (M := D.toGrayMonoid) (H.F.mapHom g) (H.F.mapHom f) _).symm)))
          Ctx.one) =
      V (W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapCompHom (A.whiskerR g y) (A.whiskerR f y)))
          (Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
        (V (W (Ctx.arr (M := D.toGrayMonoid) (H.F.mapHom (A.whiskerR g y)))
            (pack (A := D.toGrayMonoid) (H.r f y).hom) Ctx.one)
          (W Ctx.one (pack (A := D.toGrayMonoid) (H.r g y).hom)
            (Ctx.arr (M := D.toGrayMonoid) (D.whiskerR (H.F.mapHom f) (H.F.mapObj y))))) := by
  rw [← r_comp H g f y, Raw.vr]

/-- `l` of a composite, with the bracketing of a composite 1-cell. -/
theorem split_l (x : A.Obj) (g : A.Hom y' y'') (f : A.Hom y y') :
    V (pack (A := D.toGrayMonoid) (H.l x (A.comp₁ g f)).hom)
        (W (Ctx.arr (M := D.toGrayMonoid) (H.t x y''))
          (pack (A := D.toGrayMonoid) (D.vcomp (D.whiskerL2 (H.F.mapObj x) (H.F.mapCompHom g f))
            (D.eqToHom₂ (homL_comp (M := D.toGrayMonoid) _ (H.F.mapHom g) (H.F.mapHom f)).symm)))
          Ctx.one) =
      V (W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapCompHom (A.whiskerL x g) (A.whiskerL x f)))
          (Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
        (V (W (Ctx.arr (M := D.toGrayMonoid) (H.F.mapHom (A.whiskerL x g)))
            (pack (A := D.toGrayMonoid) (H.l x f).hom) Ctx.one)
          (W Ctx.one (pack (A := D.toGrayMonoid) (H.l x g).hom)
            (Ctx.arr (M := D.toGrayMonoid) (D.whiskerL (H.F.mapObj x) (H.F.mapHom f))))) := by
  rw [← l_comp H x g f, Raw.vr]

/-- The six squares over a composable pair in both variables. -/
theorem tensor_grid (g : A.Hom x' x'') (f : A.Hom x x') (g' : A.Hom y' y'') (f' : A.Hom y y') :
    type_of% (grid (D := D.toGrayMonoid) (A := A.toGrayMonoid) H.F
      (homR_comp g f y'') (homL_comp x g' f')
      (H.l x f').hom (H.l x g').hom (H.l x' g').hom (H.r g y'').hom (H.r f y'').hom (H.r f y').hom
      (H.l x (A.comp₁ g' f')).hom (H.r (A.comp₁ g f) y'').hom _ _
      (A.interInv f g') (D.interInv (H.F.mapHom f) (H.F.mapHom g'))
      (split_l H x g' f') (split_r H g f y'')
      (solve (D := D.toGrayMonoid) (A := A.toGrayMonoid) H.F (H.l x g').hom (H.l x' g').hom
        (H.r f y'').hom (H.r f y').hom (interIso A.toGrayMonoid f g')
        (interIso D.toGrayMonoid (H.F.mapHom f) (H.F.mapHom g')) (lr_inter H f g'))) :=
  grid (D := D.toGrayMonoid) (A := A.toGrayMonoid) H.F
    (homR_comp g f y'') (homL_comp x g' f')
    (H.l x f').hom (H.l x g').hom (H.l x' g').hom (H.r g y'').hom (H.r f y'').hom (H.r f y').hom
    (H.l x (A.comp₁ g' f')).hom (H.r (A.comp₁ g f) y'').hom _ _
    (A.interInv f g') (D.interInv (H.F.mapHom f) (H.F.mapHom g'))
    (split_l H x g' f') (split_r H g f y'')
    (solve (D := D.toGrayMonoid) (A := A.toGrayMonoid) H.F (H.l x g').hom (H.l x' g').hom
      (H.r f y'').hom (H.r f y').hom (interIso A.toGrayMonoid f g')
      (interIso D.toGrayMonoid (H.F.mapHom f) (H.F.mapHom g')) (lr_inter H f g'))

/-- The composition law of the tensor cells, as layers. -/
theorem tensor_comp (g : A.Hom x' x'') (f : A.Hom x x') (g' : A.Hom y' y'') (f' : A.Hom y y') :
    V (pack (A := D.toGrayMonoid) (pairSquare H (A.comp₁ g f) (A.comp₁ g' f')).hom)
        (W (Ctx.arr (M := D.toGrayMonoid) (H.t x'' y''))
          (pack (A := D.toGrayMonoid) (D.vcomp
            (D.hcomp (D.whiskerR2 (H.F.mapCompHom g f) (H.F.mapObj y''))
              (D.whiskerL2 (H.F.mapObj x) (H.F.mapCompHom g' f')))
            (D.G.compMapCompHom (H.F.mapHom g) (H.F.mapHom f) (H.F.mapHom g') (H.F.mapHom f'))))
          Ctx.one) =
      V (W Ctx.one (pack (A := D.toGrayMonoid) (D.vcomp (H.F.mapHom2 (A.G.compMapCompHom g f g' f'))
            (H.F.mapCompHom (A.G.interSrc g g') (A.G.interSrc f f'))))
          (Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
        (V (W (Ctx.arr (M := D.toGrayMonoid) (H.F.mapHom (A.G.interSrc g g')))
            (pack (A := D.toGrayMonoid) (pairSquare H f f').hom) Ctx.one)
          (W Ctx.one (pack (A := D.toGrayMonoid) (pairSquare H g g').hom)
            (Ctx.arr (M := D.toGrayMonoid) (D.G.interSrc (H.F.mapHom f) (H.F.mapHom f'))))) := by
  slide [tensor_grid H g f g' f']
    using pairSquare, Frames.paste, arr_mapAssoc, arr_mapL_comp, arr_mapR_comp, W_mapV, W_mapCast

/-- The composition law of a pseudonatural transformation, read from layers. -/
theorem fromLayers {M : GrayMonoid} {a b c a' b' c' : M.Obj} {t : M.Hom a a'} {t' : M.Hom b b'}
    {t'' : M.Hom c c'} {f : M.Hom a b} {g : M.Hom b c} {k : M.Hom a c} {f' : M.Hom a' b'}
    {g' : M.Hom b' c'} {k' : M.Hom a' c'} {N : M.Hom2 (M.comp₁ t'' k) (M.comp₁ k' t)}
    {φ : M.Hom2 (M.comp₁ g f) k} {ψ : M.Hom2 (M.comp₁ g' f') k'}
    {P : M.Hom2 (M.comp₁ t' f) (M.comp₁ f' t)} {Q : M.Hom2 (M.comp₁ t'' g) (M.comp₁ g' t')}
    (h : V (pack (A := M) N) (W (Ctx.arr (M := M) t'') (pack (A := M) φ) Ctx.one) =
      V (W Ctx.one (pack (A := M) ψ) (Ctx.arr (M := M) t))
        (V (W (Ctx.arr (M := M) g') (pack (A := M) P) Ctx.one)
          (W Ctx.one (pack (A := M) Q) (Ctx.arr (M := M) f)))) :
    M.vcomp N (M.hcomp (M.id₂ t'') φ) =
      M.vcomp (M.hcomp ψ (M.id₂ t)) (M.vcomp (M.eqToHom₂ (M.hom2Cat.assoc₁ _ _ _).symm)
        (M.vcomp (M.hcomp (M.id₂ g') P) (M.vcomp (M.eqToHom₂ (M.hom2Cat.assoc₁ _ _ _))
          (M.vcomp (M.hcomp Q (M.id₂ f)) (M.eqToHom₂ (M.hom2Cat.assoc₁ _ _ _).symm))))) := by
  slide [h]

/-- The identity law of the tensor cells. -/
theorem tensorTrans_id (x y : A.Obj) :
    D.vcomp (D.hcomp (D.vcomp (H.F.mapHom2 (A.eqToHom₂ (A.G.compMap_id_eq (a := A.o) (b := A.o)
          (c := A.o) x y))) (H.F.mapIdHom (A.tensor x y))) (D.id₂ (H.t x y)))
        (D.vcomp (D.eqToHom₂ (D.hom2Cat.id_comp₁ (H.t x y)).symm)
          (D.eqToHom₂ (D.hom2Cat.comp₁_id (H.t x y)))) =
      D.vcomp (pairSquare H (A.id₁ x) (A.id₁ y)).hom (D.hcomp (D.id₂ (H.t x y))
        (D.vcomp (D.hcomp (D.whiskerR2 (H.F.mapIdHom x) _) (D.whiskerL2 _ (H.F.mapIdHom y)))
          (D.eqToHom₂ (D.G.compMap_id_eq (a := D.o) (b := D.o) (c := D.o) (H.F.mapObj x)
            (H.F.mapObj y))))) := by
  refine Eq.symm ?_
  slide_rw [tensor_id H x y] using arr_mapL_id, arr_mapR_id, W_mapCast

/-- The composition law of the tensor cells. -/
theorem tensorTrans_comp (g : A.Hom x' x'') (f : A.Hom x x') (g' : A.Hom y' y'')
    (f' : A.Hom y y') :
    D.vcomp (pairSquare H (A.comp₁ g f) (A.comp₁ g' f')).hom (D.hcomp (D.id₂ (H.t x'' y''))
        (D.vcomp (D.hcomp (D.whiskerR2 (H.F.mapCompHom g f) (H.F.mapObj y''))
              (D.whiskerL2 (H.F.mapObj x) (H.F.mapCompHom g' f')))
            (D.G.compMapCompHom (H.F.mapHom g) (H.F.mapHom f) (H.F.mapHom g') (H.F.mapHom f')))) =
      D.vcomp (D.hcomp (D.vcomp (H.F.mapHom2 (A.G.compMapCompHom g f g' f'))
            (H.F.mapCompHom (A.G.interSrc g g') (A.G.interSrc f f'))) (D.id₂ (H.t x y)))
        (D.vcomp (D.eqToHom₂ (D.hom2Cat.assoc₁ _ _ _).symm)
          (D.vcomp (D.hcomp (D.id₂ (H.F.mapHom (A.G.interSrc g g'))) (pairSquare H f f').hom)
            (D.vcomp (D.eqToHom₂ (D.hom2Cat.assoc₁ _ _ _))
              (D.vcomp (D.hcomp (pairSquare H g g').hom
                  (D.id₂ (D.G.interSrc (H.F.mapHom f) (H.F.mapHom f'))))
                (D.eqToHom₂ (D.hom2Cat.assoc₁ _ _ _).symm))))) := by
  exact fromLayers (tensor_comp H g f g' f')

/-- The tensor cells of a comparison as a pseudonatural transformation. -/
def tensorTrans : PseudonaturalTrans ((tensor D.toGrayMonoid).comp (H.F.prod H.F))
    (H.F.comp (tensor A.toGrayMonoid)) where
  app a := H.t a.1 a.2
  natHom f := (pairSquare H f.1 f.2).hom
  natInv f := (pairSquare H f.1 f.2).inv
  nat_inv_hom f := (pairSquare H f.1 f.2).inv_hom
  nat_hom_inv f := (pairSquare H f.1 f.2).hom_inv
  nat_naturality u := pairNatural H u.1 u.2
  nat_id a := tensorTrans_id H a.1 a.2
  nat_comp g f := tensorTrans_comp H g.1 f.1 g.2 f.2

/-- **The tensor comparison of the strictification leg.** -/
def tensorLeg : Compare (tensor A.toGrayMonoid) (tensor D.toGrayMonoid) H.F :=
  psNatAdjointEquivOfPointwise (tensorTrans H) (fun a => adjointify
    ⟨H.tInv a.1 a.2, H.tUnit a.1 a.2, H.tCounit a.1 a.2⟩)

/-- The braiding cells and `move₁`, as layers. -/
theorem b_first (u : A.Hom x x') (y : A.Obj) :
    V (W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapHom2 (A.move₁ u y).hom))
          (Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
        (V (W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapCompHom (A.R x' y) (A.whiskerR u y)))
            (Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
          (V (W (Ctx.arr (M := D.toGrayMonoid) (H.F.mapHom (A.R x' y)))
              (pack (A := D.toGrayMonoid) (H.r u y).hom) Ctx.one)
            (W Ctx.one (pack (A := D.toGrayMonoid) (H.b x' y).hom)
              (Ctx.arr (M := D.toGrayMonoid) (D.whiskerR (H.F.mapHom u) (H.F.mapObj y)))))) =
      V (W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapCompHom (A.whiskerL y u) (A.R x y)))
          (Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
        (V (W (Ctx.arr (M := D.toGrayMonoid) (H.F.mapHom (A.whiskerL y u)))
            (pack (A := D.toGrayMonoid) (H.b x y).hom) Ctx.one)
          (V (W Ctx.one (pack (A := D.toGrayMonoid) (H.l y u).hom)
              (Ctx.arr (M := D.toGrayMonoid) (D.R (H.F.mapObj x) (H.F.mapObj y))))
            (W (Ctx.arr (M := D.toGrayMonoid) (H.t y x'))
              (pack (A := D.toGrayMonoid) (D.move₁ (H.F.mapHom u) (H.F.mapObj y)).hom) Ctx.one))) := by
  slide [H.b_move₁ u y]

/-- The braiding cells and `move₂`, as layers. -/
theorem b_second (x : A.Obj) (v : A.Hom y y') :
    V (W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapHom2 (A.move₂ x v).hom))
          (Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
        (V (W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapCompHom (A.R x y') (A.whiskerL x v)))
            (Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
          (V (W (Ctx.arr (M := D.toGrayMonoid) (H.F.mapHom (A.R x y')))
              (pack (A := D.toGrayMonoid) (H.l x v).hom) Ctx.one)
            (W Ctx.one (pack (A := D.toGrayMonoid) (H.b x y').hom)
              (Ctx.arr (M := D.toGrayMonoid) (D.whiskerL (H.F.mapObj x) (H.F.mapHom v)))))) =
      V (W Ctx.one (pack (A := D.toGrayMonoid) (H.F.mapCompHom (A.whiskerR v x) (A.R x y)))
          (Ctx.arr (M := D.toGrayMonoid) (H.t x y)))
        (V (W (Ctx.arr (M := D.toGrayMonoid) (H.F.mapHom (A.whiskerR v x)))
            (pack (A := D.toGrayMonoid) (H.b x y).hom) Ctx.one)
          (V (W Ctx.one (pack (A := D.toGrayMonoid) (H.r v x).hom)
              (Ctx.arr (M := D.toGrayMonoid) (D.R (H.F.mapObj x) (H.F.mapObj y))))
            (W (Ctx.arr (M := D.toGrayMonoid) (H.t y' x))
              (pack (A := D.toGrayMonoid) (D.move₂ (H.F.mapObj x) (H.F.mapHom v)).hom) Ctx.one))) := by
  slide [H.b_move₂ x v]

/-- The braiding cells of a comparison against the full crossing cells. -/
theorem b_grid (u : A.Hom x x') (v : A.Hom y y') :
    type_of% (braid_grid (D := D.toGrayMonoid) (A := A.toGrayMonoid) H.F
      (A.inter u v) (A.move₂ x' v).hom (A.move₁ u y).hom
      (D.inter (H.F.mapHom u) (H.F.mapHom v)) (D.move₂ (H.F.mapObj x') (H.F.mapHom v)).hom
      (D.move₁ (H.F.mapHom u) (H.F.mapObj y)).hom
      (H.l x v).hom (H.r u y').hom (H.r u y).hom (H.l x' v).hom (H.l y u).hom (H.r v x').hom
      (H.b x y).hom (H.b x' y).hom (H.b x' y').hom
      (lr_inter H u v) (b_first H u y) (b_second H x' v)) :=
  braid_grid (D := D.toGrayMonoid) (A := A.toGrayMonoid) H.F
    (A.inter u v) (A.move₂ x' v).hom (A.move₁ u y).hom
    (D.inter (H.F.mapHom u) (H.F.mapHom v)) (D.move₂ (H.F.mapObj x') (H.F.mapHom v)).hom
    (D.move₁ (H.F.mapHom u) (H.F.mapObj y)).hom
    (H.l x v).hom (H.r u y').hom (H.r u y).hom (H.l x' v).hom (H.l y u).hom (H.r v x').hom
    (H.b x y).hom (H.b x' y).hom (H.b x' y').hom
    (lr_inter H u v) (b_first H u y) (b_second H x' v)

/-- The braiding cells are natural in both variables together. -/
theorem b_natural (u : A.Hom x x') (v : A.Hom y y') :
    D.vcomp (D.hcomp (D.id₂ (H.F.mapHom (A.G.interSrc v u))) (H.b x y).hom)
        (D.vcomp (D.eqToHom₂ (D.hom2Cat.assoc₁ _ _ _))
          (D.vcomp (D.hcomp (pairSquare H v u).hom (D.id₂ (D.R (H.F.mapObj x) (H.F.mapObj y))))
            (D.vcomp (D.eqToHom₂ (D.hom2Cat.assoc₁ _ _ _).symm)
              (D.vcomp (D.hcomp (D.id₂ (H.t y' x'))
                  (crossCell D (H.F.mapHom u) (H.F.mapHom v)).hom)
                (D.eqToHom₂ (D.hom2Cat.assoc₁ _ _ _)))))) =
      D.vcomp (D.vcomp (D.eqToHom₂ (D.hom2Cat.assoc₁ _ _ _))
          (D.vcomp (D.hcomp (D.vcomp (D.vcomp (H.F.mapCompInv (A.G.interSrc v u) (A.R x y))
                (H.F.mapHom2 (crossCell A u v).hom)) (H.F.mapCompHom (A.R x' y') (A.G.interSrc u v)))
              (D.id₂ (H.t x y)))
            (D.vcomp (D.eqToHom₂ (D.hom2Cat.assoc₁ _ _ _).symm)
              (D.vcomp (D.hcomp (D.id₂ (H.F.mapHom (A.R x' y'))) (pairSquare H u v).hom)
                (D.eqToHom₂ (D.hom2Cat.assoc₁ _ _ _))))))
        (D.hcomp (H.b x' y').hom (D.id₂ (D.G.interSrc (H.F.mapHom u) (H.F.mapHom v)))) := by
  slide [b_grid H u v]
    using crossCell, interIso, pairSquare, Frames.paste, arr_mapAssoc, W_mapV, W_mapCast

/-- **The braiding comparison of the strictification leg.** The cells `b` form one invertible
modification between the two braidings. -/
def braidLeg : Braiding (crossingOf A) (crossingOf D) (tensorLeg H) :=
  ofIso (fun a => H.b a.1 a.2) (fun f => b_natural H f.1 f.2)
end Tensor

#print axioms tensorLeg
#print axioms braidLeg
end TriDHTT.CransPowers.Adjoint.Transport.Compose
