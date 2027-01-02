import DrinfeldCenter

/-!
# The braiding cells of the centre

The braiding of `X = (a, P)` and `Y = (b, Q)` is the 1-cell `P.R b : a ⊗ b ⟶ b ⊗ a`. Its
modification at `y` is the composite

  `(Q y ⊗ a)(b ⊗ P y)(P b ⊗ y) ⇛ (Q y ⊗ a) P (b ⊗ y) ⇛ P (y ⊗ b) (a ⊗ Q y)
      ⇛ (y ⊗ P b)(P y ⊗ b)(a ⊗ Q y)`

of two hexagon cells of `P` and one naturality cell of `P` at the 1-cell `Q y`. This is the
Yang–Baxter cell, so that axiom B4 of `FullBraided` holds by construction. The content is
that these cells form a 1-cell of the centre, and that `cup`, `capInv`, `move` and `hex` are
2-cells of the centre.
-/
namespace TriDHTT.CransPowers.Adjoint.Drinfeld
open Bridge Transport Transport.Pasting Transport.NormCoh
open Transport.Raw (SetC Box V H L pack I inj pv ph pl vl)
open Ctx (arr)
set_option autoImplicit false

variable {M : GrayMonoid}

/-! ## Crossing a 1-cell `q : b ⊗ y ⟶ y ⊗ b`

The composite of the three cells only uses the half-braiding `P`. The 1-cell `Q y` enters
as an arbitrary 1-cell `q`. -/
section Cross
variable {a b y : M.Obj} (P : HalfBraiding M a)

/-- `(q ⊗ a)(b ⊗ P y)(P b ⊗ y)`. -/
abbrev crossSrc (q : M.Hom (M.tensor b y) (M.tensor y b)) :
    M.Hom (M.tensor a (M.tensor b y)) (M.tensor (M.tensor y b) a) :=
  M.comp₁ (M.whiskerR q a) (split P.R b y)
/-- `(y ⊗ P b)(P y ⊗ b)(a ⊗ q)`. -/
abbrev crossTgt (q : M.Hom (M.tensor b y) (M.tensor y b)) :
    M.Hom (M.tensor a (M.tensor b y)) (M.tensor (M.tensor y b) a) :=
  M.comp₁ (split P.R y b) (M.whiskerL a q)

def cross (q : M.Hom (M.tensor b y) (M.tensor y b)) : Iso (crossSrc P q) (crossTgt P q) :=
  tr (lay (M.whiskerR q a) (sy (P.hex b y)) (M.id₁ _) (by dpath_eq))
    (tr (lay (M.id₁ _) (sy (P.move q)) (M.id₁ _) (by dpath_eq))
      (tr (lay (M.id₁ _) (P.hex y b) (M.whiskerL a q) (by dpath_eq)) (eqI (by dpath_eq))))

theorem cross_nat2 {q q' : M.Hom (M.tensor b y) (M.tensor y b)} (θ : M.Hom2 q q') :
    M.vcomp (M.hcomp (M.id₂ (split P.R y b)) (M.whiskerL2 a θ)) (cross P q).hom =
      M.vcomp (cross P q').hom (M.hcomp (M.whiskerR2 θ a) (M.id₂ (split P.R b y))) := by
  dslide [P.nat2T θ] using cross, tr, lay, eqI, mkI, sy

/-- Naturality of `cross` in the object `y`. -/
theorem cross_nat {y' : M.Obj} (v : M.Hom y y') {q : M.Hom (M.tensor b y) (M.tensor y b)}
    {q' : M.Hom (M.tensor b y') (M.tensor y' b)}
    (θ : M.Hom2 (M.comp₁ q' (M.whiskerL b v)) (M.comp₁ (M.whiskerR v b) q)) :
    V (H (H (pack (M.inter v (P.R b))) (I (M.whiskerR (P.R y) b))) (I (M.whiskerL a q)))
      (V (H (I (M.whiskerR v (M.tensor b a))) (pack (A := M) (cross P q).hom))
        (V (H (pack (M.whiskerR2 θ a)) (I (split P.R b y)))
          (V (H (I (M.whiskerR q' a)) (H (pack (M.whiskerL2 b (P.move v).hom)) (I (M.whiskerR (P.R b) y))))
            (H (I (M.whiskerR q' a)) (H (I (M.whiskerL b (P.R y'))) (pack (M.inter (P.R b) v))))))) =
    V (H (I (M.whiskerL y' (P.R b))) (H (pack (M.whiskerR2 (P.move v).hom b)) (I (M.whiskerL a q))))
      (V (H (I (M.whiskerL y' (P.R b))) (H (I (M.whiskerR (P.R y') b)) (pack (M.whiskerL2 a θ))))
        (H (pack (cross P q').hom) (I (M.whiskerL a (M.whiskerL b v))))) := by
  dslide [P.nat₁T v b, P.nat₂T b v, P.nat2T θ] using cross, tr, lay, eqI, mkI, sy

/-- The 1-cell `b ⊗ y ⊗ z ⟶ y ⊗ b ⊗ z ⟶ y ⊗ z ⊗ b`. -/
abbrev crossTwo {z : M.Obj} (q : M.Hom (M.tensor b y) (M.tensor y b))
    (r : M.Hom (M.tensor b z) (M.tensor z b)) :
    M.Hom (M.tensor b (M.tensor y z)) (M.tensor (M.tensor y z) b) :=
  M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y z b).symm)
    (M.comp₁ (M.whiskerL y r)
      (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y b z))
        (M.comp₁ (M.whiskerR q z) (M.eqToHom₁ (M.G.assoc₁ b y z).symm))))

/-- `cross` at a tensor product of objects. -/
theorem cross_tens {z : M.Obj} (q : M.Hom (M.tensor b y) (M.tensor y b))
    (r : M.Hom (M.tensor b z) (M.tensor z b)) :
    V (H (I (M.whiskerL (M.tensor y z) (P.R b)))
        (H (pack (M.whiskerR2 (P.hex y z).hom b)) (I (M.whiskerL a (crossTwo q r)))))
      (pack (A := M) (cross P (crossTwo q r)).hom) =
    V (H (I (M.whiskerL y (M.whiskerL z (P.R b)))) (H (I (M.whiskerL y (M.whiskerR (P.R z) b)))
        (H (pack (M.interInv (P.R y) r)) (I (M.whiskerL a (M.whiskerR q z))))))
      (V (H (H (pack (M.whiskerL2 y (cross P r).hom)) (I (M.whiskerR (M.whiskerR (P.R y) b) z)))
          (I (M.whiskerR (M.whiskerL a q) z)))
        (V (H (I (M.whiskerL y (M.whiskerR r a))) (H (I (M.whiskerL y (M.whiskerL b (P.R z))))
            (pack (M.whiskerR2 (cross P q).hom z))))
          (V (H (I (M.whiskerL y (M.whiskerR r a)))
              (H (H (pack (M.inter q (P.R z))) (I (M.whiskerL b (M.whiskerR (P.R y) z))))
                (I (M.whiskerR (P.R b) (M.tensor y z)))))
            (H (I (M.whiskerR (crossTwo q r) a))
              (H (pack (M.whiskerL2 b (P.hex y z).hom)) (I (M.whiskerR (P.R b) (M.tensor y z)))))))) := by
  dslide [P.assocT y z b, P.assocT y b z, P.assocT b y z, P.nat₁T q z, P.nat₂T y r]
    using cross, tr, lay, eqI, mkI, sy

end Cross
/-- The modification of the braiding. -/
def braidCell (X Y : Obj M) (y : M.Obj) :
    Iso (M.comp₁ ((tensObj Y X).half.R y) (M.whiskerR (X.half.R Y.obj) y))
      (M.comp₁ (M.whiskerL y (X.half.R Y.obj)) ((tensObj X Y).half.R y)) :=
  tr (lay (M.eqToHom₁ (M.G.assoc₁ y Y.obj X.obj)) (cross X.half (Y.half.R y))
      (M.eqToHom₁ (M.G.assoc₁ X.obj Y.obj y)) (by dpath_eq using tensObj, Ten.half, Ten.R))
    (eqI (by dpath_eq using tensObj, Ten.half, Ten.R))

/-- **The braiding of the centre.** -/
def braid (X Y : Obj M) : Mor (tensObj X Y) (tensObj Y X) where
  hom := X.half.R Y.obj
  cell := braidCell X Y
  nat {y y'} v := by
    dslide [cross_nat X.half v (Y.half.move v).hom]
      using braidCell, tensObj, Ten.half, Ten.R, Ten.move, tr, lay, eqI, mkI, oL, oR
  tens y z := by
    dslide [cross_nat2 X.half (Y.half.hex y z).hom, cross_tens X.half (Y.half.R y) (Y.half.R z)]
      using braidCell, tensObj, Ten.half, Ten.R, Ten.hex, tr, lay, eqI, mkI, oL, oR, it

/-! ## Adjoint inverses

If a 1-cell of `M` that underlies a 1-cell `f` of the centre has an adjoint inverse `g` in
`M`, then `g` also underlies a 1-cell of the centre, and the unit and the counit are 2-cells
of the centre. The modification of `g` is the mate of the inverse of that of `f`. -/
section Mate
variable {X Y : Obj M} (f : Mor X Y) (g : M.Hom Y.obj X.obj)
  (u : Iso (M.id₁ X.obj) (M.comp₁ g f.hom)) (c : Iso (M.id₁ Y.obj) (M.comp₁ f.hom g))

/-- `X y (g ⊗ y) ⇛ (y ⊗ g)(y ⊗ f) X y (g ⊗ y) ⇛ (y ⊗ g) Y y (f ⊗ y)(g ⊗ y) ⇛ (y ⊗ g) Y y`. -/
def mateCell (y : M.Obj) : Iso (M.comp₁ (X.half.R y) (M.whiskerR g y))
    (M.comp₁ (M.whiskerL y g) (Y.half.R y)) :=
  tr (lay (M.id₁ _) (oL y u) (M.comp₁ (X.half.R y) (M.whiskerR g y)) (by dpath_eq))
    (tr (lay (M.whiskerL y g) (sy (f.cell y)) (M.whiskerR g y) (by dpath_eq))
      (tr (lay (M.comp₁ (M.whiskerL y g) (Y.half.R y)) (oR (sy c) y) (M.id₁ _) (by dpath_eq))
        (eqI (by dpath_eq))))

/-- The triangle used to cancel `c` against `u`. -/
def Tri : Prop := M.vcomp (M.hcomp c.inv (M.id₂ f.hom)) (M.vcomp
    (M.eqToHom₂ (M.hom2Cat.assoc₁ f.hom g f.hom).symm) (M.hcomp (M.id₂ f.hom) u.hom)) =
  M.eqToHom₂ ((M.hom2Cat.comp₁_id f.hom).trans (M.hom2Cat.id_comp₁ f.hom).symm)

theorem tri_of_zigzag (h : Zigzag M f.hom g (toK u) (toK c)) : Tri f g u c := by
  have k : M.hcomp c.hom (M.id₂ f.hom) =
    M.vcomp (M.eqToHom₂ (M.hom2Cat.assoc₁ f.hom g f.hom).symm)
      (M.vcomp (M.hcomp (M.id₂ f.hom) u.hom)
        (M.eqToHom₂ ((M.hom2Cat.id_comp₁ f.hom).trans (M.hom2Cat.comp₁_id f.hom).symm))) := h
  unfold Tri
  dslide [k]

variable (t : Tri f g u c)

/-- The adjoint inverse of a 1-cell of the centre. -/
def mate : Mor Y X where
  hom := g
  cell := mateCell f g u c
  nat {y y'} v := by
    dslide [f.natT v, inter_nat (M.id₂ v) u.hom, inter_nat (M.id₂ v) c.hom, inter_nat u.hom (M.id₂ v), inter_nat c.hom (M.id₂ v)]
      using mateCell, tr, lay, eqI, mkI, oL, oR, sy
  tens y z := by
    have t' := t
    unfold Tri at t'
    dslide [f.tensT y z, t'] using mateCell, tr, lay, eqI, mkI, oL, oR, sy

theorem mate_unit : Fits (Mor.one X) ((mate f g u c t).comp f) u.hom := by
  intro y
  have t' := t
  unfold Tri at t'
  dslide [t'] using mate, mateCell, Mor.comp, Mor.one, tr, lay, eqI, mkI, oL, oR, sy

theorem mate_counit : Fits (Mor.one Y) (f.comp (mate f g u c t)) c.hom := by
  intro y
  have t' := t
  unfold Tri at t'
  dslide [t'] using mate, mateCell, Mor.comp, Mor.one, tr, lay, eqI, mkI, oL, oR, sy
end Mate

/-! ## The inverse braiding -/
section Inverse
variable (X Y : Obj M)

theorem braid_tri : Tri (braid X Y) (X.half.S Y.obj) (ofK (X.half.cup Y.obj))
    (ofK (X.half.capInv Y.obj)) := tri_of_zigzag _ _ _ _ (X.half.triangleR Y.obj)

/-- The adjoint inverse of the braiding. -/
def braidInv : Mor (tensObj Y X) (tensObj X Y) := mate (braid X Y) _ _ _ (braid_tri X Y)

def braidCup : Two (Mor.one (tensObj X Y)) ((braidInv X Y).comp (braid X Y)) :=
  ⟨(X.half.cup Y.obj).hom, mate_unit _ _ _ _ (braid_tri X Y)⟩
def braidCup' : Two ((braidInv X Y).comp (braid X Y)) (Mor.one (tensObj X Y)) :=
  ⟨(X.half.cup Y.obj).inv, Two.fits_inv (braidCup X Y) _ (X.half.cup Y.obj).inv_hom
    (X.half.cup Y.obj).hom_inv⟩
def braidCap : Two (Mor.one (tensObj Y X)) ((braid X Y).comp (braidInv X Y)) :=
  ⟨(X.half.capInv Y.obj).hom, mate_counit _ _ _ _ (braid_tri X Y)⟩
def braidCap' : Two ((braid X Y).comp (braidInv X Y)) (Mor.one (tensObj Y X)) :=
  ⟨(X.half.capInv Y.obj).inv, Two.fits_inv (braidCap X Y) _ (X.half.capInv Y.obj).inv_hom
    (X.half.capInv Y.obj).hom_inv⟩
end Inverse

/-! ## Naturality cells of the braiding -/
section Moves
variable {X X' Y Y' : Obj M}

/-- Naturality in the first variable is the modification of the 1-cell. -/
def braidMove₁ (u : Mor X X') (Y : Obj M) :
    Two ((braid X' Y).comp (u.right Y)) ((u.left Y).comp (braid X Y)) :=
  ⟨(u.cell Y.obj).hom, fun z => by
    dslide [u.natT (Y.half.R z), u.tensT Y.obj z, u.tensT z Y.obj]
      using braid, braidCell, cross, Mor.comp, Mor.left, Mor.right, tensObj, Ten.half, Ten.R,
        tr, lay, eqI, mkI, oL, oR, it, sy⟩
def braidMove₁' (u : Mor X X') (Y : Obj M) :
    Two ((u.left Y).comp (braid X Y)) ((braid X' Y).comp (u.right Y)) :=
  ⟨(u.cell Y.obj).inv, Two.fits_inv (braidMove₁ u Y) _ (u.cell Y.obj).inv_hom (u.cell Y.obj).hom_inv⟩

/-- Naturality in the second variable is the naturality cell of the half-braiding. -/
def braidMove₂ (X : Obj M) (v : Mor Y Y') :
    Two ((braid X Y').comp (v.left X)) ((v.right X).comp (braid X Y)) :=
  ⟨(X.half.move v.hom).hom, fun z => by
    dslide [X.half.nat₁T v.hom z, X.half.nat₂T z v.hom, X.half.nat2T (v.cell z).hom]
      using braid, braidCell, cross, Mor.comp, Mor.left, Mor.right, tensObj, Ten.half, Ten.R,
        tr, lay, eqI, mkI, oL, oR, it, sy⟩
def braidMove₂' (X : Obj M) (v : Mor Y Y') :
    Two ((v.right X).comp (braid X Y)) ((braid X Y').comp (v.left X)) :=
  ⟨(X.half.move v.hom).inv, Two.fits_inv (braidMove₂ X v) _ (X.half.move v.hom).inv_hom
    (X.half.move v.hom).hom_inv⟩
end Moves

/-! ## Hexagons -/
section Hexagons
variable {X Y Z : Obj M}

/-- The 1-cell of the centre given by an equation of objects. -/
def castMor (h : X = Y) : Mor X Y := (coreCat M).eqToHom₁ h

theorem castMor_hom (h : X = Y) : (castMor h).hom = M.eqToHom₁ (congrArg Obj.obj h) := cast_hom h
theorem arr_castMor (h : X = Y) : arr (castMor h).hom = arr (M.id₁ X.obj) :=
  (congrArg arr (castMor_hom h)).trans (Ctx.arr_cast _)
theorem W_castMor (l : Ctx M) (h : X = Y) (y : M.Obj) (r : Ctx M) :
    W l (pack (A := M) ((castMor h).cell y).hom) r = J (l ⋄ arr (X.half.R y) ⋄ r) := by
  exact (W_congr l r (cast_cell h y)).trans (W_id l _ r)

variable (X Y Z)

/-- `splitFirst` for the braiding of the centre. -/
abbrev braidFirst : Mor (tensObj (tensObj X Y) Z) (tensObj Z (tensObj X Y)) :=
  (castMor (tens_assoc Z X Y)).comp (((braid X Z).right Y).comp
    ((castMor (tens_assoc X Z Y).symm).comp (((braid Y Z).left X).comp (castMor (tens_assoc X Y Z)))))
/-- `splitSecond` for the braiding of the centre. -/
abbrev braidSecond : Mor (tensObj X (tensObj Y Z)) (tensObj (tensObj Y Z) X) :=
  (castMor (tens_assoc Y Z X).symm).comp (((braid X Z).left Y).comp
    ((castMor (tens_assoc Y X Z)).comp (((braid X Y).right Z).comp (castMor (tens_assoc X Y Z).symm))))

/-- The first hexagon of the centre is strict. -/
theorem braid_first : braid (tensObj X Y) Z = braidFirst X Y Z := by
  refine Mor.ext_pack ?_ fun y => ?_
  · dpath_eq using braid, tensObj, Ten.half, Ten.R, Mor.comp, Mor.left, Mor.right, braidFirst, braidSecond
  · dslide using braid, braidCell, cross, Mor.comp, Mor.left, Mor.right, tensObj, Ten.half, Ten.R,
      Ten.move, Ten.hex, tr, lay, eqI, mkI, oL, oR, it, sy, W_castMor, braidFirst, braidSecond

/-- The boundary of the second hexagon in `M`. -/
theorem split_second : split X.half.R Y.obj Z.obj = (braidSecond X Y Z).hom := by
  dpath_eq using braid, tensObj, Mor.comp, Mor.left, Mor.right, braidFirst, braidSecond

/-- The second hexagon cell with the boundary of the centre. -/
def hexIso : Iso (X.half.R (M.tensor Y.obj Z.obj)) (braidSecond X Y Z).hom :=
  tr (X.half.hex Y.obj Z.obj) (eqI (split_second X Y Z))

def braidHex : Two (braid X (tensObj Y Z)) (braidSecond X Y Z) :=
  ⟨(hexIso X Y Z).hom,
    fits_of_pack (vl (split_second X Y Z) (X.half.hex Y.obj Z.obj).hom) fun w => by
    dslide [X.half.assocT w Y.obj Z.obj, X.half.assocT Y.obj w Z.obj, X.half.assocT Y.obj Z.obj w,
        X.half.nat₁T (Y.half.R w) Z.obj, X.half.nat₂T Y.obj (Z.half.R w)]
      using braid, braidCell, cross, Mor.comp, Mor.left, Mor.right, tensObj, Ten.half, Ten.R,
      tr, lay, eqI, mkI, oL, oR, it, sy, W_castMor, braidFirst, braidSecond⟩
end Hexagons

/-- The inverse of the second hexagon cell. -/
def braidHex' (X Y Z : Obj M) : Two (braidSecond X Y Z) (braid X (tensObj Y Z)) :=
  ⟨(hexIso X Y Z).inv, Two.fits_inv (braidHex X Y Z) _ (hexIso X Y Z).inv_hom (hexIso X Y Z).hom_inv⟩

/-! ## The braiding at the unit object -/
theorem braid_unitL (X : Obj M) : braid (unitObj M) X =
    castMor ((unit_tens X).trans (tens_unit X).symm) := by
  refine Mor.ext_pack (castMor_hom ((unit_tens X).trans (tens_unit X).symm)).symm fun y => ?_
  refine Eq.trans ?_ (cast_cell ((unit_tens X).trans (tens_unit X).symm) y).symm
  dslide using braid, braidCell, cross, tensObj, unitObj, Ten.half, Ten.R, One.half, One.R, One.hex,
    One.move, tr, lay, eqI, mkI, oL, oR, it, sy

theorem braid_unitR (X : Obj M) : braid X (unitObj M) =
    castMor ((tens_unit X).trans (unit_tens X).symm) := by
  refine Mor.ext_pack (X.half.R_unit.trans (castMor_hom ((tens_unit X).trans (unit_tens X).symm)).symm) fun y => ?_
  refine Eq.trans ?_ (cast_cell ((tens_unit X).trans (unit_tens X).symm) y).symm
  dslide using braid, braidCell, cross, tensObj, unitObj, Ten.half, Ten.R, One.half, One.R, One.hex,
    One.move, tr, lay, eqI, mkI, oL, oR, it, sy
end TriDHTT.CransPowers.Adjoint.Drinfeld
