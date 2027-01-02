import DrinfeldHalf

/-!
# The tensor product of half-braidings

For half-braidings `h` on `a` and `k` on `b` the object `a ⊗ b` carries

  `R y = (h.R y ⊗ b) ∘ (a ⊗ k.R y)`,

which is `splitFirst` for the two families. The hexagon cell contains one Gray
interchanger, as in axiom B3 (`hex_mixed`) of `FullBraided`.
-/
namespace TriDHTT.CransPowers.Adjoint.Drinfeld
open Bridge Transport Transport.Pasting Transport.NormCoh
open Transport.Raw (SetC Box V H L pack I inj pv ph pl)
open Ctx (arr)
set_option autoImplicit false

variable {M : GrayMonoid} {a b : M.Obj} (h : HalfBraiding M a) (k : HalfBraiding M b)

namespace Ten

/-- `a ⊗ b ⊗ y ⟶ a ⊗ y ⊗ b ⟶ y ⊗ a ⊗ b`. -/
def R (y : M.Obj) : M.Hom (M.tensor (M.tensor a b) y) (M.tensor y (M.tensor a b)) :=
  M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y a b))
    (M.comp₁ (M.whiskerR (h.R y) b)
      (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ a y b).symm)
        (M.comp₁ (M.whiskerL a (k.R y)) (M.eqToHom₁ (M.G.assoc₁ a b y)))))

def S (y : M.Obj) : M.Hom (M.tensor y (M.tensor a b)) (M.tensor (M.tensor a b) y) :=
  M.comp₁ (M.eqToHom₁ (M.G.assoc₁ a b y).symm)
    (M.comp₁ (M.whiskerL a (k.S y))
      (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ a y b))
        (M.comp₁ (M.whiskerR (h.S y) b) (M.eqToHom₁ (M.G.assoc₁ y a b).symm))))

def cup (y : M.Obj) :
    Iso (M.id₁ (M.tensor (M.tensor a b) y)) (M.comp₁ (S h k y) (R h k y)) :=
  tr (lay (M.eqToHom₁ (M.G.assoc₁ a b y).symm) (oL a (ofK (k.cup y))) (M.eqToHom₁ (M.G.assoc₁ a b y))
      (by path_eq))
    (tr (lay (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ a b y).symm)
          (M.comp₁ (M.whiskerL a (k.S y)) (M.eqToHom₁ (M.G.assoc₁ a y b))))
        (oR (ofK (h.cup y)) b)
        (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ a y b).symm)
          (M.comp₁ (M.whiskerL a (k.R y)) (M.eqToHom₁ (M.G.assoc₁ a b y))))
        (by path_eq))
      (eqI (by path_eq using S, R)))

def capInv (y : M.Obj) :
    Iso (M.id₁ (M.tensor y (M.tensor a b))) (M.comp₁ (R h k y) (S h k y)) :=
  tr (lay (M.eqToHom₁ (M.G.assoc₁ y a b)) (oR (ofK (h.capInv y)) b)
      (M.eqToHom₁ (M.G.assoc₁ y a b).symm) (by path_eq))
    (tr (lay (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y a b))
          (M.comp₁ (M.whiskerR (h.R y) b) (M.eqToHom₁ (M.G.assoc₁ a y b).symm)))
        (oL a (ofK (k.capInv y)))
        (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ a y b))
          (M.comp₁ (M.whiskerR (h.S y) b) (M.eqToHom₁ (M.G.assoc₁ y a b).symm)))
        (by path_eq))
      (eqI (by path_eq using S, R)))

def move {y y' : M.Obj} (v : M.Hom y y') :
    Iso (M.comp₁ (R h k y') (M.whiskerL (M.tensor a b) v))
      (M.comp₁ (M.whiskerR v (M.tensor a b)) (R h k y)) :=
  tr (lay (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ y' a b))
        (M.comp₁ (M.whiskerR (h.R y') b) (M.eqToHom₁ (M.G.assoc₁ a y' b).symm)))
      (oL a (k.move v)) (M.eqToHom₁ (M.G.assoc₁ a b y)) (by path_eq using R))
    (tr (lay (M.eqToHom₁ (M.G.assoc₁ y' a b)) (oR (h.move v) b)
        (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ a y b).symm)
          (M.comp₁ (M.whiskerL a (k.R y)) (M.eqToHom₁ (M.G.assoc₁ a b y))))
        (by path_eq))
      (eqI (by path_eq using R)))

theorem swap₃ (p q r s : M.Obj) :
    M.tensor (M.tensor p q) (M.tensor r s) = M.tensor p (M.tensor (M.tensor q r) s) := by
  rw [tensor_assoc, tensor_assoc]

def hex (y z : M.Obj) : Iso (R h k (M.tensor y z)) (split (R h k) y z) :=
  tr (lay (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ (M.tensor y z) a b))
        (M.comp₁ (M.whiskerR (h.R (M.tensor y z)) b) (M.eqToHom₁ (M.G.assoc₁ a (M.tensor y z) b).symm)))
      (oL a (k.hex y z)) (M.eqToHom₁ (M.G.assoc₁ a b (M.tensor y z))) (by path_eq using R))
    (tr (lay (M.eqToHom₁ (M.G.assoc₁ (M.tensor y z) a b)) (oR (h.hex y z) b)
        (M.comp₁ (M.eqToHom₁ (M.G.assoc₁ a (M.tensor y z) b).symm)
          (M.comp₁ (M.whiskerL a (split k.R y z)) (M.eqToHom₁ (M.G.assoc₁ a b (M.tensor y z)))))
        (by path_eq))
      (tr (lay (M.comp₁ (M.eqToHom₁ (swap₃ y z a b).symm)
            (M.comp₁ (M.whiskerL y (M.whiskerR (h.R z) b)) (M.eqToHom₁ (swap₃ y a z b))))
          (it (h.R y) (k.R z))
          (M.comp₁ (M.eqToHom₁ (swap₃ a y b z).symm)
            (M.comp₁ (M.whiskerL a (M.whiskerR (k.R y) z)) (M.eqToHom₁ (swap₃ a b y z))))
          (by path_eq))
        (eqI (by path_eq using R))))



theorem tri_R (y : M.Obj) :
    Zigzag M (R h k y) (S h k y) (toK (cup h k y)) (toK (capInv h k y)) := by
  unfold Zigzag
  have e := h.triR y
  have e' := k.triR y
  dslide [e, e'] using toK, cup, capInv, tr, lay, eqI, mkI, oL, oR, ofK, R, S
theorem tri_S (y : M.Obj) :
    Zigzag M (S h k y) (R h k y) (toK (capInv h k y)) (toK (cup h k y)) := by
  unfold Zigzag
  have e := h.triS y
  have e' := k.triS y
  dslide [e, e'] using toK, cup, capInv, tr, lay, eqI, mkI, oL, oR, ofK, R, S
theorem nat2 {y y' : M.Obj} {v₁ v₂ : M.Hom y y'} (β : M.Hom2 v₁ v₂) :
    M.vcomp (M.whiskerR₁ (M.whiskerR2 β (M.tensor a b)) (R h k y)) (move h k v₁).hom =
      M.vcomp (move h k v₂).hom (M.whiskerL₁ (R h k y') (M.whiskerL2 (M.tensor a b) β)) := by
  dslide [h.nat2T β, k.nat2T β] using move, tr, lay, eqI, mkI, oL, oR, R
theorem move_comp {y y' y'' : M.Obj} (g : M.Hom y' y'') (f : M.Hom y y') :
    pack (A := M) (move h k (M.comp₁ g f)).hom =
      V (H (I (M.whiskerR g (M.tensor a b))) (pack (move h k f).hom))
        (H (pack (move h k g).hom) (I (M.whiskerL (M.tensor a b) f))) := by
  dslide using move, tr, lay, eqI, mkI, oL, oR, R
theorem nat₁ {y y' : M.Obj} (v : M.Hom y y') (z : M.Obj) :
    V (H (I (M.whiskerR (M.whiskerR v z) (M.tensor a b))) (pack (A := M) (hex h k y z).hom))
      (pack (move h k (M.whiskerR v z)).hom) =
    V (H (pack (M.interInv v (R h k z))) (I (M.whiskerR (R h k y) z)))
      (V (H (I (M.whiskerL y' (R h k z))) (Rop z (pack (move h k v).hom)))
        (H (pack (hex h k y' z).hom) (I (M.whiskerL (M.tensor a b) (M.whiskerR v z))))) := by
  dslide [h.nat₁T v z, k.nat₁T v z, inter_nat (h.move v).hom (M.id₂ (k.R z))] using hex, move, tr, lay, eqI, mkI, oL, oR, it, R
theorem nat₂ (y : M.Obj) {z z' : M.Obj} (w : M.Hom z z') :
    V (H (I (M.whiskerR (M.whiskerL y w) (M.tensor a b))) (pack (A := M) (hex h k y z).hom))
      (pack (move h k (M.whiskerL y w)).hom) =
    V (H (L y (pack (move h k w).hom)) (I (M.whiskerR (R h k y) z)))
      (V (H (I (M.whiskerL y (R h k z'))) (pack (M.inter (R h k y) w)))
        (H (pack (hex h k y z').hom) (I (M.whiskerL (M.tensor a b) (M.whiskerL y w))))) := by
  dslide [h.nat₂T y w, k.nat₂T y w, inter_nat (M.id₂ (h.R y)) (k.move w).hom] using hex, move, tr, lay, eqI, mkI, oL, oR, it, R
theorem assoc (c d e : M.Obj) :
    V (H (I (M.whiskerL (M.tensor c d) (R h k e))) (Rop e (pack (A := M) (hex h k c d).hom)))
      (pack (hex h k (M.tensor c d) e).hom) =
    V (H (L c (pack (hex h k d e).hom)) (I (M.whiskerR (R h k c) (M.tensor d e))))
      (pack (hex h k c (M.tensor d e)).hom) := by
  dslide [h.assocT c d e, k.assocT c d e, inter_nat (h.hex c d).hom (M.id₂ (k.R e)),
    inter_nat (M.id₂ (h.R c)) (k.hex d e).hom] using hex, move, tr, lay, eqI, mkI, oL, oR, it, R

theorem R_unit : R h k M.unit =
    M.eqToHom₁ ((M.G.comp₁_id (M.tensor a b)).trans (M.G.id_comp₁ (M.tensor a b)).symm) := by
  unfold R; rw [h.R_unit, k.R_unit]; dpath_eq

theorem move_id (y : M.Obj) : M.hom2Cat.IsEqToHom₂ (move h k (M.id₁ y)).hom := by
  refine plain_of_pack (p := M.comp₁ (R h k y) (M.whiskerL (M.tensor a b) (M.id₁ y))) ?_
  dslide using move, tr, lay, eqI, mkI, oL, oR, R

theorem hex_unitL (z : M.Obj) : M.hom2Cat.IsEqToHom₂ (hex h k M.unit z).hom := by
  refine plain_of_pack (p := R h k (M.tensor M.unit z)) ?_
  dslide using hex, tr, lay, eqI, mkI, oL, oR, it, R

theorem hex_unitR (y : M.Obj) : M.hom2Cat.IsEqToHom₂ (hex h k y M.unit).hom := by
  refine plain_of_pack (p := R h k (M.tensor y M.unit)) ?_
  dslide using hex, tr, lay, eqI, mkI, oL, oR, it, R

/-- **Tensor product of half-braidings.** -/
def half : HalfBraiding M (M.tensor a b) where
  R := R h k
  S := S h k
  cup y := toK (cup h k y)
  capInv y := toK (capInv h k y)
  triangleR := tri_R h k
  triangleS := tri_S h k
  move := move h k
  hex := hex h k
  R_unit := R_unit h k
  move_nat2 := nat2 h k
  move_id := move_id h k
  move_comp := move_comp h k
  hex_unitL := hex_unitL h k
  hex_unitR := hex_unitR h k
  hex_nat₁ := nat₁ h k
  hex_nat₂ := nat₂ h k
  hex_assoc := assoc h k
end Ten

/-! ## The unit object -/
namespace One

def R (y : M.Obj) : M.Hom (M.tensor M.unit y) (M.tensor y M.unit) :=
  M.eqToHom₁ ((M.G.id_comp₁ y).trans (M.G.comp₁_id y).symm)
def S (y : M.Obj) : M.Hom (M.tensor y M.unit) (M.tensor M.unit y) :=
  M.eqToHom₁ ((M.G.comp₁_id y).trans (M.G.id_comp₁ y).symm)

def move {y y' : M.Obj} (v : M.Hom y y') :
    Iso (M.comp₁ (R y') (M.whiskerL M.unit v)) (M.comp₁ (M.whiskerR v M.unit) (R y)) :=
  eqI (by dpath_eq using R)
def hex (y z : M.Obj) : Iso (R (M.tensor y z)) (split R y z) := eqI (by dpath_eq using R)

theorem nat2 {y y' : M.Obj} {v₁ v₂ : M.Hom y y'} (β : M.Hom2 v₁ v₂) :
    M.vcomp (M.whiskerR₁ (M.whiskerR2 β M.unit) (R y)) (move v₁).hom =
      M.vcomp (move v₂).hom (M.whiskerL₁ (R y') (M.whiskerL2 M.unit β)) := by
  dslide using move, eqI, R

/-- The half-braiding of the unit object. -/
def half : HalfBraiding M M.unit where
  R := R
  S := S
  cup y := toK (eqI (by dpath_eq using R, S))
  capInv y := toK (eqI (by dpath_eq using R, S))
  triangleR y := by unfold Zigzag; dslide using toK, eqI, R, S
  triangleS y := by unfold Zigzag; dslide using toK, eqI, R, S
  move := move
  hex := hex
  R_unit := by dpath_eq using R
  move_nat2 := nat2
  move_id y := ⟨_, rfl⟩
  move_comp g f := by dslide using move, eqI, R
  hex_unitL z := ⟨_, rfl⟩
  hex_unitR y := ⟨_, rfl⟩
  hex_nat₁ {_ _} v z := by dslide using move, hex, eqI, R
  hex_nat₂ y {_ _} w := by dslide using move, hex, eqI, R
  hex_assoc b c d := by dslide using hex, eqI, R
end One

/-! ## Strict associativity and unit laws -/

/-- The unit object of the centre. -/
def unitObj (M : GrayMonoid) : Obj M := ⟨M.unit, One.half⟩
/-- The tensor product of two objects of the centre. -/
def tensObj (X Y : Obj M) : Obj M := ⟨M.tensor X.obj Y.obj, Ten.half X.half Y.half⟩

theorem unit_tens (X : Obj M) : tensObj (unitObj M) X = X := by
  refine Obj.ext_pack (M.G.id_comp₁ X.obj) (fun y => ?_) (fun y => ?_) (fun y => ?_) (fun y => ?_)
    (fun v => ?_) (fun y z => ?_)
  · darr_eq using tensObj, unitObj, One.half, Ten.half, Ten.R, One.R
  · darr_eq using tensObj, unitObj, One.half, Ten.half, Ten.S, One.S
  · dslide using tensObj, unitObj, One.half, Ten.half, Ten.cup, Ten.R, Ten.S, One.R, One.S, toK, ofK, tr, lay, eqI, mkI, oL, oR
  · dslide using tensObj, unitObj, One.half, Ten.half, Ten.capInv, Ten.R, Ten.S, One.R, One.S, toK, ofK, tr, lay, eqI, mkI, oL, oR
  · dslide using tensObj, unitObj, One.half, Ten.half, Ten.move, One.move, Ten.R, One.R, tr, lay, eqI, mkI, oL, oR
  · dslide using tensObj, unitObj, One.half, Ten.half, Ten.hex, One.hex, Ten.R, One.R, tr, lay, eqI, mkI, oL, oR, it

theorem tens_unit (X : Obj M) : tensObj X (unitObj M) = X := by
  refine Obj.ext_pack (M.G.comp₁_id X.obj) (fun y => ?_) (fun y => ?_) (fun y => ?_) (fun y => ?_)
    (fun v => ?_) (fun y z => ?_)
  · darr_eq using tensObj, unitObj, One.half, Ten.half, Ten.R, One.R
  · darr_eq using tensObj, unitObj, One.half, Ten.half, Ten.S, One.S
  · dslide using tensObj, unitObj, One.half, Ten.half, Ten.cup, Ten.R, Ten.S, One.R, One.S, toK, ofK, tr, lay, eqI, mkI, oL, oR
  · dslide using tensObj, unitObj, One.half, Ten.half, Ten.capInv, Ten.R, Ten.S, One.R, One.S, toK, ofK, tr, lay, eqI, mkI, oL, oR
  · dslide using tensObj, unitObj, One.half, Ten.half, Ten.move, One.move, Ten.R, One.R, tr, lay, eqI, mkI, oL, oR
  · dslide using tensObj, unitObj, One.half, Ten.half, Ten.hex, One.hex, Ten.R, One.R, tr, lay, eqI, mkI, oL, oR, it

theorem tens_assoc (X Y Z : Obj M) : tensObj (tensObj X Y) Z = tensObj X (tensObj Y Z) := by
  refine Obj.ext_pack (M.G.assoc₁ X.obj Y.obj Z.obj) (fun y => ?_) (fun y => ?_) (fun y => ?_)
    (fun y => ?_) (fun v => ?_) (fun y z => ?_)
  · darr_eq using tensObj, Ten.half, Ten.R
  · darr_eq using tensObj, Ten.half, Ten.S
  · dslide using tensObj, Ten.half, Ten.cup, Ten.R, Ten.S, toK, ofK, tr, lay, eqI, mkI, oL, oR
  · dslide using tensObj, Ten.half, Ten.capInv, Ten.R, Ten.S, toK, ofK, tr, lay, eqI, mkI, oL, oR
  · dslide using tensObj, Ten.half, Ten.move, Ten.R, tr, lay, eqI, mkI, oL, oR
  · dslide using tensObj, Ten.half, Ten.hex, Ten.R, tr, lay, eqI, mkI, oL, oR, it
end TriDHTT.CransPowers.Adjoint.Drinfeld
