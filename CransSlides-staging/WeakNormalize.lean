import WeakReplace
import WeakAssembly

/-! Normalize a braiding at the unit using only the ability to
recognize that unit. On GPS paths this is a constructor test. -/
namespace TriDHTT.CransPowers.Adjoint.Transport
open Bridge Replace
set_option autoImplicit false

variable {M : GrayMonoid}
abbrev Cross (M : GrayMonoid) := ∀ x y, M.Hom (M.tensor x y) (M.tensor y x)

def whiskerL (a : M.Obj) {x y : M.Obj} {f g : M.Hom x y}
    (u : M.homBicat.Iso2 f g) : M.homBicat.Iso2 (M.whiskerL a f) (M.whiskerL a g) where
  hom := M.whiskerL2 a u.hom
  inv := M.whiskerL2 a u.inv
  inv_hom := (M.G.whiskerL₃_vcomp a u.inv u.hom).symm.trans
    ((congrArg (M.whiskerL2 a) u.inv_hom).trans (M.G.whiskerL₃_id _ _))
  hom_inv := (M.G.whiskerL₃_vcomp a u.hom u.inv).symm.trans
    ((congrArg (M.whiskerL2 a) u.hom_inv).trans (M.G.whiskerL₃_id _ _))

def whiskerR {x y : M.Obj} {f g : M.Hom x y}
    (u : M.homBicat.Iso2 f g) (a : M.Obj) :
    M.homBicat.Iso2 (M.whiskerR f a) (M.whiskerR g a) where
  hom := M.whiskerR2 u.hom a
  inv := M.whiskerR2 u.inv a
  inv_hom := (M.G.whiskerR₃_vcomp u.inv u.hom a).symm.trans
    ((congrArg (fun t => M.whiskerR2 t a) u.inv_hom).trans (M.G.whiskerR₃_id _ _))
  hom_inv := (M.G.whiskerR₃_vcomp u.hom u.inv a).symm.trans
    ((congrArg (fun t => M.whiskerR2 t a) u.hom_inv).trans (M.G.whiskerR₃_id _ _))

def changeFirst {r s : Cross M} (e : ∀ a b, M.homBicat.Iso2 (r a b) (s a b)) (x y z : M.Obj) :
    M.homBicat.Iso2 (M.splitFirst r x y z) (M.splitFirst s x y z) :=
  horizontal (ident _) (horizontal (whiskerR (e x z) y)
    (horizontal (ident _) (horizontal (whiskerL x (e y z)) (ident _))))

def changeSecond {r s : Cross M} (e : ∀ a b, M.homBicat.Iso2 (r a b) (s a b)) (x y z : M.Obj) :
    M.homBicat.Iso2 (M.splitSecond r x y z) (M.splitSecond s x y z) :=
  horizontal (ident _) (horizontal (whiskerL y (e x z))
    (horizontal (ident _) (horizontal (whiskerR (e x y) z) (ident _))))

structure SplitCells (r : Crossing (tensor M)) where
  first : ∀ x y z : M.Obj,
    M.homBicat.Iso2 (Raw.R r (M.tensor x y) z) (M.splitFirst (Raw.R r) x y z)
  second : ∀ x y z : M.Obj,
    M.homBicat.Iso2 (Raw.R r x (M.tensor y z)) (M.splitSecond (Raw.R r) x y z)

structure UnitCells (r : Crossing (tensor M)) where
  left : ∀ x : M.Obj, M.homBicat.Iso2 (Raw.R r M.unit x)
    (M.eqToHom₁ ((M.G.id_comp₁ x).trans (M.G.comp₁_id x).symm))
  right : ∀ x : M.Obj, M.homBicat.Iso2 (Raw.R r x M.unit)
    (M.eqToHom₁ ((M.G.comp₁_id x).trans (M.G.id_comp₁ x).symm))

def eqAdj {x y : M.Obj} (e : x = y) : BicatAdjEquiv M.homBicat (M.eqToHom₁ e) := by
  cases e
  exact BicatAdjEquiv.s2Id M.hom2Cat _

abbrev UnitTest (M : GrayMonoid) := ∀ x : M.Obj, Decidable (x = M.unit)

section
variable (d : UnitTest M) (r : Crossing (tensor M)) (u : UnitCells r)

structure Pick (x y : M.Obj) where
  val : M.Hom (M.tensor x y) (M.tensor y x)
  eqv : BicatAdjEquiv M.homBicat val
  iso : M.homBicat.Iso2 (Raw.R r x y) val

def pickAt (x y : M.Obj) (dx : Decidable (x = M.unit)) (dy : Decidable (y = M.unit)) : Pick r x y := by
  cases dx with
  | isTrue h =>
    subst x
    exact ⟨_,eqAdj (M := M) _,u.left y⟩
  | isFalse _ =>
    cases dy with
    | isTrue h =>
      subst y
      exact ⟨_,eqAdj (M := M) _,u.right x⟩
    | isFalse _ =>
      exact ⟨_,point r (x,y),ident _⟩

def pick (x y : M.Obj) := pickAt r u x y (d x) (d y)

def normal : Crossing (tensor M) :=
  psNatAdjointEquivOfPointwise
    (Replace.replace r.toFun (fun a => (pick d r u a.1 a.2).val)
      (fun a => (pick d r u a.1 a.2).iso)) (fun a => (pick d r u a.1 a.2).eqv)

def normalIso : InvertibleModification r.toFun (normal d r u).toFun :=
  Replace.comparison r.toFun (fun a => (pick d r u a.1 a.2).val)
    (fun a => (pick d r u a.1 a.2).iso)

theorem normalLeft (x : M.Obj) : Raw.R (normal d r u) M.unit x =
    M.eqToHom₁ ((M.G.id_comp₁ x).trans (M.G.comp₁_id x).symm) := by
  change (pick d r u M.unit x).val = _
  unfold pick
  cases d M.unit with
  | isFalse h => exact (h rfl).elim
  | isTrue _ => rfl

theorem normalRight (x : M.Obj) : Raw.R (normal d r u) x M.unit =
    M.eqToHom₁ ((M.G.comp₁_id x).trans (M.G.id_comp₁ x).symm) := by
  change (pick d r u x M.unit).val = _
  unfold pick
  cases d x with
  | isTrue h => subst x; rfl
  | isFalse _ =>
    cases d M.unit with
    | isFalse h => exact (h rfl).elim
    | isTrue _ => rfl

def normalize (b : SplitCells r) : Blocks (normal d r u) where
  left := normalLeft d r u
  right := normalRight d r u
  first x y z := chain (flip (pick d r u _ _).iso) (chain (b.first x y z)
    (changeFirst (M := M) (r := Raw.R r) (s := Raw.R (normal d r u))
      (fun a b => (pick d r u a b).iso) x y z))
  second x y z := chain (flip (pick d r u _ _).iso) (chain (b.second x y z)
    (changeSecond (M := M) (r := Raw.R r) (s := Raw.R (normal d r u))
      (fun a b => (pick d r u a b).iso) x y z))
end

def testNil {T : GPSTricategory} {a : T.Obj} (p : Path₁ T a a) :
    Decidable (p = .nil) := by
  cases p with
  | nil => exact isTrue rfl
  | cons _ _ => exact isFalse (by intro h; cases h)

abbrev gpsTest (T : GPSTricategory) (a : T.Obj) : UnitTest (strictPoint T a) :=
  fun p => testNil (T := T) (a := (gpsCoherence T).toFun.mapObj a) p

#print axioms normalIso
#print axioms normalize
#print axioms gpsTest
end TriDHTT.CransPowers.Adjoint.Transport
