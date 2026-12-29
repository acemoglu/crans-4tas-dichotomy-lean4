import CransDichotomy.WordLaws
/-! # Constructive flattening of the second rigid quotient -/
namespace TriDHTT.CransPowers.Coherent
open Bridge Check GeneralWord Mark Reduction.Resolution Label Reverse WordBridge Equiv
set_option autoImplicit false

namespace Flatten
variable {A : BraidedGrayMonoid} {F : Read A}
variable {x y : A.Obj}

/-- Drop positions and absorb the external phase in the existing path. -/
def adjust (p : Path A x y) (d : Bool) : Path A x y :=
  ⟨p.run, Label.nil, p.phase ^^ d⟩

theorem adjust_norm (a b : Path A x y) (s t : Bool) (v : Cell a b) :
    norm F (adjust a s) (adjust b t) v = (norm F a b v ^^ (s ^^ t)) := by
  unfold norm adjust
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

private theorem link {a b : Path A x y} {s t : Bool} (u : Two (proj F a) (proj F b))
    (h : u.val = (s ^^ t)) : Nonempty (Link F (adjust a s) (adjust b t)) := by
  obtain ⟨v,hv⟩ := u.property a b rfl rfl
  exact ⟨⟨v,rfl,by rw [adjust_norm,hv,h,Bool.xor_self]⟩⟩

theorem merge {a b : Path A x y} {s t : Bool} (u : Two (proj F a) (proj F b))
    (v : Two (proj F b) (proj F a)) (h : u.val = (s ^^ t)) (k : v.val = (t ^^ s)) :
    proj F (adjust a s) = proj F (adjust b t) := sound ⟨link u h,link v k⟩

def shift (p : Q F x y) (s : Bool) : Q F x y :=
  Quotient.lift (fun a => proj F (adjust a s)) (by
    intro a b e
    have h : proj F a = proj F b := sound e
    have l : Realized (proj F a) (proj F b) false := by rw [h]; exact (ident _).property
    have r : Realized (proj F b) (proj F a) false := by rw [h]; exact (ident _).property
    exact merge ⟨false,l⟩ ⟨false,r⟩ (Bool.xor_self s).symm (Bool.xor_self s).symm) p

theorem shift_eq {a b : Q F x y} {s t : Bool} (u : Two a b) (v : Two b a)
    (h : u.val = (s ^^ t)) (k : v.val = (t ^^ s)) :
    shift a s = shift b t := by
  obtain ⟨a,rfl⟩ := covered a
  obtain ⟨b,rfl⟩ := covered b
  exact merge u v h k

theorem shift_cells (p : Q F x y) (s : Bool) :
    Realized (shift p s) p s ∧ Realized p (shift p s) s := by
  obtain ⟨a,rfl⟩ := covered p
  have e := norm_id F a
  have h : (F.mapHom2 (A.id₂ a.run)).1 = false := by
    simpa only [norm,Bool.xor_self,Bool.xor_false] using e
  constructor
  · let v := push F (adjust a s) a (A.id₂ a.run)
    have k : v.val = s := by
      change norm F (adjust a s) a _ = _
      simp only [norm,adjust,h,Bool.false_xor]
      cases a.phase <;> cases s <;> rfl
    exact Eq.mp (congrArg (Realized _ _) k) v.property
  · let v := push F a (adjust a s) (A.id₂ a.run)
    have k : v.val = s := by
      change norm F a (adjust a s) _ = _
      simp only [norm,adjust,h,Bool.false_xor]
      cases a.phase <;> cases s <;> rfl
    exact Eq.mp (congrArg (Realized _ _) k) v.property


variable (w : Laws A F)
local notation "U" => StandardCrans4Tas.toBraidedGrayMonoid (model w)
local notation "P" => readout w
variable {i j : List A.Obj}

private theorem sign {a b : Path (U) i j} (v : Link (P) a b) :
    v.cell.val = (a.phase ^^ b.phase) := by
  have h : (v.cell.val ^^ (a.phase ^^ b.phase)) = false := v.zero
  have t (x y : Bool) (e : (x ^^ y) = false) : x = y := by
    cases x <;> cases y <;> first | rfl | contradiction
  exact t _ _ h

def collapse (p : Q (P) i j) : (U).Hom i j :=
  Quotient.lift (fun a : Path (U) i j => shift a.run a.phase) (by
    intro a b h
    obtain ⟨⟨u⟩,⟨v⟩⟩ := (show Same (P) a b from h)
    exact shift_eq u.cell v.cell (sign w u) (sign w v)) p

theorem compare (p : Q (P) i j) :
    Realized (inc (P) (collapse w p)) p false ∧
    Realized p (inc (P) (collapse w p)) false := by
  obtain ⟨a,rfl⟩ := covered p
  obtain ⟨l,r⟩ := shift_cells a.run a.phase
  let b := raw (A:=U) (collapse w (proj (P) a))
  let u : Cell b a := ⟨a.phase,l⟩
  let v : Cell a b := ⟨a.phase,r⟩
  have h : norm (P) b a u = false := by
    change (a.phase ^^ (false ^^ a.phase)) = false
    simp
  have k : norm (P) a b v = false := by
    change (a.phase ^^ (a.phase ^^ false)) = false
    simp
  exact ⟨Eq.mp (congrArg (Realized _ _) h) (push (P) b a u).property,
    Eq.mp (congrArg (Realized _ _) k) (push (P) a b v).property⟩

def decode (a b : (U).Hom i j) (v : Two (inc (P) a) (inc (P) b)) : (U).Hom2 a b :=
  ⟨v.val,by
    obtain ⟨u,h⟩ := v.property (raw (A:=U) a) (raw (A:=U) b) rfl rfl
    have e : u.val = v.val := by
      change (u.val ^^ (false ^^ false)) = v.val at h
      exact (Bool.xor_false _).symm.trans h
    rw [← e]
    exact u.property⟩

def canonical : Split (U) (P) where
  arrow := collapse w
  up p := ⟨false,(compare w p).1⟩
  down p := ⟨false,(compare w p).2⟩
  decode := decode w
  reads _ _ _ := rfl

theorem compatible : Compatible (canonical w) := fun _ => rfl

def stabilization : StandardBraidedMonoidalBiequiv (U)
    (model (wordLaws w)).toBraidedGrayMonoid :=
  braided (wordLaws w) (canonical w) (compatible w)

theorem stabilization_laws : Represents (wordLaws w) (stabilization w) :=
  coherent_word_equivalence _ _ (compatible w)

#print axioms canonical
#print axioms stabilization
#print axioms stabilization_laws


section
private abbrev ok := targetLaws 2 (by decide) rfl
private abbrev a := generator 2 (by decide)
private abbrev f := (cyclicBraided 2 (by decide) rfl).F.mapHom ((target 2 (by decide)).R a a)

theorem four_stabilization :
    let e := stabilization ok
    let p := (model ok).inter f f
    Represents (wordLaws ok) e ∧
      ((readout (wordLaws ok)).mapHom2 (e.F.mapHom2 p)).1 ≠ false := by
  refine ⟨stabilization_laws ok,?_⟩
  exact fun h => four_verified.2 (((stabilization_laws ok).sign ((model ok).inter f f)).symm.trans h)
end
#print axioms four_stabilization
end Flatten
end TriDHTT.CransPowers.Coherent

