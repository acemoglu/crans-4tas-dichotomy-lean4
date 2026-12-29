import CransDichotomy.WordFlatten
/-! # Encoding an arbitrary small setoid in a locally thin braided Gray monoid -/
namespace TriDHTT.CransPowers.Coherent
open Bridge Check Reverse
set_option autoImplicit false

namespace TestMonoid
variable {X : Type} (r : Setoid X)

inductive Arr (X : Type)
  | one
  | atom (x : X)
  | zero
open Arr

def mul : Arr X → Arr X → Arr X
  | one, y => y
  | x, one => x
  | _, _ => zero

theorem right (u : Arr X) : mul u one = u := by cases u <;> rfl
theorem comm (u v : Arr X) : mul u v = mul v u := by cases u <;> cases v <;> rfl
theorem assoc (u v w : Arr X) : mul (mul u v) w = mul u (mul v w) := by
  cases u <;> cases v <;> cases w <;> rfl

def tag : Arr X → Arr (Quotient r)
  | one => one
  | zero => zero
  | atom x => atom (Quotient.mk r x)
theorem tag_mul (u v : Arr X) : tag r (mul u v) = mul (tag r u) (tag r v) := by
  cases u <;> cases v <;> rfl

abbrev Thin (u v : Arr X) := PLift (tag r u = tag r v)
private theorem thin {u v : Arr X} (a b : Thin r u v) : a = b := by cases a; cases b; rfl
local macro "uniqueCell" : tactic => `(tactic| (intros; apply thin))

abbrev thinHom : Strict2Cat where
  Obj := Unit
  Hom _ _ := Arr X
  Hom2 := Thin r
  id₁ _ := one
  comp₁ := mul
  id_comp₁ _ := rfl
  comp₁_id := right
  assoc₁ := assoc
  id₂ _ := ⟨rfl⟩
  vcomp v u := ⟨u.down.trans v.down⟩
  hcomp v u := ⟨(tag_mul r _ _).trans ((congr (congrArg mul v.down) u.down).trans (tag_mul r _ _).symm)⟩
  id_vcomp := by uniqueCell
  vcomp_id := by uniqueCell
  vcomp_assoc := by uniqueCell
  hcomp_id := by uniqueCell
  interchange := by uniqueCell
  id_hcomp := by uniqueCell
  hcomp_id_right := by uniqueCell
  hcomp_assoc := by uniqueCell

abbrev gray : GrayCategory where
  Obj := Unit
  hom _ _ := thinHom r
  id₁ _ := ()
  comp₁ _ _ := ()
  id_comp₁ _ := rfl
  comp₁_id _ := rfl
  assoc₁ _ _ _ := rfl
  whiskerL₂ := fun {_ _ _} _ {_ _} u => u
  whiskerR₂ u _ := u
  whiskerL₃ := fun {_ _ _} _ {_ _ _ _} v => v
  whiskerR₃ v _ := v
  whiskerL₂_id _ _ := rfl
  whiskerR₂_id _ _ := rfl
  whiskerL₂_comp := by intros; rfl
  whiskerR₂_comp := by intros; rfl
  whiskerL₃_id := by uniqueCell
  whiskerR₃_id := by uniqueCell
  whiskerL₃_vcomp := by uniqueCell
  whiskerR₃_vcomp := by uniqueCell
  whiskerL₃_hcomp := by uniqueCell
  whiskerR₃_hcomp := by uniqueCell
  id_whiskerL₂ := by intros; exact (right _).symm
  whiskerR_id₂ := by intros; exact (right _).symm
  comp_whiskerL₂ := by intros; exact (right _).symm
  whiskerR_comp₂ := by intros; exact (right _).symm
  whisker_mid₂ := by intros; exact (right _).symm
  id_whiskerL₃ := by uniqueCell
  whiskerR_id₃ := by uniqueCell
  comp_whiskerL₃ := by uniqueCell
  whiskerR_comp₃ := by uniqueCell
  whisker_mid₃ := by uniqueCell
  inter u v := ⟨congrArg (tag r) (comm u v)⟩
  interInv u v := ⟨congrArg (tag r) (comm v u)⟩
  inter_inv_comp := by uniqueCell
  inter_comp_inv := by uniqueCell
  inter_natural := by uniqueCell
  inter_id_left := by uniqueCell
  inter_id_right := by uniqueCell
  inter_comp_left := by uniqueCell
  inter_comp_right := by uniqueCell
  inter_whiskerL := by uniqueCell
  inter_whiskerR := by uniqueCell
  inter_whiskerMid := by uniqueCell


abbrev base : GrayMonoid := ⟨gray r, ()⟩
private def iso {f g : Arr X} (h : f = g) :
    (base r).homBicat.Iso2 (a:=()) (b:=()) f g := by
  cases h
  exact ⟨(base r).id₂ (x:=()) (y:=()) f,(base r).id₂ (x:=()) (y:=()) f,by uniqueCell,by uniqueCell⟩

def test : BraidedGrayMonoid where
  toGrayMonoid := base r
  R _ _ := one
  S _ _ := one
  R_inv _ _ := rfl
  R_rev _ _ := rfl
  move₁ u _ := iso r (right u).symm
  move₂ := fun x {_ _} v => iso r (right v).symm
  hex₁ _ _ _ := iso r rfl
  hex₂ _ _ _ := iso r rfl
  R_unitL _ := rfl
  R_unitR _ := rfl
  move₁_nat2 := by uniqueCell
  move₂_nat2 := by uniqueCell
  move₁_id _ _ := ⟨rfl,by uniqueCell⟩
  move₂_id _ _ := ⟨rfl,by uniqueCell⟩
  move₁_comp := by uniqueCell
  move₂_comp := by uniqueCell
  move_interchange := by uniqueCell

def read : Read (test r) where
  mapObj _ := ()
  mapHom _ := false
  mapHom2 _ := ⟨false,rfl⟩
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapCompHom _ _ := ⟨false,rfl⟩
  mapCompInv _ _ := ⟨false,rfl⟩
  mapComp_inv_hom _ _ := rfl
  mapComp_hom_inv _ _ := rfl
  mapComp_natural := by intros; rfl
  mapIdHom _ := ⟨false,rfl⟩
  mapIdInv _ := ⟨false,rfl⟩
  mapId_inv_hom _ := rfl
  mapId_hom_inv _ := rfl
  map_assoc := by intros; rfl
  map_leftUnitor := by intros; rfl
  map_rightUnitor := by intros; rfl

theorem laws : Laws (test r) (read r) where
  faithful := by uniqueCell
  normal _ := rfl
  left := by intros; rfl
  right := by intros; rfl
  wl := by intros; rfl
  wr := by intros; rfl
  cl := by intros; rfl
  cr := by intros; rfl
  swap := by intros; rfl
  slideUnit _ := ⟨rfl,rfl⟩
  splitUnit _ _ := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  axes _ _ _ := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  blocks _ _ _ _ := ⟨rfl,rfl,rfl⟩
  braid _ _ _ := rfl

#print axioms laws


/-- The target itself is sharp, independently of any section. -/
def sharp : StandardCrans4Tas where
  toBraidedGrayMonoid := test r
  first_strict _ _ _ := rfl
  second_strict _ _ _ := rfl
  hex₁_strict _ _ _ := by uniqueCell
  hex₂_strict _ _ _ := by uniqueCell
  mixed_sharp _ _ _ _ := ⟨rfl,by uniqueCell⟩

structure Section (r : Setoid X) where
  pick : Quotient r → X
  spec : ∀ q, Quotient.mk r (pick q) = q

private def unpack (u : Arr X) (q : Quotient r) (h : tag r u = atom q) :
    {x : X // Quotient.mk r x = q} := by
  cases u with
  | one => contradiction
  | zero => contradiction
  | atom x => exact ⟨x,Arr.atom.inj h⟩

def select (f : X → Arr X)
    (h : ∀ x, tag r (f x) = atom (Quotient.mk r x))
    (c : ∀ a b, r.r a b → f a = f b) : Section r :=
  let g : Quotient r → Arr X := Quotient.lift f c
  let e : ∀ q, tag r (g q) = atom q :=
    fun q => Quotient.inductionOn q (motive := fun q => tag r (g q) = atom q) h
  ⟨fun q => (unpack r (g q) q (e q)).val, fun q => (unpack r (g q) q (e q)).property⟩

open Mark
local notation "B₀" => test r
local notation "F" => read r
variable {i j : Unit}

theorem related (a b : Arr X) (e : tag r a = tag r b) :
    inc (F) (x:=i) (y:=j) a = inc (F) (x:=i) (y:=j) b :=
  sound ⟨⟨⟨⟨e⟩,rfl,rfl⟩⟩,⟨⟨⟨e.symm⟩,rfl,rfl⟩⟩⟩

theorem reflect {a b : (B₀).Hom i j} (v : Two (inc (F) a) (inc (F) b)) :
    tag r a = tag r b := by
  obtain ⟨u,_⟩ := v.property (raw (A:=test r) a) (raw (A:=test r) b) rfl rfl
  exact u.down

def fromSplit (s : Split (B₀) (F)) : Section r :=
  select r (fun x => s.arrow (inc (F) (x:=()) (y:=()) (atom x)))
    (fun x => reflect r (s.up (inc (F) (x:=()) (y:=()) (atom x))))
    (fun a b e => congrArg (fun p => s.arrow (x:=()) (y:=()) p)
      (related r (atom a) (atom b) (congrArg Arr.atom (Quotient.sound e))))

def key (p : Q (F) i j) : Arr (Quotient r) :=
  Quotient.lift (fun a : Path (B₀) i j => tag r a.run) (by
    intro a b h
    obtain ⟨u⟩ := (show Same (F) a b from h).1
    exact u.cell.down) p

theorem key_eq {p q : Q (F) i j} (v : Two p q) : key r p = key r q := by
  obtain ⟨a,rfl⟩ := covered p
  obtain ⟨b,rfl⟩ := covered q
  obtain ⟨u,_⟩ := v.property a b rfl rfl
  exact u.down

def bit (p : Q (F) i j) : Bool :=
  Quotient.lift Path.phase (by
    intro a b h
    obtain ⟨u⟩ := (show Same (F) a b from h).1
    have e : (false ^^ (a.phase ^^ b.phase)) = false := u.zero
    cases ea : a.phase <;> cases eb : b.phase <;> simp_all only [Bool.false_xor,Bool.true_xor,
      Bool.not_true,Bool.not_false,Bool.true_eq_false]) p



theorem realizes {p q : Q (F) i j} (e : key r p = key r q) :
    Realized p q (bit r p ^^ bit r q) := by
  intro a b u v
  subst p; subst q
  exact ⟨⟨e⟩,Bool.false_xor _⟩

def realizeKey (s : Section r) : Arr (Quotient r) → Arr X
  | .one => .one
  | .zero => .zero
  | .atom q => .atom (s.pick q)

theorem picked (s : Section r) (p : Q (F) i j) :
    key r (inc (F) (x:=i) (y:=j) (realizeKey r s (key r p))) = key r p := by
  change tag r (realizeKey r s (key r p)) = key r p
  cases key r p with
  | atom q => exact congrArg Arr.atom (s.spec q)
  | _ => rfl

theorem even_cell {a b : (B₀).Hom i j} (v : Two (inc (F) a) (inc (F) b)) :
    false = v.val := by
  obtain ⟨_,h⟩ := v.property (raw (A:=test r) a) (raw (A:=test r) b) rfl rfl
  exact h

def toSplit (s : Section r) : Split (B₀) (F) where
  arrow p := realizeKey r s (key r p)
  up p := ⟨_,realizes r (picked r s p)⟩
  down p := ⟨_,realizes r (picked r s p).symm⟩
  decode _ _ v := ⟨reflect r v⟩
  reads _ _ v := even_cell r v

theorem compatible (s : Section r) : Compatible (toSplit r s) :=
  fun _ => Bool.xor_comm _ _

theorem split_iff : Nonempty (Split (B₀) (F)) ↔ Nonempty (Section r) :=
  ⟨fun ⟨s⟩ => ⟨fromSplit r s⟩,fun ⟨s⟩ => ⟨toSplit r s⟩⟩

/-- All arrows linked by a cell get the same normalized representative
    *in the quotient*, without choosing a point in the original type. -/
def normalize (p : Q (F) i j) : Q (F) i j :=
  Quotient.lift (fun a : Path (B₀) i j => inc (F) a.run) (by
    intro a b h
    obtain ⟨u⟩ := (show Same (F) a b from h).1
    exact related r a.run b.run u.cell.down) p

theorem normalized (p : Q (F) i j) : key r (normalize r p) = key r p := by
  obtain ⟨a,rfl⟩ := covered p
  rfl

theorem constant {p q : Q (F) i j} (v : Two p q) : normalize r p = normalize r q := by
  obtain ⟨a,rfl⟩ := covered p
  obtain ⟨b,rfl⟩ := covered q
  exact related r a.run b.run (key_eq r v)

#print axioms sharp
#print axioms fromSplit
#print axioms toSplit
#print axioms split_iff
end TestMonoid
end TriDHTT.CransPowers.Coherent

