import CransDichotomy.WordDecorate
/-! # Choice is still visible in the presence of an odd self-braiding -/
namespace TriDHTT.CransPowers.Coherent
open Bridge Check GeneralWord Mark Reduction.Resolution Label Reverse WordBridge Equiv
set_option autoImplicit false

namespace OddChoice
open TestMonoid
variable {X : Type} (r : Setoid X)

abbrev odd := Decorate.product r (target 2 (by decide))
abbrev color := Decorate.paint r (targetRead 2 (by decide))
theorem ok : Laws (odd r) (color r) := Decorate.coherent r (targetLaws 2 (by decide) rfl)

local notation "T" => odd r
local notation "P" => color r
variable {i j : Fin 4}

def label (p : Q (P) i j) : Arr (Quotient r) :=
  Quotient.lift (fun a : Path (T) i j => tag r a.run.2) (by
    intro a b h
    obtain ⟨u⟩ := (show Same (P) a b from h).1
    exact u.cell.2.down) p

theorem sameLabel {p q : Q (P) i j} (u : Two p q) : label r p = label r q := by
  obtain ⟨a,rfl⟩ := covered p
  obtain ⟨b,rfl⟩ := covered q
  obtain ⟨v,_⟩ := u.property a b rfl rfl
  exact v.2.down

theorem realize {p q : Q (P) i j} (e : label r p = label r q) (d : deg p = deg q) :
    Realized p q false := by
  intro a b ha hb
  subst p; subst q
  exact ⟨⟨⟨a.phase ^^ b.phase,d⟩,⟨e⟩⟩,Bool.xor_self _⟩

def arrow (s : Section r) (p : Q (P) i j) : (T).Hom i j :=
  (⟨deg p,by obtain ⟨a,rfl⟩ := covered p; exact a.run.1.2⟩,realizeKey r s (label r p))

theorem good (s : Section r) (p : Q (P) i j) :
    label r (inc (P) (x:=i) (y:=j) (arrow r s p)) = label r p := by
  change tag r (realizeKey r s (label r p)) = label r p
  cases label r p with
  | atom q => exact congrArg Arr.atom (s.spec q)
  | _ => rfl

def split (s : Section r) : Split (T) (P) where
  arrow := arrow r s
  up p := ⟨false,realize r (good r s p) rfl⟩
  down p := ⟨false,realize r (good r s p).symm rfl⟩
  decode _ _ u := (⟨u.val,deg_eq u⟩,⟨sameLabel r u⟩)
  reads _ _ _ := rfl

def reset (p : Q (P) i j) : Q (P) i j :=
  Quotient.lift (fun a : Path (T) i j => inc (P) a.run) (by
    intro a b h
    obtain ⟨u⟩ := (show Same (P) a b from h).1
    exact sound ⟨⟨⟨⟨⟨false,u.cell.1.2⟩,u.cell.2⟩,rfl,rfl⟩⟩,
      ⟨⟨⟨⟨false,u.cell.1.2.symm⟩,⟨u.cell.2.down.symm⟩⟩,rfl,rfl⟩⟩⟩) p

theorem constant {p q : Q (P) i j} (u : Two p q) : reset r p = reset r q := by
  obtain ⟨a,rfl⟩ := covered p
  obtain ⟨b,rfl⟩ := covered q
  have d := deg_eq u
  have h := sameLabel r u
  change inc (P) a.run = inc (P) b.run
  exact sound ⟨⟨⟨⟨⟨false,d⟩,⟨h⟩⟩,rfl,rfl⟩⟩,⟨⟨⟨⟨false,d.symm⟩,⟨h.symm⟩⟩,rfl,rfl⟩⟩⟩

theorem back (p : Q (P) i j) : Realized (reset r p) p false := by
  obtain ⟨a,rfl⟩ := covered p
  exact realize r rfl rfl

#print axioms split
#print axioms constant

local notation "D" => GrayMonoid.homBicat (BraidedGrayMonoid.toGrayMonoid (odd r))
local notation "C" => GrayMonoid.homBicat (BraidedGrayMonoid.toGrayMonoid
  (StandardCrans4Tas.toBraidedGrayMonoid (model (ok r))))
private abbrev a := generator 2 (by decide)
private theorem invertible {u v : Arr X} (h : tag r (TestMonoid.mul u v) = tag r .one) :
    v = .one := by
  cases u <;> cases v <;> first | rfl | contradiction

theorem unit_label {H : Pseudofunctor (D) (D)}
    (u : PseudonaturalAdjointEquiv (Pseudofunctor.id (D)) H)
    (f : (D).Hom a a) : tag r (H.mapHom f).2 = tag r f.2 := by
  have e : (u.toFun.app a).2 = Arr.one := invertible r
    (u:=(u.invFun.app a).2) (v:=(u.toFun.app a).2) (u.unit.inv.app a).2.down
  have h : tag r (TestMonoid.mul (u.toFun.app a).2 f.2) =
      tag r (TestMonoid.mul (H.mapHom f).2 (u.toFun.app a).2) := (u.toFun.natHom f).2.down
  erw [e,TestMonoid.right] at h
  exact h.symm

variable (E : Biequivalence (odd r).homBicat (model (ok r)).homBicat)

def liftAtom (f : (D).Hom a a) : Arr X :=
  (E.invFun.mapHom (a:=E.toFun.mapObj a) (b:=E.toFun.mapObj a)
    (reset r (E.toFun.mapHom f))).2

theorem lift_label (f : (D).Hom a a) : tag r (liftAtom r E f) = tag r f.2 := by
  let i := E.toFun.mapObj a
  let v : (C).Hom i i := E.toFun.mapHom f
  let p : (C).Hom i i := reset r v
  let h : (C).Hom2 p v := ⟨_,back r v⟩
  exact (E.invFun.mapHom2 h).2.down.trans (unit_label r E.unit f)

def atom (x : X) : (D).Hom a a := (⟨false,rfl⟩,.atom x)

theorem lift_congr (x y : X) (e : r.r x y) :
    liftAtom r E (atom r x) = liftAtom r E (atom r y) := by
  let u : (D).Hom2 (a:=a) (b:=a) (atom r x) (atom r y) :=
    (⟨false,rfl⟩,⟨congrArg Arr.atom (Quotient.sound e)⟩)
  exact congrArg (fun v : (C).Hom (E.toFun.mapObj a) (E.toFun.mapObj a) =>
    (E.invFun.mapHom v).2) (constant r (E.toFun.mapHom2 u))

def sectionOfEquivalence : Section r :=
  TestMonoid.select r (fun x => liftAtom r E (atom r x))
    (fun x => lift_label r E (atom r x)) (lift_congr r E)

def sectionOfSplit (s : Split (T) (P)) : Section r :=
  sectionOfEquivalence r (Forward.complete (ok r) s).homEquiv

def fromSection (s : Section r) :
    StandardBraidedMonoidalBiequiv (T) (model (ok r)).toBraidedGrayMonoid :=
  Forward.complete (ok r) (split r s)

theorem split_iff : Nonempty (Split (T) (P)) ↔ Nonempty (Section r) :=
  ⟨fun ⟨s⟩ => ⟨sectionOfSplit r s⟩, fun ⟨s⟩ => ⟨split r s⟩⟩

theorem equivalence_iff : Nonempty (Biequivalence (D) (C)) ↔ Nonempty (Section r) :=
  ⟨fun ⟨e⟩ => ⟨sectionOfEquivalence r e⟩,fun ⟨s⟩ => ⟨(fromSection r s).homEquiv⟩⟩

theorem braided_iff :
    Nonempty (StandardBraidedMonoidalBiequiv (T) (model (ok r)).toBraidedGrayMonoid) ↔
      Nonempty (Section r) :=
  ⟨fun ⟨e⟩ => ⟨sectionOfEquivalence r e.homEquiv⟩,fun ⟨s⟩ => ⟨fromSection r s⟩⟩

#print axioms sectionOfEquivalence
#print axioms split_iff
#print axioms equivalence_iff
#print axioms braided_iff


def Odd (A : BraidedGrayMonoid) (F : Read A) : Prop :=
  ∃ x : A.Obj, let u := A.R x x
    F.mapHom u = true ∧ (F.mapHom2 (A.inter u u)).1 = true ∧
    ¬ A.hom2Cat.IsEqToHom₂ (A.inter u u)

theorem odd_witness : Odd (T) (P) := by
  refine ⟨a,rfl,rfl,?_⟩
  rintro ⟨e,h⟩
  let u := (T).R a a
  have z : ((P).mapHom2 ((T).inter u u)).1 = false := by
    rw [h]; exact eqSign (P) e
  exact Bool.false_ne_true z.symm

theorem odd_gate (p : Prop) :
    let b := odd (gate p)
    let m := model (ok (gate p))
    Odd b (color (gate p)) ∧
    (Nonempty (Split b (color (gate p))) ↔ p ∨ ¬p) ∧
    (Nonempty (Biequivalence b.homBicat m.homBicat) ↔ p ∨ ¬p) ∧
    (Nonempty (StandardBraidedMonoidalBiequiv b m.toBraidedGrayMonoid) ↔ p ∨ ¬p) :=
  ⟨odd_witness _,(split_iff _).trans (gate_iff p),
    (equivalence_iff _).trans (gate_iff p),(braided_iff _).trans (gate_iff p)⟩

theorem odd_implies_em
    (h : ∀ {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F),
      Odd A F → Nonempty (Biequivalence A.homBicat (model w).homBicat)) :
    ∀ p : Prop, p ∨ ¬p :=
  fun p => (odd_gate p).2.2.1.mp (h _ (odd_witness (gate p)))

#print axioms odd_witness
#print axioms odd_gate
#print axioms odd_implies_em



open Boundary Search

private def decorateList {Y : Type} (l : Listing Y) (p : Prop) [Decidable p] :
    Listing ({_b : Bool // p} × Y) where
  atIndex n :=
    if h : p then (l.atIndex (n/2)).map (fun y => (⟨decide (n%2 = 1),h⟩,y))
    else none
  complete := by
    rintro ⟨⟨b,h⟩,y⟩
    obtain ⟨n,e⟩ := l.complete y
    cases b
    · refine ⟨2*n,?_⟩
      have d : 2*n / 2 = n := by omega
      have m : 2*n % 2 = 0 := by omega
      simp [h,d,m,e]
    · refine ⟨2*n+1,?_⟩
      have d : (2*n+1) / 2 = n := by omega
      have m : (2*n+1) % 2 = 1 := by omega
      simp [h,d,m,e]

private def arrList (f : Nat → Bool) (x y : Fin 4) :
    Listing ((odd (gate (∃ n, f n = true))).Hom x y) :=
  decorateList ((sample f).arrows () ()) (x = y)

def listed (f : Nat → Bool) : Listed (odd (gate (∃ n, f n = true))) where
  arrows := arrList f
  cells u v := decorateList ((sample f).cells (x:=()) (y:=()) u.2 v.2) (u.1.val = v.1.val)

def OddProcedure := ∀ {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F),
  Odd A F → Listed A → StandardBraidedMonoidalBiequiv A (model w).toBraidedGrayMonoid

def detector (p : OddProcedure) : Detector :=
  fun f => decideGate (sectionOfEquivalence (gate (∃ n, f n = true))
    (p (ok _) (odd_witness _) (listed f)).homEquiv)

theorem odd_iff_detector : Nonempty OddProcedure ↔ Nonempty Detector :=
  ⟨fun ⟨p⟩ => ⟨detector p⟩,fun ⟨d⟩ => ⟨fun w _ l => resolution (effective d l _) w⟩⟩

#print axioms listed
#print axioms detector
#print axioms odd_iff_detector
end OddChoice
end TriDHTT.CransPowers.Coherent

