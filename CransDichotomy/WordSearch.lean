import CransDichotomy.WordForward
/-! # Searching countable homs without choosing quotient representatives -/
namespace TriDHTT.CransPowers.Coherent
open Bridge Check GeneralWord Mark Reduction.Resolution Label Reverse WordBridge Equiv
set_option autoImplicit false

namespace Search
variable {Y : Type}

/-- Only an unsuccessful probe permits a further step. -/
private def next (f : Nat → Option Y) (m n : Nat) : Prop := m = n+1 ∧ f n = none

private theorem terminates (f : Nat → Option Y) (n k : Nat) (h : f (n+k) ≠ none) :
    Acc (next f) n := by
  induction k generalizing n with
  | zero => exact Acc.intro _ fun _ t => False.elim (h t.2)
  | succ k ih =>
    refine Acc.intro _ ?_
    rintro _ ⟨rfl,_⟩
    apply ih
    rw [Nat.succ_add]
    exact h

private def loop (f : Nat → Option Y) (i : {n // Acc (next f) n}) : Y :=
  letI : WellFoundedRelation {n // Acc (next f) n} :=
    ⟨fun a b => next f a.val b.val, ⟨by
      rintro ⟨n,h⟩
      induction h with
      | intro n h ih =>
        refine Acc.intro _ ?_
        rintro ⟨m,_⟩ e
        exact ih m e⟩⟩
  WellFounded.fix (WellFoundedRelation.wf (α:={n // Acc (next f) n}))
    (C:=fun _ => Y) (fun n step =>
    match e : f n.val with
    | some y => y
    | none => step ⟨n.val+1,n.property.inv ⟨rfl,e⟩⟩ ⟨rfl,e⟩) i

def extract (f : Nat → Option Y) (h : ∃ n, f n ≠ none) : Y :=
  loop f ⟨0,by obtain ⟨n,h⟩ := h; exact terminates f 0 n (by rwa [Nat.zero_add])⟩

structure Listing (Y : Type) where
  atIndex : Nat → Option Y
  complete : ∀ y, ∃ n, atIndex n = some y

def find (l : Listing Y) (p : Y → Prop) (d : ∀ y, Decidable (p y)) (h : ∃ y, p y) :
    {y : Y // p y} :=
  let f (n : Nat) : Option {y : Y // p y} :=
    match l.atIndex n with
    | none => none
    | some y => @dite _ (p y) (d y) (fun e => some ⟨y,e⟩) (fun _ => none)
  extract f (by
    obtain ⟨y,e⟩ := h
    obtain ⟨n,t⟩ := l.complete y
    refine ⟨n,?_⟩
    simp [f,t,e])

def fromList (l : List Y) (h : ∀ y, y ∈ l) : Listing Y where
  atIndex i := l[i]?
  complete y := List.mem_iff_getElem?.mp (h y)
#print axioms extract
#print axioms find

variable {A : BraidedGrayMonoid} {F : Read A} {x y : A.Obj}

def Signed (F : Read A) (a b : A.Hom x y) (s : Bool) :=
  ∃ u : A.Hom2 a b, (F.mapHom2 u).1 = s

/-- All inputs concern the original presentation. No quotient data. -/
structure Effective (A : BraidedGrayMonoid) (F : Read A) where
  arrows : ∀ x y, Listing (A.Hom x y)
  cells : ∀ {x y} (a b : A.Hom x y), Listing (A.Hom2 a b)
  check : ∀ {x y} (a b : A.Hom x y) (s : Bool), Decidable (Signed F a b s)

def finiteCells (F : Read A) (arrows : ∀ x y, Listing (A.Hom x y))
    (l : ∀ {i j} (a b : A.Hom i j), List (A.Hom2 a b))
    (all : ∀ {i j} {a b : A.Hom i j} (v : A.Hom2 a b), v ∈ l a b) :
    Effective A F where
  arrows := arrows
  cells a b := fromList (l a b) all
  check a b s := by
    let test := fun v : A.Hom2 a b => (F.mapHom2 v).1 == s
    cases e : (l a b).find? test with
    | none =>
      apply isFalse
      rintro ⟨u,h⟩
      exact List.find?_eq_none.mp e u (all u) (beq_iff_eq.mpr h)
    | some u => exact isTrue ⟨u,beq_iff_eq.mp (show test u = true from List.find?_some e)⟩

private theorem flip (d s t : Bool) : (d ^^ t) = s ↔ d = (s ^^ t) := by
  cases d <;> cases s <;> cases t <;> decide

theorem raw_iff (F : Read A) (a b : Path A x y) (s : Bool) :
    Realized (proj F a) (proj F b) s ↔ Signed F a.run b.run (s ^^ (a.phase ^^ b.phase)) := by
  constructor
  · intro h
    obtain ⟨u,e⟩ := h a b rfl rfl
    exact ⟨u,(flip _ _ _).mp e⟩
  · rintro ⟨u,e⟩
    have t : norm F a b u = s := (flip _ _ _).mpr e
    rw [← t]
    exact (push F a b u).property

variable (c : Effective A F)

def checkQ (p q : Q F x y) (s : Bool) : Decidable (Realized p q s) :=
  Quotient.recOnSubsingleton₂ (motive:=fun p q => Decidable (Realized p q s)) p q
    (fun a b =>
      match c.check a.run b.run (s ^^ (a.phase ^^ b.phase)) with
      | isTrue h => isTrue ((raw_iff F a b s).mpr h)
      | isFalse h => isFalse (h ∘ (raw_iff F a b s).mp))

def Hit (p : Q F x y) (a : A.Hom x y) (s : Bool) :=
  Realized (inc F a) p s ∧ Realized p (inc F a) s

def hits (p : Q F x y) (a : A.Hom x y) (s : Bool) : Decidable (Hit p a s) :=
  letI := checkQ c (inc F a) p s
  letI := checkQ c p (inc F a) s
  inferInstanceAs (Decidable (_ ∧ _))

theorem available (p : Q F x y) : ∃ a, Hit p a false ∨ Hit p a true := by
  obtain ⟨a,rfl⟩ := covered p
  have h : (F.mapHom2 (A.id₂ a.run)).1 = false := congrArg Subtype.val (F.map_id₂ a.run)
  have e : Hit (proj F a) a.run a.phase := by
    unfold Hit inc
    rw [raw_iff,raw_iff]
    constructor <;> refine ⟨A.id₂ a.run,?_⟩ <;> simp only [raw,h,Bool.false_xor,Bool.xor_false,Bool.xor_self]
  exact ⟨a.run,by cases b : a.phase <;> rw [b] at e; exact .inl e; exact .inr e⟩



def locate (p : Q F x y) : Σ a : A.Hom x y, {s : Bool // Hit p a s} :=
  let t := find (c.arrows x y) (fun a => Hit p a false ∨ Hit p a true)
    (fun a => by
      letI := hits c p a false
      letI := hits c p a true
      exact inferInstance) (available p)
  match hits c p t.val false with
  | isTrue h => ⟨t.val,false,h⟩
  | isFalse h => ⟨t.val,true,t.property.resolve_left h⟩

def lift (a b : A.Hom x y) (v : Two (inc F a) (inc F b)) :
    {u : A.Hom2 a b // (F.mapHom2 u).1 = v.val} :=
  find (c.cells a b) (fun u => (F.mapHom2 u).1 = v.val) (fun _ => inferInstance) (by
    obtain ⟨u,h⟩ := v.property (raw (A:=A) a) (raw (A:=A) b) rfl rfl
    exact ⟨u,by simpa only [norm,raw,Bool.xor_false] using h⟩)

def split : Split A F where
  arrow p := (locate c p).1
  up p := ⟨_,(locate c p).2.property.1⟩
  down p := ⟨_,(locate c p).2.property.2⟩
  decode a b v := (lift c a b v).val
  reads a b v := (lift c a b v).property

theorem compatible : Compatible (split c) := fun _ => rfl

variable (w : Laws A F)

def resolution : StandardBraidedMonoidalBiequiv A (model w).toBraidedGrayMonoid :=
  braided w (split c) (compatible c)

theorem resolution_laws : Represents w (resolution c w) :=
  coherent_word_equivalence w (split c) (compatible c)

#print axioms finiteCells
#print axioms checkQ
#print axioms split
#print axioms resolution
#print axioms resolution_laws



private def signs (p : Prop) [Decidable p] : List { _s : Bool // p } :=
  if h : p then [⟨false,h⟩,⟨true,h⟩] else []

private theorem all_signs {p : Prop} [Decidable p] (v : { _s : Bool // p }) : v ∈ signs p := by
  obtain ⟨v,h⟩ := v
  cases v <;> simp [signs,h]

private def enumFin {m : Nat} (x y : Fin m) : Listing { _s : Bool // x = y } :=
  fromList (signs (x = y)) all_signs

def cyclicData (n : Nat) (hn : 0 < n) : Effective (target n hn) (targetRead n hn) :=
  finiteCells (targetRead n hn)
    (fun x y => enumFin (m:=2*n) x y)
    (fun a b => signs (a.val = b.val)) (fun v => all_signs v)

theorem cyclic_search (n : Nat) (hn : 0 < n) (even : n%2 = 0) :
    Represents (targetLaws n hn even) (resolution (cyclicData n hn) (targetLaws n hn even)) :=
  resolution_laws _ _

section
private abbrev T := target 2 (by decide)
private abbrev R := targetRead 2 (by decide)
private abbrev a := generator 2 (by decide)
private abbrev u := T.R a a
private abbrev ok := targetLaws 2 (by decide) rfl
private abbrev data := cyclicData 2 (by decide)
private abbrev e := resolution data ok

/-- The inverse obtained by search retains the odd interchange after a round trip. -/
theorem four_search :
    let p := T.inter u u
    (R.mapHom2 (e.inv.mapHom2 (e.F.mapHom2 p))).1 ≠ false := by
  have h := roundtrip_phase ok (split data) (compatible data) (T.inter u u)
  let v := T.comp₁ (T.whiskerR u (T.tensor a a)) (T.whiskerL (T.tensor a a) u)
  let d := Reverse.phase (split data) (inc R v)
  change (R.mapHom2 (e.inv.mapHom2 (e.F.mapHom2 (T.inter u u)))).1 =
    (d ^^ (true ^^ d)) at h
  have k : (d ^^ (true ^^ d)) ≠ false := by cases d <;> decide
  exact fun f => k (h.symm.trans f)
end

#print axioms cyclic_search
#print axioms four_search
end Search
end TriDHTT.CransPowers.Coherent

