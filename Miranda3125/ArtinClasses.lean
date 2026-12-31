import Miranda3125.ArtinGray

/-! The homotopy category and tests separating braid classes. -/
namespace Miranda3125
open TriDHTT.CransPowers.Coherent.FreeBraid
set_option autoImplicit false
open TriDHTT TriDHTT.CransPowers TriDHTT.CransPowers.Bridge
open TriDHTT.CransPowers.Adjoint
open TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full

variable {n m k : Nat} {u v : W}

/-- Quotient by precisely the Artin congruence, not the permutation action. -/
def presentation (n : Nat) : Setoid (Arrow n n) where
  r f g := Art n f.word g.word
  iseqv := ⟨fun _ => .refl _, fun h => Art.symm h, fun h k => Art.trans h k⟩

def GroupAt (n : Nat) := Quotient (presentation n)
def cls (f : Arrow n n) : GroupAt n := Quotient.mk (presentation n) f

theorem exactClass {f g : Arrow n n} : cls f = cls g ↔ Nonempty (Two f g) :=
  ⟨fun h => ⟨⟨Quotient.exact h⟩⟩, fun ⟨p⟩ => Quotient.sound p.rel⟩

def product : GroupAt n → GroupAt n → GroupAt n :=
  Quotient.lift₂ (fun g f => cls (mul g f))
    (fun _ _ _ _ h k => Quotient.sound (Art.app h k))

theorem assoc (a b c : GroupAt n) : product (product a b) c = product a (product b c) := by
  induction a using Quotient.inductionOn with | _ a =>
  induction b using Quotient.inductionOn with | _ b =>
  induction c using Quotient.inductionOn with | _ c =>
  exact congrArg cls (strict.assoc₁ a b c)

theorem unitL (a : GroupAt n) : product (cls (ident n)) a = a := by
  induction a using Quotient.inductionOn; rfl

theorem unitR (a : GroupAt n) : product a (cls (ident n)) = a := by
  induction a using Quotient.inductionOn with | _ a =>
  exact congrArg cls (strict.comp₁_id a)

theorem inverseUnique {a b c : GroupAt n}
    (l : product b a = cls (ident n)) (r : product a c = cls (ident n)) : b = c := by
  calc
    b = product b (cls (ident n)) := (unitR _).symm
    _ = product (cls (ident n)) c := by rw [← r, ← assoc, l, r]
    _ = c := unitL _

def inverse : GroupAt n → GroupAt n :=
  Quotient.lift (fun f => cls (rev f)) (by
    intro f g h
    have e : cls f = cls g := Quotient.sound h
    apply inverseUnique (a := cls f)
    · exact exactClass.mpr ⟨(unitIso f).inv⟩
    · rw [e]; exact exactClass.mpr ⟨(counitInvIso g).inv⟩)

theorem cancel (a : GroupAt n) :
    product (inverse a) a = cls (ident n) ∧ product a (inverse a) = cls (ident n) := by
  induction a using Quotient.inductionOn with | _ f =>
  exact ⟨exactClass.mpr ⟨(unitIso f).inv⟩, exactClass.mpr ⟨(counitInvIso f).inv⟩⟩

def writhe : W → Int
  | [] => 0
  | (_,s) :: t => (if s then -1 else 1) + writhe t

theorem writheApp (a b : W) : writhe (a++b) = writhe a + writhe b := by
  induction a with
  | nil => simp [writhe]
  | cons g t ih => simp only [List.cons_append, writhe, ih, Int.add_assoc]

theorem Art.writheEq (h : Art n u v) : writhe u = writhe v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k
  | app _ _ h k => rw [writheApp, writheApp, h, k]
  | far => simp only [writhe]; omega
  | cancel g => rcases g with ⟨i, t⟩; cases t <;> rfl
  | iii => rfl

def powers (k : Nat) : Arrow 2 2 :=
  ⟨List.replicate k (pos 0), rfl, by
    intro g h
    rw [(List.mem_replicate.mp h).2]; exact Nat.le_refl _⟩

theorem powerWrithe (k : Nat) : writhe (powers k).word = (k : Int) := by
  change writhe (List.replicate k (pos 0)) = _
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; change 1 + _ = _; omega

theorem swapCons {X : Type} (a : X) (t : List X) (i : Nat) :
    swapAt (i+1) (a::t) = a :: swapAt i t := by
  cases t <;> cases i <;> rfl

theorem swapIII {X : Type} (i : Nat) (t : List X) (p : i+3 ≤ t.length) :
    swapAt i (swapAt (i+1) (swapAt i t)) =
    swapAt (i+1) (swapAt i (swapAt (i+1) t)) := by
  induction i generalizing t with
  | zero =>
    match t with
    | _::_::_::_ => rfl
    | [] | [_] | [_,_] => simp at p
  | succ i ih =>
    cases t with
    | nil => simp at p
    | cons a t =>
      simp only [swapCons]
      rw [ih t (by simp only [List.length_cons] at p; omega)]

theorem Art.action {X : Type} (h : Art n u v) (t : List X) (p : n ≤ t.length) :
    applyWord u t = applyWord v t := by
  induction h generalizing t with
  | refl => rfl
  | symm _ ih => exact (ih t p).symm
  | trans _ _ h k => exact (h t p).trans (k t p)
  | app _ _ h k => rw [applyWord_append, applyWord_append, k t p, h _ (by simpa using p)]
  | far g j _ _ d => exact swapAt_comm ((comm_iff _ _).mpr d) t
  | cancel g => exact swapAt_involutive g.1 t
  | iii i d => exact swapIII i t (Nat.le_trans d p)

def s0 : Arrow 3 3 := right (cross 1 1) 1
def s1 : Arrow 3 3 := left 1 (cross 1 1)
theorem noncommuting : ¬ Nonempty (Two (mul s0 s1) (mul s1 s0)) := by
  rintro ⟨p⟩
  have h := p.rel.action [0,1,2] (Nat.le_refl 3)
  change [2,0,1] = [1,2,0] at h
  contradiction

theorem yangBaxter :
    mul s0 (mul s1 s0) ≠ mul s1 (mul s0 s1) ∧
    Nonempty (Two (mul s0 (mul s1 s0)) (mul s1 (mul s0 s1))) := by
  refine ⟨fun h => ?_, ⟨⟨.iii 0 (Nat.le_refl _)⟩⟩⟩
  have k := congrArg Arrow.word h
  change [pos 0,pos 1,pos 0] = [pos 1,pos 0,pos 1] at k
  contradiction

theorem notStrict : ¬ ∃ f : Arrow 2 2, mul f (cross 1 1) = ident 2 := by
  rintro ⟨f,e⟩
  have h := congrArg (fun g => g.word.length) e
  change (f.word ++ [pos 0]).length = 0 at h
  simp at h

theorem powersDistinct (h : Nonempty (Two (powers m) (powers k))) : m = k := by
  obtain ⟨p⟩ := h
  have e := p.rel.writheEq
  rw [powerWrithe, powerWrithe] at e
  omega

theorem notSymmetric : ¬ Nonempty (Two (mul (cross 1 1) (cross 1 1)) (ident 2)) :=
  fun h => Nat.noConfusion (powersDistinct (m := 2) (k := 0) h)

#print axioms exactClass
#print axioms cancel
#print axioms powersDistinct
#print axioms notStrict
#print axioms notSymmetric
#print axioms noncommuting
#print axioms yangBaxter
end Miranda3125
