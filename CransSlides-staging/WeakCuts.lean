import WeakPaths
namespace TriDHTT.CransPowers.Adjoint.Wire.Packed
open Bridge FreeBraid Coherent.Diamond
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided} {x y z i j : A.Obj}
def right (a : A.Obj) (P : SetC A) : SetC A := fun z =>
  ∃ (x y : A.Obj) (f g : A.Hom x y) (t : A.Hom2 f g), P (.of t) ∧ z = .of (A.whiskerR2 t a)

theorem rpack {f g : A.Hom x y} (u : A.Hom2 f g) (a : A.Obj) :
    pack (A.whiskerR2 u a) = right a (pack u) := by
  funext b; apply propext; constructor
  · intro h; exact ⟨_,_,_,_,u,rfl,h⟩
  · rintro ⟨_,_,_,_,_,h,k⟩; unfold pack at h; cases h; exact k

theorem rhoriz {f g : A.Hom x y} {p q : A.Hom y z}
    (v : A.Hom2 p q) (u : A.Hom2 f g) (a : A.Obj) :
    right a (H (pack v) (pack u)) = H (right a (pack v)) (right a (pack u)) := by
  rw [← ph,← rpack,← rpack,← rpack,← ph]
  have k := congrArg (pack (A := A)) (A.G.whiskerR₃_hcomp v u a)
  exact (vl _ _).symm.trans (k.trans (vr _ _))

theorem rid (u : A.Hom x y) (a : A.Obj) : right a (I u) = I (A.whiskerR u a) := by
  rw [I,← rpack]; exact congrArg (pack (A := A)) (A.G.whiskerR₃_id _ _)

theorem triangle {f : A.Hom x y} {g : A.Hom y x}
    {u : IsoA A (A.id₁ x) (A.comp₁ g f)} {v : IsoA A (A.id₁ y) (A.comp₁ f g)}
    (h : Zigzag A.toGrayMonoid f g u v) :
    H (pack v.hom) (I f) = H (I f) (pack u.hom) := by
  rw [← ph,← ph]
  exact (congrArg (pack (A := A)) h).trans ((vl _ _).trans (vr _ _))

variable (A)
def U (i : Nat) (s : Bool) (l : List A.Obj) := pack (A := A) (expandStep A i s l).hom
def unitAt (s : Bool) (a b : A.Obj) :
    IsoA A (A.id₁ (A.tensor a b)) (A.comp₁ (braid A (!s) b a) (braid A s a b)) := by
  cases s
  · exact A.cup a b
  · exact A.capInv b a

theorem U_nil (n : Nat) (s : Bool) : U A n s [] = I (A.id₁ A.unit) := by
  cases n <;> exact identity _
theorem U_one (n : Nat) (s : Bool) (a : A.Obj) :
    U A n s [a] = I (A.id₁ (A.tensor a A.unit)) := by
  cases n <;> exact identity _
theorem U_zero (a b : A.Obj) (s : Bool) (l : List A.Obj) :
    U A 0 s (a::b::l) = right (foldObj A l) (pack (unitAt A s a b).hom) := by
  cases s <;> unfold U expandStep <;> unfold expand0 <;>
    erw [eql,eqr,reP] <;> exact rpack _ _
theorem U_cons (n : Nat) (s : Bool) (a : A.Obj) (l : List A.Obj) :
    U A (n+1) s (a::l) = L a (U A n s l) := by
  cases l with
  | nil =>
    rw [U_one,U_nil,L_I]; exact congrArg (I (A := A)) (A.G.whiskerL₂_id _ _).symm
  | cons b t =>
    unfold U; conv => lhs; unfold expandStep
    erw [eql,eqr]; exact pl _ _
theorem U_two (n : Nat) (s : Bool) (a b : A.Obj) (l : List A.Obj) :
    U A (n+2) s (a::b::l) = L (A.tensor a b) (U A n s l) := by
  rw [U_cons,U_cons]; exact ll _ _ _

theorem triangleAt (s : Bool) (a b : A.Obj) :
    H (pack (unitAt A (!s) b a).hom) (I (braid A s a b)) =
      H (I (braid A s a b)) (pack (unitAt A s a b).hom) := by
  cases s
  · exact triangle (A := A) (A.triangleR a b)
  · exact triangle (A := A) (A.triangleS b a)

/-- The local diamond on three alternating letters is exactly the triangle,
transported along the common prefix and suffix. -/
theorem zig (n : Nat) (s : Bool) (l : List A.Obj) :
    H (U A n (!s) (swapAt n l)) (S A n s l) = H (S A n s l) (U A n s l) := by
  induction n generalizing l with
  | zero =>
    match l with
    | [] => rw [show swapAt 0 ([] : List A.Obj) = [] from rfl,U_nil,U_nil,S_nil]
    | [a] => rw [show swapAt 0 [a] = [a] from rfl,U_one,U_one,S_single]
    | a::b::l =>
      change H (U A 0 (!s) (b::a::l)) _ = _
      rw [U_zero,S_zero,U_zero,← rid,← rhoriz,← rhoriz,triangleAt]
  | succ n ih =>
    cases l with
    | nil => rw [show swapAt (n+1) ([] : List A.Obj) = [] from rfl,U_nil,U_nil,S_nil]
    | cons a l =>
      rw [swUp,U_cons,S_cons,U_cons]
      have h := congrArg (L a) (ih l)
      unfold U S at h
      erw [← ph,← ph,lh,lh] at h
      exact h

variable (l : List A.Obj)
theorem cut_image {a b : Step} (h : Opp a b) (t : W) :
    see (edge A l (.cut h t)) = H (U A b.1 b.2 (applyWord t l)) (I (evalWord A t l)) := by
  have e : a = invStep b := by
    refine Prod.ext h.1 ?_
    change a.2 = !b.2
    have k := h.2
    cases ha : a.2 <;> cases hb : b.2 <;> simp_all
  subst a
  rw [edge]
  dsimp only [erase,Slide.seq,Slide.rev,group,replace,dropUnit]
  erw [pure_l (Link.Pure.rev (Link.pure_eq _)),pure_r _ (Link.pure_eq _),see_pre,see_cast]
  rfl
theorem cut_under (a : Step) {b c : Step} (h : Opp b c) :
    see (edge A l (.under a (.cut h []))) = H (S A a.1 a.2 l) (U A c.1 c.2 l) := by
  erw [edge,see_map,cut_image]
  change H (S A a.1 a.2 (swapAt b.1 (swapAt c.1 l))) (H (U A c.1 c.2 l) (I (A.id₁ _))) = _
  rw [h.1,swapAt_involutive]; exact congrArg (H _) (pre_id _)

theorem cut_over {a b : Step} (h : Opp a b) (c : Step) :
    see (edge A l (.cut h [c])) =
      H (U A b.1 b.2 (swapAt c.1 l)) (S A c.1 c.2 l) := by
  rw [cut_image,S_one]; rfl
#print axioms zig
#print axioms cut_image
variable {x y z w : A.Obj} {a b c : A.Hom x y} {f g h : A.Hom y z}
  {p q : A.Hom z w}

theorem assocCut (u : A.Hom2 p q) (v : A.Hom2 f g) (t : A.Hom2 a b) :
    H (H (pack u) (pack v)) (pack t) = H (pack u) (H (pack v) (pack t)) := by
  rw [← ph, ← ph, ← ph, ← ph]
  have k := congrArg (pack (A := A)) (A.hom2Cat.hcomp_assoc u v t)
  exact (vl _ _).symm.trans (k.trans (vr _ _))

theorem zigSuffix (n : Nat) (s : Bool) (m : List A.Obj) {o : A.Obj}
    (p : A.Hom o (foldObj A m)) :
    H (U A n (!s) (swapAt n m)) (I (A.comp₁ (evalStep A n s m) p)) =
    H (S A n s m) (H (U A n s m) (I p)) := by
  rw [← hh]
  unfold U S I
  rw [← assocCut,← assocCut]
  exact congrArg (fun e => H e (I p)) (zig A n s m)

theorem overlap {a b : Step} (h : Opp a b) (k : Opp b a) (t : W) :
    edge A l (.cut h (a :: t)) = edge A l (.under a (.cut k t)) := by
  have e : b = invStep a := by
    refine Prod.ext k.1 ?_
    change b.2 = !a.2
    have z := k.2
    cases ha : a.2 <;> cases hb : b.2 <;> simp_all
  subst b
  apply faithful
  rw [cut_image]
  erw [edge,see_map,cut_image]
  change _ = H (S A a.1 a.2 (swapAt a.1 (swapAt a.1 (applyWord t l)))) _
  rw [swapAt_involutive]
  exact zigSuffix A a.1 a.2 _ _
end TriDHTT.CransPowers.Adjoint.Wire.Packed
