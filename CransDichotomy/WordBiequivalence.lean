import CransDichotomy.WordTransport
/-!
# The word biequivalence with chosen local lifts
-/
namespace TriDHTT.CransPowers.Coherent.Equiv
open Bridge Check GeneralWord Mark Reduction.Resolution Label Reverse WordBridge
set_option autoImplicit false
local infixr:60 " ⊕ₛ " => Bool.xor
private theorem twice (x y : Bool) : (x ⊕ₛ x ⊕ₛ y) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

local macro "bits" : tactic => `(tactic|
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, twice, Bool.xor_self,
    Bool.xor_false, Bool.false_xor, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true])


variable {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F)
local notation "D" => Bicategory.ofStrict2Cat (quotient w)
local notation "V" => Word.read (A:=A) (id : A.Obj → A.Obj)
local notation "W" => wordStrict2Cat w (id : A.Obj → A.Obj)
local notation "B" => Bicategory.ofStrict2Cat (W)

variable (s : Split A F) (k : Compatible s)
local notation "E" => Reverse.descend s k w
local notation "I" => inclusion w
local notation "H" => Pseudofunctor.comp (E) (I)
local notation "L" => Pseudofunctor.comp (I) (E)

def da (s : Split A F) : Phase A.homBicat := fun u => Reverse.phase s (inc F u)
def dq (s : Split A F) : Phase (D) := fun u => Reverse.phase s u

theorem originalDelta : Delta (original w) (H) (Pseudofunctor.id A.homBicat) (da s) where
  cells := by
    intro x y a b u
    change ((F.mapHom2 u).1 ⊕ₛ Reverse.phase s (inc F a)) =
      (Reverse.phase s (inc F b) ⊕ₛ (F.mapHom2 (Reverse.map s (liftCell F u))).1)
    rw [map_val s k,lift_val,twice]
  unit x := by
    change (F.mapHom2 (A.id₂ (A.id₁ x))).1 = (Reverse.phase s (one F x) ⊕ₛ
      (F.mapHom2 (A.vcomp (Reverse.map s (ident (one F x))) (unitCell s x))).1)
    have e := (original w).v (Reverse.map s (ident (one F x))) (unitCell s x)
    have t : (F.mapHom2 (Reverse.map s (ident (one F x)))).1 = false :=
      (congrArg (fun u => (F.mapHom2 u).1) ((E).map_id₂ (one F x))).trans ((original w).i _)
    exact ((original w).i _).trans (by
      change false = (_ ⊕ₛ (original w).val _)
      rw [e]
      change false = (_ ⊕ₛ (F.mapHom2 _).1 ⊕ₛ (F.mapHom2 _).1)
      rw [t,unit_val s k,Bool.false_xor,Bool.xor_self])
  comp := by
    intro x y z a b
    change (Reverse.phase s (inc F (A.comp₁ a b)) ⊕ₛ
      (original w).val (A.vcomp (Reverse.map s (cmp F a b)) (Reverse.tensor s (inc F a) (inc F b)))) =
      ((original w).val (A.id₂ _) ⊕ₛ Reverse.phase s (inc F b) ⊕ₛ Reverse.phase s (inc F a) ⊕ₛ
        (F.mapCompHom a b).1 ⊕ₛ (F.mapCompHom (s.arrow (inc F a)) (s.arrow (inc F b))).1)
    erw [(original w).v,(original w).i]
    change (_ ⊕ₛ (F.mapHom2 _).1 ⊕ₛ (F.mapHom2 _).1) = _
    erw [map_val s k,cmp_val,tensor_val s k]
    simp only [cost,pos_inc,cz]
    bits

theorem baseDelta : Delta (base w) (L) (Pseudofunctor.id (D)) (dq w s) where
  cells := by
    intro x y a b u
    change (u.val ⊕ₛ Reverse.phase s a) =
      (Reverse.phase s b ⊕ₛ (liftCell F (Reverse.map s u)).val)
    erw [lift_val,map_val s k,twice]
  unit x := by
    change false = (Reverse.phase s (one F x) ⊕ₛ (liftCell F (unitCell s x)).val ⊕ₛ false)
    erw [lift_val,unit_val s k,Bool.xor_false,Bool.xor_self]
  comp := by
    intro x y z a b
    change (Reverse.phase s (compose a b) ⊕ₛ (liftCell F (Reverse.tensor s a b)).val ⊕ₛ
      (cmp F (s.arrow a) (s.arrow b)).val) =
      (false ⊕ₛ Reverse.phase s b ⊕ₛ Reverse.phase s a ⊕ₛ c (pos a) (pos b) ⊕ₛ c Label.nil Label.nil)
    erw [lift_val,cmp_val,tensor_val s k,cz]
    unfold cost
    bits


def basePair : Pair (base w) (L) (Pseudofunctor.id (D)) (dq w s) :=
  sameObjects (base w) (L) (Pseudofunctor.id (D)) rfl
    (fun p => ⟨s.up p,s.down p,
      Subtype.ext (show ((s.down p).val ⊕ₛ (s.up p).val) = false from
        (congrArg (fun u => u ⊕ₛ (s.up p).val) (k p)).trans (Bool.xor_self _)),
      Subtype.ext (show ((s.up p).val ⊕ₛ (s.down p).val) = false from
        (congrArg (fun u => (s.up p).val ⊕ₛ u) (k p)).trans (Bool.xor_self _))⟩)
    (dq w s) (baseDelta w s k) (fun _ => rfl)

def originalIso {x y : A.Obj} (u : A.Hom x y) :
    A.homBicat.Iso2 (s.arrow (inc F u)) u where
  hom := s.decode _ _ (s.up (inc F u))
  inv := s.decode _ _ (s.down (inc F u))
  inv_hom := by
    apply w.faithful
    refine ((original w).v _ _).trans (Eq.trans ?_ ((original w).i _).symm)
    change ((F.mapHom2 _).1 ⊕ₛ (F.mapHom2 _).1) = false
    erw [s.reads,s.reads,down_val s k]
    exact Bool.xor_self _
  hom_inv := by
    apply w.faithful
    refine ((original w).v _ _).trans (Eq.trans ?_ ((original w).i _).symm)
    change ((F.mapHom2 _).1 ⊕ₛ (F.mapHom2 _).1) = false
    erw [s.reads,s.reads,down_val s k]
    exact Bool.xor_self _

def originalPair : Pair (original w) (H) (Pseudofunctor.id A.homBicat) (da s) :=
  sameObjects (original w) (H) (Pseudofunctor.id A.homBicat) rfl (fun u => originalIso w s k u) (da s)
    (originalDelta w s k) (fun u => s.reads _ _ (s.up (inc F u)))

def counit : PseudonaturalAdjointEquiv
    (Pseudofunctor.comp (evaluate w s k) (embed w)) (Pseudofunctor.id A.homBicat) := by
  rw [zig]
  exact (originalPair w s k).adj

def unit : PseudonaturalAdjointEquiv (Pseudofunctor.id (B))
    (Pseudofunctor.comp (embed w) (evaluate w s k)) := by
  apply PseudonaturalAdjointEquiv.symm
  apply Pair.adj (P:=words w) (d:=fun {_ _} a => Reverse.phase s a)
  apply rePair w
  rw [zag]
  exact indexPair w (basePair w s k)

def wordBiequivalence : Biequivalence (model w).homBicat A.homBicat where
  toFun := evaluate w s k
  invFun := embed w
  unit := unit w s k
  counit := counit w s k

#print axioms unit
#print axioms counit
#print axioms wordBiequivalence



def cyclic (n : Nat) (hn : 0 < n) (even : n%2 = 0) :=
  wordBiequivalence (targetLaws n hn even) (cycle n hn) (cycle_ok n hn)

section
private abbrev M := target 2 (by decide)
private abbrev ok := targetLaws 2 (by decide) rfl
private abbrev a := generator 2 (by decide)
private abbrev u := M.R a a
private abbrev N : M.Hom2 u u := ⟨true,rfl⟩

theorem roundtrip_phase {x y : A.Obj} {u v : A.Hom x y} (p : A.Hom2 u v) :
    (F.mapHom2 ((wordBiequivalence w s k).toFun.mapHom2
      ((wordBiequivalence w s k).invFun.mapHom2 p))).1 =
      (Reverse.phase s (inc F v) ⊕ₛ (F.mapHom2 p).1 ⊕ₛ Reverse.phase s (inc F u)) := by
  have ee : ((embed w).mapHom2 p).val = (F.mapHom2 p).1 := by
    change ((erase w (embed w)).mapHom2 p).val = _
    rw [forget_embed]
    exact lift_val F p
  change (F.mapHom2 (Reverse.map s ((embed w).mapHom2 p))).1 = _
  erw [map_val s k,ee]
  have t (f : A.Hom x y) : Reverse.phase s ((embed w).mapHom f) = Reverse.phase s (inc F f) := by
    change Reverse.phase s ((erase w (embed w)).mapHom f) = _
    rw [forget_embed]
    rfl
  erw [t,t]

theorem four_noncollapse :
    let e := cyclic 2 (by decide) rfl
    e.toFun.mapHom2 (e.invFun.mapHom2 N) ≠ e.toFun.mapHom2 (e.invFun.mapHom2 (M.id₂ u)) := by
  dsimp only
  intro h
  have p := roundtrip_phase ok (cycle 2 (by decide)) (cycle_ok 2 (by decide)) N
  have q := roundtrip_phase ok (cycle 2 (by decide)) (cycle_ok 2 (by decide)) (M.id₂ u)
  exact Bool.false_ne_true (q.symm.trans ((congrArg (fun r => ((targetRead 2 (by decide)).mapHom2 r).1) h.symm).trans p))
end
#print axioms cyclic
#print axioms four_noncollapse
end TriDHTT.CransPowers.Coherent.Equiv

