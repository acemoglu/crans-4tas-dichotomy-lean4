import CransDichotomy.WordMoves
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

local notation "M" => model w
local notation "J" => embed w
local notation "j" => Pseudofunctor.mapObj (embed w)
variable {x y z t i l : A.Obj}

variable (s : Split A F) (k : Compatible s)

private theorem swapEnd {a b d e : Bool} (h : (a ⊕ₛ b ⊕ₛ d) = e) :
    (a ⊕ₛ b) = (d ⊕ₛ e) := by rw [← h]; bits
private theorem moveEnd (a b d : Bool) : (a ⊕ₛ b) = (d ⊕ₛ a ⊕ₛ b ⊕ₛ d) := by bits

private theorem finish {a b d e i f g h m n : Bool}
    (ei : i = false) (ef : f = false) (eg : g = false) (eh : h = false)
    (em : m = false) (en : n = false) (r : (a ⊕ₛ b) = (d ⊕ₛ e)) :
    (a ⊕ₛ b ⊕ₛ i ⊕ₛ f ⊕ₛ g) = (d ⊕ₛ h ⊕ₛ m ⊕ₛ n ⊕ₛ e) := by
  rw [ei,ef,eg,eh,em,en]
  simpa only [Bool.false_xor,Bool.xor_false] using r

private theorem finishId {a b d : Bool} (e : a = false) (f : b = false) (g : d = false) :
    (a ⊕ₛ b) = d := by rw [e,f,g]; rfl

private theorem finishComp {a b d e i f g : Bool} (h : a = false) (k : d = false)
    (u : i = false) (v : f = false) (t : g = false) (p : e = b) :
    (a ⊕ₛ b ⊕ₛ d) = (e ⊕ₛ i ⊕ₛ f ⊕ₛ g) := by
  rw [h,k,u,v,t,p]
  simp

def braided : StandardBraidedMonoidalBiequiv A (M).toBraidedGrayMonoid where
  homEquiv := (wordBiequivalence w s k).symm
  t := ten w
  tInv := tenInv w
  tUnit x y := cleanIso w (clean_id w _) (clean_mul w (clean_tenInv w x y) (clean_ten w x y))
  tCounit x y := cleanIso w (clean_mul w (clean_ten w x y) (clean_tenInv w x y)) (clean_id w _)
  l x _ _ v := padL w x v
  r := padR w
  e := uni w
  eInv := uniInv w
  eUnit := cleanIso w (clean_id w _) (clean_mul w (clean_uniInv w) (clean_uni w))
  eCounit := cleanIso w (clean_mul w (clean_uni w) (clean_uniInv w)) (clean_id w _)
  a x y z := cleanIso w
    (clean_mul w (clean_ten w _ _) (clean_r w _ (clean_ten w _ _)))
    (clean_mul w (clean_cast w _) (clean_mul w (clean_ten w _ _)
      (clean_mul w (clean_l w _ (clean_ten w _ _)) (clean_cast w _))))
  lu x := cleanIso w
    (clean_mul w (clean_ten w _ _) (clean_r w _ (clean_uni w)))
    (clean_mul w (clean_cast w _) (clean_cast w _))
  ru x := cleanIso w
    (clean_mul w (clean_ten w _ _) (clean_l w _ (clean_uni w)))
    (clean_mul w (clean_cast w _) (clean_cast w _))
  b := braiding w
  swap := by
    intros
    apply Subtype.ext
    simp only [Biequivalence.symm,wordBiequivalence,zv,zl,zr,zm,zwl,zwr,zt,padL_zero,padR_zero,jval,jcmp,jpos,swap_sign,shnil,rz,zc,Bool.xor_false,Bool.false_xor]
    apply finish
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    rename_i u v
    exact swapEnd (w.swap u v)
  cellsL := by
    intros
    apply Subtype.ext
    simp only [Biequivalence.symm,wordBiequivalence,zv,zl,zr,zpl,zwl,zt,padL_zero,jval,jpos,shnil,zc,Bool.xor_false,Bool.false_xor]
    exact w.wl _ _
  cellsR := by
    intros
    apply Subtype.ext
    simp only [Biequivalence.symm,wordBiequivalence,zv,zl,zr,zpr,zwr,zt,padR_zero,jval,jpos,zc,Bool.xor_false,Bool.false_xor]
    exact w.wr _ _
  idL := by
    intros
    apply Subtype.ext
    simp only [Biequivalence.symm,wordBiequivalence,zv,zl,zr,zpl,zwl,zt,padL_zero,jval,jpos,jid,shnil,zc,cz,Bool.xor_false,Bool.false_xor]
    apply finishId
    · exact eqSign F _
    · exact ze w _
    · exact ze w _
  idR := by
    intros
    apply Subtype.ext
    simp only [Biequivalence.symm,wordBiequivalence,zv,zl,zr,zpr,zwr,zt,padR_zero,jval,jpos,jid,zc,cz,Bool.xor_false,Bool.false_xor]
    apply finishId
    · exact eqSign F _
    · exact ze w _
    · exact ze w _
  compL := by
    intros
    apply Subtype.ext
    simp only [Biequivalence.symm,wordBiequivalence,zv,zl,zr,zpl,zm,zwl,zt,padL_zero,jval,jcmp,jpos,shnil,rz,zc,Bool.xor_false,Bool.false_xor]
    apply finishComp
    · exact eqSign F _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact w.cl _ _ _
  compR := by
    intros
    apply Subtype.ext
    simp only [Biequivalence.symm,wordBiequivalence,zv,zl,zr,zpr,zm,zwr,zt,padR_zero,jval,jcmp,jpos,rz,zc,Bool.xor_false,Bool.false_xor]
    apply finishComp
    · exact eqSign F _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact w.cr _ _ _
  b_move₁ := by
    intros
    apply Subtype.ext
    simp only [Biequivalence.symm,wordBiequivalence,zv,zl,zr,zm,zwl,zwr,zt,zb,padL_zero,padR_zero,jval,jcmp,jpos,moveL_sign,shnil,lz,rz,zc,cz,Bool.xor_false,Bool.false_xor]
    apply finish
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    unfold Check.slideL
    exact moveEnd _ _ _
  b_move₂ := by
    intros
    apply Subtype.ext
    simp only [Biequivalence.symm,wordBiequivalence,zv,zl,zr,zm,zwl,zwr,zt,zb,padL_zero,padR_zero,jval,jcmp,jpos,moveR_sign,shnil,lz,rz,zc,cz,Bool.xor_false,Bool.false_xor]
    apply finish
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    unfold Check.slideR
    exact moveEnd _ _ _

#print axioms braided


def cyclicBraided (n : Nat) (hn : 0 < n) (even : n%2 = 0) :=
  braided (targetLaws n hn even) (cycle n hn) (cycle_ok n hn)

section
private abbrev A₄ := target 2 (by decide)
private abbrev ok := targetLaws 2 (by decide) rfl
private abbrev E₄ := cyclicBraided 2 (by decide) rfl
private abbrev a := generator 2 (by decide)
private abbrev u := A₄.R a a

theorem four_braided :
    E₄.F.mapObj a = [a] ∧
    ((model ok).inter (E₄.F.mapHom u) (E₄.F.mapHom u)).val = true ∧
    (model ok).hom2Cat.IsEqToHom₂
      ((model ok).inter ((model ok).R [a] [a]) ((model ok).R [a] [a])) ∧
    E₄.inv.mapObj (E₄.F.mapObj a) = a := by
  refine ⟨embed_obj ok a,(swap_sign ok u u).trans rfl,(model ok).mixed_sharp [a] [a] [a] [a],?_⟩
  exact eval_j ok a
end
#print axioms cyclicBraided
#print axioms four_braided
end TriDHTT.CransPowers.Coherent.Equiv

