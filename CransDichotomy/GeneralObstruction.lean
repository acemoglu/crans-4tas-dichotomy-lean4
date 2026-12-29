import CransDichotomy.Bridge

/-!
# General Periodicity and Finite-Presentation Obstruction for Crans 4-tas

This module generalizes the finite/periodic Crans 4-tas obstruction from the
single target `Four` to **every** braided Gray-monoid `B : BraidedGrayMonoid`
equipped with a Koszul comparison `F : KoszulComparison B.G B.o` detecting an
odd self-braiding `B.R y y` at some object `y : B.Obj`.

Main results (100% constructive, zero `sorry`, zero `Classical.choice`,
strictly `⊆ [propext, Quot.sound]`):
- `pullbackGeneral`: pulls back any `KoszulComparison B.G B.o` along any
  `StandardBraidedMonoidalBiequiv A B` to a `KoszulComparison A.G A.o`
  via `Pseudofunctor.comp F.P E.homEquiv.toFun`.
- `detectsGeneral`: given any object `y : B.Obj` with odd self-braiding `B.R y y`,
  the lifted object `x := E.homEquiv.invFun.mapObj y` in `A` has odd
  self-braiding `A.R x x` under `pullbackGeneral E F`.
- `general_powers_injective`: for any `StandardCrans4Tas A` admitting a
  `StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid B` to an odd-braided `B`,
  all tensor powers `A.power x m` of the lifted object `x` are pairwise distinct.
- `general_no_periodic` and `general_no_finite`: no periodic-power and no
  finite-object `StandardCrans4Tas` can be braided-monoidally biequivalent to
  **any** odd-braided `BraidedGrayMonoid B`.
-/

set_option autoImplicit false

namespace TriDHTT.CransPowers.General

open TriDHTT.CransPowers
open TriDHTT.CransPowers.Bridge

/-! ## 1. Boolean Algebra & General `SuperB` Readout Calculus -/

private theorem xor_cancel_left (a b c : Bool) (h : xor a b = xor a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem xor_solve (a b c d : Bool) (h : xor a b = xor c d) :
    a = xor (xor b c) d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem xor_eq_of_xor_false (a b : Bool) (h : xor a b = false) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem xor_swap_eq (a b c d : Bool)
    (h : xor a b = xor c d) : xor a c = xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

section ReadoutCalculus
variable {G : GrayCategory} {o : G.Obj}

/-- General compositor phase of a `SuperB` readout `P` on arbitrary composable 1-cells. -/
private def ph (P : Readout G o) {x y z : G.Hom₁ o o}
    (g : G.Hom₂ y z) (f : G.Hom₂ x y) : Bool :=
  (P.mapCompHom g f).1

/-- Any 2-cell in `B.homBicat` forces equal `SuperB` parities on its endpoints. -/
private theorem readout_hom2_eq (P : Readout G o) {x y : G.Hom₁ o o}
    {f g : G.Hom₂ x y} (α : G.Hom₃ f g) :
    P.mapHom f = P.mapHom g :=
  (P.mapHom2 α).2

/-- `P.mapHom` is additive (mod 2) on 1-cell composition. -/
private theorem readout_comp (P : Readout G o) {x y z : G.Hom₁ o o}
    (g : G.Hom₂ y z) (f : G.Hom₂ x y) :
    P.mapHom ((G.hom o o).comp₁ g f) = xor (P.mapHom g) (P.mapHom f) :=
  (P.mapCompHom g f).2.symm

/-- Vertical composition of 2-cells adds signs in `Bool`. -/
private theorem readout_vcomp (P : Readout G o) {x y : G.Hom₁ o o}
    {f g h : G.Hom₂ x y} (v : G.Hom₃ g h) (u : G.Hom₃ f g) :
    (P.mapHom2 ((G.hom o o).vcomp v u)).1 =
      xor (P.mapHom2 v).1 (P.mapHom2 u).1 :=
  congrArg Subtype.val (P.map_vcomp v u)

/-- Canonical `eqToHom₂` carries sign `false` (+1). -/
private theorem readout_eqToHom₂ (P : Readout G o) {x y : G.Hom₁ o o}
    {f g : G.Hom₂ x y} (h : f = g) :
    (P.mapHom2 ((G.hom o o).eqToHom₂ h)).1 = false := by
  cases h
  exact congrArg Subtype.val (P.map_id₂ f)

/-- `P.map_assoc` in `SuperB` gives the 2-cocycle equation for `ph P`. -/
private theorem readout_phase_cocycle (P : Readout G o) {w x y z : G.Hom₁ o o}
    (h : G.Hom₂ y z) (g : G.Hom₂ x y) (f : G.Hom₂ w x) :
    xor (ph P ((G.hom o o).comp₁ h g) f) (ph P h g) =
      xor (ph P h ((G.hom o o).comp₁ g f)) (ph P g f) := by
  have ha := congrArg Subtype.val (P.map_assoc h g f)
  have hL :
      (SuperB.vcomp
        (P.mapHom2 ((Bicategory.ofStrict2Cat (G.hom o o)).assocHom h g f))
        (SuperB.vcomp
          (P.mapCompHom ((G.hom o o).comp₁ h g) f)
          (SuperB.hcomp (P.mapCompHom h g) (SuperB.id₂ (P.mapHom f))))).1 =
      xor (ph P ((G.hom o o).comp₁ h g) f) (ph P h g) := by
    have heq : (P.mapHom2 ((Bicategory.ofStrict2Cat (G.hom o o)).assocHom h g f)).1 = false :=
      readout_eqToHom₂ P ((G.hom o o).assoc₁ h g f)
    change xor (P.mapHom2 ((Bicategory.ofStrict2Cat (G.hom o o)).assocHom h g f)).1
      (xor (ph P ((G.hom o o).comp₁ h g) f) (xor (ph P h g) false)) = _
    rw [heq]; cases ph P ((G.hom o o).comp₁ h g) f <;> cases ph P h g <;> rfl
  have hR :
      (SuperB.vcomp
        (P.mapCompHom h ((G.hom o o).comp₁ g f))
        (SuperB.vcomp
          (SuperB.hcomp (SuperB.id₂ (P.mapHom h)) (P.mapCompHom g f))
          (SuperB.assocHom (P.mapHom h) (P.mapHom g) (P.mapHom f)))).1 =
      xor (ph P h ((G.hom o o).comp₁ g f)) (ph P g f) := by
    change xor (ph P h ((G.hom o o).comp₁ g f))
      (xor (xor false (ph P g f)) (SuperGray.homCore.eqToHom₂ _).1) = _
    rw [SuperGray.homCore_eqToHom₂]
    cases ph P h ((G.hom o o).comp₁ g f) <;> cases ph P g f <;> rfl
  rw [← hL, ← hR]
  exact ha

/-- Sign of left-whiskering `whiskerL g α` under `P`. -/
private theorem readout_whiskerL₁ (P : Readout G o) {x y z : G.Hom₁ o o}
    (g : G.Hom₂ y z) {f₁ f₂ : G.Hom₂ x y} (α : G.Hom₃ f₁ f₂) :
    (P.mapHom2 ((G.hom o o).whiskerL g α)).1 =
      xor (xor (ph P g f₁) (ph P g f₂)) (P.mapHom2 α).1 := by
  have hn := congrArg Subtype.val (P.mapComp_natural ((G.hom o o).id₂ g) α)
  have hid : (P.mapHom2 ((G.hom o o).id₂ g)).1 = false :=
    congrArg Subtype.val (P.map_id₂ g)
  change xor (P.mapHom2 ((G.hom o o).whiskerL g α)).1 (ph P g f₁) =
    xor (ph P g f₂) (xor (P.mapHom2 ((G.hom o o).id₂ g)).1 (P.mapHom2 α).1) at hn
  rw [hid, Bool.false_xor] at hn
  exact xor_solve _ _ _ _ hn

/-- Sign of right-whiskering `whiskerR β f` under `P`. -/
private theorem readout_whiskerR₁ (P : Readout G o) {x y z : G.Hom₁ o o}
    {g₁ g₂ : G.Hom₂ y z} (β : G.Hom₃ g₁ g₂) (f : G.Hom₂ x y) :
    (P.mapHom2 ((G.hom o o).whiskerR β f)).1 =
      xor (xor (ph P g₁ f) (ph P g₂ f)) (P.mapHom2 β).1 := by
  have hn := congrArg Subtype.val (P.mapComp_natural β ((G.hom o o).id₂ f))
  have hid : (P.mapHom2 ((G.hom o o).id₂ f)).1 = false :=
    congrArg Subtype.val (P.map_id₂ f)
  change xor (P.mapHom2 ((G.hom o o).whiskerR β f)).1 (ph P g₁ f) =
    xor (ph P g₂ f) (xor (P.mapHom2 β).1 (P.mapHom2 ((G.hom o o).id₂ f)).1) at hn
  rw [hid, Bool.xor_false] at hn
  exact xor_solve _ _ _ _ hn

end ReadoutCalculus

/-! ## 2. General Pullback of `KoszulComparison` Along Any `StandardBraidedMonoidalBiequiv` -/

/-- Pull back **any** `KoszulComparison B.G B.o` along **any**
`StandardBraidedMonoidalBiequiv A B` to obtain a `KoszulComparison A.G A.o`. -/
def pullbackGeneral {A B : BraidedGrayMonoid}
    (E : StandardBraidedMonoidalBiequiv A B)
    (F : KoszulComparison B.G B.o) : KoszulComparison A.G A.o where
  P := Pseudofunctor.comp F.P E.homEquiv.toFun
  padL x u := by
    let Q := E.homEquiv.toFun
    have hl := readout_hom2_eq F.P (E.l x u.cell).hom
    rw [readout_comp F.P, readout_comp F.P] at hl
    have h1 : F.P.mapHom (Q.mapHom (A.whiskerL x u.cell)) =
        F.P.mapHom (B.whiskerL (Q.mapObj x) (Q.mapHom u.cell)) := by
      have hl' : xor (F.P.mapHom (E.t x u.base)) (F.P.mapHom (B.whiskerL (Q.mapObj x) (Q.mapHom u.cell))) =
          xor (F.P.mapHom (E.t x u.base)) (F.P.mapHom (Q.mapHom (A.whiskerL x u.cell))) := by
        rw [hl]; cases F.P.mapHom (Q.mapHom (A.whiskerL x u.cell)) <;> cases F.P.mapHom (E.t x u.base) <;> rfl
      exact (xor_cancel_left _ _ _ hl').symm
    change F.P.mapHom (Q.mapHom (A.whiskerL x u.cell)) = F.P.mapHom (Q.mapHom u.cell)
    rw [h1]
    exact F.padL (Q.mapObj x) ⟨Q.mapObj u.base, Q.mapHom u.cell⟩
  padR u y := by
    let Q := E.homEquiv.toFun
    have hr := readout_hom2_eq F.P (E.r u.cell y).hom
    rw [readout_comp F.P, readout_comp F.P] at hr
    have h1 : F.P.mapHom (Q.mapHom (A.whiskerR u.cell y)) =
        F.P.mapHom (B.whiskerR (Q.mapHom u.cell) (Q.mapObj y)) := by
      have hr' : xor (F.P.mapHom (E.t u.base y)) (F.P.mapHom (B.whiskerR (Q.mapHom u.cell) (Q.mapObj y))) =
          xor (F.P.mapHom (E.t u.base y)) (F.P.mapHom (Q.mapHom (A.whiskerR u.cell y))) := by
        rw [hr]; cases F.P.mapHom (Q.mapHom (A.whiskerR u.cell y)) <;> cases F.P.mapHom (E.t u.base y) <;> rfl
      exact (xor_cancel_left _ _ _ hr').symm
    change F.P.mapHom (Q.mapHom (A.whiskerR u.cell y)) = F.P.mapHom (Q.mapHom u.cell)
    rw [h1]
    exact F.padR ⟨Q.mapObj u.base, Q.mapHom u.cell⟩ (Q.mapObj y)
  square u v := by
    let Q := E.homEquiv.toFun
    let x := u.base
    let y := v.base
    let T := E.t x y
    let uR := A.whiskerR u.cell y
    let vL := A.whiskerL x v.cell
    let bR := B.whiskerR (Q.mapHom u.cell) (Q.mapObj y)
    let bL := B.whiskerL (Q.mapObj x) (Q.mapHom v.cell)
    -- Apply (F.P.mapHom2 _).1 to both sides of E.swap u.cell v.cell
    have hsw := congrArg (fun α => (F.P.mapHom2 α).1) (E.swap u.cell v.cell)
    simp only [readout_vcomp, readout_whiskerR₁, readout_whiskerL₁, readout_eqToHom₂] at hsw
    -- Collect the 6 cocycle identities along the assoc₁ steps
    have c1 := readout_phase_cocycle F.P (Q.mapHom uR) (Q.mapHom vL) T
    have c2 := readout_phase_cocycle F.P (Q.mapHom uR) T bL
    have c3 := readout_phase_cocycle F.P T bR bL
    have c4 := readout_phase_cocycle F.P (Q.mapHom vL) (Q.mapHom uR) T
    have c5 := readout_phase_cocycle F.P (Q.mapHom vL) T bR
    have c6 := readout_phase_cocycle F.P T bL bR
    -- Target Koszul square in B on loops ⟨Q.mapObj x, Q.mapHom u.cell⟩ and ⟨Q.mapObj y, Q.mapHom v.cell⟩
    have hB := F.square ⟨Q.mapObj x, Q.mapHom u.cell⟩ ⟨Q.mapObj y, Q.mapHom v.cell⟩
    change xor (F.P.mapHom2 (B.inter (Q.mapHom u.cell) (Q.mapHom v.cell))).1 (ph F.P bR bL) =
      xor (ph F.P bL bR) (SuperGray.inter (F.P.mapHom (Q.mapHom u.cell)) (F.P.mapHom (Q.mapHom v.cell))).1 at hB
    -- Goal in terms of xor and ph
    change xor (F.P.mapHom2 (Q.mapHom2 (A.inter u.cell v.cell))).1
        (xor (F.P.mapHom2 (Q.mapCompHom uR vL)).1 (ph F.P (Q.mapHom uR) (Q.mapHom vL))) =
      xor (xor (F.P.mapHom2 (Q.mapCompHom vL uR)).1 (ph F.P (Q.mapHom vL) (Q.mapHom uR)))
        (SuperGray.inter (F.P.mapHom (Q.mapHom u.cell)) (F.P.mapHom (Q.mapHom v.cell))).1
    -- Generalize all boolean atoms to close by pure Z/2 (Bool) cancellation:
    revert hsw c1 c2 c3 c4 c5 c6 hB
    generalize (F.P.mapHom2 (Q.mapHom2 (A.inter u.cell v.cell))).1 = aInter
    generalize (F.P.mapHom2 (Q.mapCompHom uR vL)).1 = qCompRL
    generalize (F.P.mapHom2 (Q.mapCompHom vL uR)).1 = qCompLR
    generalize (F.P.mapHom2 (E.l x v.cell).hom).1 = sL
    generalize (F.P.mapHom2 (E.r u.cell y).hom).1 = sR
    generalize (F.P.mapHom2 (B.inter (Q.mapHom u.cell) (Q.mapHom v.cell))).1 = bInter
    generalize (SuperGray.inter (F.P.mapHom (Q.mapHom u.cell)) (F.P.mapHom (Q.mapHom v.cell))).1 = kSign
    generalize ph F.P (Q.mapHom (A.comp₁ uR vL)) T = p1
    generalize ph F.P (Q.mapHom (A.comp₁ vL uR)) T = p2
    generalize ph F.P (B.comp₁ (Q.mapHom uR) (Q.mapHom vL)) T = p3
    generalize ph F.P (Q.mapHom uR) (Q.mapHom vL) = p4
    generalize ph F.P (Q.mapHom uR) (B.comp₁ (Q.mapHom vL) T) = p5
    generalize ph F.P (Q.mapHom uR) (B.comp₁ T bL) = p6
    generalize ph F.P (B.comp₁ (Q.mapHom uR) T) bL = p7
    generalize ph F.P (B.comp₁ T bR) bL = p8
    generalize ph F.P T (B.comp₁ bR bL) = p9
    generalize ph F.P bR bL = p10
    generalize ph F.P (B.comp₁ (Q.mapHom vL) (Q.mapHom uR)) T = q3
    generalize ph F.P (Q.mapHom vL) (Q.mapHom uR) = q4
    generalize ph F.P (Q.mapHom vL) (B.comp₁ (Q.mapHom uR) T) = q5
    generalize ph F.P (Q.mapHom vL) (B.comp₁ T bR) = q6
    generalize ph F.P (B.comp₁ (Q.mapHom vL) T) bR = q7
    generalize ph F.P (B.comp₁ T bL) bR = q8
    generalize ph F.P T (B.comp₁ bL bR) = q9
    generalize ph F.P bL bR = q10
    generalize ph F.P (Q.mapHom uR) T = rU
    generalize ph F.P (Q.mapHom vL) T = rV
    generalize ph F.P T bL = rL
    generalize ph F.P T bR = rR
    intro hsw c1 c2 c3 c4 c5 c6 hB
    simp only [Bool.false_xor, Bool.xor_false] at hsw
    have hsw_zero :
        xor (xor (xor (xor p1 p2) aInter)
              (xor (xor (xor p3 p1) qCompRL)
                (xor (xor (xor p6 p5) sL) (xor (xor p8 p7) sR))))
            (xor (xor (xor q3 p2) qCompLR)
              (xor (xor (xor q6 q5) sR)
                (xor (xor (xor q8 q7) sL) (xor (xor p9 q9) bInter)))) = false := by
      rw [hsw, Bool.xor_self]
    have z1 : xor (xor p3 p4) (xor p5 rV) = false := by rw [c1, Bool.xor_self]
    have z2 : xor (xor p7 rU) (xor p6 rL) = false := by rw [c2, Bool.xor_self]
    have z3 : xor (xor p8 rR) (xor p9 p10) = false := by rw [c3, Bool.xor_self]
    have z4 : xor (xor q3 q4) (xor q5 rU) = false := by rw [c4, Bool.xor_self]
    have z5 : xor (xor q7 rV) (xor q6 rR) = false := by rw [c5, Bool.xor_self]
    have z6 : xor (xor q8 rL) (xor q9 q10) = false := by rw [c6, Bool.xor_self]
    have zB : xor (xor bInter p10) (xor q10 kSign) = false := by rw [hB, Bool.xor_self]
    have zAll :
        xor (xor (xor (xor p1 p2) aInter)
              (xor (xor (xor p3 p1) qCompRL)
                (xor (xor (xor p6 p5) sL) (xor (xor p8 p7) sR))))
            (xor (xor (xor (xor q3 p2) qCompLR)
              (xor (xor (xor q6 q5) sR)
                (xor (xor (xor q8 q7) sL) (xor (xor p9 q9) bInter))))
              (xor (xor (xor p3 p4) (xor p5 rV))
                (xor (xor (xor p7 rU) (xor p6 rL))
                  (xor (xor (xor p8 rR) (xor p9 p10))
                    (xor (xor (xor q3 q4) (xor q5 rU))
                      (xor (xor (xor q7 rV) (xor q6 rR))
                        (xor (xor (xor q8 rL) (xor q9 q10))
                          (xor (xor bInter p10) (xor q10 kSign))))))))) = false := by
      rw [zB, z6, z5, z4, z3, z2, z1]
      simp only [Bool.xor_false]
      exact hsw_zero
    have cancel_pair : ∀ x y : Bool, xor x (xor x y) = y := by
      intro x y; cases x <;> cases y <;> rfl
    haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
    haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
    have hAC :
        xor (xor (xor (xor p1 p2) aInter)
              (xor (xor (xor p3 p1) qCompRL)
                (xor (xor (xor p6 p5) sL) (xor (xor p8 p7) sR))))
            (xor (xor (xor (xor q3 p2) qCompLR)
              (xor (xor (xor q6 q5) sR)
                (xor (xor (xor q8 q7) sL) (xor (xor p9 q9) bInter))))
              (xor (xor (xor p3 p4) (xor p5 rV))
                (xor (xor (xor p7 rU) (xor p6 rL))
                  (xor (xor (xor p8 rR) (xor p9 p10))
                    (xor (xor (xor q3 q4) (xor q5 rU))
                      (xor (xor (xor q7 rV) (xor q6 rR))
                        (xor (xor (xor q8 rL) (xor q9 q10))
                          (xor (xor bInter p10) (xor q10 kSign))))))))) =
        xor p1 (xor p1 (xor p2 (xor p2 (xor p3 (xor p3 (xor p5 (xor p5 (xor p6 (xor p6
          (xor p7 (xor p7 (xor p8 (xor p8 (xor p9 (xor p9 (xor p10 (xor p10
            (xor q3 (xor q3 (xor q5 (xor q5 (xor q6 (xor q6 (xor q7 (xor q7
              (xor q8 (xor q8 (xor q9 (xor q9 (xor q10 (xor q10
                (xor rU (xor rU (xor rV (xor rV (xor rL (xor rL (xor rR (xor rR
                  (xor sL (xor sL (xor sR (xor sR (xor bInter (xor bInter
                    (xor (xor aInter (xor qCompRL p4)) (xor (xor qCompLR q4) kSign))))))))))))))))))))))))))))))))))))))))))))))) := by
      ac_rfl
    rw [hAC] at zAll
    simp only [cancel_pair] at zAll
    exact xor_eq_of_xor_false _ _ zAll

/-- **General Odd Self-Braiding Detection:**
If `B` has an object `y : B.Obj` whose self-braiding `B.R y y` is odd under `F`,
then the lifted object `x := E.homEquiv.invFun.mapObj y : A.Obj` has odd
self-braiding `A.R x x` under `pullbackGeneral E F`. -/
theorem detectsGeneral {A B : BraidedGrayMonoid}
    (E : StandardBraidedMonoidalBiequiv A B)
    (F : KoszulComparison B.G B.o) (y : B.Obj)
    (hOdd : F.parity ⟨B.tensor y y, B.R y y⟩ = true) :
    (pullbackGeneral E F).parity ⟨A.tensor (E.homEquiv.invFun.mapObj y) (E.homEquiv.invFun.mapObj y),
      A.R (E.homEquiv.invFun.mapObj y) (E.homEquiv.invFun.mapObj y)⟩ = true := by
  let Q := E.homEquiv.toFun
  let x := E.homEquiv.invFun.mapObj y
  let fx := Q.mapObj x
  have hb := readout_hom2_eq F.P (E.b x x).hom
  rw [readout_comp F.P, readout_comp F.P] at hb
  have hAR : F.P.mapHom (Q.mapHom (A.R x x)) = F.P.mapHom (B.R fx fx) := by
    have hb' : xor (F.P.mapHom (E.t x x)) (F.P.mapHom (B.R fx fx)) =
        xor (F.P.mapHom (E.t x x)) (F.P.mapHom (Q.mapHom (A.R x x))) := by
      rw [hb]; cases F.P.mapHom (Q.mapHom (A.R x x)) <;> cases F.P.mapHom (E.t x x) <;> rfl
    exact (xor_cancel_left _ _ _ hb').symm
  let u : B.Hom fx y := E.homEquiv.counit.toFun.app y
  have hm1 := readout_hom2_eq F.P (B.move₁ u fx).hom
  rw [readout_comp F.P, readout_comp F.P] at hm1
  have hm2 := readout_hom2_eq F.P (B.move₂ y u).hom
  rw [readout_comp F.P, readout_comp F.P] at hm2
  have hint := readout_hom2_eq F.P (B.inter u u)
  rw [readout_comp F.P, readout_comp F.P] at hint
  have hRR : F.P.mapHom (B.R fx fx) = F.P.mapHom (B.R y y) := by
    revert hm1 hm2 hint
    generalize F.P.mapHom (B.R fx fx) = a
    generalize F.P.mapHom (B.R y fx) = b
    generalize F.P.mapHom (B.R y y) = c
    generalize F.P.mapHom (B.whiskerR u fx) = w1
    generalize F.P.mapHom (B.whiskerL fx u) = w2
    generalize F.P.mapHom (B.whiskerR u y) = w3
    generalize F.P.mapHom (B.whiskerL y u) = w4
    intro hm1 hm2 hint
    cases a <;> cases b <;> cases c <;> cases w1 <;> cases w2 <;> cases w3 <;> cases w4 <;> simp_all
  change F.P.mapHom (Q.mapHom (A.R x x)) = true
  rw [hAR, hRR]
  exact hOdd

/-! ## 3. General Headline Obstruction Theorems (For Arbitrary Odd-Braided Targets `B`) -/

/-- **General Power-Injectivity Theorem (Target-Agnostic):**
Let `B` be **any** braided Gray-monoid carrying a `KoszulComparison F` detecting an
odd self-braiding at some object `y : B.Obj`. For **any** `StandardCrans4Tas A`
admitting a `StandardBraidedMonoidalBiequiv E : A ≃ B`, all tensor powers of the
lifted object `x := E.homEquiv.invFun.mapObj y` are pairwise distinct:
`A.power x m = A.power x n → m = n`. -/
theorem general_powers_injective {A : StandardCrans4Tas} {B : BraidedGrayMonoid}
    (E : StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid B)
    (F : KoszulComparison B.G B.o) (y : B.Obj)
    (hOdd : F.parity ⟨B.tensor y y, B.R y y⟩ = true)
    {m n : Nat}
    (h : A.power (E.homEquiv.invFun.mapObj y) m = A.power (E.homEquiv.invFun.mapObj y) n) :
    m = n := by
  let x := E.homEquiv.invFun.mapObj y
  have hCross : (pullbackGeneral E F).parity (A.towerAt x).cross = true := by
    have hd : (A.towerAt x).cross = ⟨A.tensor x x, A.R x x⟩ := (A.towerAt x).diagonal
    rw [hd]
    exact detectsGeneral E F y hOdd
  exact powers_injective (A.towerAt x).toBlockTower (pullbackGeneral E F) hCross h

/-- **General Periodic-Power No-Go Theorem (Target-Agnostic):**
No `StandardCrans4Tas` whose objects have periodic tensor powers can be
braided-monoidally biequivalent to **any** braided Gray-monoid `B` carrying a
Koszul comparison detecting an odd self-braiding. -/
theorem general_no_periodic {A : StandardCrans4Tas} {B : BraidedGrayMonoid}
    (F : KoszulComparison B.G B.o) (y : B.Obj)
    (hOdd : F.parity ⟨B.tensor y y, B.R y y⟩ = true)
    (periodic : ∀ x : A.Obj, ∃ m n : Nat, m ≠ n ∧ A.power x m = A.power x n)
    (E : StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid B) : False := by
  obtain ⟨m, n, hne, heq⟩ := periodic (E.homEquiv.invFun.mapObj y)
  exact hne (general_powers_injective E F y hOdd heq)

/-- Constructive decidable search on `Fin m` (zero `Classical.choice`). -/
private theorem fin_exists_or_forall {m : Nat} (P : Fin m → Prop) [DecidablePred P] :
    (∃ i : Fin m, P i) ∨ (∀ i : Fin m, ¬ P i) := by
  let rec go : (k : Nat) → (hk : k ≤ m) →
      (∃ i : Fin m, P i) ∨ (∀ i : Fin m, i.val < k → ¬ P i)
    | 0, _ => Or.inr (fun i hi => False.elim (Nat.not_lt_zero i.val hi))
    | k + 1, hk =>
      match go k (Nat.le_of_succ_le hk) with
      | Or.inl h => Or.inl h
      | Or.inr hall =>
        let cur : Fin m := ⟨k, hk⟩
        if hp : P cur then
          Or.inl ⟨cur, hp⟩
        else
          Or.inr (fun i hi => by
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
            | inl h => exact hall i h
            | inr h =>
              have hci : i = cur := Fin.ext h
              rw [hci]; exact hp)
  match go m (Nat.le_refl m) with
  | Or.inl h => exact Or.inl h
  | Or.inr hall => exact Or.inr (fun i => hall i i.isLt)

/-- Constructive pigeonhole principle on `Fin` (zero `Classical.choice`):
any `f : Fin (n + 1) → Fin n` has two distinct colliding inputs. -/
private theorem fin_pigeonhole_core :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n), ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, f => by
    cases fin_exists_or_forall (fun i : Fin (n + 2) => (f i).val = n) with
    | inr hall =>
      let g : Fin (n + 1) → Fin n := fun i =>
        ⟨(f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val,
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (f _).isLt) (hall _)⟩
      obtain ⟨i, j, hne, hcol⟩ := fin_pigeonhole_core n g
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_, ?_⟩
      · intro h; exact hne (Fin.ext (congrArg (fun k : Fin (n + 2) => k.val) h))
      · exact Fin.ext (congrArg (fun k : Fin n => k.val) hcol)
    | inl hhitEx =>
      obtain ⟨hit, hhit⟩ := hhitEx
      let skip (j : Fin (n + 1)) : Fin (n + 2) :=
        if j.val < hit.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      have skip_ne : ∀ j : Fin (n + 1), skip j ≠ hit := by
        intro j heq
        have hv := congrArg (fun k : Fin (n + 2) => k.val) heq
        dsimp only [skip] at hv
        split at hv
        · rename_i hlt; exact Nat.ne_of_lt hlt hv
        · rename_i hnlt; dsimp only at hv; omega
      have skip_inj : ∀ j₁ j₂ : Fin (n + 1), skip j₁ = skip j₂ → j₁ = j₂ := by
        intro j₁ j₂ heq
        have hv := congrArg (fun k : Fin (n + 2) => k.val) heq
        dsimp only [skip] at hv
        split at hv <;> split at hv <;> dsimp only at hv
        · exact Fin.ext hv
        · omega
        · omega
        · exact Fin.ext (Nat.succ.inj hv)
      cases fin_exists_or_forall (fun j : Fin (n + 1) => (f (skip j)).val = n) with
      | inl hjEx =>
        obtain ⟨j, hj⟩ := hjEx
        exact ⟨skip j, hit, skip_ne j, Fin.ext (hj.trans hhit.symm)⟩
      | inr hall =>
        let g : Fin (n + 1) → Fin n := fun j =>
          ⟨(f (skip j)).val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (f _).isLt) (hall j)⟩
        obtain ⟨j₁, j₂, hne, hcol⟩ := fin_pigeonhole_core n g
        exact ⟨skip j₁, skip j₂, fun h => hne (skip_inj j₁ j₂ h),
          Fin.ext (congrArg (fun k : Fin n => k.val) hcol)⟩

/-- **General Finite-Object No-Go Theorem (Target-Agnostic):**
No finite-object `StandardCrans4Tas` can be braided-monoidally biequivalent to
**any** braided Gray-monoid `B` carrying a Koszul comparison detecting an odd
self-braiding. -/
theorem general_no_finite {A : StandardCrans4Tas} {B : BraidedGrayMonoid}
    (F : KoszulComparison B.G B.o) (y : B.Obj)
    (hOdd : F.parity ⟨B.tensor y y, B.R y y⟩ = true)
    (n : Nat) (code : A.Obj → Fin n) (faithful : ∀ x₁ x₂, code x₁ = code x₂ → x₁ = x₂)
    (E : StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid B) : False := by
  let x := E.homEquiv.invFun.mapObj y
  obtain ⟨i, j, hne, hcol⟩ := fin_pigeonhole_core n (fun idx => code (A.power x idx.val))
  exact hne (Fin.ext (general_powers_injective E F y hOdd (faithful _ _ hcol)))

/-- **Combined General No-Go Theorem:**
For **every** braided Gray-monoid `B` equipped with a Koszul comparison `F`
detecting an odd self-braiding at some object `y : B.Obj`, neither a finite-object
nor a periodic-power `StandardCrans4Tas` can be braided-monoidally biequivalent to `B`. -/
theorem general_no_finite_or_periodic {B : BraidedGrayMonoid}
    (F : KoszulComparison B.G B.o) (y : B.Obj)
    (hOdd : F.parity ⟨B.tensor y y, B.R y y⟩ = true) :
    (∀ (A : StandardCrans4Tas) (n : Nat) (code : A.Obj → Fin n),
      (∀ x₁ x₂, code x₁ = code x₂ → x₁ = x₂) →
      StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid B → False) ∧
    (∀ (A : StandardCrans4Tas),
      (∀ x : A.Obj, ∃ m n : Nat, m ≠ n ∧ A.power x m = A.power x n) →
      StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid B → False) :=
  ⟨fun _ n code faithful E => general_no_finite F y hOdd n code faithful E,
   fun _ periodic E => general_no_periodic F y hOdd periodic E⟩

end TriDHTT.CransPowers.General
