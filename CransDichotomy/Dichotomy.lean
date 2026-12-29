import CransDichotomy.Coherent

/-!
# Cyclic dichotomy with sign coherence

The quantifier ranges over changes of the two slides and both hexagon
signs on the fixed cyclic Gray category, keeping its crossing arrows and
interchange. A negative result here does not exclude a different tensor
or a different model of weak higher categories.
-/

namespace TriDHTT.CransPowers.Coherent
open CyclicFamily Bridge Check General Reduction.Resolution Four
set_option autoImplicit false
local infixr:60 " ⊕ₛ " => Bool.xor

section Maps
variable {A B : BraidedGrayMonoid}

abbrev pull (E : StandardBraidedMonoidalBiequiv A B) (W : Read B) : Read A :=
  W.comp E.F

def betaSign (E : StandardBraidedMonoidalBiequiv A B) (W : Read B) (x y : A.Obj) :=
  (W.mapHom2 (E.b x y).hom).1

/-- A sufficient normalized form for this family. The target readout
is strict on composition. The tensor and unit constraints have zero bit,
and their naturality cells and the associativity and unit modifications
have zero sign. The comparison b and local compositors are unrestricted.
The two split equations use the pullback readout, so both include the
actual local compositor, even when the split is strict in the source. -/
structure MapLaws (E : StandardBraidedMonoidalBiequiv A B) (W : Read B) : Prop where
  strictTarget : ∀ {x y z} (g : B.Hom y z) (f : B.Hom x y), (W.mapCompHom g f).1 = false
  imageUnit : ∀ x, (W.mapHom2 (E.F.mapIdHom x)).1 = false
  tensor : ∀ x y, W.mapHom (E.t x y) = false
  unit : W.mapHom E.e = false
  left : ∀ x {y z} (v : A.Hom y z), (W.mapHom2 (E.l x v).hom).1 = false
  right : ∀ {x y} (u : A.Hom x y) z, (W.mapHom2 (E.r u z).hom).1 = false
  assoc : ∀ x y z, (W.mapHom2 (E.a x y z).hom).1 = false
  lu : ∀ x, (W.mapHom2 (E.lu x).hom).1 = false
  ru : ∀ x, (W.mapHom2 (E.ru x).hom).1 = false
  braidingUnit : ∀ x, betaSign E W A.unit x = false ∧ betaSign E W x A.unit = false
  first : ∀ x y z, betaSign E W (A.tensor x y) z =
    (splitL B W (E.F.mapObj x) (E.F.mapObj y) (E.F.mapObj z) ⊕ₛ
     betaSign E W y z ⊕ₛ betaSign E W x z ⊕ₛ splitL A (pull E W) x y z)
  second : ∀ x y z, betaSign E W x (A.tensor y z) =
    (splitR B W (E.F.mapObj x) (E.F.mapObj y) (E.F.mapObj z) ⊕ₛ
     betaSign E W x y ⊕ₛ betaSign E W x z ⊕ₛ splitR A (pull E W) x y z)

/-- In sign coordinates, the associativity and unit equations
follow from the displayed normal form. -/
theorem MapLaws.pentagon {E : StandardBraidedMonoidalBiequiv A B} {W : Read B}
    (w : MapLaws E W) (x y z t : A.Obj) :
    ((W.mapHom2 (E.a (A.tensor x y) z t).hom).1 ⊕ₛ (W.mapHom2 (E.a x y (A.tensor z t)).hom).1 ⊕ₛ
      (W.mapHom (E.t x y) && W.mapHom (E.t z t))) =
    ((W.mapHom2 (E.a x y z).hom).1 ⊕ₛ (W.mapHom2 (E.a x (A.tensor y z) t).hom).1 ⊕ₛ
      (W.mapHom2 (E.a y z t).hom).1) := by
  simp only [w.assoc,w.tensor]; rfl

theorem MapLaws.triangles {E : StandardBraidedMonoidalBiequiv A B} {W : Read B}
    (w : MapLaws E W) (x y : A.Obj) :
    (W.mapHom2 (E.a x A.unit y).hom).1 =
        ((W.mapHom2 (E.ru x).hom).1 ⊕ₛ (W.mapHom2 (E.lu y).hom).1) ∧
    (W.mapHom2 (E.a A.unit x y).hom).1 = ((W.mapHom2 (E.lu (A.tensor x y)).hom).1 ⊕ₛ
        (W.mapHom2 (E.lu x).hom).1 ⊕ₛ (W.mapHom E.e && W.mapHom (E.t x y))) ∧
    (W.mapHom2 (E.a x y A.unit).hom).1 = ((W.mapHom2 (E.ru (A.tensor x y)).hom).1 ⊕ₛ
        (W.mapHom2 (E.ru y).hom).1 ⊕ₛ (W.mapHom (E.t x y) && W.mapHom E.e)) := by
  simp [w.assoc,w.lu,w.ru,w.tensor,w.unit]


/-- Naturality of the associativity and unit modifications on each axis
in the chosen normalization. -/
theorem MapLaws.naturality {E : StandardBraidedMonoidalBiequiv A B} {W : Read B}
    (w : MapLaws E W) {x x' : A.Obj} (u : A.Hom x x') (y z : A.Obj) :
    let a := fun i j l => (W.mapHom2 (E.a i j l).hom).1
    let deg := W.mapHom (E.F.mapHom u)
    (a x' y z ⊕ₛ (W.mapHom2 (E.r u (A.tensor y z)).hom).1 ⊕ₛ (deg && W.mapHom (E.t y z))) =
      (a x y z ⊕ₛ (W.mapHom2 (E.r u y).hom).1 ⊕ₛ (W.mapHom2 (E.r (A.whiskerR u y) z).hom).1) ∧
    (a y x' z ⊕ₛ (W.mapHom2 (E.r u z).hom).1 ⊕ₛ (W.mapHom2 (E.l y (A.whiskerR u z)).hom).1) =
      (a y x z ⊕ₛ (W.mapHom2 (E.l y u).hom).1 ⊕ₛ (W.mapHom2 (E.r (A.whiskerL y u) z).hom).1) ∧
    (a y z x' ⊕ₛ (W.mapHom2 (E.l z u).hom).1 ⊕ₛ (W.mapHom2 (E.l y (A.whiskerL z u)).hom).1) =
      (a y z x ⊕ₛ (W.mapHom2 (E.l (A.tensor y z) u).hom).1 ⊕ₛ (W.mapHom (E.t y z) && deg)) ∧
    ((W.mapHom2 (E.lu x').hom).1 ⊕ₛ (W.mapHom2 (E.lu x).hom).1) =
      ((W.mapHom2 (E.l A.unit u).hom).1 ⊕ₛ (W.mapHom E.e && deg)) ∧
    ((W.mapHom2 (E.ru x').hom).1 ⊕ₛ (W.mapHom2 (E.ru x).hom).1) =
      ((W.mapHom2 (E.r u A.unit).hom).1 ⊕ₛ (deg && W.mapHom E.e)) := by
  simp [w.assoc,w.right,w.left,w.tensor,w.unit,w.lu,w.ru]

end Maps

variable (k : Nat) (hk : 0 < k) (even : k%2 = 0)
local notation "B₀" => target k hk
local notation "F₀" => targetRead k hk
local notation "E₁" => comparison k hk even

theorem betaValue (x y : Nat) : betaSign E₁ F₀ x y = beta x y := Bool.xor_false _

theorem mapLaws : MapLaws E₁ F₀ where
  strictTarget := by intros; rfl
  imageUnit := by intros; rfl
  tensor := by intros; rfl
  unit := rfl
  left := by intros; rfl
  right := by intros; rfl
  assoc := by intros; rfl
  lu := by intros; rfl
  ru := by intros; rfl
  braidingUnit x := by
    erw [betaValue k hk even 0 x,betaValue k hk even x 0]
    exact ⟨betaZero x,rfl⟩
  first x y z := by
    erw [betaValue k hk even (Nat.add x y) z,betaValue k hk even y z,betaValue k hk even x z,
      sourceD k hk even x y z,targetD k hk,objectColor k hk even x,
      objectColor k hk even y,objectColor k hk even z]
    erw [beta₁ x y z]
    unfold h D
    simp only [Bool.xor_left_comm]
  second x y z := by
    erw [betaValue k hk even x (Nat.add y z),betaValue k hk even x y,betaValue k hk even x z,
      sourceK k hk even x y z,targetK k hk]
    unfold J
    rw [Bool.false_xor]
    exact beta₂ x y z

#print axioms mapLaws
#print axioms MapLaws.pentagon
#print axioms MapLaws.triangles


/-! A completion is allowed to change both slides and both splits.
The fixed data are the cyclic objects, the underlying Gray category,
the crossing arrows and the Koszul readout. -/

local notation "Old" => CyclicEven k hk
abbrev Phase3 (n : Nat) := Fin (2*n) → Fin (2*n) → Fin (2*n) → Bool

def candidate (s : Change (Old).toGrayMonoid) (f g : Phase3 k) : BraidedGrayMonoid :=
  rephase Old (paintTarget k hk) s f g

/-- Even arbitrary slide corrections cannot repair the mixed obstruction
when the modulus is 2 modulo 4. -/
theorem necessary (s : Change (Old).toGrayMonoid) (f g : Phase3 k)
    (laws : Laws (candidate k hk s f g) F₀) : k%2 = 0 := by
  let B := candidate k hk s f g
  apply (mixed_criterion k hk).mp
  refine ⟨splitL B F₀,splitR B F₀,?_⟩
  intro a b c d
  exact (laws.blocks a b c d).2.2

def HasCompletion : Prop :=
  ∃ (s : Change (Old).toGrayMonoid) (f g : Phase3 k), Laws (candidate k hk s f g) F₀

theorem completion_iff : HasCompletion k hk ↔ 4 ∣ 2*k := by
  constructor
  · rintro ⟨s,f,g,w⟩
    have e := necessary k hk s f g w
    exact ⟨k/2,by omega⟩
  · intro d
    have ev : k%2 = 0 := by omega
    exact ⟨(targetGrade k hk).delta (fun _ _ => false),
      fun x y z => H (modFour k x) (modFour k y) (modFour k z),
      fun _ _ _ => false,targetLaws k hk ev⟩

/-- The original zero signs do not certify even the modulus-four case. -/
theorem legacy_not_coherent : ¬ Laws Old F₀ := by
  intro w
  let x : Fin (2*k) := ⟨1,by omega⟩
  exact actual_mixed_fails k hk (w.blocks x x x x).2.2

def generator (n : Nat) (hn : 0 < n) : Fin (2*n) := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_mul_of_pos_right 2 hn)⟩

theorem odd : (cyclicEvenKoszul k hk).parity
    ⟨(B₀).tensor (generator k hk) (generator k hk), (B₀).R (generator k hk) (generator k hk)⟩ =
    true := rfl

def NoFinite (B : BraidedGrayMonoid) : Prop :=
  ∀ (A : StandardCrans4Tas) (n : Nat) (code : A.Obj → Fin n),
    (∀ x y, code x = code y → x = y) →
    StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid B → False

def NoPeriodic (B : BraidedGrayMonoid) : Prop :=
  ∀ A : StandardCrans4Tas, (∀ x : A.Obj, ∃ m n : Nat, m ≠ n ∧ A.power x m = A.power x n) →
    StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid B → False

def Dichotomy (B : BraidedGrayMonoid) (W : KoszulComparison B.G B.o) (g : B.Obj) : Prop :=
  Laws B W.P ∧ NoFinite B ∧ NoPeriodic B ∧
    ∃ (A : StandardCrans4Tas) (E : StandardBraidedMonoidalBiequiv A.toBraidedGrayMonoid B),
      Laws A.toBraidedGrayMonoid (pull E W.P) ∧ MapLaws E W.P ∧
      (pullbackGeneral E W).parity (A.towerAt (E.inv.mapObj g)).cross = true ∧
      ∀ m n : Nat, A.power (E.inv.mapObj g) m = A.power (E.inv.mapObj g) n → m = n

include even in
theorem dichotomy : Dichotomy B₀ (cyclicEvenKoszul k hk) (generator k hk) := by
  have no := general_no_finite_or_periodic (B := B₀)
    (cyclicEvenKoszul k hk) (generator k hk) (odd k hk)
  refine ⟨targetLaws k hk even,no.1,no.2,source k hk even,E₁,
    sourceLaws k hk even,mapLaws k hk even,?_,?_⟩
  · unfold Spine.cross
    erw [((source k hk even).towerAt ((E₁).inv.mapObj (generator k hk))).diagonal]
    exact detectsGeneral E₁ (cyclicEvenKoszul k hk) (generator k hk) (odd k hk)
  · exact fun _ _ e => general_powers_injective E₁ (cyclicEvenKoszul k hk)
      (generator k hk) (odd k hk) e

/-- Sharp arithmetic classification for this fixed family of sign data. -/
theorem dichotomy_iff :
    (∃ (s : Change (Old).toGrayMonoid) (f g : Phase3 k),
      Dichotomy (candidate k hk s f g) (cyclicEvenKoszul k hk) (generator k hk)) ↔
    4 ∣ 2*k := by
  constructor
  · rintro ⟨s,f,g,w⟩
    exact (completion_iff k hk).mp ⟨s,f,g,w.1⟩
  · intro div
    exact ⟨(targetGrade k hk).delta (fun _ _ => false),
      fun x y z => H (modFour k x) (modFour k y) (modFour k z),
      fun _ _ _ => false,dichotomy k hk (by omega)⟩

#print axioms necessary
#print axioms legacy_not_coherent
#print axioms completion_iff
#print axioms dichotomy
#print axioms dichotomy_iff



/-! ## Regression tests on the actual cells -/

/-- The target has a carry and a nontrivial slide. The source has
strict separated crossings, with opposite local compositor signs. -/
theorem noncollapse :
    let x := generator k hk
    let A := source k hk even
    let r := A.R (1 : Nat) (1 : Nat)
    let f := A.whiskerR r (2 : Nat)
    let g := A.whiskerL (2 : Nat) r
    ((B₀).hex₁ x x ((B₀).tensor x x)).hom.val = true ∧
    ((B₀).move₁ (⟨true,rfl⟩ : (B₀).Hom x x) x).hom.val = true ∧
    ((B₀).inter ((B₀).R x x) ((B₀).R x x)).val = true ∧
    A.hom2Cat.IsEqToHom₂ (A.inter r r) ∧
    ((E₁).F.mapCompHom f g).val = false ∧
    ((E₁).F.mapCompHom g f).val = true ∧
    betaSign E₁ F₀ (1 : Nat) (2 : Nat) = true := by
  have carry : ((B₀).hex₁ (generator k hk) (generator k hk)
      ((B₀).tensor (generator k hk) (generator k hk))).hom.val = true := by
    let x := generator k hk
    change (H (modFour k x) (modFour k x) (modFour k ((Old).tensor x x)) ⊕ₛ false) = true
    erw [tensorColor k hk even x x]
    rfl
  exact ⟨carry,rfl,rfl,(source k hk even).mixed_sharp (1 : Nat) (1 : Nat) (1 : Nat) (1 : Nat),
    rfl,rfl,rfl⟩

theorem small_moduli :
    ¬ HasCompletion 1 (by decide) ∧ HasCompletion 2 (by decide) ∧
    ¬ HasCompletion 3 (by decide) ∧ HasCompletion 4 (by decide) := by
  simp only [completion_iff]
  decide

theorem four_dichotomy :
    Dichotomy (target 2 (by decide)) (cyclicEvenKoszul 2 (by decide)) (generator 2 (by decide)) :=
  dichotomy 2 (by decide) rfl

theorem eight_dichotomy :
    Dichotomy (target 4 (by decide)) (cyclicEvenKoszul 4 (by decide)) (generator 4 (by decide)) :=
  dichotomy 4 (by decide) rfl

#print axioms MapLaws.naturality
#print axioms noncollapse
#print axioms small_moduli
#print axioms four_dichotomy
#print axioms eight_dichotomy

end TriDHTT.CransPowers.Coherent


