import SyllepticAxioms

/-!
# Strictification of sylleptic and symmetric braided Gray-monoids

`natural_sharp_resolution` replaces a braided Gray-monoid `A` by the sharp 4-tas
`fullSharp A`. Its objects are words, its 1-cells are alternating words of free
braids and arrows of `A`, and its 2-cells `p ⟹ q` are the 2-cells of `A` between
the evaluations of `p` and `q`.

In this model `R y x ∘ R x y` is a free braid of length two, so it is not an
identity. Its evaluation is isomorphic to `R_A ∘ R_A`, and the syllepsis of `A`
transported along that chart is the syllepsis of the model. Each law is the image
of the same law of `A` under the charts, as for the ten braiding laws.
No obstruction appears.
-/

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
open Bridge FreeBraid Wire.Packed Cubical Slide
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

namespace Diagram
section Ends
variable {A : Braided} {x y : List A.Obj}

/-- The chart of an identity word. -/
abbrev unitTag (x : List A.Obj) : Label A := tag (base (id1 A x))

theorem unitTag_cat {p : Hom1 A x y} (P : Chart p) :
    cat (unitTag y) (tag P) = tag P := by
  rw [cat_tag]
  exact single (congrArg (I (A := braided A)) (id_comp1 A p)) (leftId P)
theorem cat_unitTag {p : Hom1 A x y} (P : Chart p) :
    cat (tag P) (unitTag x) = tag P := by
  rw [cat_tag]
  exact single (congrArg (I (A := braided A)) (comp1_id A p)) (rightId P)
theorem unitTag_catL (i : List A.Obj) {p : Hom1 A x y} (P : Chart p) :
    cat (unitTag (i ++ y)) (l i (tag P)) = l i (tag P) := by
  unfold l; rw [side_tag]; exact unitTag_cat (layer .left i P)
theorem unitTag_catR (i : List A.Obj) {p : Hom1 A x y} (P : Chart p) :
    cat (unitTag (y ++ i)) (rgt i (tag P)) = rgt i (tag P) := by
  unfold rgt; rw [side_tag]; exact unitTag_cat (layer .right i P)
theorem unitTag_catR' {j k : List A.Obj} (i : List A.Obj) {p : Hom1 A x (j ++ k)} (P : Chart p) :
    cat (unitTag (j ++ (k ++ i))) (rgt i (tag P)) = rgt i (tag P) := by
  rw [← List.append_assoc]; exact unitTag_catR i P
theorem cat_unitTagR (i : List A.Obj) {p : Hom1 A x y} (P : Chart p) :
    cat (rgt i (tag P)) (unitTag (x ++ i)) = rgt i (tag P) := by
  unfold rgt; rw [side_tag]; exact cat_unitTag (layer .right i P)
theorem cat_unitTagL (i : List A.Obj) {p : Hom1 A x y} (P : Chart p) :
    cat (l i (tag P)) (unitTag (i ++ x)) = l i (tag P) := by
  unfold l; rw [side_tag]; exact cat_unitTag (layer .left i P)
theorem l_unitTag (i x : List A.Obj) : l i (unitTag (A := A) x) = unitTag (i ++ x) :=
  (tagL i (id1 A x)).symm.trans
    (congrArg (fun p => tag (base p)) (whiskerL1_id A i x))
theorem rgt_unitTag (x i : List A.Obj) : rgt i (unitTag (A := A) x) = unitTag (x ++ i) :=
  (tagR (id1 A x) i).symm.trans
    (congrArg (fun p => tag (base p)) (whiskerR1_id A x i))
end Ends

/-- Charts also reflect equations: one cell of the model has one displayed form. -/
theorem Film.value {A : Braided} {x y i j : List A.Obj} {C D E F : Label A}
    {U V' : SetC (braided A)} {T S : SetC A}
    (a : Film x y C D U T) (b : Film i j E F V' S)
    (hs : C = E) (ht : D = F) (h : U = V') : T = S := by
  subst E F V'
  obtain ⟨_, _, _, _, u, rfl, rfl, hu, a⟩ := a
  obtain ⟨_, _, _, _, v, c, d, hv, b⟩ := b
  cases tags c; cases tags d
  have e := inj (A := braided A) (hu.symm.trans hv)
  cases e
  exact a.symm.trans b

section Syllepsis
variable (M : FullSylleptic)
local notation "G" => M.toBraided
local notation "W" => braided M.toBraided

/-- The displayed form of the syllepsis, from `reidx R ∘ reidx R` to the identity. -/
def midν (x y : List M.Obj) :
    IsoA G (join (Slide.braid (A := G) y x) (Slide.braid (A := G) x y)).dst
      ((G).id₁ (foldObj G (x ++ y))) :=
  isoA_trans G (isoA_eq G (by
    change (G).comp₁ (reidxA G _ _ _) (reidxA G _ _ _) = _
    rw [reidxA_comp]))
    (isoA_trans G (isoA_reidx G (foldObj_append G x y).symm (foldObj_append G x y).symm
      (asIso (M.ν (foldObj G x) (foldObj G y)))) (isoA_eq G (reidx_id _)))
where
  reidx_id {a b : (G).Obj} (e : a = b) :
      reidxA G e e ((G).id₁ a) = (G).id₁ b := by cases e; rfl

/-- The syllepsis of the sharp model. -/
def pullν (x y : List M.Obj) :=
  pull (join (Slide.braid (A := G) y x) (Slide.braid (A := G) x y))
    (base (A := G) (id1 G (x ++ y))) (midν M x y)

def freeν : SylFamily W := fun x y => Slide.iso (pullν M x y)

theorem midν_image (x y : List M.Obj) :
    pack (A := G) (midν M x y).hom = pack (M.ν (foldObj G x) (foldObj G y)).hom := by
  unfold midν
  rw [eql, eqr, reP]
  rfl

theorem showsν (x y : List M.Obj) :
    Shows (A := G) (join (Slide.braid y x) (Slide.braid x y)) (base (id1 G (x ++ y)))
      (freeν M x y).hom (pack (A := G) (M.ν (foldObj G x) (foldObj G y)).hom) := by
  exact (realize (A := G) (join (Slide.braid y x) (Slide.braid x y)) (base (id1 G (x ++ y)))
    (midν M x y)).trans (midν_image M x y)

theorem stepν (x y : List M.Obj) :
    Film (A := G) (x ++ y) (x ++ y)
      (cat (tag (Slide.braid y x)) (tag (Slide.braid x y))) (unitTag (x ++ y))
      (pack (A := W) (freeν M x y).hom)
      (pack (A := G) (M.ν (foldObj G x) (foldObj G y)).hom) := by
  rw [cat_tag]; exact showAt (showsν M x y)

local macro "ends" : tactic =>
  `(tactic| (first
    | rfl
    | (simp only [lcat, rcat, tagL, tagR, middle, multil, multir, assoc, List.append_assoc,
        unitTag_cat, cat_unitTag, unitTag_catL, unitTag_catR, unitTag_catR', cat_unitTagL, cat_unitTagR,
        l_unitTag, rgt_unitTag]; done)))

theorem lift_ν_nat₁ {x x' : List M.Obj} (u : Hom1 G x x') (y : List M.Obj) :
    Syl.nat₁L (A := W) (freeν M) u y = Syl.nat₁R (A := W) (freeν M) u y := by
  have lhs := ((idR (base u) y).h (stepν M x y) rfl).v
    (((stepTwo (base u) y).h (ident (Slide.braid (A := G) x y)) rfl).v
      ((ident (Slide.braid (A := G) y x')).h (stepOne (base u) y) rfl) (by ends)) (by ends)
  have rhs := (stepν M x' y).h (idR (base u) y) rfl
  refine lhs.eq rhs (by ends) (by ends) ?_
  simp only [base, Slide.braid, reI, R_I]
  exact M.ν_nat₁ (eval G u) (foldObj G y)

theorem lift_ν_nat₂ (x : List M.Obj) {y y' : List M.Obj} (v : Hom1 G y y') :
    Syl.nat₂L (A := W) (freeν M) x v = Syl.nat₂R (A := W) (freeν M) x v := by
  have lhs := ((idL x (base v)).h (stepν M x y) rfl).v
    (((stepOne (base v) x).h (ident (Slide.braid (A := G) x y)) rfl).v
      ((ident (Slide.braid (A := G) y' x)).h (stepTwo (base v) x) rfl) (by ends)) (by ends)
  have rhs := (stepν M x y').h (idL x (base v)) rfl
  refine lhs.eq rhs (by ends) (by ends) ?_
  simp only [base, Slide.braid, reI, L_I]
  exact M.ν_nat₂ (foldObj G x) (eval G v)

/-! Crossings with the empty word are displayed by transports. -/

theorem plain_word {i j k : List M.Obj} (e : Braid j k) (b : Braid i j) (he : e.word = []) :
    AllPlain (pack (A := G) (evalB_comp G e b).hom) := by
  have h : j = k := by
    have t := e.target
    rw [he] at t
    exact t
  cases h
  have t : e = Braid.id j := Braid.ext he
  cases t
  exact .ofPack (clean_idL (A := G) (.pure b))

theorem plain_unitR : ∀ x : List M.Obj,
    AllPlain (pack (A := G) (evalR_iso (A := G) x []).hom)
  | [] => by rw [evalR_iso_nil]; exact .ofI _
  | a :: x => by
    have h := evalR_splitFirst M.toFullBraided [a] x []
    change pack (A := G) (evalR_iso (A := G) (a :: x) []).hom = _ at h
    rw [h]
    have u : Plain (A := G) (M.hex₁ (foldObj G [a]) (foldObj G x) (foldObj G [])).inv :=
      plainInv (asIso (M.hex₁ (foldObj G [a]) (foldObj G x) (foldObj G [])))
        (M.hex₁_unitR (foldObj G [a]) (foldObj G x))
    have v : AllPlain (pack (A := G) (evalR_iso (A := G) [a] []).hom) := by
      rw [evalR_iso_single_nil M.toFullBraided a]; exact .ofI _
    exact .ofV (.ofPack u) (.ofV (.ofH (.ofR _ v) (.ofL _ (plain_unitR x)))
      (plain_word M _ _ rfl))

theorem plain_unitL (x : List M.Obj) :
    AllPlain (pack (A := G) (evalR_iso (A := G) [] x).hom) := by
  rw [evalR_iso_nil]; exact .ofI _

/-- The transported syllepsis is a transport when both crossings and the source
syllepsis are. -/
theorem plain_pullν (x y : List M.Obj)
    (h : AllPlain (pack (A := G) (evalR_iso (A := G) y x).hom))
    (k : AllPlain (pack (A := G) (evalR_iso (A := G) x y).hom))
    (w : (Braid.R y x).word = [])
    (c : Plain (A := G) (M.ν (foldObj G x) (foldObj G y)).hom) :
    Plain (A := G) (pullν M x y).hom := by
  have p : Plain (A := G) (join (Slide.braid (A := G) y x) (Slide.braid (A := G) x y)).iso.hom := by
    refine AllPlain.plain (S := face (join (Slide.braid (A := G) y x) (Slide.braid (A := G) x y)))
      ?_ _ rfl
    rw [joinFace]
    exact .ofV (.ofH h k) (plain_word M _ _ w)
  have m : Plain (A := G) (midν M x y).hom := by
    obtain ⟨e, c⟩ := c
    exact plainAny ((midν_image M x y).trans ((congrArg (pack (A := G)) c).trans (pack_eqToHom₂ e)))
  exact plainV (plainId _) (plainV m p)

theorem word_unitR (x : List M.Obj) : (Braid.R x []).word = [] := by
  have h : ∀ n : Nat, tileR n 0 = [] := by
    intro n; induction n with
    | zero => rfl
    | succ k ih => simp only [tileR, tileR1, ih]; rfl
  change nf (tileR x.length 0) = []
  rw [h]; rfl

/-- A plain 2-cell of `A` between equal words is a transport of the model. -/
theorem ofPlain {x y : List M.Obj} {p q : Hom1 G x y} {u : (G).Hom2 (eval G p) (eval G q)}
    (d : p = q) (h : Plain (A := G) u) :
    (W).hom2Cat.IsEqToHom₂ (f := p) (g := q) u := by
  cases d
  obtain ⟨_, h⟩ := h
  exact ⟨rfl, h⟩

theorem lift_ν_unitL (x : List M.Obj) :
    (W).hom2Cat.IsEqToHom₂ (freeν M (W).unit x).hom := by
  refine ofPlain M ?_ (plain_pullν M [] x (plain_unitR M x) (plain_unitL M x)
    (word_unitR M x) (M.ν_unitL (foldObj G x)))
  change (W).comp₁ ((W).R x (W).unit) ((W).R (W).unit x) = (W).id₁ _
  rw [(W).R_unitL, (W).R_unitR]
  exact (W).G.eqToHom₂_trans _ _

theorem lift_ν_unitR (x : List M.Obj) :
    (W).hom2Cat.IsEqToHom₂ (freeν M x (W).unit).hom := by
  refine ofPlain M ?_ (plain_pullν M x [] (plain_unitL M x) (plain_unitR M x)
    rfl (M.ν_unitR (foldObj G x)))
  change (W).comp₁ ((W).R (W).unit x) ((W).R x (W).unit) = (W).id₁ _
  rw [(W).R_unitL, (W).R_unitR]
  exact (W).G.eqToHom₂_trans _ _

theorem lift_syl_hex₁ (x y z : List M.Obj) :
    Syl.hex₁L (A := W) (freeν M) x y z = Syl.hex₁R (A := W) (freeν M) x y z := by
  have lhs := stepν M (x ++ y) z
  have rhs := ((stepν M y z).left x).v
    (((idL x (Slide.braid (A := G) z y)).h
      (((stepν M x z).right y).h (idL x (Slide.braid (A := G) y z)) (by simp only [List.append_assoc]))
        (by simp only [List.append_assoc])).v
      ((cutTwo M.toFullBraided z x y).h (cutOne M.toFullBraided x y z) rfl) (by ends)) (by ends)
  refine lhs.eq rhs rfl (by ends) ?_
  simp only [Slide.braid, reI, L_I]
  erw [foldObj_append G x y]
  exact M.syl_hex₁ (foldObj G x) (foldObj G y) (foldObj G z)

theorem lift_syl_hex₂ (x y z : List M.Obj) :
    Syl.hex₂L (A := W) (freeν M) x y z = Syl.hex₂R (A := W) (freeν M) x y z := by
  have lhs := stepν M x (y ++ z)
  have rhs := ((stepν M x y).right z).v
    (((idR (Slide.braid (A := G) y x) z).h
      (((stepν M x z).left y).h (idR (Slide.braid (A := G) x y) z) (by simp only [List.append_assoc]))
        (by simp only [List.append_assoc])).v
      ((cutOne M.toFullBraided y z x).h (cutTwo M.toFullBraided x y z) rfl) (by ends)) (by ends)
  refine lhs.eq rhs rfl (by ends) ?_
  simp only [Slide.braid, reI, R_I]
  erw [foldObj_append G y z]
  exact M.syl_hex₂ (foldObj G x) (foldObj G y) (foldObj G z)

/-- The two ways of cancelling agree on a pair of words as soon as they agree
on the evaluations. -/
theorem lift_sym_at (x y : List M.Obj)
    (h : Syl.SymAt M.ν (foldObj G x) (foldObj G y)) :
    Syl.SymAt (A := W) (freeν M) x y := by
  have lhs := (ident (Slide.braid (A := G) x y)).h (stepν M x y) rfl
  have rhs := (stepν M y x).h (ident (Slide.braid (A := G) x y)) rfl
  refine lhs.eq rhs (by ends) (by ends) ?_
  simp only [Slide.braid, reI]
  exact h

/-- Conversely, the symmetry equation of the model on two words forces it on
their evaluations. -/
theorem lower_sym_at (x y : List M.Obj)
    (h : Syl.SymAt (A := W) (freeν M) x y) :
    Syl.SymAt M.ν (foldObj G x) (foldObj G y) := by
  have lhs := (ident (Slide.braid (A := G) x y)).h (stepν M x y) rfl
  have rhs := (stepν M y x).h (ident (Slide.braid (A := G) x y)) rfl
  have k := lhs.value rhs (by ends) (by ends) h
  simp only [Slide.braid, reI] at k
  exact k

/-! ### Preservation of the syllepsis by evaluation -/

theorem padTen {a b : (G).Obj} {f g : (G).Hom a b} (u : (G).Hom2 f g) {c : (G).Obj}
    (e : c = a) : H (pack (A := G) u) (I ((G).eqToHom₁ e)) = pack u :=
  (ph _ _).symm.trans (hr u e)
theorem tenPad {a b : (G).Obj} {f g : (G).Hom a b} (u : (G).Hom2 f g) {c : (G).Obj}
    (e : b = c) : H (I ((G).eqToHom₁ e)) (pack (A := G) u) = pack u :=
  (ph _ _).symm.trans (hl e u)

theorem eval_b_syl (x y : List M.Obj) :
    Syl.mapL (evaluation G) (freeν M) x y = Syl.mapR (evaluation G) M.ν x y := by
  have h := backSquare (showsν M x y)
  rw [backPair] at h
  have s := divideL (A := G) (Slide.braid (A := G) y x).iso.inv (Slide.braid (A := G) x y).iso.inv
  change V (H (pack (A := G) (freeν M x y).hom) (I (ten x y)))
      (V (H (pack (A := G) (eval_comp G (freeR G y x) (freeR G x y)).inv) (I (ten x y)))
        (V (H (I (eval G (freeR G y x))) (pack (A := G) (braidCell x y).hom))
          (H (pack (A := G) (braidCell y x).hom) (I ((G).R (foldObj G x) (foldObj G y)))))) =
    V (H (I ((G).id₁ (foldObj G (x ++ y)))) (I (ten x y)))
      (H (I (ten x y)) (pack (A := G) (M.ν (foldObj G x) (foldObj G y)).hom))
  rw [padTen, padTen, padTen, tenPad, readB, readB, ← dest]
  refine Eq.trans ?_ h
  exact both rfl (both rfl s.symm)
end Syllepsis
end Diagram

open Diagram Slide.Include

/-! ### Preservation of the syllepsis by inclusion -/
section Inclusion
variable (M : FullSylleptic)

theorem idQuiet (a : M.Obj) :
    Quiet (A := M.toBraided) [a] [a] (unitTag [a]) (ja (M.id₁ a))
      (pack (A := braided M.toBraided) ((J M.toBraided).mapIdHom a)) :=
  plainQuiet (A := M.toBraided) ((J M.toBraided).mapIdHom a) (jiPlain a)

theorem incl_b_syl (x y : M.Obj) :
    Syl.mapL (Include.inclusion M.toBraided) M.ν x y =
      Syl.mapR (Include.inclusion M.toBraided) (freeν M) x y := by
  let A := M.toBraided
  have a := (brQuiet M.toFullBraided y x).h
    (quiet (ident (Slide.braid (A := A) [x] [y]))) rfl
  have b := (idJ (A.R y x)).h (brQuiet M.toFullBraided x y) rfl
  have c := (imageComp (A.R y x) (A.R x y)).h (quiet (tensorI x y)) rfl
  have d := (imageJ (M.ν x y).hom).padR (tensorI x y) rfl
  have lhs := ((d.beforeQuiet c rfl).beforeQuiet b (assoc _ _ _).symm).beforeQuiet a (assoc _ _ _)
  have e := (stepν M [x] [y]).padL (tensorI x y) rfl
  have f := (idQuiet M (A.tensor x y)).h (quiet (tensorI x y)) rfl
  have rhs := e.thenQuiet f ((cat_unitTag _).trans (unitTag_cat _).symm)
  have l := lhs
  rw [va, va] at l
  refine l.eq rhs (assoc _ _ _) rfl ?_
  erw [sing x, sing y]
end Inclusion

/-! ## Main theorems -/

/-- The sharp model of a sylleptic braided Gray-monoid. -/
def syllepticSharp (A : FullSylleptic) : SyllepticCrans4Tas where
  toFullCrans4Tas := fullSharp A.toFullBraided
  ν := freeν A
  ν_nat₁ := lift_ν_nat₁ A
  ν_nat₂ := lift_ν_nat₂ A
  ν_unitL := lift_ν_unitL A
  ν_unitR := lift_ν_unitR A
  syl_hex₁ := lift_syl_hex₁ A
  syl_hex₂ := lift_syl_hex₂ A

def syllepticEvaluation (A : FullSylleptic) :
    SyllepticFullBiequiv (syllepticSharp A).toFullSylleptic A where
  toNaturalFullBiequiv := naturalEvaluation A.toFullBraided
  b_syl := eval_b_syl A

def syllepticInclusion (A : FullSylleptic) :
    SyllepticFullBiequiv A (syllepticSharp A).toFullSylleptic where
  toNaturalFullBiequiv := naturalInclusion A.toFullBraided
  b_syl := incl_b_syl A

def syllepticBothWays (A : FullSylleptic) : SyllepticTwoSided A (syllepticSharp A) where
  out := syllepticEvaluation A
  into := syllepticInclusion A
  out_eq := rfl
  into_eq := rfl

/-- **Sylleptic strictification.** Every sylleptic braided Gray-monoid is
sylleptically biequivalent, in both directions, to a sharp sylleptic Crans 4-tas. -/
def sylleptic_sharp_resolution (A : FullSylleptic) :
    Σ C : SyllepticCrans4Tas, SyllepticTwoSided A C :=
  ⟨syllepticSharp A, syllepticBothWays A⟩

/-- The sharp model of a symmetric braided Gray-monoid. -/
def symmetricSharp (A : FullSymmetric) : SymmetricCrans4Tas where
  toFullCrans4Tas := fullSharp A.toFullBraided
  ν := freeν A.toFullSylleptic
  ν_nat₁ := lift_ν_nat₁ A.toFullSylleptic
  ν_nat₂ := lift_ν_nat₂ A.toFullSylleptic
  ν_unitL := lift_ν_unitL A.toFullSylleptic
  ν_unitR := lift_ν_unitR A.toFullSylleptic
  syl_hex₁ := lift_syl_hex₁ A.toFullSylleptic
  syl_hex₂ := lift_syl_hex₂ A.toFullSylleptic
  sym_law x y := lift_sym_at A.toFullSylleptic x y (A.sym_law _ _)

def symmetricBothWays (A : FullSymmetric) : SymmetricTwoSided A (symmetricSharp A) where
  out := syllepticEvaluation A.toFullSylleptic
  into := syllepticInclusion A.toFullSylleptic
  out_eq := rfl
  into_eq := rfl

/-- **Symmetric strictification.** -/
def symmetric_sharp_resolution (A : FullSymmetric) :
    Σ C : SymmetricCrans4Tas, SymmetricTwoSided A C :=
  ⟨symmetricSharp A, symmetricBothWays A⟩

/-- The sylleptic statement refines `natural_sharp_resolution`: same model and
same two comparisons. -/
theorem syllepticBothWays_refines (A : FullSylleptic) :
    (syllepticSharp A).toFullCrans4Tas = (natural_sharp_resolution A.toFullBraided).1 ∧
    (syllepticBothWays A).toNaturalTwoSided = naturalBothWays A.toFullBraided := ⟨rfl, rfl⟩

/-- The symmetry equation holds in the sharp model exactly when it holds in the
source. In particular the resolution never creates a symmetry. -/
theorem sharp_symmetric_iff (A : FullSylleptic) :
    (∀ x y, Syl.SymAt (syllepticSharp A).ν x y) ↔ ∀ x y, Syl.SymAt A.ν x y := by
  constructor
  · intro h x y
    have k := lower_sym_at A [x] [y] (h [x] [y])
    rw [show foldObj A.toBraided [x] = x from sing x,
      show foldObj A.toBraided [y] = y from sing y] at k
    exact k
  · intro h x y; exact lift_sym_at A x y (h _ _)

/-- On 1-cells the double crossing of two letters in the sharp model is a braid
of length two. It is never the identity, so `ν` is never an identity 2-cell there. -/
theorem sharp_double_crossing_ne_id (A : FullSylleptic) (a b : A.Obj) :
    (syllepticSharp A).comp₁ ((syllepticSharp A).R [b] [a]) ((syllepticSharp A).R [a] [b]) ≠
      (syllepticSharp A).id₁ ((syllepticSharp A).tensor [a] [b]) := by
  intro h
  have k : ((Braid.R [b] [a]).comp (Braid.R [a] [b])).word = (Braid.id ([a] ++ [b])).word :=
    congrArg Braid.word (Hom1.pure.inj h)
  have w : ((Braid.R [b] [a]).comp (Braid.R [a] [b])).word = [(0, false), (0, false)] := rfl
  rw [w] at k
  cases k

#print axioms freeν
#print axioms lift_ν_nat₁
#print axioms lift_ν_nat₂
#print axioms lift_syl_hex₁
#print axioms lift_syl_hex₂
#print axioms lift_sym_at
#print axioms lower_sym_at
#print axioms eval_b_syl
#print axioms incl_b_syl
#print axioms syllepticSharp
#print axioms syllepticEvaluation
#print axioms syllepticInclusion
#print axioms sylleptic_sharp_resolution
#print axioms symmetric_sharp_resolution
#print axioms syllepticBothWays_refines
#print axioms sharp_symmetric_iff
#print axioms sharp_double_crossing_ne_id

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full
