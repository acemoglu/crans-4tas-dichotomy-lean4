import CransDichotomy.WordChoice
/-! # Forward braided structure without extracting any representatives
The forward fields below follow Bridge.StandardBraidedMonoidalBiequiv.
The constructor upgrade checks them against the original record. -/
namespace TriDHTT.CransPowers.Coherent
open Bridge Check GeneralWord Mark Reduction.Resolution Label Reverse WordBridge Equiv
set_option autoImplicit false

namespace Forward
structure Cover (A B : BraidedGrayMonoid) where
  map : Pseudofunctor A.homBicat B.homBicat
  loc : Local map
  onto : ∀ b : B.Obj, Σ a : A.Obj, ObjectIso B.homBicat (map.mapObj a) b

  -- Tensorator 1-cells and internal equivalence data in `B`
  t : ∀ x y : A.Obj,
    B.Hom (B.tensor (map.mapObj x) (map.mapObj y))
      (map.mapObj (A.tensor x y))
  tInv : ∀ x y : A.Obj,
    B.Hom (map.mapObj (A.tensor x y))
      (B.tensor (map.mapObj x) (map.mapObj y))
  tUnit : ∀ x y : A.Obj,
    B.homBicat.Iso2 (B.id₁ _) (B.comp₁ (tInv x y) (t x y))
  tCounit : ∀ x y : A.Obj,
    B.homBicat.Iso2 (B.comp₁ (t x y) (tInv x y)) (B.id₁ _)

  -- Invertible cubical naturality 2-cells in `B`
  l : ∀ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y'),
    B.homBicat.Iso2
      (B.comp₁ (t x y') (B.whiskerL (map.mapObj x) (map.mapHom v)))
      (B.comp₁ (map.mapHom (A.whiskerL x v)) (t x y))
  r : ∀ {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj),
    B.homBicat.Iso2
      (B.comp₁ (t x' y) (B.whiskerR (map.mapHom u) (map.mapObj y)))
      (B.comp₁ (map.mapHom (A.whiskerR u y)) (t x y))

  -- Cubical interchange law in `B.homBicat`
  swap : ∀ {x x' y y' : A.Obj} (u : A.Hom x x') (v : A.Hom y y'),
    B.vcomp (B.whiskerR₁ (map.mapHom2 (A.inter u v)) (t x y))
      (B.vcomp (B.whiskerR₁ (map.mapCompHom (A.whiskerR u y') (A.whiskerL x v)) (t x y))
        (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
          (B.vcomp (B.whiskerL₁ (map.mapHom (A.whiskerR u y')) (l x v).hom)
            (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
              (B.vcomp (B.whiskerR₁ (r u y').hom (B.whiskerL (map.mapObj x) (map.mapHom v)))
                (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))) =
    B.vcomp (B.whiskerR₁ (map.mapCompHom (A.whiskerL x' v) (A.whiskerR u y)) (t x y))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ (map.mapHom (A.whiskerL x' v)) (r u y).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (l x' v).hom (B.whiskerR (map.mapHom u) (map.mapObj y)))
              (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
                (B.whiskerL₁ (t x' y') (B.inter (map.mapHom u) (map.mapHom v))))))))

  -- 2-cell naturality of `l` and `r`
  cellsL : ∀ (x : A.Obj) {y y' : A.Obj} {v₁ v₂ : A.Hom y y'} (α : A.Hom2 v₁ v₂),
    B.vcomp (B.whiskerR₁ (map.mapHom2 (A.whiskerL2 x α)) (t x y)) (l x v₁).hom =
      B.vcomp (l x v₂).hom (B.whiskerL₁ (t x y') (B.whiskerL2 (map.mapObj x) (map.mapHom2 α)))
  cellsR : ∀ {x x' : A.Obj} {u₁ u₂ : A.Hom x x'} (β : A.Hom2 u₁ u₂) (y : A.Obj),
    B.vcomp (B.whiskerR₁ (map.mapHom2 (A.whiskerR2 β y)) (t x y)) (r u₁ y).hom =
      B.vcomp (r u₂ y).hom (B.whiskerL₁ (t x' y) (B.whiskerR2 (map.mapHom2 β) (map.mapObj y)))

  -- Identity preservation of `l` and `r`
  idL : ∀ x y : A.Obj,
    B.vcomp (B.whiskerR₁ (map.mapHom2 (A.eqToHom₂ (A.G.whiskerL₂_id x y))) (t x y))
      (B.vcomp (l x (A.id₁ y)).hom
        (B.whiskerL₁ (t x y)
          (B.vcomp (B.whiskerL2 (map.mapObj x) (map.mapIdHom y))
            (B.eqToHom₂ (B.G.whiskerL₂_id (map.mapObj x) (map.mapObj y)).symm)))) =
    B.vcomp (B.whiskerR₁ (map.mapIdHom (A.tensor x y)) (t x y))
      (B.eqToHom₂ ((B.hom2Cat.comp₁_id _).trans (B.hom2Cat.id_comp₁ _).symm))
  idR : ∀ x y : A.Obj,
    B.vcomp (B.whiskerR₁ (map.mapHom2 (A.eqToHom₂ (A.G.whiskerR₂_id x y))) (t x y))
      (B.vcomp (r (A.id₁ x) y).hom
        (B.whiskerL₁ (t x y)
          (B.vcomp (B.whiskerR2 (map.mapIdHom x) (map.mapObj y))
            (B.eqToHom₂ (B.G.whiskerR₂_id (map.mapObj x) (map.mapObj y)).symm)))) =
    B.vcomp (B.whiskerR₁ (map.mapIdHom (A.tensor x y)) (t x y))
      (B.eqToHom₂ ((B.hom2Cat.comp₁_id _).trans (B.hom2Cat.id_comp₁ _).symm))

  -- Composition preservation of `l` and `r`
  compL : ∀ (x : A.Obj) {a b d : A.Obj} (g : A.Hom b d) (f : A.Hom a b),
    B.vcomp (B.whiskerR₁ (map.mapHom2 (A.eqToHom₂ (A.G.whiskerL₂_comp x g f))) (t x a))
      (B.vcomp (l x (A.comp₁ g f)).hom
        (B.vcomp (B.whiskerL₁ (t x d) (B.whiskerL2 (map.mapObj x) (map.mapCompHom g f)))
          (B.whiskerL₁ (t x d) (B.eqToHom₂ (B.G.whiskerL₂_comp (map.mapObj x) (map.mapHom g) (map.mapHom f)).symm)))) =
    B.vcomp (B.whiskerR₁ (map.mapCompHom (A.whiskerL x g) (A.whiskerL x f)) (t x a))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ (map.mapHom (A.whiskerL x g)) (l x f).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (l x g).hom (B.whiskerL (map.mapObj x) (map.mapHom f)))
              (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))
  compR : ∀ {a b d : A.Obj} (g : A.Hom b d) (f : A.Hom a b) (x : A.Obj),
    B.vcomp (B.whiskerR₁ (map.mapHom2 (A.eqToHom₂ (A.G.whiskerR₂_comp g f x))) (t a x))
      (B.vcomp (r (A.comp₁ g f) x).hom
        (B.vcomp (B.whiskerL₁ (t d x) (B.whiskerR2 (map.mapCompHom g f) (map.mapObj x)))
          (B.whiskerL₁ (t d x) (B.eqToHom₂ (B.G.whiskerR₂_comp (map.mapHom g) (map.mapHom f) (map.mapObj x)).symm)))) =
    B.vcomp (B.whiskerR₁ (map.mapCompHom (A.whiskerR g x) (A.whiskerR f x)) (t a x))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ (map.mapHom (A.whiskerR g x)) (r f x).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (r g x).hom (B.whiskerR (map.mapHom f) (map.mapObj x)))
              (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))

  -- Unit equivalence in `B`
  e : B.Hom B.unit (map.mapObj A.unit)
  eInv : B.Hom (map.mapObj A.unit) B.unit
  eUnit : B.homBicat.Iso2 (B.id₁ B.unit) (B.comp₁ eInv e)
  eCounit : B.homBicat.Iso2 (B.comp₁ e eInv) (B.id₁ (map.mapObj A.unit))

  -- Associator and unitor invertible modifications in `B`
  a : ∀ x y z : A.Obj,
    B.homBicat.Iso2
      (B.comp₁ (t (A.tensor x y) z) (B.whiskerR (t x y) (map.mapObj z)))
      (B.comp₁ (B.eqToHom₁ (congrArg map.mapObj (A.G.assoc₁ x y z).symm))
        (B.comp₁ (t x (A.tensor y z))
          (B.comp₁ (B.whiskerL (map.mapObj x) (t y z))
            (B.eqToHom₁ (B.G.assoc₁ (map.mapObj x) (map.mapObj y) (map.mapObj z))))))
  lu : ∀ x : A.Obj,
    B.homBicat.Iso2
      (B.comp₁ (t A.unit x) (B.whiskerR e (map.mapObj x)))
      (B.comp₁ (B.eqToHom₁ (congrArg map.mapObj (A.G.id_comp₁ x).symm))
        (B.eqToHom₁ (B.G.id_comp₁ (map.mapObj x))))
  ru : ∀ x : A.Obj,
    B.homBicat.Iso2
      (B.comp₁ (t x A.unit) (B.whiskerL (map.mapObj x) e))
      (B.comp₁ (B.eqToHom₁ (congrArg map.mapObj (A.G.comp₁_id x).symm))
        (B.eqToHom₁ (B.G.comp₁_id (map.mapObj x))))

  -- Invertible braiding comparison modification in `B`
  b : ∀ x y : A.Obj,
    B.homBicat.Iso2
      (B.comp₁ (t y x) (B.R (map.mapObj x) (map.mapObj y)))
      (B.comp₁ (map.mapHom (A.R x y)) (t x y))

  -- Braided naturality of `b` with respect to `move₁` and `move₂`
  b_move₁ : ∀ {x x' : A.Obj} (u : A.Hom x x') (y : A.Obj),
    B.vcomp (B.whiskerR₁ (map.mapHom2 (A.move₁ u y).hom) (t x y))
      (B.vcomp (B.whiskerR₁ (map.mapCompHom (A.R x' y) (A.whiskerR u y)) (t x y))
        (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
          (B.vcomp (B.whiskerL₁ (map.mapHom (A.R x' y)) (r u y).hom)
            (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
              (B.vcomp (B.whiskerR₁ (b x' y).hom (B.whiskerR (map.mapHom u) (map.mapObj y)))
                (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))) =
    B.vcomp (B.whiskerR₁ (map.mapCompHom (A.whiskerL y u) (A.R x y)) (t x y))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ (map.mapHom (A.whiskerL y u)) (b x y).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (l y u).hom (B.R (map.mapObj x) (map.mapObj y)))
              (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
                (B.whiskerL₁ (t y x') (B.move₁ (map.mapHom u) (map.mapObj y)).hom))))))
  b_move₂ : ∀ (x : A.Obj) {y y' : A.Obj} (v : A.Hom y y'),
    B.vcomp (B.whiskerR₁ (map.mapHom2 (A.move₂ x v).hom) (t x y))
      (B.vcomp (B.whiskerR₁ (map.mapCompHom (A.R x y') (A.whiskerL x v)) (t x y))
        (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
          (B.vcomp (B.whiskerL₁ (map.mapHom (A.R x y')) (l x v).hom)
            (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
              (B.vcomp (B.whiskerR₁ (b x y').hom (B.whiskerL (map.mapObj x) (map.mapHom v)))
                (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)))))) =
    B.vcomp (B.whiskerR₁ (map.mapCompHom (A.whiskerR v x) (A.R x y)) (t x y))
      (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
        (B.vcomp (B.whiskerL₁ (map.mapHom (A.whiskerR v x)) (b x y).hom)
          (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _))
            (B.vcomp (B.whiskerR₁ (r v x).hom (B.R (map.mapObj x) (map.mapObj y)))
              (B.vcomp (B.eqToHom₂ (B.hom2Cat.assoc₁ _ _ _).symm)
                (B.whiskerL₁ (t y' x) (B.move₂ (map.mapObj x) (map.mapHom v)).hom))))))


def upgrade {A B : BraidedGrayMonoid} (p : Cover A B)
    (equiv : Biequivalence A.homBicat B.homBicat) (h : equiv.toFun = p.map) :
    StandardBraidedMonoidalBiequiv A B := by
  cases p with
  | mk map loc onto t tInv tUnit tCounit l r swap cellsL cellsR idL idR compL compR e eInv eUnit eCounit a lu ru b b_move₁ b_move₂ =>
    dsimp only at h
    subst map
    exact {
      homEquiv := equiv
      t := t
      tInv := tInv
      tUnit := tUnit
      tCounit := tCounit
      l := l
      r := r
      swap := swap
      cellsL := cellsL
      cellsR := cellsR
      idL := idL
      idR := idR
      compL := compL
      compR := compR
      e := e
      eInv := eInv
      eUnit := eUnit
      eCounit := eCounit
      a := a
      lu := lu
      ru := ru
      b := b
      b_move₁ := b_move₁
      b_move₂ := b_move₂ }

variable {A : BraidedGrayMonoid} {F : Read A} (w : Laws A F)
local notation "D" => Bicategory.ofStrict2Cat (quotient w)
local notation "V" => Word.read (A:=A) (id : A.Obj → A.Obj)
local notation "W" => wordStrict2Cat w (id : A.Obj → A.Obj)
local notation "B" => Bicategory.ofStrict2Cat (W)
local notation "M" => model w
local notation "J" => embed w
local infixr:60 " ⊕ₛ " => Bool.xor

theorem local_embed : Local (J) := by
  have h : Local (erase w (embed w)) := by
    rw [forget_embed]
    exact inclusion_local w
  intro x y
  refine ⟨(h x y).1, fun p => ?_⟩
  obtain ⟨a,⟨i⟩⟩ := (h x y).2 p
  exact ⟨a,⟨⟨i.hom,i.inv,i.inv_hom,i.hom_inv⟩⟩⟩
private theorem twice (x y : Bool) : (x ⊕ₛ x ⊕ₛ y) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

local macro "bits" : tactic => `(tactic|
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, twice, Bool.xor_self,
    Bool.xor_false, Bool.false_xor, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true])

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

def forward : Cover A (M).toBraidedGrayMonoid where
  map := embed w
  loc := local_embed w
  onto a := ⟨V a,wordIso w _ _ (eval_j w _)⟩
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
    simp only [zv,zl,zr,zm,zwl,zwr,zt,padL_zero,padR_zero,jval,jcmp,jpos,swap_sign,shnil,rz,zc,Bool.xor_false,Bool.false_xor]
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
    simp only [zv,zl,zr,zpl,zwl,zt,padL_zero,jval,jpos,shnil,zc,Bool.xor_false,Bool.false_xor]
    exact w.wl _ _
  cellsR := by
    intros
    apply Subtype.ext
    simp only [zv,zl,zr,zpr,zwr,zt,padR_zero,jval,jpos,zc,Bool.xor_false,Bool.false_xor]
    exact w.wr _ _
  idL := by
    intros
    apply Subtype.ext
    simp only [zv,zl,zr,zpl,zwl,zt,padL_zero,jval,jpos,jid,shnil,zc,cz,Bool.xor_false,Bool.false_xor]
    apply finishId
    · exact eqSign F _
    · exact ze w _
    · exact ze w _
  idR := by
    intros
    apply Subtype.ext
    simp only [zv,zl,zr,zpr,zwr,zt,padR_zero,jval,jpos,jid,zc,cz,Bool.xor_false,Bool.false_xor]
    apply finishId
    · exact eqSign F _
    · exact ze w _
    · exact ze w _
  compL := by
    intros
    apply Subtype.ext
    simp only [zv,zl,zr,zpl,zm,zwl,zt,padL_zero,jval,jcmp,jpos,shnil,rz,zc,Bool.xor_false,Bool.false_xor]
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
    simp only [zv,zl,zr,zpr,zm,zwr,zt,padR_zero,jval,jcmp,jpos,rz,zc,Bool.xor_false,Bool.false_xor]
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
    simp only [zv,zl,zr,zm,zwl,zwr,zt,zb,padL_zero,padR_zero,jval,jcmp,jpos,moveL_sign,shnil,lz,rz,zc,cz,Bool.xor_false,Bool.false_xor]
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
    simp only [zv,zl,zr,zm,zwl,zwr,zt,zb,padL_zero,padR_zero,jval,jcmp,jpos,moveR_sign,shnil,lz,rz,zc,cz,Bool.xor_false,Bool.false_xor]
    apply finish
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    · exact ze w _
    unfold Check.slideR
    exact moveEnd _ _ _


#print axioms forward


/-- The two comparisons can always be balanced. The composite
    down-up-down has exactly the sign of up. -/
def balance (s : Split A F) : Split A F where
  arrow := s.arrow
  up := s.up
  down p := vert (s.down p) (vert (s.up p) (s.down p))
  decode := s.decode
  reads := s.reads

theorem balanced (s : Split A F) : Compatible (balance s) := by
  intro x y p
  change ((s.down p).val ⊕ₛ (s.up p).val ⊕ₛ (s.down p).val) = (s.up p).val
  bits

def complete (s : Split A F) : StandardBraidedMonoidalBiequiv A (M).toBraidedGrayMonoid :=
  upgrade (forward w) (wordBiequivalence w (balance s) (balanced s)).symm rfl

theorem complete_laws (s : Split A F) : Represents w (complete w s) where
  laws := wordLaws w
  singleton := embed_obj w
  degree := fun u => jdeg w u
  sign := fun p => jval w p
  hex := tensor_hex w

/-- The forward comparison with both split diagrams, unconditionally on Laws. -/
theorem forward_hex (x y z : A.Obj) :
    let e := forward w
    let i := e.map.mapObj
    let m := (M).toBraidedGrayMonoid
    (slideL m (readout w) (e.t x y) (i z) ⊕ₛ splitL m (readout w) (i x) (i y) (i z)) =
      splitL A F x y z ∧
    (slideR m (readout w) (i x) (e.t y z) ⊕ₛ splitR m (readout w) (i x) (i y) (i z)) =
      splitR A F x y z := tensor_hex w x y z

theorem arbitrary_upgrade_implies_em
    (h : ∀ {T : BraidedGrayMonoid} {R : Read T} (v : Laws T R),
      Cover T (model v).toBraidedGrayMonoid →
      Nonempty (Biequivalence T.homBicat (model v).homBicat)) :
    ∀ P : Prop, P ∨ ¬ P :=
  fun P => (TestMonoid.word_gate P).mp (h _ (forward (TestMonoid.laws (TestMonoid.gate P))))

theorem four_forward :
    let v := targetLaws 2 (by decide) rfl
    let a := generator 2 (by decide)
    let f := (forward v).map.mapHom ((target 2 (by decide)).R a a)
    Local (forward v).map ∧ ((model v).inter f f).val ≠ false :=
  ⟨(forward _).loc,four_verified.2⟩

#print axioms upgrade
#print axioms balanced
#print axioms complete_laws
#print axioms forward_hex
#print axioms arbitrary_upgrade_implies_em
#print axioms four_forward
end Forward
end TriDHTT.CransPowers.Coherent

