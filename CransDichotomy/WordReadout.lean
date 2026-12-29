import CransDichotomy.WordBraided
/-! # A faithful readout on the sharp word model -/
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

local notation "U" => StandardCrans4Tas.toBraidedGrayMonoid (model w)
local notation "T" => Word.pull w (id : A.Obj → A.Obj)
local notation "G" => Word.tiles (Word.entry (T))

def readout : Read (U) where
  mapObj _ := ()
  mapHom := deg
  mapHom2 u := ⟨u.val,deg_eq u⟩
  map_id₂ _ := SuperGray.Super3.ext rfl
  map_vcomp _ _ := SuperGray.Super3.ext rfl
  mapCompHom g f := ⟨c (pos g) (pos f),(deg_compose g f).symm⟩
  mapCompInv g f := ⟨c (pos g) (pos f),deg_compose g f⟩
  mapComp_inv_hom _ _ := SuperGray.Super3.ext (Bool.xor_self _)
  mapComp_hom_inv _ _ := SuperGray.Super3.ext (Bool.xor_self _)
  mapComp_natural := by
    intro _ _ _ g g' f f' u v
    apply SuperGray.Super3.ext
    change ((u.val ⊕ₛ v.val ⊕ₛ c (pos g) (pos f) ⊕ₛ c (pos g') (pos f')) ⊕ₛ c (pos g) (pos f)) =
      (c (pos g') (pos f') ⊕ₛ u.val ⊕ₛ v.val)
    bits
  mapIdHom _ := ⟨false,(deg_one _).symm⟩
  mapIdInv _ := ⟨false,deg_one _⟩
  mapId_inv_hom _ := SuperGray.Super3.ext rfl
  mapId_hom_inv _ := SuperGray.Super3.ext rfl
  map_assoc := by
    intro _ _ _ _ a b d
    apply SuperGray.Super3.ext
    change (((M).homBicat.assocHom a b d).val ⊕ₛ c (pos (compose a b)) (pos d) ⊕ₛ
      c (pos a) (pos b) ⊕ₛ false) =
      (c (pos a) (pos (compose b d)) ⊕ₛ (false ⊕ₛ c (pos b) (pos d)) ⊕ₛ
        (SuperGray.homCore.eqToHom₂ (SuperGray.homCore.assoc₁ (deg a) (deg b) (deg d))).1)
    have h : ((M).homBicat.assocHom a b d).val = false := (words w).a a b d
    erw [h,SuperGray.homCore_eqToHom₂,pos_comp,pos_comp,cl,cr]
    bits
  map_leftUnitor := by
    intro x y f
    apply SuperGray.Super3.ext
    change (((M).homBicat.leftUnitorHom f).val ⊕ₛ c Label.nil (pos f) ⊕ₛ false ⊕ₛ false) =
      (SuperGray.homCore.eqToHom₂ (SuperGray.homCore.id_comp₁ (deg f))).1
    have h : ((M).homBicat.leftUnitorHom f).val = false := (words w).l f
    erw [h,SuperGray.homCore_eqToHom₂]
    rfl
  map_rightUnitor := by
    intro x y f
    apply SuperGray.Super3.ext
    change (((M).homBicat.rightUnitorHom f).val ⊕ₛ c (pos f) Label.nil ⊕ₛ false ⊕ₛ false) =
      (SuperGray.homCore.eqToHom₂ (SuperGray.homCore.comp₁_id (deg f))).1
    have h : ((M).homBicat.rightUnitorHom f).val = false := (words w).r f
    erw [h,SuperGray.homCore_eqToHom₂,zc]
    rfl

local notation "P" => readout w
theorem coords : Coordinates (U) (P) where
  faithful := by intros; apply Subtype.ext; assumption
  normal _ := rfl
  left x _ _ v := deg_wordWhiskerL w id x v
  right u x := deg_wordWhiskerR w id u x
  wl x _ _ _ _ v := zpl w x v
  wr u x := zpr w u x
  cl x _ _ _ u v := by
    change c (pos ((M).whiskerL x u)) (pos ((M).whiskerL x v)) = _
    erw [zwl,zwl,cs]
    rfl
  cr u v x := by
    change c (pos ((M).whiskerR u x)) (pos ((M).whiskerR v x)) = _
    erw [zwr,zwr]; rfl
  swap := by
    intro a b d e u v
    change (swapPhase (List.length a) (List.length b) u v ⊕ₛ
      c (pos ((M).whiskerR u e)) (pos ((M).whiskerL a v)) ⊕ₛ
      c (pos ((M).whiskerL b v)) (pos ((M).whiskerR u d))) = (deg u && deg v)
    erw [zwr,zwr,zwl,zwl]
    unfold swapPhase
    bits


theorem cross_pos (a b : List A.Obj) : pos ((M).R a b) = G a b :=
  pos_reidxQ _ _ (proj F (Mark.cross w id a b))

theorem cross_deg (a b : List A.Obj) : (P).mapHom ((M).R a b) =
    (Word.canonical (Word.entry (T))).r a b := by
  exact (deg_reidxQ (Word.read_append (A:=A) id a b).symm
    (Word.read_append (A:=A) id b a).symm (proj F (Mark.cross w id a b))).trans
    (Word.recover (T) a b).symm

theorem split_l (a b d : List A.Obj) :
    splitL (U) (P) a b d = Word.fst (Word.entry (T)) a b d := by
  let e := List.append_assoc a d b
  change (((M).hex₁ a b d).hom.val ⊕ₛ c (pos ((M).whiskerR ((M).R a d) b))
    (pos ((M).comp₁ ((M).eqToHom₁ e.symm) ((M).whiskerL a ((M).R b d))))) = _
  have h : ((M).hex₁ a b d).hom.val = false := wordCore_eqToHom₂ w id _
  erw [h,zm,plain_pos (clean_cast w e.symm),lz,zwr,zwl,cross_pos,cross_pos,Bool.false_xor]
  rfl

theorem split_r (a b d : List A.Obj) :
    splitR (U) (P) a b d = Word.snd (Word.entry (T)) a b d := by
  let e := List.append_assoc b a d
  change (((M).hex₂ a b d).hom.val ⊕ₛ c (pos ((M).whiskerL b ((M).R a d)))
    (pos ((M).comp₁ ((M).eqToHom₁ e) ((M).whiskerR ((M).R a b) d)))) = _
  have h : ((M).hex₂ a b d).hom.val = false := wordCore_eqToHom₂ w id _
  erw [h,zm,plain_pos (clean_cast w e),lz,zwr,zwl,cross_pos,cross_pos,Bool.false_xor]
  rfl
#print axioms readout
#print axioms coords
#print axioms split_l
#print axioms split_r
end TriDHTT.CransPowers.Coherent.Equiv

