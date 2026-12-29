import CransDichotomy.WordReadout
/-! # Verification of all Check.Laws on the free-word quotient -/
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

local notation "P" => readout w
local notation "DL" => Check.slideL (U) (P)
local notation "DR" => Check.slideR (U) (P)

private theorem cancelCost (m p q d e f g h : Bool) :
    ((m ⊕ₛ (p ⊕ₛ q ⊕ₛ d ⊕ₛ e) ⊕ₛ q ⊕ₛ f ⊕ₛ g ⊕ₛ h) ⊕ₛ d ⊕ₛ g) =
    ((m ⊕ₛ e ⊕ₛ h) ⊕ₛ f ⊕ₛ p) := by bits

theorem slide_l {a b : List A.Obj} (u : Path A (V a) (V b)) (d : List A.Obj) :
    Check.slideL (U) (P) (x:=a) (x':=b) (proj F u) d = Word.L (T) a b d (Check.slideL A F u.run (V d)) := by
  change (norm F (mul F (Mark.cross w id b d) (back u (V d)))
    (mul F (front (V d) d.length u) (Mark.cross w id a d)) (A.move₁ u.run (V d)).hom ⊕ₛ
      c (pos ((M).R b d)) (pos ((M).whiskerR (x:=a) (x':=b) (proj F u) d)) ⊕ₛ
      c (pos ((M).whiskerL (y:=a) (y':=b) d (proj F u))) (pos ((M).R a d))) = _
  erw [zwr,zwl,cross_pos,cross_pos]
  exact cancelCost _ _ _ _ _ _ _ _

theorem slide_r {a b : List A.Obj} (d : List A.Obj) (u : Path A (V a) (V b)) :
    Check.slideR (U) (P) (y:=a) (y':=b) d (proj F u) = Word.R (T) d a b (Check.slideR A F (V d) u.run) := by
  change (norm F (mul F (Mark.cross w id d b) (front (V d) d.length u))
    (mul F (back u (V d)) (Mark.cross w id d a)) (A.move₂ (V d) u.run).hom ⊕ₛ
      c (pos ((M).R d b)) (pos ((M).whiskerL (y:=a) (y':=b) d (proj F u))) ⊕ₛ
      c (pos ((M).whiskerR (x:=a) (x':=b) (proj F u) d)) (pos ((M).R d a))) = _
  erw [zwr,zwl,cross_pos,cross_pos]
  exact cancelCost _ _ _ _ _ _ _ _

theorem transported {a b : List A.Obj} (e : x = V a) (h : y = V b)
    (u : Path A x y) (d : List A.Obj) :
    Check.slideL (U) (P) (x:=a) (x':=b) (reidxQ e h (proj F u)) d = Word.L (T) a b d (Check.slideL A F u.run (V d)) ∧
    Check.slideR (U) (P) (y:=a) (y':=b) d (reidxQ e h (proj F u)) = Word.R (T) d a b (Check.slideR A F (V d) u.run) := by
  subst x; subst y
  exact ⟨slide_l w u d,slide_r w d u⟩

theorem braid_coord (a b d : List A.Obj) :
    (splitL (U) (P) a b d ⊕ₛ DL ((M).R a b) d ⊕ₛ splitL (U) (P) b a d) =
    (splitR (U) (P) a b d ⊕ₛ DR a ((M).R b d) ⊕ₛ splitR (U) (P) a d b) := by
  have t (a b d : List A.Obj) := transported w
    (Word.read_append (A:=A) id a b).symm (Word.read_append (A:=A) id b a).symm
    (Mark.cross w id a b) d
  have t1 : DL ((M).R a b) d = _ := (t a b d).1
  have t2 : DR a ((M).R b d) = _ := (t b d a).2
  rw [split_l,split_l,split_r,split_r,t1,t2]
  exact Word.word_braid w id a b d

theorem wordLaws : Laws (U) (P) where
  toCoordinates := coords w
  slideUnit := by
    intro a b u
    change List A.Obj at a b
    obtain ⟨r,rfl⟩ := covered (show Q F (V a) (V b) from u)
    change DL (proj F r) [] = false ∧ DR [] (proj F r) = false
    erw [slide_l w (a:=a) (b:=b) r [],slide_r w (a:=a) (b:=b) [] r]
    have h : Check.slideL A F r.run (V []) = false ∧ Check.slideR A F (V []) r.run = false :=
      w.slideUnit r.run
    simp only [Word.L,Word.R,h.1,h.2,(Word.correction_unit (T) a).1,
      (Word.correction_unit (T) a).2,(Word.correction_unit (T) b).1,
      (Word.correction_unit (T) b).2,Bool.false_xor,and_self]
  splitUnit := by
    intro a b
    change List A.Obj at a b
    have e : (U).unit = [] := rfl
    simp only [e,split_l,split_r,Word.fst,Word.snd,Word.empty,Word.tiles,shnil,cz,zc,and_self]
  axes := by
    intro a b u y z
    change List A.Obj at a b y z
    obtain ⟨r,rfl⟩ := covered (show Q F (V a) (V b) from u)
    have br := transported w (Word.read_append (A:=A) id a y).symm
      (Word.read_append (A:=A) id b y).symm (back r (V y)) z
    have fr := transported w (Word.read_append (A:=A) id y a).symm
      (Word.read_append (A:=A) id y b).symm (front (V y) (List.length y) r) z
    have l1 : DL ((M).whiskerR (x:=a) (x':=b) (proj F r) y) z = _ := br.1
    have l2 : DL ((M).whiskerL (y:=a) (y':=b) y (proj F r)) z = _ := fr.1
    have r1 : DR z ((M).whiskerR (x:=a) (x':=b) (proj F r) y) = _ := br.2
    have r2 : DR z ((M).whiskerL (y:=a) (y':=b) y (proj F r)) = _ := fr.2
    have t : (M).tensor y z = y ++ z := rfl
    simp only [t,l1,l2,r1,r2,slide_l,slide_r,split_l,split_r,cross_deg]
    exact Word.word_axes w id (x:=a) (x':=b) r.run y z
  blocks := by
    intro a b d e
    change List A.Obj at a b d e
    have t (i p : List A.Obj) : (M).tensor i p = i ++ p := rfl
    simp only [t,split_l,split_r,cross_deg]
    let g := Word.canonical (Word.entry (T))
    exact ⟨g.first a b d e,g.second a b d e,g.mixed a b d e⟩
  braid := braid_coord w
#print axioms wordLaws


include w in
private theorem slide_cast (h : x = y) (d : A.Obj) :
    Check.slideL A F (Mark.cast A h).run d = false ∧
    Check.slideR A F d (Mark.cast A h).run = false := by
  cases h
  change Check.slideL A F (A.id₁ x) d = false ∧ Check.slideR A F d (A.id₁ x) = false
  obtain ⟨el,hl⟩ := A.move₁_id x d
  obtain ⟨er,hr⟩ := A.move₂_id d x
  have hl' : (F.mapHom2 (A.move₁ (A.id₁ x) d).hom).1 = false := by
    rw [hl]; exact eqSign F _
  have hr' : (F.mapHom2 (A.move₂ d (A.id₁ x)).hom).1 = false := by
    rw [hr]; exact eqSign F _
  have l : A.whiskerL d (A.id₁ x) = A.id₁ (A.tensor d x) := A.G.whiskerL₂_id d x
  have r : A.whiskerR (A.id₁ x) d = A.id₁ (A.tensor x d) := A.G.whiskerR₂_id x d
  unfold Check.slideL Check.slideR
  erw [hl',hr',l,r,rightUnit w,leftUnit w,rightUnit w,leftUnit w]
  exact ⟨rfl,rfl⟩

/-- Hexagons in faithful coordinates. The extra slide is along the tensorator
    identifying a two-letter word with the singleton of its product. -/
theorem tensor_hex (x y z : A.Obj) :
    (DL (ten w x y) (j z) ⊕ₛ splitL (U) (P) (j x) (j y) (j z)) = splitL A F x y z ∧
    (DR (j x) (ten w y z) ⊕ₛ splitR (U) (P) (j x) (j y) (j z)) = splitR A F x y z := by
  have l := slide_l w (a:=j x ++ j y) (b:=j (A.tensor x y))
    (Mark.cast A (wires w x y)) (j z)
  have r := slide_r w (a:=j y ++ j z) (b:=j (A.tensor y z))
    (j x) (Mark.cast A (wires w y z))
  have h : (T).h (j x) (j y) (j z) = splitL A F x y z := by
    change splitL A F (V (j x)) (V (j y)) (V (j z)) = _
    erw [eval_j,eval_j,eval_j]
  have k : (T).j (j x) (j y) (j z) = splitR A F x y z := by
    change splitR A F (V (j x)) (V (j y)) (V (j z)) = _
    erw [eval_j,eval_j,eval_j]
  erw [l,r,split_l,split_r,Word.first_coord,Word.second_coord,h,k]
  unfold Word.L Word.R
  erw [(slide_cast w (wires w x y) _).1,(slide_cast w (wires w y z) _).2,
    beta_j,beta_j,beta_j,beta_j,beta_j]
  constructor <;> bits
#print axioms tensor_hex


/-- For this embedding both the degree and the phase are preserved.
The last field compares the two splits using the actual tensorator of E. -/
structure Represents (E : StandardBraidedMonoidalBiequiv A (U)) : Prop where
  laws : Laws (U) (P)
  singleton : ∀ a, E.F.mapObj a = [a]
  degree : ∀ {a b} (u : A.Hom a b), (P).mapHom (E.F.mapHom u) = F.mapHom u
  sign : ∀ {a b} {u v : A.Hom a b} (p : A.Hom2 u v),
    ((P).mapHom2 (E.F.mapHom2 p)).1 = (F.mapHom2 p).1
  hex : ∀ a b d,
    (DL (E.t a b) (E.F.mapObj d) ⊕ₛ splitL (U) (P) (E.F.mapObj a) (E.F.mapObj b) (E.F.mapObj d)) =
      splitL A F a b d ∧
    (DR (E.F.mapObj a) (E.t b d) ⊕ₛ splitR (U) (P) (E.F.mapObj a) (E.F.mapObj b) (E.F.mapObj d)) =
      splitR A F a b d

theorem coherent_word_equivalence (s : Split A F) (k : Compatible s) :
    Represents w (braided w s k) where
  laws := wordLaws w
  singleton := embed_obj w
  degree := fun u => jdeg w u
  sign := fun p => jval w p
  hex := tensor_hex w

theorem cyclic_represents (n : Nat) (hn : 0 < n) (even : n%2 = 0) :
    Represents (targetLaws n hn even) (cyclicBraided n hn even) :=
  coherent_word_equivalence _ (cycle n hn) (cycle_ok n hn)

theorem four_verified :
    let h := targetLaws 2 (by decide) rfl
    let e := cyclicBraided 2 (by decide) rfl
    let a := generator 2 (by decide)
    let u := e.F.mapHom ((target 2 (by decide)).R a a)
    Represents h e ∧ ((model h).inter u u).val ≠ false :=
  ⟨cyclic_represents 2 (by decide) rfl,fun eq => Bool.false_ne_true (eq.symm.trans four_braided.2.1)⟩

#print axioms coherent_word_equivalence
#print axioms cyclic_represents
#print axioms four_verified
end TriDHTT.CransPowers.Coherent.Equiv

