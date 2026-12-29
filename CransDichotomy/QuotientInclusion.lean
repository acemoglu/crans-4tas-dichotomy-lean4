import CransDichotomy.LiftedHexagons

/-!
# The undecorated inclusion into the rigid quotient

A weak pseudofunctor with its actual comparison cells. Full faithfulness
and essential surjectivity on hom categories are expressed in Prop.
-/
namespace TriDHTT.CransPowers.Coherent.Mark
open Bridge Check Reduction.Resolution Label
set_option autoImplicit false
local infixr:60 " ⊕ₛ " => Bool.xor

variable {A : BraidedGrayMonoid} {F : Read A}
variable {x y z t : A.Obj}

def inc (F : Read A) (u : A.Hom x y) := proj F (raw (A:=A) u)
def liftCell (F : Read A) {u v : A.Hom x y} (a : A.Hom2 u v) : Two (inc F u) (inc F v) :=
  push F (raw (A:=A) u) (raw (A:=A) v) a
def cmp (F : Read A) (v : A.Hom y z) (u : A.Hom x y) :
    Two (compose (inc F v) (inc F u)) (inc F (A.comp₁ v u)) :=
  push F (mul F (raw (A:=A) v) (raw (A:=A) u)) (raw (A:=A) (A.comp₁ v u))
    (A.id₂ (A.comp₁ v u))
def cmpInv (F : Read A) (v : A.Hom y z) (u : A.Hom x y) :
    Two (inc F (A.comp₁ v u)) (compose (inc F v) (inc F u)) :=
  push F (raw (A:=A) (A.comp₁ v u)) (mul F (raw (A:=A) v) (raw (A:=A) u))
    (A.id₂ (A.comp₁ v u))
theorem lift_val (F : Read A) {u v : A.Hom x y} (a : A.Hom2 u v) :
    (liftCell F a).val = (F.mapHom2 a).1 := by simp [liftCell,push,norm,raw]
theorem cmp_val (F : Read A) (v : A.Hom y z) (u : A.Hom x y) :
    (cmp F v u).val = (F.mapCompHom v u).1 := by
  have e : (F.mapHom2 (A.id₂ (A.comp₁ v u))).1 = false :=
    congrArg Subtype.val (F.map_id₂ _)
  simp [cmp,push,norm,mul,raw,e]
theorem cmpInv_val (F : Read A) (v : A.Hom y z) (u : A.Hom x y) :
    (cmpInv F v u).val = (F.mapCompHom v u).1 := by
  have e : (F.mapHom2 (A.id₂ (A.comp₁ v u))).1 = false :=
    congrArg Subtype.val (F.map_id₂ _)
  simp [cmpInv,push,norm,mul,raw,e]
theorem pos_inc (F : Read A) (u : A.Hom x y) : pos (inc F u) = Label.nil := rfl

private theorem cmp_nat (F : Read A) {v v' : A.Hom y z} {u u' : A.Hom x y}
    (b : A.Hom2 v v') (a : A.Hom2 u u') :
    vert (liftCell F (A.hcomp b a)) (cmp F v u) =
    vert (cmp F v' u') (horiz (liftCell F b) (liftCell F a)) := by
  apply Subtype.ext
  simp only [vert,horiz,lift_val,cmp_val,pos_inc,cz,Bool.xor_false]
  exact congrArg Subtype.val (F.mapComp_natural b a)

private theorem cmp_assoc (w : Laws A F) (a : A.Hom z t) (b : A.Hom y z) (d : A.Hom x y) :
    vert (liftCell F (A.eqToHom₂ (A.hom2Cat.assoc₁ a b d)))
      (vert (cmp F (A.comp₁ a b) d) (horiz (cmp F a b) (ident (inc F d)))) =
    vert (cmp F a (A.comp₁ b d))
      (vert (horiz (ident (inc F a)) (cmp F b d))
        ((core w).eqToHom₂ (assocQ (inc F a) (inc F b) (inc F d)))) := by
  apply Subtype.ext
  simp only [vert,horiz,lift_val,cmp_val,eqPhase,eqSign,ident,pos_inc,zc,cz,Bool.xor_false,Bool.false_xor]
  exact assocSign F a b d

private theorem cmp_left (w : Laws A F) (u : A.Hom x y) :
    vert (liftCell F (A.eqToHom₂ (A.hom2Cat.id_comp₁ u)))
      (vert (cmp F (A.id₁ y) u) (horiz (ident (one F y)) (ident (inc F u)))) =
    (core w).eqToHom₂ (one_l w (inc F u)) := by
  apply Subtype.ext
  simp only [vert,horiz,lift_val,cmp_val,eqPhase,eqSign,ident,pos_one,pos_inc,cz,leftUnit w,Bool.xor_false]

private theorem cmp_right (w : Laws A F) (u : A.Hom x y) :
    vert (liftCell F (A.eqToHom₂ (A.hom2Cat.comp₁_id u)))
      (vert (cmp F u (A.id₁ x)) (horiz (ident (inc F u)) (ident (one F x)))) =
    (core w).eqToHom₂ (one_r w (inc F u)) := by
  apply Subtype.ext
  simp only [vert,horiz,lift_val,cmp_val,eqPhase,eqSign,ident,pos_one,pos_inc,zc,rightUnit w,Bool.xor_false]

def inclusion (w : Laws A F) :
    Pseudofunctor A.homBicat (Bicategory.ofStrict2Cat (quotient w)) where
  mapObj x := x
  mapHom := inc F
  mapHom2 := liftCell F
  map_id₂ u := Subtype.ext (norm_id F (raw (A:=A) u))
  map_vcomp v u := push_v F (raw (A:=A) _) (raw (A:=A) _) (raw (A:=A) _) v u
  mapCompHom := cmp F
  mapCompInv := cmpInv F
  mapComp_inv_hom v u := by
    apply Subtype.ext
    change ((cmpInv F v u).val ⊕ₛ (cmp F v u).val) = false
    rw [cmpInv_val,cmp_val,Bool.xor_self]
  mapComp_hom_inv v u := by
    apply Subtype.ext
    change ((cmp F v u).val ⊕ₛ (cmpInv F v u).val) = false
    rw [cmpInv_val,cmp_val,Bool.xor_self]
  mapComp_natural := cmp_nat F
  mapIdHom x := ident (one F x)
  mapIdInv x := ident (one F x)
  mapId_inv_hom _ := Subtype.ext rfl
  mapId_hom_inv _ := Subtype.ext rfl
  map_assoc := cmp_assoc w
  map_leftUnitor := cmp_left w
  map_rightUnitor := cmp_right w


theorem inclusion_local (w : Laws A F) (x y : A.Obj) :
    (∀ a b : A.Hom x y, ∀ v : Two (inc F a) (inc F b),
      ∃ u : A.Hom2 a b, (inclusion w).mapHom2 u = v ∧
        ∀ u', (inclusion w).mapHom2 u' = v → u' = u) ∧
    (∀ p : Q F x y, ∃ a : A.Hom x y, Nonempty
      ((Bicategory.ofStrict2Cat (quotient w)).Iso2 ((inclusion w).mapHom a) p)) := by
  refine ⟨fun a b => (local_equivalence w x y).2 (raw (A:=A) a) (raw (A:=A) b),?_⟩
  intro p
  obtain ⟨a,rfl⟩ := covered p
  exact ⟨a.run,⟨compare w a⟩⟩

/-- Compatibility with horizontal composition, including the local compositor. -/
theorem compare_mul (w : Laws A F) (g : Path A y z) (f : Path A x y) :
    (compare w (mul F g f)).hom =
      vert (horiz (compare w g).hom (compare w f).hom) (cmpInv F g.run f.run) := by
  apply Subtype.ext
  change (compare w (mul F g f)).hom.val =
    ((compare w g).hom.val ⊕ₛ (compare w f).hom.val ⊕ₛ c Label.nil Label.nil ⊕ₛ
      c g.pos f.pos) ⊕ₛ (cmpInv F g.run f.run).val
  rw [compare_phase,compare_phase,compare_phase,cmpInv_val,cz,Bool.false_xor]
  simp only [mul,Bool.xor_assoc]

/-- A square of actual cells for every unmarked target cell. -/
theorem compare_square (w : Laws A F) (a b : Path A x y) (u : Cell a b) :
    vert (push F a b u) (compare w a).hom =
      vert (compare w b).hom ((inclusion w).mapHom2 u) := by
  apply Subtype.ext
  change (norm F a b u ⊕ₛ (compare w a).hom.val) =
    ((compare w b).hom.val ⊕ₛ (liftCell F u).val)
  rw [compare_phase,compare_phase,lift_val]
  unfold norm
  rw [Bool.xor_comm a.phase, Bool.xor_assoc, Bool.xor_assoc, Bool.xor_self,
    Bool.xor_false, Bool.xor_comm]

/-- The hexagon comparison square reduces to a transport on its marked side. -/
theorem compare_link (w : Laws A F) {a b : Path A x y} (u : Link F a b) (v : Link F b a) :
    vert ((core w).eqToHom₂ (sound (show Same F a b from ⟨⟨u⟩,⟨v⟩⟩))) (compare w a).hom =
      vert (compare w b).hom ((inclusion w).mapHom2 u.cell) := by
  exact (congrArg (fun k => vert k (compare w a).hom) (contracts w u v).symm).trans
    (compare_square w a b u.cell)

theorem cyclic_inclusion (k : Nat) (hk : 0 < k) (even : k%2 = 0) :
    let w := targetLaws k hk even
    let M := target k hk
    let i := generator k hk
    let a := M.tensor i i
    (targetRead k hk).mapHom (M.R i i) = true ∧
    (∀ p : Q (targetRead k hk) a a, ∃ b : M.Hom a a, Nonempty
      ((Bicategory.ofStrict2Cat (quotient w)).Iso2 ((inclusion w).mapHom b) p)) ∧
    (∀ u v : M.Hom2 (M.R i i) (M.R i i),
      (inclusion w).mapHom2 u = (inclusion w).mapHom2 v → u = v) := by
  dsimp only
  refine ⟨?_,(inclusion_local (targetLaws k hk even) _ _).2,?_⟩
  · rfl
  · intro u v h
    exact faithful (targetLaws k hk even) (raw (A:=target k hk) _)
      (raw (A:=target k hk) _) h

#print axioms inclusion
#print axioms inclusion_local
#print axioms compare_mul
#print axioms compare_square
#print axioms compare_link
#print axioms cyclic_inclusion
end TriDHTT.CransPowers.Coherent.Mark

