import GridResults
import CellSix
import JointWeight

namespace TriDHTT.CransPowers.Coherent.Wire.Packed
open Bridge FreeBraid Diamond
set_option autoImplicit false

namespace Example
abbrev M := fourBraidedGrayMonoid
abbrev weighted := Joint.Weight.weighted M

theorem arbitrary_four (l : List M.Obj) : Critical M l ∧ CoherentPaths M l :=
  ⟨critical _ _, all_paths _ _⟩

theorem odd_cube :
    let p := Six.firstRoute false false false
    let q := Six.secondRoute false false false
    (Route.pos p).cell M Six.I = (Route.pos q).cell M Six.I ∧
    ((canon M Six.I (nf_path p)).atTarget (i := Six.I) rfl rfl).hom.2.1 = true := by
  intro p q
  refine ⟨all_routes M Six.I _ _,?_⟩
  rw [← factor M Six.I (all_paths M Six.I) p]
  exact Six.cube_nontrivial

def hi (s : Bool) : Braid Six.I Six.I :=
  ⟨[Six.a s], by trivial, by
    intro g hg
    rw [List.mem_singleton] at hg
    subst g
    change 4 < 5
    decide, rfl⟩

def mid (s : Bool) : Braid Six.I Six.I :=
  ⟨[Six.b s], by trivial, by
    intro g hg
    rw [List.mem_singleton] at hg
    subst g
    change 2 < 5
    decide, rfl⟩

def lo (s : Bool) : Braid Six.I Six.I :=
  ⟨[Six.c s], by trivial, by
    intro g hg
    rw [List.mem_singleton] at hg
    subst g
    change 0 < 5
    decide, rfl⟩

theorem odd_compositor : (evalB_comp M (hi false) (mid false)).hom.2.1 = true := by rfl

theorem weighted_beyond : ¬ Joint.Separates weighted ∧
    (∀ l, Critical weighted l ∧ CoherentPaths weighted l) ∧
    (evalB_comp weighted (hi false) (mid false)).hom.1.2.1 = true :=
  ⟨Joint.Weight.notSeparated M, fun l => ⟨critical weighted l,all_paths weighted l⟩,rfl⟩

/-- Two distinct pastings on the weighted model, with an odd first
comparison on the left. -/
theorem weighted_assoc :
    let A := weighted
    let a := hi false
    let b := mid false
    let c := lo false
    let lhs := A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ (evalB A a) (evalB A b) (evalB A c)))
      (A.vcomp (A.whiskerR₁ (evalB_comp A a b).hom (evalB A c)) (evalB_comp A (a.comp b) c).hom)
    let rhs := A.vcomp (A.whiskerL₁ (evalB A a) (evalB_comp A b c).hom)
      (A.vcomp (evalB_comp A a (b.comp c)).hom
        (A.eqToHom₂ (congrArg (evalB A) (Braid.assoc a b c))))
    lhs = rhs ∧ (evalB_comp weighted (hi false) (mid false)).hom.1.2.1 = true := by
  exact ⟨evalB_comp_assoc weighted (hi false) (mid false) (lo false),weighted_beyond.2.2⟩

#print axioms weighted_assoc
#print axioms arbitrary_four
#print axioms odd_cube
#print axioms odd_compositor
#print axioms weighted_beyond
end Example

end TriDHTT.CransPowers.Coherent.Wire.Packed

