import TriDHTT.GrayCategory

/-! Pasting on two consecutive blocks of an arbitrary Gray category.
A partition tree can be refined in either direction. Its value is a 3-cell. -/
namespace TriDHTT.CransPowers.Coherent.Grid
set_option autoImplicit false
variable (G : GrayCategory) {a b c : G.Obj}
  {x y z : G.Hom₁ b c} {i j k : G.Hom₁ a b}

abbrev Face (u : G.Hom₂ x y) (v : G.Hom₂ i j) :=
  G.Hom₃ (G.interSrc u v) (G.interTgt u v)

def rows {g : G.Hom₂ y z} {f : G.Hom₂ x y} {v : G.Hom₂ i j}
    (p : Face G g v) (q : Face G f v) : Face G ((G.hom b c).comp₁ g f) v :=
  (G.hom a c).vcomp (G.eqToHom₃ (G.interTgt_comp_left g f v))
    ((G.hom a c).vcomp ((G.hom a c).whiskerR p (G.whiskerR₂ f i))
      ((G.hom a c).vcomp (G.eqToHom₃ (G.interMid_comp_left g f v))
        ((G.hom a c).vcomp ((G.hom a c).whiskerL (G.whiskerR₂ g j) q)
          (G.eqToHom₃ (G.interSrc_comp_left g f v)))))

def cols {u : G.Hom₂ x y} {g : G.Hom₂ j k} {f : G.Hom₂ i j}
    (p : Face G u g) (q : Face G u f) : Face G u ((G.hom a b).comp₁ g f) :=
  (G.hom a c).vcomp (G.eqToHom₃ (G.interTgt_comp_right u g f))
    ((G.hom a c).vcomp ((G.hom a c).whiskerL (G.whiskerL₂ y g) q)
      ((G.hom a c).vcomp (G.eqToHom₃ (G.interMid_comp_right u g f))
        ((G.hom a c).vcomp ((G.hom a c).whiskerR p (G.whiskerL₂ x f))
          (G.eqToHom₃ (G.interSrc_comp_right u g f)))))

def source {u u' : G.Hom₂ x y} {v v' : G.Hom₂ i j} (s : G.Hom₃ u u') (t : G.Hom₃ v v') :
    G.Hom₃ (G.interSrc u v) (G.interSrc u' v') :=
  (G.hom a c).hcomp (G.whiskerR₃ s j) (G.whiskerL₃ x t)

def target {u u' : G.Hom₂ x y} {v v' : G.Hom₂ i j} (s : G.Hom₃ u u') (t : G.Hom₃ v v') :
    G.Hom₃ (G.interTgt u v) (G.interTgt u' v') :=
  (G.hom a c).hcomp (G.whiskerL₃ y t) (G.whiskerR₃ s i)

def change {u u' : G.Hom₂ x y} {v v' : G.Hom₂ i j}
    (s : (G.hom b c).Iso2 u u') (t : (G.hom a b).Iso2 v v') (p : Face G u v) :
    Face G u' v' :=
  (G.hom a c).vcomp (target G s.hom t.hom)
    ((G.hom a c).vcomp p (source G s.inv t.inv))

theorem change_inter {u u' : G.Hom₂ x y} {v v' : G.Hom₂ i j}
    (s : (G.hom b c).Iso2 u u') (t : (G.hom a b).Iso2 v v') :
    change G s t (G.inter u v) = G.inter u' v' := by
  unfold change target source
  rw [← (G.hom a c).vcomp_assoc, G.inter_natural, (G.hom a c).vcomp_assoc,
    (G.hom a c).interchange, ← G.whiskerR₃_vcomp, ← G.whiskerL₃_vcomp,
    s.hom_inv, t.hom_inv, G.whiskerR₃_id, G.whiskerL₃_id, (G.hom a c).hcomp_id,
    (G.hom a c).vcomp_id]

/-- Syntax of finite rectangular subdivisions with changes of boundary. -/
inductive Plan : ∀ {x y : G.Hom₁ b c} {i j : G.Hom₁ a b},
    G.Hom₂ x y → G.Hom₂ i j → Type
  | tile {x y : G.Hom₁ b c} {i j : G.Hom₁ a b} (u : G.Hom₂ x y) (v : G.Hom₂ i j) : Plan u v
  | row {x y z : G.Hom₁ b c} {i j : G.Hom₁ a b}
      {g : G.Hom₂ y z} {f : G.Hom₂ x y} {v : G.Hom₂ i j} :
      Plan g v → Plan f v → Plan ((G.hom b c).comp₁ g f) v
  | col {x y : G.Hom₁ b c} {i j k : G.Hom₁ a b}
      {u : G.Hom₂ x y} {g : G.Hom₂ j k} {f : G.Hom₂ i j} :
      Plan u g → Plan u f → Plan u ((G.hom a b).comp₁ g f)
  | via {x y : G.Hom₁ b c} {i j : G.Hom₁ a b}
      {u u' : G.Hom₂ x y} {v v' : G.Hom₂ i j} :
      (G.hom b c).Iso2 u u' → (G.hom a b).Iso2 v v' → Plan u v → Plan u' v'

def paste {x y : G.Hom₁ b c} {i j : G.Hom₁ a b} {u : G.Hom₂ x y} {v : G.Hom₂ i j} :
    Plan G u v → Face G u v
  | .tile u v => G.inter u v
  | .row p q => rows G (paste p) (paste q)
  | .col p q => cols G (paste p) (paste q)
  | .via s t p => change G s t (paste p)

variable {u u' : G.Hom₂ x y} {v v' : G.Hom₂ i j}

theorem normal (p : Plan G u v) : paste G p = G.inter u v := by
  induction p with
  | tile => rfl
  | row _ _ h k => rw [paste,h,k]; exact (G.inter_comp_left _ _ _).symm
  | col _ _ h k => rw [paste,h,k]; exact (G.inter_comp_right _ _ _).symm
  | via s t _ h => rw [paste,h,change_inter]

theorem unique (p q : Plan G u v) : paste G p = paste G q :=
  (normal G p).trans (normal G q).symm

/-- The boundary cells may be noninvertible. -/
theorem natural (s : G.Hom₃ u u') (t : G.Hom₃ v v')
    (p : Plan G u v) (q : Plan G u' v') :
    (G.hom a c).vcomp (target G s t) (paste G p) =
    (G.hom a c).vcomp (paste G q) (source G s t) := by
  rw [normal,normal]
  exact G.inter_natural s t

theorem cutRow {g : G.Hom₂ y x} {f : G.Hom₂ x y} (h : (G.hom b c).comp₁ g f = (G.hom b c).id₁ x)
    (p : Plan G g v) (q : Plan G f v) :
    (G.hom a c).vcomp (G.eqToHom₃ ((congrArg (fun t => G.interTgt t v) h).trans
      (G.interTgt_id_left x v))) (rows G (paste G p) (paste G q)) =
    G.eqToHom₃ ((congrArg (fun t => G.interSrc t v) h).trans (G.interSrc_id_left x v)) := by
  change (G.hom a c).vcomp _ (paste G (.row p q)) = _
  rw [normal]
  generalize (G.hom b c).comp₁ g f = m at h ⊢
  subst m
  exact G.inter_id_left x v

theorem cutCol {g : G.Hom₂ j i} {f : G.Hom₂ i j} (h : (G.hom a b).comp₁ g f = (G.hom a b).id₁ i)
    (p : Plan G u g) (q : Plan G u f) :
    (G.hom a c).vcomp (G.eqToHom₃ ((congrArg (G.interTgt u) h).trans
      (G.interTgt_id_right u i))) (cols G (paste G p) (paste G q)) =
    G.eqToHom₃ ((congrArg (G.interSrc u) h).trans (G.interSrc_id_right u i)) := by
  change (G.hom a c).vcomp _ (paste G (.col p q)) = _
  rw [normal]
  generalize (G.hom a b).comp₁ g f = m at h ⊢
  subst m
  exact G.inter_id_right u i

/-- Two orders for the three crossings of a cube. The two outer faces
on each side may themselves be subdivided. -/
theorem cube {d : G.Obj} {r r' : G.Hom₁ a d} {s s' : G.Hom₁ d b}
    (f : G.Hom₂ r r') (g : G.Hom₂ s s') (p : Plan G g f)
    (p₁ : Plan G u (G.whiskerR₂ g r')) (p₂ : Plan G u (G.whiskerL₂ s f))
    (q₁ : Plan G u (G.whiskerL₂ s' f)) (q₂ : Plan G u (G.whiskerR₂ g r)) :
    (G.hom a c).vcomp (target G ((G.hom b c).id₂ u) (paste G p))
      (cols G (paste G p₁) (paste G p₂)) =
    (G.hom a c).vcomp (cols G (paste G q₁) (paste G q₂))
      (source G ((G.hom b c).id₂ u) (paste G p)) :=
  natural G _ _ (.col p₁ p₂) (.col q₁ q₂)

/-- Compatibility of arbitrary refinements with the middle reassociation. -/
theorem middle {d : G.Obj} (r : G.Hom₁ d b) {s s' : G.Hom₁ a d} (f : G.Hom₂ s s')
    (p : Plan G (G.whiskerR₂ u r) f) (q : Plan G u (G.whiskerL₂ r f)) :
    (G.hom a c).vcomp (G.eqToHom₃ (G.interTgt_whiskerMid u r f))
      ((G.hom a c).whiskerL (G.eqToHom₂ (G.assoc₁ y r s')) (paste G p)) =
    (G.hom a c).vcomp ((G.hom a c).whiskerR (paste G q) (G.eqToHom₂ (G.assoc₁ x r s)))
      (G.eqToHom₃ (G.interSrc_whiskerMid u r f)) := by
  rw [normal, normal]
  exact G.inter_whiskerMid u r f

theorem outerLeft {d : G.Obj} (r : G.Hom₁ c d)
    (p : Plan G (G.whiskerL₂ r u) v) (q : Plan G u v) :
    (G.hom a d).vcomp (G.eqToHom₃ (G.interTgt_whiskerL r u v))
      ((G.hom a d).whiskerL (G.eqToHom₂ (G.assoc₁ r y j)) (paste G p)) =
    (G.hom a d).vcomp ((G.hom a d).whiskerR (G.whiskerL₃ r (paste G q)) (G.eqToHom₂ (G.assoc₁ r x i)))
      (G.eqToHom₃ (G.interSrc_whiskerL r u v)) := by
  rw [normal, normal]
  exact G.inter_whiskerL r u v

theorem outerRight {d : G.Obj} (r : G.Hom₁ d a)
    (p : Plan G u v) (q : Plan G u (G.whiskerR₂ v r)) :
    (G.hom d c).vcomp (G.eqToHom₃ (G.interTgt_whiskerR u v r))
      ((G.hom d c).whiskerL (G.eqToHom₂ (G.assoc₁ y j r)) (G.whiskerR₃ (paste G p) r)) =
    (G.hom d c).vcomp ((G.hom d c).whiskerR (paste G q) (G.eqToHom₂ (G.assoc₁ x i r)))
      (G.eqToHom₃ (G.interSrc_whiskerR u v r)) := by
  rw [normal, normal]
  exact G.inter_whiskerR u v r

#print axioms normal
#print axioms unique
#print axioms natural
#print axioms cutRow
#print axioms cutCol
#print axioms cube
#print axioms middle
#print axioms outerLeft
#print axioms outerRight
end TriDHTT.CransPowers.Coherent.Grid

