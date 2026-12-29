import MixPlain
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

variable {x y z : A.Obj}
theorem sing (x : A.Obj) : foldObj A [x] = x := A.G.comp₁_id x

def j (u : A.Hom x y) : Hom1 A [x] [y] :=
  lift (reidxA A (sing x).symm (sing y).symm u)

theorem ej (u : A.Hom x y) :
    eval A (j u) = reidxA A (sing x).symm (sing y).symm u := value _

def move {x' y' : A.Obj} (e : x = x') (d : y = y') {u v : A.Hom x y} (t : A.Hom2 u v) :
    A.Hom2 (reidxA A e d u) (reidxA A e d v) := by cases e; cases d; exact t

theorem shift_cell {x' y' : A.Obj} (e : x = x') (d : y = y')
    {u v : A.Hom x y} (t : A.Hom2 u v) : pack (move e d t) = pack t := by cases e; cases d; rfl

def j₂ {u v : A.Hom x y} (t : A.Hom2 u v) : A.Hom2 (eval A (j u)) (eval A (j v)) :=
  A.vcomp (A.eqToHom₂ (ej v).symm)
    (A.vcomp (move (sing x).symm (sing y).symm t) (A.eqToHom₂ (ej u)))

theorem image_j {u v : A.Hom x y} (t : A.Hom2 u v) : pack (j₂ t) = pack t :=
  (vl _ _).trans ((vr _ _).trans (shift_cell _ _ _))

theorem plainJ {u v : A.Hom x y} {t : A.Hom2 u v} (p : Plain t) : Plain (j₂ t) := by
  obtain ⟨rfl,rfl⟩ := p
  exact plainOf ((image_j _).trans ((reI (sing x).symm (sing y).symm u).symm.trans
    (congrArg (I (A := A)) (ej u).symm)))

def ji (x : A.Obj) : IsoA A (eval A (id1 A [x])) (eval A (j (A.id₁ x))) :=
  isoA_eq A (by
    rw [ej]
    change A.id₁ _ = _
    exact (reidxA_id A (sing x).symm).symm)

def jc (g : A.Hom y z) (f : A.Hom x y) :
    IsoA A (eval A (comp1 A (j g) (j f))) (eval A (j (A.comp₁ g f))) :=
  isoA_trans A (eval_comp A (j g) (j f)) (isoA_eq A (by rw [ej,ej,ej,reidxA_comp]))

theorem jiPlain (x : A.Obj) : Plain (A := A) (ji x).hom := plainEq _
theorem jcPlain (g : A.Hom y z) (f : A.Hom x y) : Plain (A := A) (jc g f).hom :=
  plainV (plainEq _) (show Clean (j g) (j f) from cleanL _ _)

theorem jnat {g g' : A.Hom y z} {f f' : A.Hom x y}
    (v : A.Hom2 g g') (u : A.Hom2 f f') :
    A.vcomp (j₂ (A.hcomp v u)) (jc g f).hom =
      A.vcomp (jc g' f').hom (freeHcomp (j₂ v) (j₂ u)) := by
  apply inj
  rw [eraseR _ (jcPlain _ _),eraseL (jcPlain _ _),image_j,ph]
  refine Eq.trans ?_ (clearH (p := j g) (p' := j g') (q := j f) (q' := j f')
    (cleanL _ _) (cleanL _ _) _ _).symm
  rw [image_j,image_j]


macro "mix_plain" : tactic =>
  `(tactic| (repeat' first
    | apply jiPlain
    | apply jcPlain
    | apply plainJ
    | apply plainId
    | apply plainB
    | apply plainEq
    | apply plainV
    | apply plainH
    | apply plainF
    | apply clean_idL
    | apply clean_idR
    | apply cleanL
    | apply cleanR
    | apply clean_end
    | apply clean_post
    | apply clean_pre))

def J (A : BraidedGrayMonoid) : Pseudofunctor A.homBicat (B A) where
  mapObj x := [x]
  mapHom := j
  mapHom2 := j₂
  map_id₂ _ := inj ((image_j _).trans ((reI _ _ _).symm.trans (congrArg (I (A := A)) (ej _).symm)))
  map_vcomp v u := by
    apply inj (A := A)
    exact (image_j _).trans ((pv _ _).trans ((both (image_j v).symm (image_j u).symm).trans
      (pv _ _).symm))
  mapIdHom x := (ji x).hom
  mapIdInv x := (ji x).inv
  mapId_inv_hom x := (ji x).inv_hom
  mapId_hom_inv x := (ji x).hom_inv
  mapCompHom g f := (jc g f).hom
  mapCompInv g f := (jc g f).inv
  mapComp_inv_hom g f := (jc g f).inv_hom
  mapComp_hom_inv g f := (jc g f).hom_inv
  mapComp_natural := jnat
  map_assoc a b c := by apply Plain.eq (A := A) <;> mix_plain
  map_leftUnitor f := by apply Plain.eq (A := A) <;> mix_plain
  map_rightUnitor f := by apply Plain.eq (A := A) <;> mix_plain

#print axioms J

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

