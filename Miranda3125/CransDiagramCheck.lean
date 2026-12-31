import WeakFullNaturality

/-!
We check both sides of each packed law in WeakFullAxioms independently.
The input is just Braided, without any of the ten equalities in question.
-/
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full.MirandaCheck
open Bridge Wire.Packed Boundary
set_option autoImplicit false

section
variable {B : Braided} {P Q : SetC B} {x y z w : B.Obj}
variable {s t s' t' : Arrs B.toGrayMonoid}

private theorem parallel (p : Cell P x y s t) (q : Cell Q z w s' t')
    (e : x = z) (d : y = w) (i : s = s') (j : t = t') : Meaningful P Q :=
  Meaningful.ofCells ((p.cast e d).bound i j) q

private theorem vertical (p : Cell P x y s t) (q : Cell Q z w s' t')
    (e : x = z) (d : y = w) (i : s = t') : Cell (V P Q) x y s' t :=
  (p.bound i rfl).vert (q.cast e.symm d.symm)

private theorem horizontal (p : Cell P x y s t) (q : Cell Q z w s' t')
    (e : x = w) : Cell (H P Q) z y (comp s s') (comp t t') :=
  (p.cast e rfl).horiz q

private theorem assoc (M : GrayMonoid) (a b c : M.Obj) :
    M.tensor (M.tensor a b) c = M.tensor a (M.tensor b c) := M.G.assoc₁ a b c

private theorem crossing {a b c d : B.Obj} (f : B.Hom a b) (g : B.Hom c d) :
    Cell (pack (B.inter f g)) (B.tensor a c) (B.tensor b d)
      (comp (arr (B.whiskerR f d)) (arr (B.whiskerL a g)))
      (comp (arr (B.whiskerL b g)) (arr (B.whiskerR f c))) :=
  (Cell.ofPack _).bound (arr_comp _ _) (arr_comp _ _)

private theorem crossingInv {a b c d : B.Obj} (f : B.Hom a b) (g : B.Hom c d) :
    Cell (pack (B.G.interInv f g)) (B.tensor a c) (B.tensor b d)
      (comp (arr (B.whiskerL b g)) (arr (B.whiskerR f c)))
      (comp (arr (B.whiskerR f d)) (arr (B.whiskerL a g))) :=
  (Cell.ofPack (B := B) (B.interInv f g)).bound (arr_comp _ _) (arr_comp _ _)

private theorem assocR₁ (A : Braided) (a b c d : A.Obj) :
    arr (A.R (A.tensor (A.tensor a b) c) d) = arr (A.R (A.tensor a (A.tensor b c)) d) :=
  congrArg (fun t => arr (A.R t d)) (assoc _ _ _ _)

private theorem assocR₂ (A : Braided) (a b c d : A.Obj) :
    arr (A.R a (A.tensor (A.tensor b c) d)) = arr (A.R a (A.tensor b (A.tensor c d))) :=
  congrArg (fun t => arr (A.R a t)) (assoc _ _ _ _)

variable {M : GrayMonoid} {a b c : M.Obj}

private theorem lPost (u : M.Obj) (h : b = c) (f : M.Hom a b) :
    arr (M.whiskerL u (M.comp₁ (M.eqToHom₁ h) f)) = arr (M.whiskerL u f) := by
  cases h
  exact congrArg (fun p => arr (M.whiskerL u p)) (M.hom2Cat.id_comp₁ f)

private theorem lPre (u : M.Obj) (f : M.Hom b c) (h : a = b) :
    arr (M.whiskerL u (M.comp₁ f (M.eqToHom₁ h))) = arr (M.whiskerL u f) := by
  cases h
  exact congrArg (fun p => arr (M.whiskerL u p)) (M.hom2Cat.comp₁_id f)

private theorem rPost (u : M.Obj) (h : b = c) (f : M.Hom a b) :
    arr (M.whiskerR (M.comp₁ (M.eqToHom₁ h) f) u) = arr (M.whiskerR f u) := by
  cases h
  exact congrArg (fun p => arr (M.whiskerR p u)) (M.hom2Cat.id_comp₁ f)

private theorem rPre (u : M.Obj) (f : M.Hom b c) (h : a = b) :
    arr (M.whiskerR (M.comp₁ f (M.eqToHom₁ h)) u) = arr (M.whiskerR f u) := by
  cases h
  exact congrArg (fun p => arr (M.whiskerR p u)) (M.hom2Cat.comp₁_id f)

end

local macro "checkFaces" : tactic => `(tactic| (
  apply parallel
  repeat' first
    | apply vertical
    | apply horizontal
    | apply Cell.left
    | apply Cell.right
    | apply crossing
    | apply crossingInv
    | apply Cell.ofI
    | apply Cell.ofPack
  all_goals first | rfl | try simp only [assoc, GrayMonoid.splitFirst, GrayMonoid.splitSecond,
    arr_comp, arr_Lcomp, arr_Rcomp, arr_LL, arr_RR, arr_RL, Boundary.comp_assoc,
    assocR₁, assocR₂, ↓lPost, ↓rPost, ↓lPre, ↓rPre, ↓cast_comp, ↓comp_cast]
))

variable (M : Braided)

theorem hex₁_nat₁_faces {x x' : M.Obj} (u : M.Hom x x')
    (y z : M.Obj) :
    Meaningful (V (H (I (M.whiskerL z (M.whiskerR u y))) (pack (M.hex₁ x y z).hom))
      (pack (M.move₁ (M.whiskerR u y) z).hom))
    (V (H (Rop y (pack (M.move₁ u z).hom)) (I (M.whiskerL x (M.R y z))))
      (V (H (I (M.whiskerR (M.R x' z) y))
          (pack (M.G.interInv u (M.R y z))))
        (H (pack (M.hex₁ x' y z).hom) (I (M.whiskerR (M.whiskerR u y) z))))) := by
  checkFaces

theorem hex₁_nat₂_faces (x : M.Obj) {y y' : M.Obj}
    (v : M.Hom y y') (z : M.Obj) :
    Meaningful (V (H (I (M.whiskerL z (M.whiskerL x v))) (pack (M.hex₁ x y z).hom))
      (pack (M.move₁ (M.whiskerL x v) z).hom))
    (V (H (pack (M.inter (M.R x z) v)) (I (M.whiskerL x (M.R y z))))
      (V (H (I (M.whiskerR (M.R x z) y')) (L x (pack (M.move₁ v z).hom)))
        (H (pack (M.hex₁ x y' z).hom) (I (M.whiskerR (M.whiskerL x v) z))))) := by
  checkFaces

theorem hex₁_nat₃_faces (x y : M.Obj) {z z' : M.Obj}
    (w : M.Hom z z') :
    Meaningful (V (H (I (M.whiskerR w (M.tensor x y))) (pack (M.hex₁ x y z).hom))
      (pack (M.move₂ (M.tensor x y) w).hom))
    (V (H (Rop y (pack (M.move₂ x w).hom)) (I (M.whiskerL x (M.R y z))))
      (V (H (I (M.whiskerR (M.R x z') y)) (L x (pack (M.move₂ y w).hom)))
        (H (pack (M.hex₁ x y z').hom) (I (M.whiskerL (M.tensor x y) w))))) := by
  checkFaces

theorem hex₂_nat₁_faces {x x' : M.Obj} (u : M.Hom x x')
    (y z : M.Obj) :
    Meaningful (V (H (I (M.whiskerL (M.tensor y z) u)) (pack (M.hex₂ x y z).hom))
      (pack (M.move₁ u (M.tensor y z)).hom))
    (V (H (L y (pack (M.move₁ u z).hom)) (I (M.whiskerR (M.R x y) z)))
      (V (H (I (M.whiskerL y (M.R x' z))) (Rop z (pack (M.move₁ u y).hom)))
        (H (pack (M.hex₂ x' y z).hom) (I (M.whiskerR u (M.tensor y z)))))) := by
  checkFaces

theorem hex₂_nat₂_faces (x : M.Obj) {y y' : M.Obj}
    (v : M.Hom y y') (z : M.Obj) :
    Meaningful (V (H (I (M.whiskerR (M.whiskerR v z) x)) (pack (M.hex₂ x y z).hom))
      (pack (M.move₂ x (M.whiskerR v z)).hom))
    (V (H (pack (M.G.interInv v (M.R x z))) (I (M.whiskerR (M.R x y) z)))
      (V (H (I (M.whiskerL y' (M.R x z))) (Rop z (pack (M.move₂ x v).hom)))
        (H (pack (M.hex₂ x y' z).hom) (I (M.whiskerL x (M.whiskerR v z)))))) := by
  checkFaces

theorem hex₂_nat₃_faces (x y : M.Obj) {z z' : M.Obj}
    (w : M.Hom z z') :
    Meaningful (V (H (I (M.whiskerR (M.whiskerL y w) x)) (pack (M.hex₂ x y z).hom))
      (pack (M.move₂ x (M.whiskerL y w)).hom))
    (V (H (L y (pack (M.move₂ x w).hom)) (I (M.whiskerR (M.R x y) z)))
      (V (H (I (M.whiskerL y (M.R x z'))) (pack (M.inter (M.R x y) w)))
        (H (pack (M.hex₂ x y z').hom) (I (M.whiskerL x (M.whiskerL y w)))))) := by
  checkFaces

theorem hex₁_assoc_faces (a b c d : M.Obj) :
    Meaningful (V (H (Rop c (pack (M.hex₁ a b d).hom))
        (I (M.whiskerL (M.tensor a b) (M.R c d))))
      (pack (M.hex₁ (M.tensor a b) c d).hom))
    (V (H (I (M.whiskerR (M.R a d) (M.tensor b c)))
        (L a (pack (M.hex₁ b c d).hom)))
      (pack (M.hex₁ a (M.tensor b c) d).hom)) := by
  checkFaces

theorem hex₂_assoc_faces (a b c d : M.Obj) :
    Meaningful (V (H (I (M.whiskerL (M.tensor b c) (M.R a d)))
        (Rop d (pack (M.hex₂ a b c).hom)))
      (pack (M.hex₂ a (M.tensor b c) d).hom))
    (V (H (L b (pack (M.hex₂ a c d).hom))
        (I (M.whiskerR (M.R a b) (M.tensor c d))))
      (pack (M.hex₂ a b (M.tensor c d)).hom)) := by
  checkFaces

theorem hex_mixed_faces (a b c d : M.Obj) :
    Meaningful (V (H (I (M.whiskerR (M.whiskerL c (M.R a d)) b))
        (H (pack (M.inter (M.R a c) (M.R b d)))
          (I (M.whiskerL a (M.whiskerR (M.R b c) d)))))
      (V (H (Rop b (pack (M.hex₂ a c d).hom)) (L a (pack (M.hex₂ b c d).hom)))
        (pack (M.hex₁ a b (M.tensor c d)).hom)))
    (V (H (L c (pack (M.hex₁ a b d).hom)) (Rop d (pack (M.hex₁ a b c).hom)))
      (pack (M.hex₂ (M.tensor a b) c d).hom)) := by
  checkFaces

theorem yang_baxter_faces (a b c : M.Obj) :
    Meaningful (V (H (I (M.whiskerL c (M.R a b))) (pack (M.hex₁ a b c).hom))
      (V (pack (M.move₁ (M.R a b) c).hom)
        (H (pack (M.hex₁ b a c).inv) (I (M.whiskerR (M.R a b) c)))))
    (V (H (pack (M.hex₂ a c b).hom) (I (M.whiskerL a (M.R b c))))
      (V (pack (M.move₂ a (M.R b c)).inv)
        (H (I (M.whiskerR (M.R b c) a)) (pack (M.hex₂ a b c).inv)))) := by
  checkFaces

/- Tie each formula above to the exact field in the imported definition. -/
def Checks {B : Braided} {P Q : SetC B} (_ : P = Q) : Prop := Meaningful P Q

variable (N : FullBraided)

theorem check_hex₁_nat₁ {x x' : N.Obj} (u : N.Hom x x') (y z : N.Obj) :
    Checks (N.hex₁_nat₁ u y z) := hex₁_nat₁_faces N.toBraided u y z

theorem check_hex₁_nat₂ (x : N.Obj) {y y' : N.Obj} (v : N.Hom y y') (z : N.Obj) :
    Checks (N.hex₁_nat₂ x v z) := hex₁_nat₂_faces N.toBraided x v z

theorem check_hex₁_nat₃ (x y : N.Obj) {z z' : N.Obj} (w : N.Hom z z') :
    Checks (N.hex₁_nat₃ x y w) := hex₁_nat₃_faces N.toBraided x y w

theorem check_hex₂_nat₁ {x x' : N.Obj} (u : N.Hom x x') (y z : N.Obj) :
    Checks (N.hex₂_nat₁ u y z) := hex₂_nat₁_faces N.toBraided u y z

theorem check_hex₂_nat₂ (x : N.Obj) {y y' : N.Obj} (v : N.Hom y y') (z : N.Obj) :
    Checks (N.hex₂_nat₂ x v z) := hex₂_nat₂_faces N.toBraided x v z

theorem check_hex₂_nat₃ (x y : N.Obj) {z z' : N.Obj} (w : N.Hom z z') :
    Checks (N.hex₂_nat₃ x y w) := hex₂_nat₃_faces N.toBraided x y w

theorem check_hex₁_assoc (a b c d : N.Obj) :
    Checks (N.hex₁_assoc a b c d) := hex₁_assoc_faces N.toBraided a b c d

theorem check_hex₂_assoc (a b c d : N.Obj) :
    Checks (N.hex₂_assoc a b c d) := hex₂_assoc_faces N.toBraided a b c d

theorem check_hex_mixed (a b c d : N.Obj) :
    Checks (N.hex_mixed a b c d) := hex_mixed_faces N.toBraided a b c d

theorem check_yang_baxter (a b c : N.Obj) :
    Checks (N.yang_baxter a b c) := yang_baxter_faces N.toBraided a b c

#print axioms check_hex₁_nat₁
#print axioms check_hex₁_nat₂
#print axioms check_hex₁_nat₃
#print axioms check_hex₂_nat₁
#print axioms check_hex₂_nat₂
#print axioms check_hex₂_nat₃
#print axioms check_hex₁_assoc
#print axioms check_hex₂_assoc
#print axioms check_hex_mixed
#print axioms check_yang_baxter

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full.MirandaCheck
