import GridPacking
namespace TriDHTT.CransPowers.Coherent.Wire.Packed
open Bridge FreeBraid Diamond
set_option autoImplicit false

variable {A : BraidedGrayMonoid} {x y z i j k : A.Obj}

theorem both {a b c d : SetC A} (h : a = b) (k : c = d) : V a c = V b d := by rw [h,k]

theorem row_image (g : A.Hom y z) (f : A.Hom x y) (v : A.Hom i j) :
    pack (A := A) (Grid.rows A.G (A.inter g v) (A.inter f v)) =
      V (H (pack (A.inter g v)) (I (A.whiskerR f i)))
        (H (I (A.whiskerR g j)) (pack (A.inter f v))) := by
  unfold Grid.rows
  refine (vl _ _).trans ((pv _ _).trans ?_)
  refine both (ph _ _) ((vl _ _).trans ((vr _ _).trans (ph _ _)))

theorem col_image (u : A.Hom x y) (g : A.Hom j k) (f : A.Hom i j) :
    pack (A := A) (Grid.cols A.G (A.inter u g) (A.inter u f)) =
      V (H (I (A.whiskerL y g)) (pack (A.inter u f)))
        (H (pack (A.inter u g)) (I (A.whiskerL x f))) := by
  unfold Grid.cols
  refine (vl _ _).trans ((pv _ _).trans ?_)
  exact both (ph _ _) ((vl _ _).trans ((vr _ _).trans (ph _ _)))

theorem row_cancel (g : A.Hom y x) (f : A.Hom x y) (v : A.Hom i j)
    (h : A.comp₁ g f = A.id₁ x) :
    V (H (pack (A.inter g v)) (I (A.whiskerR f i)))
      (H (I (A.whiskerR g j)) (pack (A.inter f v))) = I (A.whiskerL x v) := by
  have k := congrArg (pack (A := A)) (Grid.cutRow A.G h (.tile g v) (.tile f v))
  refine (row_image _ _ _).symm.trans ((vl _ _).symm.trans (k.trans ?_))
  let e := (congrArg (fun t => A.G.interSrc t v) h).trans (A.G.interSrc_id_left x v)
  exact (identity e).trans (congrArg (I (A := A)) e)

theorem col_cancel (u : A.Hom x y) (g : A.Hom j i) (f : A.Hom i j)
    (h : A.comp₁ g f = A.id₁ i) :
    I (A.whiskerR u i) =
    V (H (I (A.whiskerL y g)) (pack (A.inter u f)))
      (H (pack (A.inter u g)) (I (A.whiskerL x f))) := by
  have t := congrArg (pack (A := A)) (Grid.cutCol A.G h (.tile u g) (.tile u f))
  symm
  refine (col_image _ _ _).symm.trans ((vl _ _).symm.trans (t.trans ?_))
  let e := (congrArg (A.G.interSrc u) h).trans (A.G.interSrc_id_right u i)
  exact (identity e).trans (congrArg (I (A := A)) e)

theorem col_transport (u : A.Hom x y) {k : A.Obj} (g : A.Hom j k) (f : A.Hom i j)
    (e : k = i) (h : reidxA A rfl e (A.comp₁ g f) = A.id₁ i) :
    I (A.whiskerR u i) =
    V (H (I (A.whiskerL y g)) (pack (A.inter u f)))
      (H (pack (A.inter u g)) (I (A.whiskerL x f))) := by
  subst k
  exact col_cancel u g f h

/-- The cube with a general inner face. Specialising that face to the
interchanger gives Grid.cube. Here it includes all suffix transports. -/
theorem cube_image {m : A.Obj} (u : A.Hom x y) (a : A.Hom j k) (b : A.Hom i j)
    (c : A.Hom m k) (d : A.Hom i m) (t : A.Hom2 (A.comp₁ a b) (A.comp₁ c d)) :
    V (H (L y (pack t)) (I (A.whiskerR u i)))
      (V (H (I (A.whiskerL y a)) (pack (A.inter u b)))
         (H (pack (A.inter u a)) (I (A.whiskerL x b)))) =
    V (V (H (I (A.whiskerL y c)) (pack (A.inter u d)))
         (H (pack (A.inter u c)) (I (A.whiskerL x d))))
      (H (I (A.whiskerR u k)) (L x (pack t))) := by
  have n := congrArg (pack (A := A)) (Grid.natural A.G (A.id₂ u) t
    (.col (.tile u a) (.tile u b)) (.col (.tile u c) (.tile u d)))
  have left : pack (A := A) (Grid.target A.G (A.id₂ u) t) =
      H (L y (pack t)) (I (A.whiskerR u i)) := by
    unfold Grid.target
    rw [A.G.whiskerR₃_id]
    exact (ph _ _).trans (congrArg (fun w => H w _) (pl y t))
  have right : pack (A := A) (Grid.source A.G (A.id₂ u) t) =
      H (I (A.whiskerR u k)) (L x (pack t)) := by
    unfold Grid.source
    rw [A.G.whiskerR₃_id]
    exact (ph _ _).trans (congrArg (H _) (pl x t))
  exact ((pv _ _).trans (both left (col_image u a b))).symm.trans
    (n.trans ((pv _ _).trans (both (col_image u c d) right)))

theorem cube_transport {m k' : A.Obj} (u : A.Hom x y) (a : A.Hom j k) (b : A.Hom i j)
    (c : A.Hom m k') (d : A.Hom i m) (e : k = k')
    (t : A.Hom2 (reidxA A rfl e (A.comp₁ a b)) (A.comp₁ c d)) :
    V (H (L y (pack t)) (I (A.whiskerR u i)))
      (V (H (I (A.whiskerL y a)) (pack (A.inter u b)))
         (H (pack (A.inter u a)) (I (A.whiskerL x b)))) =
    V (V (H (I (A.whiskerL y c)) (pack (A.inter u d)))
         (H (pack (A.inter u c)) (I (A.whiskerL x d))))
      (H (I (A.whiskerR u k')) (L x (pack t))) := by
  subst k'
  exact cube_image u a b c d t

#print axioms row_cancel
#print axioms col_transport
#print axioms cube_transport

end TriDHTT.CransPowers.Coherent.Wire.Packed

