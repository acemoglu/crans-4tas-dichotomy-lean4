import MixPadding
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

namespace Cubical
variable {i j : A.Obj} {a b c d : A.Hom i j}

theorem va (P Q T : SetC A) : V (V P Q) T = V P (V Q T) := by
  funext z; apply propext; constructor
  · rintro ⟨i,j,f,g,h,p,t,⟨i',j',a,b,c,u,v,hp,hq,k⟩,ht,rfl⟩
    cases k
    exact ⟨_,_,_,_,_,_,_,hp,⟨_,_,_,_,_,_,_,hq,ht,rfl⟩,
      congrArg (Box.of (A := A)) (A.hom2Cat.vcomp_assoc _ _ _)⟩
  · rintro ⟨i,j,f,g,h,u,p,hp,⟨i',j',a,b,c,v,t,hq,ht,k⟩,rfl⟩
    cases k
    exact ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,hp,hq,rfl⟩,ht,
      congrArg (Box.of (A := A)) (A.hom2Cat.vcomp_assoc _ _ _).symm⟩

theorem cancel (q : IsoA A b c) {s t : A.Hom2 a b}
    (h : V (pack (A := A) q.hom) (pack s) = V (pack q.hom) (pack t)) : s = t := by
  rw [← pv,← pv] at h
  have m := congrArg (A.hom2Cat.vcomp q.inv) (inj h)
  change A.hom2Cat.vcomp q.inv (A.hom2Cat.vcomp q.hom s) =
    A.hom2Cat.vcomp q.inv (A.hom2Cat.vcomp q.hom t) at m
  rwa [← A.hom2Cat.vcomp_assoc,← A.hom2Cat.vcomp_assoc,q.inv_hom,
    A.hom2Cat.id_vcomp,A.hom2Cat.id_vcomp] at m

def Square (p q t u : SetC A) := V q t = V u p

theorem sq (p : IsoA A a b) (q : IsoA A c d) (t : A.Hom2 b d) :
    Square (pack p.hom) (pack q.hom) (pack (conj p q t)) (pack t) := by
  unfold Square
  rw [← pv,← pv]
  apply congrArg (pack (A := A))
  change A.hom2Cat.vcomp q.hom (A.hom2Cat.vcomp q.inv (A.hom2Cat.vcomp t p.hom)) = _
  rw [← A.hom2Cat.vcomp_assoc,q.hom_inv,A.hom2Cat.id_vcomp]

variable {P Q T U X Y M N : SetC A}
theorem stack (h : Square P Q T U) (k : Square Q M X Y) :
    Square P M (V X T) (V Y U) := by
  unfold Square at *
  rw [← va,k,va,h,va]

theorem widen (h : Square P Q T U) (k : Square X Y U N) :
    Square (V X P) (V Y Q) T N := by
  unfold Square at *
  rw [va,h,← va,k,va]


theorem cancelAt (q : IsoA A b c) (e : b = d) {s t : A.Hom2 a d}
    (h : V (pack (A := A) q.hom) (pack s) = V (pack q.hom) (pack t)) : s = t := by
  cases e; exact cancel q h

variable {x y z w m : List A.Obj}
abbrev frame (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :=
  pack (A := A) (left3 A a b c).hom

theorem frameL (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :
    frame a b c = V (H (mu A a b) (I (eval A c))) (mu A (comp1 A a b) c) :=
  (compose _ _ _).trans (both (liftR _ _ _) rfl)
theorem frameR (a : Hom1 A y z) (b : Hom1 A x y) (c : Hom1 A w x) :
    frame a b c = V (H (I (eval A a)) (mu A b c)) (mu A a (comp1 A b c)) :=
  (frameL _ _ _).trans (mixed A a b c)


theorem baseSquare (g : Hom1 A x y) (f : Hom1 A z w) :
    Square (mu A (whiskerR1 A g w) (whiskerL1 A x f))
      (mu A (whiskerL1 A y f) (whiskerR1 A g z)) (pack (freeInter g f))
      (pack (A.inter (eval A g) (eval A f))) := by
  rw [inter,← readCross g f]
  exact sq _ _ _

theorem after (g : Hom1 A x y) (f : Hom1 A z w) (p : Hom1 A (y ++ w) m) :
    Square (frame p (whiskerR1 A g w) (whiskerL1 A x f))
      (frame p (whiskerL1 A y f) (whiskerR1 A g z))
      (pack (freeHcomp (A.id₂ (eval A p)) (freeInter g f)))
      (H (I (eval A p)) (pack (A.inter (eval A g) (eval A f)))) := by
  rw [inter,fh,conjL,conj_trans,← readCross g f]
  unfold frame
  rw [three_hom,three_hom]
  erw [← ph]
  exact sq _ _ _

theorem before (g : Hom1 A x y) (f : Hom1 A z w) (p : Hom1 A m (x ++ z)) :
    Square (frame (whiskerR1 A g w) (whiskerL1 A x f) p)
      (frame (whiskerL1 A y f) (whiskerR1 A g z) p)
      (pack (freeHcomp (freeInter g f) (A.id₂ (eval A p))))
      (H (pack (A.inter (eval A g) (eval A f))) (I (eval A p))) := by
  rw [inter,fh,conjR,conj_trans,← readCross g f]
  erw [← ph]
  exact sq _ _ _


theorem rowNat (g : Hom1 A y m) (b : Hom1 A x y) (f : Hom1 A z w) :
    Square
      (H (mu A (whiskerR1 A g w) (whiskerR1 A b w)) (I (eval A (whiskerL1 A x f))))
      (H (I (eval A (whiskerL1 A m f))) (mu A (whiskerR1 A g z) (whiskerR1 A b z)))
      (pack (A.inter (eval A (comp1 A g b)) (eval A f)))
      (V (H (pack (A.inter (eval A g) (eval A f))) (I (eval A (whiskerR1 A b z))))
         (H (I (eval A (whiskerR1 A g w))) (pack (A.inter (eval A b) (eval A f))))) := by
  have k := congrArg (pack (A := A)) (A.G.inter_natural (eval_comp A g b).hom (A.id₂ (eval A f)))
  rw [A.G.whiskerL₃_id,A.G.whiskerL₃_id,A.G.inter_comp_left] at k
  have r (t : List A.Obj) : mu A (whiskerR1 A g t) (whiskerR1 A b t) =
      pack (A.whiskerR2 (eval_comp A g b).hom (foldObj A t)) := Side.right.tensor_mu t g b
  unfold Square
  rw [r,r,eval_whiskerL,eval_whiskerL,eval_whiskerR,eval_whiskerR,reI,reI,reI,reI,← row_image]
  erw [← ph,← ph,← pv,← pv]
  exact k

theorem colNat (g : Hom1 A x y) (b : Hom1 A w m) (f : Hom1 A z w) :
    Square
      (H (I (eval A (whiskerR1 A g m))) (mu A (whiskerL1 A x b) (whiskerL1 A x f)))
      (H (mu A (whiskerL1 A y b) (whiskerL1 A y f)) (I (eval A (whiskerR1 A g z))))
      (pack (A.inter (eval A g) (eval A (comp1 A b f))))
      (V (H (I (eval A (whiskerL1 A y b))) (pack (A.inter (eval A g) (eval A f))))
         (H (pack (A.inter (eval A g) (eval A b))) (I (eval A (whiskerL1 A x f))))) := by
  have k := congrArg (pack (A := A)) (A.G.inter_natural (A.id₂ (eval A g)) (eval_comp A b f).hom)
  rw [A.G.whiskerR₃_id,A.G.whiskerR₃_id,A.G.inter_comp_right] at k
  have r (t : List A.Obj) : mu A (whiskerL1 A t b) (whiskerL1 A t f) =
      pack (A.whiskerL2 (foldObj A t) (eval_comp A b f).hom) := Side.left.tensor_mu t b f
  unfold Square
  rw [r,r,eval_whiskerL,eval_whiskerL,eval_whiskerR,eval_whiskerR,reI,reI,reI,reI,← col_image]
  erw [← ph,← ph,← pv,← pv]
  exact k


theorem rowSquare (g : Hom1 A y m) (b : Hom1 A x y) (f : Hom1 A z w) :
    V (frame (whiskerL1 A m f) (whiskerR1 A g z) (whiskerR1 A b z))
      (pack (freeInter (comp1 A g b) f)) =
    V (frame (whiskerL1 A m f) (whiskerR1 A g z) (whiskerR1 A b z))
      (V (pack (freeHcomp (freeInter g f) (A.id₂ (eval A (whiskerR1 A b z)))))
         (pack (freeHcomp (A.id₂ (eval A (whiskerR1 A g w))) (freeInter b f)))) := by
  have h := widen (baseSquare (comp1 A g b) f) (rowNat g b f)
  simp only [whiskerR1_comp,← frameL,← frameR] at h
  exact Eq.trans h (show _ = _ from
    stack (after b f (whiskerR1 A g w)) (before g f (whiskerR1 A b z))).symm

theorem colSquare (g : Hom1 A x y) (b : Hom1 A w m) (f : Hom1 A z w) :
    V (frame (whiskerL1 A y b) (whiskerL1 A y f) (whiskerR1 A g z))
      (pack (freeInter g (comp1 A b f))) =
    V (frame (whiskerL1 A y b) (whiskerL1 A y f) (whiskerR1 A g z))
      (V (pack (freeHcomp (A.id₂ (eval A (whiskerL1 A y b))) (freeInter g f)))
         (pack (freeHcomp (freeInter g b) (A.id₂ (eval A (whiskerL1 A x f)))))) := by
  have h := widen (baseSquare g (comp1 A b f)) (colNat g b f)
  simp only [whiskerL1_comp,← frameR,← frameL] at h
  exact Eq.trans h (show _ = _ from
    stack (before g b (whiskerL1 A x f)) (after g f (whiskerL1 A y b))).symm

theorem eraseGrid {e r : A.Hom i j} (f : A.Hom2 b c) (g : A.Hom2 d e)
    {s : A.Hom2 a b} {t : A.Hom2 c d} {u : A.Hom2 e r}
    (hs : Plain s) (ht : Plain t) (hu : Plain u) :
    pack (A.vcomp u (A.vcomp g (A.vcomp t (A.vcomp f s)))) =
    V (pack g) (pack f) := by
  rw [eraseL hu,pv,eraseL ht,eraseR _ hs]

#print axioms rowSquare
#print axioms colSquare


end Cubical

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

