import MixTile
import MixResults
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

namespace Sharp
open Wire Diamond Cubical
variable {x y z w m : List A.Obj}

theorem generators (A : BraidedGrayMonoid)
    (P : ∀ {x y : List A.Obj}, Braid x y → Prop)
    (nil : ∀ x, P (Braid.id x))
    (single : ∀ (x : List A.Obj) (b : Step) (h : b.1 < x.length - 1), P (atom A x b h))
    (comp : ∀ {x y z} (g : Braid y z) (f : Braid x y), P g → P f → P (g.comp f))
    {x y : List A.Obj} (g : Braid x y) : P g := by
  obtain ⟨u,n,v,h⟩ := g
  induction u generalizing y with
  | nil =>
    cases h
    exact nil x
  | cons b t ih =>
    cases h
    have d : Below (x.length - 1) t := fun a k => v a (List.mem_cons_of_mem _ k)
    have e : b.1 < (applyWord t x).length - 1 := by
      rw [applyWord_length]
      exact v b (List.mem_cons_self ..)
    let r : Braid x (applyWord t x) := ⟨t,isNF_tail n,d,rfl⟩
    have same : Braid.mk (b :: t) n v (rfl : applyWord (b :: t) x = _) =
        (atom A (applyWord t x) b e).comp r := by
      apply Braid.ext
      change b :: t = ins b t
      have k := appNF_idempotent n
      rw [nf,appNF_idempotent (isNF_tail n)] at k
      exact k.symm
    rw [same]
    exact comp _ _ (single _ _ _) (ih _ _ rfl)

section
variable (G : GrayCategory) (o : G.Obj)
  {a b c d e : G.Hom₁ o o}

def Flat (g : G.Hom₂ a b) (f : G.Hom₂ d e) := (G.hom o o).IsEqToHom₂ (G.inter g f)

theorem flatLeft (g : G.Hom₂ b c) (b' : G.Hom₂ a b) (f : G.Hom₂ d e)
    (s : Flat G o g f) (t : Flat G o b' f) :
    Flat G o ((G.hom o o).comp₁ g b') f := by
  unfold Flat at *
  rw [G.inter_comp_left]
  exact ((G.hom o o).isEqToHom₂_eqToHom₂ _).vcomp
    ((s.hcomp ((G.hom o o).isEqToHom₂_id₂ _)).vcomp
      (((G.hom o o).isEqToHom₂_eqToHom₂ _).vcomp
        ((((G.hom o o).isEqToHom₂_id₂ _).hcomp t).vcomp ((G.hom o o).isEqToHom₂_eqToHom₂ _))))

theorem flatRight (g : G.Hom₂ d e) (b' : G.Hom₂ b c) (f : G.Hom₂ a b)
    (s : Flat G o g b') (t : Flat G o g f) :
    Flat G o g ((G.hom o o).comp₁ b' f) := by
  unfold Flat at *
  rw [G.inter_comp_right]
  exact ((G.hom o o).isEqToHom₂_eqToHom₂ _).vcomp
    ((((G.hom o o).isEqToHom₂_id₂ _).hcomp t).vcomp
      (((G.hom o o).isEqToHom₂_eqToHom₂ _).vcomp
        ((s.hcomp ((G.hom o o).isEqToHom₂_id₂ _)).vcomp ((G.hom o o).isEqToHom₂_eqToHom₂ _))))
end

abbrev inert (p : Hom1 A x y) (q : Hom1 A z w) :=
  (strict A).IsEqToHom₂ (freeInter p q)

theorem zeroL (x : List A.Obj) (p : Hom1 A z w) : inert (id1 A x) p := by
  have e := (grayCore A).interSrc_id_left (a := ()) (b := ()) (c := ()) x p
  have d := (grayCore A).interTgt_id_left (a := ()) (b := ()) (c := ()) x p
  exact ⟨e.trans d.symm, Plain.eq (idleL _ _) (plainTransport _)⟩
theorem zeroR (p : Hom1 A x y) (z : List A.Obj) : inert p (id1 A z) := by
  have e := (grayCore A).interSrc_id_right (a := ()) (b := ()) (c := ()) p z
  have d := (grayCore A).interTgt_id_right (a := ()) (b := ()) (c := ()) p z
  exact ⟨e.trans d.symm, Plain.eq (idleR _ _) (plainTransport _)⟩

theorem joinL (p : Hom1 A y m) (q : Hom1 A x y) (r : Hom1 A z w)
    (h : inert p r) (k : inert q r) : inert (comp1 A p q) r :=
  flatLeft (gray A) () p q r h k
theorem joinR (p : Hom1 A x y) (q : Hom1 A w m) (r : Hom1 A z w)
    (h : inert p q) (k : inert p r) : inert p (comp1 A q r) :=
  flatRight (gray A) () p q r h k

variable (A)
theorem pureInter {x y z w : List A.Obj} (g : Braid x y) (f : Braid z w) :
    inert (A := A) (.pure g) (.pure f) := by
  refine generators A (fun g => inert (A := A) (.pure g) (.pure f))
    (fun _ => zeroL _ _) ?_ (fun g b h k => joinL (.pure g) (.pure b) _ h k) g
  intro i b h
  refine generators A (fun f => inert (A := A) (.pure (atom A i b h)) (.pure f))
    (fun _ => zeroR _ _) (fun j c d => atomSharp A i j b c h d)
    (fun g f v u => joinR _ (.pure g) (.pure f) v u) f

theorem mixed_sharp (a b c d : List A.Obj) :
    (monoid A).hom2Cat.IsEqToHom₂ ((monoid A).inter (freeR A a c) (freeR A b d)) :=
  pureInter A (Braid.R a c) (Braid.R b d)

theorem weighted_sharp (a b c d : List Test.W.Obj) :
    (monoid Test.W).hom2Cat.IsEqToHom₂
      ((monoid Test.W).inter (freeR Test.W a c) (freeR Test.W b d)) ∧
    (freeInter Test.heavy Test.heavy).1.2.1 = true :=
  ⟨mixed_sharp Test.W a b c d,Test.inter_sign⟩

#print axioms pureInter
#print axioms mixed_sharp
#print axioms weighted_sharp

end Sharp

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

