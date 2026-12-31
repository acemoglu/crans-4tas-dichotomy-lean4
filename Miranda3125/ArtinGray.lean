import Miranda3125.ArtinWords
import Miranda3125.CransDiagramCheck

/-! A bigroupoid on raw, bounded braid words. Artin equivalence gives a
unique 2-cell when it holds, and no 2-cell when it fails. -/
namespace Miranda3125
open TriDHTT.CransPowers.Coherent.FreeBraid
set_option autoImplicit false
open TriDHTT TriDHTT.CransPowers TriDHTT.CransPowers.Bridge
open TriDHTT.CransPowers.Adjoint
open TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed.Full

structure Arrow (x y : Nat) where
  word : W
  ends : x = y
  fits : Fits x word

variable {x y z : Nat}
theorem ext {f g : Arrow x y} (e : f.word = g.word) : f = g := by
  cases f; cases g; cases e; rfl

def ident (x : Nat) : Arrow x x := ⟨[],rfl,fitsNil x⟩
def mul (g : Arrow y z) (f : Arrow x y) : Arrow x z :=
  ⟨g.word ++ f.word, f.ends.trans g.ends, (g.fits.pad (Nat.le_of_eq f.ends.symm)).app f.fits⟩
def rev (f : Arrow x y) : Arrow y x :=
  ⟨invWord f.word, f.ends.symm, f.fits.inv.pad (Nat.le_of_eq f.ends)⟩

structure Two (f g : Arrow x y) : Type where
  rel : Art x f.word g.word

theorem thin {f g : Arrow x y} (u v : Two f g) : u = v := by
  cases u; cases v; rfl

local macro "byThin" : tactic => `(tactic| (intros; apply thin))

def strict : Strict2Cat where
  Obj := Nat
  Hom := Arrow
  Hom2 := Two
  id₁ := ident
  comp₁ := mul
  id_comp₁ _ := rfl
  comp₁_id f := ext (List.append_nil f.word)
  assoc₁ g f h := ext (List.append_assoc g.word f.word h.word)
  id₂ _ := ⟨.refl _⟩
  vcomp p q := ⟨q.rel.trans p.rel⟩
  hcomp := fun {_ _ _ _ _ f _} p q => ⟨(p.rel.pad (Nat.le_of_eq f.ends.symm)).app q.rel⟩
  id_vcomp := by byThin
  vcomp_id := by byThin
  vcomp_assoc := by byThin
  hcomp_id := by byThin
  interchange := by byThin
  id_hcomp := by byThin
  hcomp_id_right := by byThin
  hcomp_assoc := by byThin

theorem castWord (h : x = y) : (show Arrow x y from strict.eqToHom₁ h).word = [] := by
  cases h; rfl

def left (a : Nat) (f : Arrow x y) : Arrow (a+x) (a+y) :=
  ⟨shiftWord a f.word, congrArg (a+·) f.ends, f.fits.shift a⟩

def right (f : Arrow x y) (a : Nat) : Arrow (x+a) (y+a) :=
  ⟨f.word, congrArg (·+a) f.ends, f.fits.pad (Nat.le_add_right _ _)⟩

theorem castSquare {a b c d : Nat} (h : b = d) (k : a = c)
    (f : Arrow a b) (g : Arrow c d) (e : f.word = g.word) :
    mul (strict.eqToHom₁ h) f = mul g (strict.eqToHom₁ k) := by
  cases h; cases k
  exact ext (e.trans (List.append_nil g.word).symm)

def core : GrayCore where
  Obj := Unit
  hom _ _ := strict
  id₁ _ := (0 : Nat)
  comp₁ := Nat.add
  id_comp₁ := Nat.zero_add
  comp₁_id := Nat.add_zero
  assoc₁ := Nat.add_assoc
  whiskerL₂ := fun {_ _ _} a {_ _} f => left a f
  whiskerR₂ := fun {_ _ _ _ _} f a => right f a
  whiskerL₃ := fun {_ _ _} a {_ _ _ _} p => ⟨p.rel.shift a⟩
  whiskerR₃ := fun {_ _ _ _ _ _ _} p a => ⟨p.rel.pad (Nat.le_add_right _ a)⟩
  whiskerL₂_id _ _ := rfl
  whiskerL₂_comp := by intros; exact ext (shiftWord_append _ _ _)
  whiskerR₂_id _ _ := rfl
  whiskerR₂_comp _ _ _ := rfl
  id_whiskerL₂ f := castSquare _ _ _ _ (shiftWord_zero f.word)
  whiskerR_id₂ _ := castSquare _ _ _ _ rfl
  comp_whiskerL₂ := by intros; exact castSquare _ _ _ _ (shiftWord_add _ _ _).symm
  whiskerR_comp₂ _ _ _ := castSquare _ _ _ _ rfl
  whisker_mid₂ := by intros; exact castSquare _ _ _ _ rfl
  whiskerL₃_id := by byThin
  whiskerL₃_vcomp := by byThin
  whiskerL₃_hcomp := by byThin
  whiskerR₃_id := by byThin
  whiskerR₃_vcomp := by byThin
  whiskerR₃_hcomp := by byThin
  id_whiskerL₃ := by byThin
  whiskerR_id₃ := by byThin
  comp_whiskerL₃ := by byThin
  whiskerR_comp₃ := by byThin
  whisker_mid₃ := by byThin

theorem exchange {a b c d : Nat} (f : Arrow a b) (g : Arrow c d) :
    Art (a+c) (f.word ++ shiftWord a g.word) (shiftWord b g.word ++ f.word) := by
  rcases f with ⟨w, rfl, p⟩
  exact Art.interchange p g.fits

def gray : GrayCategory where
  toGrayCore := core
  inter f g := ⟨exchange f g⟩
  interInv f g := ⟨(exchange f g).symm⟩
  inter_inv_comp := by byThin
  inter_comp_inv := by byThin
  inter_natural := by byThin
  inter_id_left := by byThin
  inter_id_right := by byThin
  inter_comp_left := by byThin
  inter_comp_right := by byThin
  inter_whiskerL := by byThin
  inter_whiskerR := by byThin
  inter_whiskerMid := by byThin

def M : GrayMonoid := ⟨gray, ()⟩


def cross (x y : Nat) : Arrow (x+y) (y+x) := ⟨tileR x y, Nat.add_comm .., fitsTile x y⟩

def strictIso {f g : Arrow x y} (h : Art x f.word g.word) : strict.Iso2 f g :=
  ⟨⟨h⟩, ⟨h.symm⟩, thin _ _, thin _ _⟩

def iso {f g : Arrow x y} (h : Art x f.word g.word) : M.homBicat.Iso2 f g :=
  ⟨⟨h⟩, ⟨h.symm⟩, thin _ _, thin _ _⟩

def unitIso (f : Arrow x y) : strict.Iso2 (ident x) (mul (rev f) f) :=
  strictIso (Art.undo f.fits).symm
def counitInvIso (f : Arrow x y) : strict.Iso2 (ident y) (mul f (rev f)) :=
  strictIso ((Art.redo f.fits).pad (Nat.le_of_eq f.ends)).symm

theorem slide1Rel (f : Arrow x y) (a : Nat) :
    Art (x+a) (tileR y a ++ f.word) (shiftWord a f.word ++ tileR x a) := by
  rcases f with ⟨w,rfl,p⟩
  exact slideFirst a p

theorem slide2Rel (a : Nat) (f : Arrow x y) :
    Art (a+x) (tileR a y ++ shiftWord a f.word) (f.word ++ tileR a x) := by
  rcases f with ⟨w,rfl,p⟩
  exact slideSecond a p

theorem castM {x y : M.Obj} (e : x = y) :
    (show Arrow x y from M.eqToHom₁ e).word = [] := by cases e; rfl
theorem compM {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y) :
    (show Arrow x z from M.comp₁ g f).word = g.word ++ f.word := rfl

theorem splitA (x y z : Nat) :
    (show Arrow ((x+y)+z) (z+(x+y)) from M.splitFirst cross x y z).word =
      tileR x z ++ shiftWord x (tileR y z) := by
  simp only [GrayMonoid.splitFirst, compM, castM, List.nil_append, List.append_nil]
  rfl

theorem splitB (x y z : Nat) :
    (show Arrow (x+(y+z)) ((y+z)+x) from M.splitSecond cross x y z).word =
      shiftWord y (tileR x z) ++ tileR x y := by
  simp only [GrayMonoid.splitSecond, compM, castM, List.nil_append, List.append_nil]
  rfl

theorem canonical {f g : Arrow x y} (u : Two f g) (e : f.word = g.word) :
    strict.IsEqToHom₂ u := ⟨ext e, thin _ _⟩

theorem firstEq (x y z : Nat) :
    (cross (x+y) z).word = (show Arrow ((x+y)+z) (z+(x+y)) from M.splitFirst cross x y z).word :=
  (tileR_first x y z).trans (splitA x y z).symm

theorem secondArt (x y z : Nat) :
    Art (x+(y+z)) (cross x (y+z)).word
      (show Arrow (x+(y+z)) ((y+z)+x) from M.splitSecond cross x y z).word := by
  rw [splitB]
  exact Art.splitRight x y z

theorem artEq (n : Nat) {u v : W} (h : u = v) : Art n u v := by cases h; exact .refl _

def braid : Braided where
  toGrayMonoid := M
  R := cross
  S x y := rev (cross x y)
  cup x y := unitIso (cross x y)
  capInv x y := counitInvIso (cross x y)
  triangleR := by intros; unfold Zigzag; apply thin
  triangleS := by intros; unfold Zigzag; apply thin
  move₁ := fun u y => iso (slide1Rel u y)
  move₂ := fun x {_ _} v => iso (slide2Rel x v)
  hex₁ x y z := iso (artEq _ (firstEq x y z))
  hex₂ x y z := iso (secondArt x y z)
  R_unitL x := ext (castM _).symm
  R_unitR x := ext ((tileR_zero_right x).trans (castM _).symm)
  move₁_nat2 := by byThin
  move₂_nat2 := by byThin
  move₁_id x y := canonical _ (List.append_nil (tileR x y))
  move₂_id x y := canonical _ (List.append_nil (tileR x y))
  move₁_comp := by byThin
  move₂_comp := by byThin
  move_interchange := by byThin

open Wire.Packed Boundary MirandaCheck

theorem agree {P Q : SetC braid} (h : Meaningful P Q) : P = Q := by
  obtain ⟨_,_,_,_,u,v,_,_,e⟩ := h
  exact e.mpr (thin u v)

theorem secondUnit (x y z : Nat) (h : x = 0 ∨ y = 0 ∨ z = 0) :
    strict.IsEqToHom₂ (braid.hex₂ x y z).hom := by
  apply canonical
  change tileR x (y+z) = (show Arrow (x+(y+z)) ((y+z)+x) from M.splitSecond cross x y z).word
  rw [splitB]
  rcases h with rfl | rfl | rfl
  · rfl
  · rw [Nat.zero_add, shiftWord_zero, tileR_zero_right, List.append_nil]
  · rw [tileR_zero_right]; rfl

def full : FullBraided where
  toBraided := braid
  hex₁_unitL y z := canonical _ (firstEq 0 y z)
  hex₁_unitM x z := canonical _ (firstEq x 0 z)
  hex₁_unitR x y := canonical _ (firstEq x y 0)
  hex₂_unitL y z := secondUnit 0 y z (.inl rfl)
  hex₂_unitM x z := secondUnit x 0 z (.inr (.inl rfl))
  hex₂_unitR x y := secondUnit x y 0 (.inr (.inr rfl))
  hex₁_nat₁ := fun {_ _} a b c => agree (hex₁_nat₁_faces braid a b c)
  hex₁_nat₂ := fun a {_ _} b c => agree (hex₁_nat₂_faces braid a b c)
  hex₁_nat₃ := fun a b {_ _} c => agree (hex₁_nat₃_faces braid a b c)
  hex₂_nat₁ := fun {_ _} a b c => agree (hex₂_nat₁_faces braid a b c)
  hex₂_nat₂ := fun a {_ _} b c => agree (hex₂_nat₂_faces braid a b c)
  hex₂_nat₃ := fun a b {_ _} c => agree (hex₂_nat₃_faces braid a b c)
  hex₁_assoc := fun a b c d => agree (hex₁_assoc_faces braid a b c d)
  hex₂_assoc := fun a b c d => agree (hex₂_assoc_faces braid a b c d)
  hex_mixed := fun a b c d => agree (hex_mixed_faces braid a b c d)
  yang_baxter := fun a b c => agree (yang_baxter_faces braid a b c)

#print axioms full
end Miranda3125
