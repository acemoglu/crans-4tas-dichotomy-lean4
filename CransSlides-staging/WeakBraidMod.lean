import WeakPassage

/-!
# Braiding comparison as an invertible modification

Builds the standard combinators on `InvertibleModification` over a strict
2-category target (`Bicategory.ofStrict2Cat S`) via packed 2-cell algebra
(`SPack`), and applies them to `conjugate` (`WeakConjugation`) to obtain:
1. `counitMod`: the counit-based braiding comparison `InvertibleModification`
   on `E.invFun`,
2. `forwardTensorMod`: the coherent forward tensor comparison `Compare T K E.toFun`
   built from `d` and `E.unit.symm`,
3. `gpsBraidMod`: the full braiding comparison `InvertibleModification` on the
   GPS leg `T.hom a a → (prepare u).homBicat` (including unit normalization via
   `normalIso`), and
4. `forwardBraidMod`: the composite braiding comparison modification law
   all the way from the weak loop bicategory `T.hom a a` to the sharp Crans 4-tas `C`.
-/

namespace TriDHTT.CransPowers.Adjoint.Transport.BraidMod
open Bridge Frames Replace
set_option autoImplicit false

section ModCombinators
variable {D B C : Bicategory}

def modVcomp {F G : Pseudofunctor B C} {θ η ζ : PseudonaturalTrans F G}
    (m₂ : InvertibleModification η ζ) (m₁ : InvertibleModification θ η) :
    InvertibleModification θ ζ where
  hom := {
    app := fun a => C.vcomp (m₂.hom.app a) (m₁.hom.app a)
    naturality := fun {a b} f => by
      rw [← C.id_vcomp (C.id₂ (G.mapHom f)), ← C.interchange, C.vcomp_assoc,
        m₁.hom.naturality f, ← C.vcomp_assoc, m₂.hom.naturality f,
        C.vcomp_assoc, C.interchange, C.id_vcomp]
  }
  inv := {
    app := fun a => C.vcomp (m₁.inv.app a) (m₂.inv.app a)
    naturality := fun {a b} f => by
      rw [← C.id_vcomp (C.id₂ (G.mapHom f)), ← C.interchange, C.vcomp_assoc,
        m₂.inv.naturality f, ← C.vcomp_assoc, m₁.inv.naturality f,
        C.vcomp_assoc, C.interchange, C.id_vcomp]
  }
  inv_hom := fun a => by
    rw [C.vcomp_assoc, ← C.vcomp_assoc (m₂.inv.app a), m₂.inv_hom, C.id_vcomp, m₁.inv_hom]
  hom_inv := fun a => by
    rw [C.vcomp_assoc, ← C.vcomp_assoc (m₁.hom.app a), m₁.hom_inv, C.id_vcomp, m₂.hom_inv]

def modSymm {F G : Pseudofunctor B C} {θ η : PseudonaturalTrans F G}
    (m : InvertibleModification θ η) : InvertibleModification η θ where
  hom := m.inv
  inv := m.hom
  inv_hom := m.hom_inv
  hom_inv := m.inv_hom

def modId {F G : Pseudofunctor B C} (θ : PseudonaturalTrans F G) :
    InvertibleModification θ θ where
  hom := {
    app := fun a => C.id₂ (θ.app a)
    naturality := fun f => by rw [C.hcomp_id, C.hcomp_id, C.id_vcomp, C.vcomp_id]
  }
  inv := {
    app := fun a => C.id₂ (θ.app a)
    naturality := fun f => by rw [C.hcomp_id, C.hcomp_id, C.id_vcomp, C.vcomp_id]
  }
  inv_hom := fun _ => C.id_vcomp _
  hom_inv := fun _ => C.id_vcomp _

def modWhiskerR {F G : Pseudofunctor B C} {θ η : PseudonaturalTrans F G}
    (m : InvertibleModification θ η) (K : Pseudofunctor D B) :
    InvertibleModification (θ.whiskerR K) (η.whiskerR K) where
  hom := {
    app := fun a => m.hom.app (K.mapObj a)
    naturality := fun f => m.hom.naturality (K.mapHom f)
  }
  inv := {
    app := fun a => m.inv.app (K.mapObj a)
    naturality := fun f => m.inv.naturality (K.mapHom f)
  }
  inv_hom := fun a => m.inv_hom (K.mapObj a)
  hom_inv := fun a => m.hom_inv (K.mapObj a)

def modSwapped {F G : Pseudofunctor (B.prod B) C} {θ η : PseudonaturalTrans F G}
    (m : InvertibleModification θ η) :
    InvertibleModification (swapped θ) (swapped η) where
  hom := {
    app := fun a => m.hom.app (a.2, a.1)
    naturality := fun {a b} f => @m.hom.naturality (a.2, a.1) (b.2, b.1) (f.2, f.1)
  }
  inv := {
    app := fun a => m.inv.app (a.2, a.1)
    naturality := fun {a b} f => @m.inv.naturality (a.2, a.1) (b.2, b.1) (f.2, f.1)
  }
  inv_hom := fun a => m.inv_hom (a.2, a.1)
  hom_inv := fun a => m.hom_inv (a.2, a.1)

def modPost (K : Pseudofunctor B C) {F G : Pseudofunctor D B}
    {θ η : PseudonaturalTrans F G} (m : InvertibleModification θ η) :
    InvertibleModification (post K θ) (post K η) where
  hom := {
    app := fun a => K.mapHom2 (m.hom.app a)
    naturality := fun {a b} f => by
      have h1 := byComp K (G.mapHom f) (θ.app a) (p := B.id₂ _) (q := m.hom.app a)
      have h2 := byComp K (θ.app b) (F.mapHom f) (p := m.hom.app b) (q := B.id₂ _)
      rw [K.map_id₂] at h1 h2
      exact reflect K (d := comp K _ _) (vert h1 (faceS K θ f)) (vert (faceS K η f) h2)
        (m.hom.naturality f)
  }
  inv := {
    app := fun a => K.mapHom2 (m.inv.app a)
    naturality := fun {a b} f => by
      have h1 := byComp K (G.mapHom f) (η.app a) (p := B.id₂ _) (q := m.inv.app a)
      have h2 := byComp K (η.app b) (F.mapHom f) (p := m.inv.app b) (q := B.id₂ _)
      rw [K.map_id₂] at h1 h2
      exact reflect K (d := comp K _ _) (vert h1 (faceS K η f)) (vert (faceS K θ f) h2)
        (m.inv.naturality f)
  }
  inv_hom := fun a => by
    change C.vcomp (K.mapHom2 (m.inv.app a)) (K.mapHom2 (m.hom.app a)) = C.id₂ (K.mapHom (θ.app a))
    rw [← K.map_vcomp, m.inv_hom, K.map_id₂]
  hom_inv := fun a => by
    change C.vcomp (K.mapHom2 (m.hom.app a)) (K.mapHom2 (m.inv.app a)) = C.id₂ (K.mapHom (η.app a))
    rw [← K.map_vcomp, m.hom_inv, K.map_id₂]

end ModCombinators

/-! ## Packed 2-cell algebra for any `Strict2Cat` -/
section SPack
variable {S : Strict2Cat}

inductive SBox (S : Strict2Cat) : Type
  | of {x y : S.Obj} {f g : S.Hom x y} (t : S.Hom2 f g)

abbrev SSet (S : Strict2Cat) := SBox S → Prop

def SV (P Q : SSet S) : SSet S := fun z =>
  ∃ (x y : S.Obj) (f g h : S.Hom x y) (p : S.Hom2 g h) (q : S.Hom2 f g),
    P (.of p) ∧ Q (.of q) ∧ z = .of (S.vcomp p q)

def SH (P Q : SSet S) : SSet S := fun z =>
  ∃ (x y w : S.Obj) (g h : S.Hom y w) (f k : S.Hom x y) (p : S.Hom2 g h) (q : S.Hom2 f k),
    P (.of p) ∧ Q (.of q) ∧ z = .of (S.hcomp p q)

def spack {x y : S.Obj} {f g : S.Hom x y} (t : S.Hom2 f g) : SSet S := fun z => z = .of t
abbrev SI {x y : S.Obj} (f : S.Hom x y) : SSet S := spack (S.id₂ f)

theorem sinj {x y : S.Obj} {f g : S.Hom x y} {u v : S.Hom2 f g}
    (e : spack u = spack v) : u = v := by
  have k : spack v (.of u) := e ▸ (show spack u (.of u) from rfl)
  change SBox.of u = SBox.of v at k
  cases k; rfl

theorem spv {x y : S.Obj} {f g h : S.Hom x y} (u : S.Hom2 g h) (v : S.Hom2 f g) :
    spack (S.vcomp u v) = SV (spack u) (spack v) := by
  funext b; apply propext; constructor
  · intro t; exact ⟨_,_,_,_,_,u,v,rfl,rfl,t⟩
  · rintro ⟨_,_,_,_,_,_,_,m,n,t⟩; unfold spack at m n; cases m; cases n; exact t

theorem sph {x y z : S.Obj} {i j : S.Hom y z} {f g : S.Hom x y}
    (u : S.Hom2 i j) (v : S.Hom2 f g) :
    spack (S.hcomp u v) = SH (spack u) (spack v) := by
  funext b; apply propext; constructor
  · intro t; exact ⟨_,_,_,_,_,_,_,u,v,rfl,rfl,t⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,m,n,t⟩; unfold spack at m n; cases m; cases n; exact t

theorem svl {x y : S.Obj} {f g h : S.Hom x y} (e : g = h) (t : S.Hom2 f g) :
    spack (S.vcomp (S.eqToHom₂ e) t) = spack t := by
  cases e; exact congrArg (spack (S := S)) (S.id_vcomp t)

theorem svr {x y : S.Obj} {f g h : S.Hom x y} (t : S.Hom2 g h) (e : f = g) :
    spack (S.vcomp t (S.eqToHom₂ e)) = spack t := by
  cases e; exact congrArg (spack (S := S)) (S.vcomp_id t)

theorem sh_eqL {x y z : S.Obj} {f g : S.Hom x y} {u v : S.Hom y z}
    (e : u = v) (t : S.Hom2 f g) :
    SH (spack (S.eqToHom₂ e)) (spack t) = SH (SI u) (spack t) := by
  cases e; rfl

theorem sh_eqR {x y z : S.Obj} {f g : S.Hom y z} {u v : S.Hom x y}
    (t : S.Hom2 f g) (e : u = v) :
    SH (spack t) (spack (S.eqToHom₂ e)) = SH (spack t) (SI u) := by
  cases e; rfl

theorem sva (P Q R : SSet S) : SV (SV P Q) R = SV P (SV Q R) := by
  funext b; apply propext; constructor
  · rintro ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,hp,hq,he⟩,hr,rfl⟩
    cases he
    exact ⟨_,_,_,_,_,_,_,hp,⟨_,_,_,_,_,_,_,hq,hr,rfl⟩,congrArg SBox.of (S.vcomp_assoc _ _ _)⟩
  · rintro ⟨_,_,_,_,_,_,_,hp,⟨_,_,_,_,_,_,_,hq,hr,he⟩,rfl⟩
    cases he
    exact ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,hp,hq,rfl⟩,hr,congrArg SBox.of (S.vcomp_assoc _ _ _).symm⟩

theorem sha (P Q R : SSet S) : SH (SH P Q) R = SH P (SH Q R) := by
  funext b; apply propext; constructor
  · rintro ⟨_,_,_,_,_,_,_,pq,r,⟨_,_,_,_,_,_,_,p,q,hp,hq,he⟩,hr,rfl⟩
    cases he
    have ha := congrArg (spack (S := S)) (S.hcomp_assoc p q r)
    rw [svl, svr] at ha
    have hmem : spack (S.hcomp (S.hcomp p q) r) (.of (S.hcomp p (S.hcomp q r))) := ha ▸ rfl
    exact ⟨_,_,_,_,_,_,_,p,S.hcomp q r,hp,⟨_,_,_,_,_,_,_,q,r,hq,hr,rfl⟩,hmem.symm⟩
  · rintro ⟨_,_,_,_,_,_,_,p,qr,hp,⟨_,_,_,_,_,_,_,q,r,hq,hr,he⟩,rfl⟩
    cases he
    have ha := congrArg (spack (S := S)) (S.hcomp_assoc p q r)
    rw [svl, svr] at ha
    have hmem : spack (S.hcomp p (S.hcomp q r)) (.of (S.hcomp (S.hcomp p q) r)) := ha.symm ▸ rfl
    exact ⟨_,_,_,_,_,_,_,S.hcomp p q,r,⟨_,_,_,_,_,_,_,p,q,hp,hq,rfl⟩,hr,hmem.symm⟩

theorem sh_idL {x y : S.Obj} {f g : S.Hom x y} (t : S.Hom2 f g) :
    SH (SI (S.id₁ y)) (spack t) = spack t := by
  rw [SI, ← sph]
  have h := congrArg (spack (S := S)) (S.id_hcomp t)
  rw [svl, svr] at h; exact h

theorem sh_idR {x y : S.Obj} {f g : S.Hom x y} (t : S.Hom2 f g) :
    SH (spack t) (SI (S.id₁ x)) = spack t := by
  rw [SI, ← sph]
  have h := congrArg (spack (S := S)) (S.hcomp_id_right t)
  rw [svl, svr] at h; exact h

theorem shh {x y z : S.Obj} (g : S.Hom y z) (f : S.Hom x y) :
    SH (SI g) (SI f) = SI (S.comp₁ g f) := by
  rw [SI, SI, ← sph]; exact congrArg (spack (S := S)) (S.hcomp_id g f)

theorem sv_idL {x y : S.Obj} {f g : S.Hom x y} (t : S.Hom2 f g) :
    SV (SI g) (spack t) = spack t := by
  rw [SI, ← spv]; exact congrArg (spack (S := S)) (S.id_vcomp t)

theorem sv_idR {x y : S.Obj} {f g : S.Hom x y} (t : S.Hom2 f g) :
    SV (spack t) (SI f) = spack t := by
  rw [SI, ← spv]; exact congrArg (spack (S := S)) (S.vcomp_id t)

theorem sv_eq_cancelL {x y : S.Obj} {f g h : S.Hom x y} (e : g = h) (t : S.Hom2 f g) :
    SV (spack (S.eqToHom₂ e)) (spack t) = spack t := by rw [← spv, svl]

theorem sv_eq_cancelR {x y : S.Obj} {f g h : S.Hom x y} (t : S.Hom2 g h) (e : f = g) :
    SV (spack t) (spack (S.eqToHom₂ e)) = spack t := by rw [← spv, svr]

theorem sh_vcomp_r {x y z : S.Obj} {f g h : S.Hom y z} (u : S.Hom2 g h) (v : S.Hom2 f g)
    (w : S.Hom x y) :
    SH (SV (spack u) (spack v)) (SI w) = SV (SH (spack u) (SI w)) (SH (spack v) (SI w)) := by
  rw [← spv, SI, ← sph, ← sph, ← sph, ← spv, S.interchange, S.id_vcomp]

theorem sh_vcomp_l {x y z : S.Obj} (w : S.Hom y z) {f g h : S.Hom x y}
    (u : S.Hom2 g h) (v : S.Hom2 f g) :
    SH (SI w) (SV (spack u) (spack v)) = SV (SH (SI w) (spack u)) (SH (SI w) (spack v)) := by
  rw [← spv, SI, ← sph, ← sph, ← sph, ← spv, S.interchange, S.id_vcomp]

theorem sh_interchange {x y z : S.Obj} {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y}
    (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) :
    SV (SH (SI g₁) (spack v)) (SH (spack u) (SI f₂)) =
    SV (SH (spack u) (SI g₂)) (SH (SI f₁) (spack v)) := by
  rw [SI, SI, SI, SI, ← sph, ← sph, ← sph, ← sph, ← spv, ← spv,
    S.interchange, S.interchange, S.id_vcomp, S.vcomp_id, S.vcomp_id, S.id_vcomp]

theorem spack_eq {x y : S.Obj} {f g : S.Hom x y} (e : f = g) :
    spack (S.eqToHom₂ e) = SI f := by cases e; rfl

theorem sv_idL_H {x y z : S.Obj} {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y}
    (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) :
    SV (SI (S.comp₁ g₁ g₂)) (SH (spack u) (spack v)) = SH (spack u) (spack v) := by
  rw [← sph, sv_idL]

theorem sv_idR_H {x y z : S.Obj} {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y}
    (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) :
    SV (SH (spack u) (spack v)) (SI (S.comp₁ f₁ f₂)) = SH (spack u) (spack v) := by
  rw [← sph, sv_idR]

theorem sv_idL_spack_V {x y : S.Obj} {f g : S.Hom x y} (u : S.Hom2 f g) (P : SSet S) :
    SV (SI g) (SV (spack u) P) = SV (spack u) P := by rw [← sva, sv_idL]

theorem sv_idL_H_V {x y z : S.Obj} {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y}
    (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) (P : SSet S) :
    SV (SI (S.comp₁ g₁ g₂)) (SV (SH (spack u) (spack v)) P) = SV (SH (spack u) (spack v)) P := by
  rw [← sva, sv_idL_H]

theorem sv_mid_H {x y z : S.Obj} {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y}
    (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) (P : SSet S) :
    SV (SH (spack u) (spack v)) (SV (SI (S.comp₁ f₁ f₂)) P) = SV (SH (spack u) (spack v)) P := by
  rw [← sva, sv_idR_H]

theorem sv_mid_spack {x y : S.Obj} {f g : S.Hom x y} (u : S.Hom2 f g) (P : SSet S) :
    SV (spack u) (SV (SI f) P) = SV (spack u) P := by rw [← sva, sv_idR]

theorem sv_idL_H3 {w x y z : S.Obj} {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y} {f₃ g₃ : S.Hom w x}
    (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) (t : S.Hom2 f₃ g₃) :
    SV (SI (S.comp₁ g₁ (S.comp₁ g₂ g₃))) (SH (spack u) (SH (spack v) (spack t))) =
      SH (spack u) (SH (spack v) (spack t)) := by
  rw [← sph, ← sph, sv_idL]

theorem sv_idL_H3_assoc {w x y z : S.Obj} {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y} {f₃ g₃ : S.Hom w x}
    (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) (t : S.Hom2 f₃ g₃) :
    SV (SI (S.comp₁ (S.comp₁ g₁ g₂) g₃)) (SH (spack u) (SH (spack v) (spack t))) =
      SH (spack u) (SH (spack v) (spack t)) := by
  rw [S.assoc₁]; exact sv_idL_H3 u v t

theorem sv_idR_H3 {w x y z : S.Obj} {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y} {f₃ g₃ : S.Hom w x}
    (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) (t : S.Hom2 f₃ g₃) :
    SV (SH (spack u) (SH (spack v) (spack t))) (SI (S.comp₁ f₁ (S.comp₁ f₂ f₃))) =
      SH (spack u) (SH (spack v) (spack t)) := by
  rw [← sph, ← sph, sv_idR]

theorem sv_idL_H3_V {w x y z : S.Obj} {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y} {f₃ g₃ : S.Hom w x}
    (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) (t : S.Hom2 f₃ g₃) (P : SSet S) :
    SV (SI (S.comp₁ g₁ (S.comp₁ g₂ g₃))) (SV (SH (spack u) (SH (spack v) (spack t))) P) =
      SV (SH (spack u) (SH (spack v) (spack t))) P := by
  rw [← sva, sv_idL_H3]

theorem sv_mid_H3 {w x y z : S.Obj} {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y} {f₃ g₃ : S.Hom w x}
    (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) (t : S.Hom2 f₃ g₃) (P : SSet S) :
    SV (SH (spack u) (SH (spack v) (spack t))) (SV (SI (S.comp₁ f₁ (S.comp₁ f₂ f₃))) P) =
      SV (SH (spack u) (SH (spack v) (spack t))) P := by
  rw [← sva, sv_idR_H3]

theorem sv_mid_H3_assoc {w x y z : S.Obj} {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y} {f₃ g₃ : S.Hom w x}
    (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) (t : S.Hom2 f₃ g₃) (P : SSet S) :
    SV (SH (spack u) (SH (spack v) (spack t))) (SV (SI (S.comp₁ (S.comp₁ f₁ f₂) f₃)) P) =
      SV (SH (spack u) (SH (spack v) (spack t))) P := by
  rw [S.assoc₁]; exact sv_mid_H3 u v t P

theorem sv_idL_eq {x y : S.Obj} {f g : S.Hom x y} (h : f = g) (u : S.Hom2 f g) (P : SSet S) :
    SV (SI f) (SV (spack u) P) = SV (spack u) P := by cases h; exact sv_idL_spack_V u P

theorem sv_mid_H_assoc {w x y z : S.Obj} {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y} {h : S.Hom w x}
    (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) (P : SSet S) :
    SV (SH (spack u) (SH (spack v) (SI h))) (SV (SI (S.comp₁ (S.comp₁ f₁ f₂) h)) P) =
      SV (SH (spack u) (SH (spack v) (SI h))) P :=
  sv_mid_H3_assoc u v (S.id₂ h) P

theorem sv_idR_H_assoc {w x y z : S.Obj} {f₁ g₁ : S.Hom y z} {a : S.Hom x y} {b : S.Hom w x}
    {g₂ : S.Hom w y} (u : S.Hom2 f₁ g₁) (v : S.Hom2 (S.comp₁ a b) g₂) :
    SV (SH (spack u) (spack v)) (SI (S.comp₁ (S.comp₁ f₁ a) b)) = SH (spack u) (spack v) := by
  rw [S.assoc₁]; exact sv_idR_H u v

theorem sv_mid_H_assocR {w x y z : S.Obj} {f₁ g₁ : S.Hom y z} {a : S.Hom x y} {b : S.Hom w x}
    {g₂ : S.Hom w y} (u : S.Hom2 f₁ g₁) (v : S.Hom2 (S.comp₁ a b) g₂) (P : SSet S) :
    SV (SH (spack u) (spack v)) (SV (SI (S.comp₁ (S.comp₁ f₁ a) b)) P) =
      SV (SH (spack u) (spack v)) P := by
  rw [← sva, sv_idR_H_assoc]

theorem sv_idL_H_assocL {w x y z : S.Obj} {a : S.Hom y z} {b : S.Hom x y} {f₁ : S.Hom x z}
    {f₂ g₂ : S.Hom w x} (u : S.Hom2 f₁ (S.comp₁ a b)) (v : S.Hom2 f₂ g₂) :
    SV (SI (S.comp₁ a (S.comp₁ b g₂))) (SH (spack u) (spack v)) = SH (spack u) (spack v) := by
  rw [← S.assoc₁]; exact sv_idL_H u v

theorem sv_idL_H_assocL_V {w x y z : S.Obj} {a : S.Hom y z} {b : S.Hom x y} {f₁ : S.Hom x z}
    {f₂ g₂ : S.Hom w x} (u : S.Hom2 f₁ (S.comp₁ a b)) (v : S.Hom2 f₂ g₂) (P : SSet S) :
    SV (SI (S.comp₁ a (S.comp₁ b g₂))) (SV (SH (spack u) (spack v)) P) =
      SV (SH (spack u) (spack v)) P := by
  rw [← sva, sv_idL_H_assocL]

theorem sv_idL_H3_assoc_V {w x y z : S.Obj} {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y} {f₃ g₃ : S.Hom w x}
    (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) (t : S.Hom2 f₃ g₃) (P : SSet S) :
    SV (SI (S.comp₁ (S.comp₁ g₁ g₂) g₃)) (SV (SH (spack u) (SH (spack v) (spack t))) P) =
      SV (SH (spack u) (SH (spack v) (spack t))) P := by
  rw [← sva, sv_idL_H3_assoc]

theorem spack_id {x y : S.Obj} (f : S.Hom x y) : spack (S.id₂ f) = SI f := rfl

theorem sh_vcomp_l_H {w x y z : S.Obj} (u₀ : S.Hom y z)
    {f₁ g₁ : S.Hom x y} {f₂ g₂ : S.Hom w x} {h : S.Hom w y}
    (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) (t : S.Hom2 h (S.comp₁ f₁ f₂)) :
    SH (SI u₀) (SV (SH (spack u) (spack v)) (spack t)) =
      SV (SH (SI u₀) (SH (spack u) (spack v))) (SH (SI u₀) (spack t)) := by
  rw [← sph, sh_vcomp_l, sph]

theorem sh_vcomp_l_H2 {w x y z : S.Obj} (u₀ : S.Hom y z)
    {f₁ g₁ : S.Hom x y} {f₂ g₂ : S.Hom w x} {h : S.Hom w y}
    (t : S.Hom2 (S.comp₁ g₁ g₂) h) (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) :
    SH (SI u₀) (SV (spack t) (SH (spack u) (spack v))) =
      SV (SH (SI u₀) (spack t)) (SH (SI u₀) (SH (spack u) (spack v))) := by
  rw [← sph, sh_vcomp_l, sph]

theorem sh_vcomp_l_HH {w x y z : S.Obj} (u₀ : S.Hom y z)
    {f₁ g₁ h₁ : S.Hom x y} {f₂ g₂ h₂ : S.Hom w x}
    (u₁ : S.Hom2 g₁ h₁) (v₁ : S.Hom2 g₂ h₂) (u₂ : S.Hom2 f₁ g₁) (v₂ : S.Hom2 f₂ g₂) :
    SH (SI u₀) (SV (SH (spack u₁) (spack v₁)) (SH (spack u₂) (spack v₂))) =
      SV (SH (SI u₀) (SH (spack u₁) (spack v₁))) (SH (SI u₀) (SH (spack u₂) (spack v₂))) := by
  rw [← sph, ← sph, sh_vcomp_l, sph, sph]

theorem sh_vcomp_r_H {w x y z : S.Obj}
    {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y} {h : S.Hom x z}
    (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) (t : S.Hom2 h (S.comp₁ f₁ f₂)) (u₀ : S.Hom w x) :
    SH (SV (SH (spack u) (spack v)) (spack t)) (SI u₀) =
      SV (SH (SH (spack u) (spack v)) (SI u₀)) (SH (spack t) (SI u₀)) := by
  rw [← sph, sh_vcomp_r, sph]

theorem sh_vcomp_r_H2 {w x y z : S.Obj}
    {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y} {h : S.Hom x z}
    (t : S.Hom2 (S.comp₁ g₁ g₂) h) (u : S.Hom2 f₁ g₁) (v : S.Hom2 f₂ g₂) (u₀ : S.Hom w x) :
    SH (SV (spack t) (SH (spack u) (spack v))) (SI u₀) =
      SV (SH (spack t) (SI u₀)) (SH (SH (spack u) (spack v)) (SI u₀)) := by
  rw [← sph, sh_vcomp_r, sph]

theorem sh_vcomp_r_HH {w x y z : S.Obj}
    {f₁ g₁ h₁ : S.Hom y z} {f₂ g₂ h₂ : S.Hom x y}
    (u₁ : S.Hom2 g₁ h₁) (v₁ : S.Hom2 g₂ h₂) (u₂ : S.Hom2 f₁ g₁) (v₂ : S.Hom2 f₂ g₂) (u₀ : S.Hom w x) :
    SH (SV (SH (spack u₁) (spack v₁)) (SH (spack u₂) (spack v₂))) (SI u₀) =
      SV (SH (SH (spack u₁) (spack v₁)) (SI u₀)) (SH (SH (spack u₂) (spack v₂)) (SI u₀)) := by
  rw [← sph, ← sph, sh_vcomp_r, sph, sph]

theorem sh_vcomp_r_HH_eq {w x y y' z : S.Obj}
    {f₁ g₁ : S.Hom y z} {f₂ g₂ : S.Hom x y}
    {f₃ g₃ : S.Hom y' z} {f₄ g₄ : S.Hom x y'}
    (he : S.comp₁ g₃ g₄ = S.comp₁ f₁ f₂)
    (u₁ : S.Hom2 f₁ g₁) (v₁ : S.Hom2 f₂ g₂) (u₂ : S.Hom2 f₃ g₃) (v₂ : S.Hom2 f₄ g₄)
    (u₀ : S.Hom w x) :
    SH (SV (SH (spack u₁) (spack v₁)) (SH (spack u₂) (spack v₂))) (SI u₀) =
      SV (SH (SH (spack u₁) (spack v₁)) (SI u₀)) (SH (SH (spack u₂) (spack v₂)) (SI u₀)) := by
  rw [← sph, ← sph]
  have aux : ∀ {a b c d : S.Hom x z} (h : c = b) (p : S.Hom2 b d) (q : S.Hom2 a c),
      SH (SV (spack p) (spack q)) (SI u₀) = SV (SH (spack p) (SI u₀)) (SH (spack q) (SI u₀)) := by
    intro _ _ _ _ h p q; subst h; exact sh_vcomp_r p q u₀
  exact aux he (S.hcomp u₁ v₁) (S.hcomp u₂ v₂)

theorem sh_vcomp_l_HH_eq {w x y y' z : S.Obj} (u₀ : S.Hom y' z)
    {f₁ g₁ : S.Hom y y'} {f₂ g₂ : S.Hom w y}
    {f₃ g₃ : S.Hom x y'} {f₄ g₄ : S.Hom w x}
    (he : S.comp₁ g₃ g₄ = S.comp₁ f₁ f₂)
    (u₁ : S.Hom2 f₁ g₁) (v₁ : S.Hom2 f₂ g₂) (u₂ : S.Hom2 f₃ g₃) (v₂ : S.Hom2 f₄ g₄) :
    SH (SI u₀) (SV (SH (spack u₁) (spack v₁)) (SH (spack u₂) (spack v₂))) =
      SV (SH (SI u₀) (SH (spack u₁) (spack v₁))) (SH (SI u₀) (SH (spack u₂) (spack v₂))) := by
  rw [← sph, ← sph]
  have aux : ∀ {a b c d : S.Hom w y'} (h : c = b) (p : S.Hom2 b d) (q : S.Hom2 a c),
      SH (SI u₀) (SV (spack p) (spack q)) = SV (SH (SI u₀) (spack p)) (SH (SI u₀) (spack q)) := by
    intro _ _ _ _ h p q; subst h; exact sh_vcomp_l u₀ p q
  exact aux he (S.hcomp u₁ v₁) (S.hcomp u₂ v₂)

theorem sv_idL_I {x y : S.Obj} (f : S.Hom x y) : SV (SI f) (SI f) = SI f := sv_idL (S.id₂ f)

end SPack

section Strict2CatMods
variable {B : Bicategory} {S : Strict2Cat}

def modWhiskerLTrans {F G H : Pseudofunctor B (Bicategory.ofStrict2Cat S)}
    (φ : PseudonaturalTrans G H) {θ η : PseudonaturalTrans F G}
    (m : InvertibleModification θ η) :
    InvertibleModification (φ.vcomp θ) (φ.vcomp η) where
  hom := {
    app := fun a => S.hcomp (S.id₂ (φ.app a)) (m.hom.app a)
    naturality := fun {a b} f => by
      apply sinj (S := S)
      have hm := congrArg (spack (S := S)) (m.hom.naturality f)
      dsimp only [PseudonaturalTrans.vcomp, Bicategory.ofStrict2Cat] at hm ⊢
      simp only [spv, sph, spack_eq, spack_id, sva, sha, sv_idL_H, sv_idL_H_V,
        sv_idR_H_assoc] at hm ⊢
      rw [← sva (SH (SI (H.mapHom f)) _), ← sha, shh, sh_interchange (φ.natHom f) (m.hom.app a), sva]
      rw [← shh, sha, ← sh_vcomp_l_H, hm, sh_vcomp_l_H2]
  }
  inv := {
    app := fun a => S.hcomp (S.id₂ (φ.app a)) (m.inv.app a)
    naturality := fun {a b} f => by
      apply sinj (S := S)
      have hm := congrArg (spack (S := S)) (m.inv.naturality f)
      dsimp only [PseudonaturalTrans.vcomp, Bicategory.ofStrict2Cat] at hm ⊢
      simp only [spv, sph, spack_eq, spack_id, sva, sha, sv_idL_H, sv_idL_H_V,
        sv_idR_H_assoc] at hm ⊢
      rw [← sva (SH (SI (H.mapHom f)) _), ← sha, shh, sh_interchange (φ.natHom f) (m.inv.app a), sva]
      rw [← shh, sha, ← sh_vcomp_l_H, hm, sh_vcomp_l_H2]
  }
  inv_hom := fun a => (S.interchange _ _ _ _).trans (by
    rw [S.id_vcomp, show S.vcomp (m.inv.app a) (m.hom.app a) = S.id₂ _ from m.inv_hom a, S.hcomp_id]; rfl)
  hom_inv := fun a => (S.interchange _ _ _ _).trans (by
    rw [S.id_vcomp, show S.vcomp (m.hom.app a) (m.inv.app a) = S.id₂ _ from m.hom_inv a, S.hcomp_id]; rfl)

def modWhiskerRTrans {F G H : Pseudofunctor B (Bicategory.ofStrict2Cat S)}
    {θ η : PseudonaturalTrans G H} (m : InvertibleModification θ η)
    (ψ : PseudonaturalTrans F G) :
    InvertibleModification (θ.vcomp ψ) (η.vcomp ψ) where
  hom := {
    app := fun a => S.hcomp (m.hom.app a) (S.id₂ (ψ.app a))
    naturality := fun {a b} f => by
      apply sinj (S := S)
      have hm := congrArg (spack (S := S)) (m.hom.naturality f)
      dsimp only [PseudonaturalTrans.vcomp, Bicategory.ofStrict2Cat] at hm ⊢
      simp only [spv, sph, spack_eq, spack_id, sva, sha, sv_idL_H, sv_idL_H_V,
        sv_idR_H_assoc] at hm ⊢
      rw [← sva (SH (SI (H.mapHom f)) _), ← sha]
      erw [← sh_vcomp_r_H, hm, sh_vcomp_r_H2, sva, sha]
      rw [spack_id, shh, shh, ← sh_interchange (m.hom.app b) (ψ.natHom f)]
  }
  inv := {
    app := fun a => S.hcomp (m.inv.app a) (S.id₂ (ψ.app a))
    naturality := fun {a b} f => by
      apply sinj (S := S)
      have hm := congrArg (spack (S := S)) (m.inv.naturality f)
      dsimp only [PseudonaturalTrans.vcomp, Bicategory.ofStrict2Cat] at hm ⊢
      simp only [spv, sph, spack_eq, spack_id, sva, sha, sv_idL_H, sv_idL_H_V,
        sv_idR_H_assoc] at hm ⊢
      rw [← sva (SH (SI (H.mapHom f)) _), ← sha]
      erw [← sh_vcomp_r_H, hm, sh_vcomp_r_H2, sva, sha]
      rw [spack_id, shh, shh, ← sh_interchange (m.inv.app b) (ψ.natHom f)]
  }
  inv_hom := fun a => (S.interchange _ _ _ _).trans (by
    rw [show S.vcomp (m.inv.app a) (m.hom.app a) = S.id₂ _ from m.inv_hom a, S.id_vcomp, S.hcomp_id]; rfl)
  hom_inv := fun a => (S.interchange _ _ _ _).trans (by
    rw [show S.vcomp (m.hom.app a) (m.inv.app a) = S.id₂ _ from m.hom_inv a, S.id_vcomp, S.hcomp_id]; rfl)

/-- Associator modification in a strict 2-category target. -/
def modAssoc {F G H K : Pseudofunctor B (Bicategory.ofStrict2Cat S)}
    (φ : PseudonaturalTrans H K) (η : PseudonaturalTrans G H) (θ : PseudonaturalTrans F G) :
    InvertibleModification ((φ.vcomp η).vcomp θ) (φ.vcomp (η.vcomp θ)) where
  hom := {
    app := fun a => (Bicategory.ofStrict2Cat S).assocHom (φ.app a) (η.app a) (θ.app a)
    naturality := fun {a b} f => by
      apply sinj (S := S)
      dsimp only [PseudonaturalTrans.vcomp, Bicategory.ofStrict2Cat]
      simp only [spv, sph, spack_eq, spack_id, sva, shh, sv_idL_H, sv_idL_H_V, sv_idR_H_assoc]
      rw [← spack_id (η.app a), ← spack_id (φ.app b),
        sh_vcomp_r_HH_eq (S.assoc₁ (φ.app b) (H.mapHom f) (η.app a)).symm,
        ← spack_id (θ.app a), ← spack_id (η.app b),
        sh_vcomp_l_HH_eq _ (S.assoc₁ (η.app b) (G.mapHom f) (θ.app a)).symm]
      simp only [spack_id, sva, sha, shh, S.assoc₁]
      rw [← sva (SI (S.comp₁ (K.mapHom f) _)), sv_idL_I, ← S.assoc₁ (K.mapHom f), sv_idL_H_V]
      rw [sv_idL_I, ← sha (SI (φ.app b)) (SI (η.app b)), shh,
        ← S.assoc₁ (φ.app b) (η.app b), sv_idR_H]
      rw [← S.assoc₁ (H.mapHom f), sv_idL_H3_V]
  }
  inv := {
    app := fun a => (Bicategory.ofStrict2Cat S).assocInv (φ.app a) (η.app a) (θ.app a)
    naturality := fun {a b} f => by
      apply sinj (S := S)
      dsimp only [PseudonaturalTrans.vcomp, Bicategory.ofStrict2Cat]
      simp only [spv, sph, spack_eq, spack_id, sva, shh, sv_idL_H, sv_idL_H_V, sv_idR_H_assoc]
      rw [← spack_id (η.app a), ← spack_id (φ.app b),
        sh_vcomp_r_HH_eq (S.assoc₁ (φ.app b) (H.mapHom f) (η.app a)).symm,
        ← spack_id (θ.app a), ← spack_id (η.app b),
        sh_vcomp_l_HH_eq _ (S.assoc₁ (η.app b) (G.mapHom f) (θ.app a)).symm]
      simp only [spack_id, sva, sha, shh, S.assoc₁]
      rw [← S.assoc₁ (K.mapHom f), sv_idL_H_V,
        ← sha (SI (φ.app b)) (SI (η.app b)), shh,
        ← S.assoc₁ (φ.app b) (η.app b), sv_idR_H,
        ← S.assoc₁ (H.mapHom f), sv_idL_H3_V, sv_idL_H_V]
  }
  inv_hom := fun a => (Bicategory.ofStrict2Cat S).assoc_inv_hom (φ.app a) (η.app a) (θ.app a)
  hom_inv := fun a => (Bicategory.ofStrict2Cat S).assoc_hom_inv (φ.app a) (η.app a) (θ.app a)

/-- Left unitor modification in a strict 2-category target. -/
def modLeftUnitor {F G : Pseudofunctor B (Bicategory.ofStrict2Cat S)}
    (θ : PseudonaturalTrans F G) :
    InvertibleModification ((PseudonaturalTrans.id G).vcomp θ) θ where
  hom := {
    app := fun a => (Bicategory.ofStrict2Cat S).leftUnitorHom (θ.app a)
    naturality := fun {a b} f => by
      apply sinj (S := S)
      dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Bicategory.ofStrict2Cat]
      simp only [spv, sph, spack_eq, spack_id, S.id_comp₁, S.comp₁_id, shh,
        sh_idL, sv_idL, sv_idR]
  }
  inv := {
    app := fun a => (Bicategory.ofStrict2Cat S).leftUnitorInv (θ.app a)
    naturality := fun {a b} f => by
      apply sinj (S := S)
      dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Bicategory.ofStrict2Cat]
      simp only [spv, sph, spack_eq, spack_id, S.id_comp₁, S.comp₁_id, shh,
        sh_idL, sv_idL, sv_idR]
  }
  inv_hom := fun a => (Bicategory.ofStrict2Cat S).leftUnitor_inv_hom (θ.app a)
  hom_inv := fun a => (Bicategory.ofStrict2Cat S).leftUnitor_hom_inv (θ.app a)

/-- Right unitor modification in a strict 2-category target. -/
def modRightUnitor {F G : Pseudofunctor B (Bicategory.ofStrict2Cat S)}
    (θ : PseudonaturalTrans F G) :
    InvertibleModification (θ.vcomp (PseudonaturalTrans.id F)) θ where
  hom := {
    app := fun a => (Bicategory.ofStrict2Cat S).rightUnitorHom (θ.app a)
    naturality := fun {a b} f => by
      apply sinj (S := S)
      dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Bicategory.ofStrict2Cat]
      simp only [spv, sph, spack_eq, spack_id, S.id_comp₁, S.comp₁_id, shh,
        sh_idR, sv_idL, sv_idR]
  }
  inv := {
    app := fun a => (Bicategory.ofStrict2Cat S).rightUnitorInv (θ.app a)
    naturality := fun {a b} f => by
      apply sinj (S := S)
      dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Bicategory.ofStrict2Cat]
      simp only [spv, sph, spack_eq, spack_id, S.id_comp₁, S.comp₁_id, shh,
        sh_idR, sv_idL, sv_idR]
  }
  inv_hom := fun a => (Bicategory.ofStrict2Cat S).rightUnitor_inv_hom (θ.app a)
  hom_inv := fun a => (Bicategory.ofStrict2Cat S).rightUnitor_hom_inv (θ.app a)

private theorem modInterchange_inv_nat {D : Bicategory}
    {F G : Pseudofunctor B (Bicategory.ofStrict2Cat S)}
    {K L : Pseudofunctor D B}
    (r : PseudonaturalTrans F G) (σ : PseudonaturalTrans K L)
    {a b : D.Obj} (f : D.Hom a b) :
    (Bicategory.ofStrict2Cat S).vcomp
      ((Bicategory.ofStrict2Cat S).hcomp ((Bicategory.ofStrict2Cat S).id₂ ((G.comp L).mapHom f))
        (r.natHom (σ.app a)))
      (((r.whiskerR L).vcomp (post F σ)).natHom f) =
    (Bicategory.ofStrict2Cat S).vcomp
      (((post G σ).vcomp (r.whiskerR K)).natHom f)
      ((Bicategory.ofStrict2Cat S).hcomp (r.natHom (σ.app b))
        ((Bicategory.ofStrict2Cat S).id₂ ((F.comp K).mapHom f))) := by
  apply sinj (S := S)
  have hcomp1 := congrArg (spack (S := S)) (r.nat_comp (L.mapHom f) (σ.app a))
  have hcomp2 := congrArg (spack (S := S)) (r.nat_comp (σ.app b) (K.mapHom f))
  have hnat := congrArg (spack (S := S)) (r.nat_naturality (σ.natHom f))
  dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.whiskerR, Pseudofunctor.comp,
    post, face, chain, send, flip, comp, Bicategory.ofStrict2Cat] at hcomp1 hcomp2 hnat ⊢
  simp only [spv, sph, spack_eq, spack_id, sva, sv_idL_H, sv_idL_H_V, sv_idR_H_assoc] at hcomp1 hcomp2 hnat ⊢
  -- Cancel `G.mapCompHom` / `G.mapCompInv` and `F.mapCompInv` / `F.mapCompHom`:
  have hG1 : SV (spack (G.mapCompInv (L.mapHom f) (σ.app a)))
      (spack (G.mapCompHom (L.mapHom f) (σ.app a))) =
      SI (S.comp₁ (G.mapHom (L.mapHom f)) (G.mapHom (σ.app a))) := by
    rw [← spv]; exact congrArg (spack (S := S)) (G.mapComp_inv_hom _ _)
  have hG2 : SV (spack (G.mapCompInv (σ.app b) (K.mapHom f)))
      (spack (G.mapCompHom (σ.app b) (K.mapHom f))) =
      SI (S.comp₁ (G.mapHom (σ.app b)) (G.mapHom (K.mapHom f))) := by
    rw [← spv]; exact congrArg (spack (S := S)) (G.mapComp_inv_hom _ _)
  have hF1 : SV (spack (F.mapCompInv (L.mapHom f) (σ.app a)))
      (spack (F.mapCompHom (L.mapHom f) (σ.app a))) =
      SI (S.comp₁ (F.mapHom (L.mapHom f)) (F.mapHom (σ.app a))) := by
    rw [← spv]; exact congrArg (spack (S := S)) (F.mapComp_inv_hom _ _)
  have hmid1 : SV (SH (SI (G.mapHom (L.mapHom f))) (spack (r.natHom (σ.app a))))
      (SH (spack (r.natHom (L.mapHom f))) (SI (F.mapHom (σ.app a)))) =
      SV (SH (spack (G.mapCompInv (L.mapHom f) (σ.app a))) (SI (r.app (K.mapObj a))))
        (SV (spack (r.natHom (B.comp₁ (L.mapHom f) (σ.app a))))
          (SH (SI (r.app (L.mapObj b))) (spack (F.mapCompHom (L.mapHom f) (σ.app a))))) := by
    rw [← S.assoc₁ (r.app (L.mapObj b)), sv_idR_H] at hcomp1
    rw [hcomp1, ← sva (SH (spack (G.mapCompInv _ _)) _), ← sh_vcomp_r, hG1, shh,
      S.assoc₁, sv_idL_H_V]
  have hmid2 : SV (SH (SI (G.mapHom (σ.app b))) (spack (r.natHom (K.mapHom f))))
      (SH (spack (r.natHom (σ.app b))) (SI (F.mapHom (K.mapHom f)))) =
      SV (SH (spack (G.mapCompInv (σ.app b) (K.mapHom f))) (SI (r.app (K.mapObj a))))
        (SV (spack (r.natHom (B.comp₁ (σ.app b) (K.mapHom f))))
          (SH (SI (r.app (L.mapObj b))) (spack (F.mapCompHom (σ.app b) (K.mapHom f))))) := by
    rw [← S.assoc₁ (r.app (L.mapObj b)), sv_idR_H] at hcomp2
    rw [hcomp2, ← sva (SH (spack (G.mapCompInv _ _)) _), ← sh_vcomp_r, hG2, shh,
      S.assoc₁, sv_idL_H_V]
  rw [← sva (SH (SI (G.mapHom (L.mapHom f))) _), hmid1]
  simp only [sva]
  rw [← spv (F.mapHom2 (σ.natHom f)), sh_vcomp_l, spv, sh_vcomp_l]
  rw [← spv (G.mapHom2 (σ.natHom f)), sh_vcomp_r, spv, sh_vcomp_r]
  simp only [sva, sv_mid_H, sv_idR_H_assoc]
  have hF_cancel : SV (spack (F.mapCompHom (L.mapHom f) (σ.app a)))
      (spack (F.mapCompInv (L.mapHom f) (σ.app a))) =
      SI (F.mapHom (B.comp₁ (L.mapHom f) (σ.app a))) := by
    rw [← spv]; exact congrArg (spack (S := S)) (F.mapComp_hom_inv _ _)
  rw [← sva (SH (SI (r.app (L.mapObj b))) (spack (F.mapCompHom _ _))),
    ← sh_vcomp_l, hF_cancel, shh, sv_idL_H_V]
  rw [← sva (spack (r.natHom (B.comp₁ (L.mapHom f) (σ.app a)))), ← hnat]
  simp only [sva]
  rw [hmid2]
  have hG_cancel : SV (spack (G.mapCompHom (σ.app b) (K.mapHom f)))
      (spack (G.mapCompInv (σ.app b) (K.mapHom f))) =
      SI (G.mapHom (B.comp₁ (σ.app b) (K.mapHom f))) := by
    rw [← spv]; exact congrArg (spack (S := S)) (G.mapComp_hom_inv _ _)
  rw [← sva (SH (spack (G.mapCompHom (σ.app b) (K.mapHom f))) _),
    ← sh_vcomp_r, hG_cancel, shh, sv_idL_spack_V, sv_idL_H_V]

private theorem conj_nat {C : Bicategory} {x y z w : C.Obj}
    {g₁ g₂ : C.Hom y z} {f₁ f₂ : C.Hom x w}
    {p₁ : C.Hom w z} {p₂ : C.Hom x y}
    {u : C.Hom2 g₁ g₂} {uInv : C.Hom2 g₂ g₁}
    {v : C.Hom2 f₁ f₂} {vInv : C.Hom2 f₂ f₁}
    (hu : C.vcomp u uInv = C.id₂ g₂) (hv : C.vcomp vInv v = C.id₂ f₁)
    {a : C.Hom2 (C.comp₁ g₁ p₂) (C.comp₁ p₁ f₁)}
    {b : C.Hom2 (C.comp₁ g₂ p₂) (C.comp₁ p₁ f₂)}
    (h : C.vcomp (C.hcomp (C.id₂ p₁) v) a = C.vcomp b (C.hcomp u (C.id₂ p₂))) :
    C.vcomp (C.hcomp (C.id₂ p₁) vInv) b = C.vcomp a (C.hcomp uInv (C.id₂ p₂)) := by
  have h1 := congrArg (fun t => C.vcomp (C.hcomp (C.id₂ p₁) vInv)
    (C.vcomp t (C.hcomp uInv (C.id₂ p₂)))) h
  simp only [C.vcomp_assoc] at h1
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ p₁) vInv), C.interchange, C.id_vcomp, hv,
    C.hcomp_id, C.id_vcomp] at h1
  rw [C.interchange, hu, C.id_vcomp, C.hcomp_id, C.vcomp_id] at h1
  exact h1.symm

/-- Pseudonatural interchange modification in a strict 2-category target:
for `r : F ⇒ G` (with `F, G : B → SC`) and `σ : K ⇒ L` (with `K, L : D → B`),
`(post G σ) • (r ⋆ K) ≅ (r ⋆ L) • (post F σ)` with component `r.natInv (σ.app a)`. -/
def modInterchange {D : Bicategory}
    {F G : Pseudofunctor B (Bicategory.ofStrict2Cat S)}
    {K L : Pseudofunctor D B}
    (r : PseudonaturalTrans F G) (σ : PseudonaturalTrans K L) :
    InvertibleModification
      ((post G σ).vcomp (r.whiskerR K))
      ((r.whiskerR L).vcomp (post F σ)) where
  hom := {
    app := fun a => r.natInv (σ.app a)
    naturality := fun {a b} f =>
      conj_nat (C := Bicategory.ofStrict2Cat S) (r.nat_hom_inv (σ.app b)) (r.nat_inv_hom (σ.app a))
        (modInterchange_inv_nat r σ f)
  }
  inv := {
    app := fun a => r.natHom (σ.app a)
    naturality := fun f => modInterchange_inv_nat r σ f
  }
  inv_hom := fun a => r.nat_hom_inv (σ.app a)
  hom_inv := fun a => r.nat_inv_hom (σ.app a)

end Strict2CatMods

/-! ## Application to `conjugate`: counit braiding modification -/
section CounitMod
variable {B : Bicategory} {S : Strict2Cat}
    (T : Bin B)
    (K : Bin (Bicategory.ofStrict2Cat S))
    (E : Biequivalence B (Bicategory.ofStrict2Cat S))
    (χ : Compare T K E.toFun)
    (r : Crossing T)

private abbrev dMap :=
  join (S := S) (capAdj K E).symm (pre χ (E.invFun.prod E.invFun))

/-- The counit-based braiding comparison is an `InvertibleModification`:
`swapped d.toFun • (conjugate T K E χ r).toFun ≅ (post E.toFun r ⋆ (G × G)) • d.toFun`. -/
def counitMod :
    InvertibleModification
      ((swapped (dMap T K E χ).toFun).vcomp (conjugate (S := S) T K E χ r).toFun)
      (((post E.toFun r.toFun).whiskerR (E.invFun.prod E.invFun)).vcomp (dMap T K E χ).toFun) :=
  let d := dMap T K E χ
  let p := (post E.toFun r.toFun).whiskerR (E.invFun.prod E.invFun)
  let m1 := modSymm (modAssoc (swapped d.toFun) (swapped d.invFun) (p.vcomp d.toFun))
  let m2 := modWhiskerRTrans (modSwapped d.counit) (p.vcomp d.toFun)
  let m3 := modLeftUnitor (p.vcomp d.toFun)
  modVcomp m3 (modVcomp m2 m1)

#print axioms modAssoc
#print axioms modLeftUnitor
#print axioms modRightUnitor
#print axioms modInterchange
#print axioms counitMod
end CounitMod

/-! ## Forward tensor comparison and full braiding comparison modification -/
section ForwardMod
variable {B : Bicategory} {S : Strict2Cat}

private theorem prod_comp_mapId {P : Pseudofunctor (B.prod B) (Bicategory.ofStrict2Cat S)}
    (E : Biequivalence B (Bicategory.ofStrict2Cat S)) (a : (B.prod B).Obj) :
    ((P.comp (E.invFun.prod E.invFun)).comp (E.toFun.prod E.toFun)).mapIdHom a =
    (P.comp ((E.invFun.comp E.toFun).prod (E.invFun.comp E.toFun))).mapIdHom a := by
  dsimp only [Pseudofunctor.comp, Pseudofunctor.prod, Bicategory.ofStrict2Cat]
  rw [← S.vcomp_assoc]
  exact congrArg (fun t => S.vcomp t _) (P.map_vcomp _ _).symm

private theorem prod_comp_mapComp {P : Pseudofunctor (B.prod B) (Bicategory.ofStrict2Cat S)}
    (E : Biequivalence B (Bicategory.ofStrict2Cat S))
    {a b c : (B.prod B).Obj} (g : (B.prod B).Hom b c) (f : (B.prod B).Hom a b) :
    ((P.comp (E.invFun.prod E.invFun)).comp (E.toFun.prod E.toFun)).mapCompHom g f =
    (P.comp ((E.invFun.comp E.toFun).prod (E.invFun.comp E.toFun))).mapCompHom g f := by
  dsimp only [Pseudofunctor.comp, Pseudofunctor.prod, Bicategory.ofStrict2Cat]
  rw [← S.vcomp_assoc]
  exact congrArg (fun t => S.vcomp t _) (P.map_vcomp _ _).symm

/-- Rebracketed unit-inverse step
`(P ∘ (E.invFun × E.invFun)) ∘ (E.toFun × E.toFun) ⇒ P` for any opaque `P`. -/
def unitBack (P : Pseudofunctor (B.prod B) (Bicategory.ofStrict2Cat S))
    (E : Biequivalence B (Bicategory.ofStrict2Cat S)) :
    PseudonaturalTrans
      ((P.comp (E.invFun.prod E.invFun)).comp (E.toFun.prod E.toFun)) P where
  app a := P.mapHom (E.unit.invFun.app a.1, E.unit.invFun.app a.2)
  natHom f := (post P (double E.unit.invFun)).natHom f
  natInv f := (post P (double E.unit.invFun)).natInv f
  nat_inv_hom f := (post P (double E.unit.invFun)).nat_inv_hom f
  nat_hom_inv f := (post P (double E.unit.invFun)).nat_hom_inv f
  nat_naturality u := (post P (double E.unit.invFun)).nat_naturality u
  nat_id a := by
    have h := (post P (double E.unit.invFun)).nat_id a
    rw [prod_comp_mapId (P := P) E a]
    have hid : (P.comp ((Pseudofunctor.id B).prod (Pseudofunctor.id B))).mapIdHom a = P.mapIdHom a := by
      dsimp only [Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Bicategory.ofStrict2Cat]
      erw [P.map_id₂, S.id_vcomp]
    erw [hid] at h
    exact h
  nat_comp g f := by
    have h := (post P (double E.unit.invFun)).nat_comp g f
    rw [prod_comp_mapComp (P := P) E g f]
    have hcomp : (P.comp ((Pseudofunctor.id B).prod (Pseudofunctor.id B))).mapCompHom g f = P.mapCompHom g f := by
      dsimp only [Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Bicategory.ofStrict2Cat]
      erw [P.map_id₂, S.id_vcomp]
    erw [hcomp] at h
    exact h

def unitBackAdj (P : Pseudofunctor (B.prod B) (Bicategory.ofStrict2Cat S))
    (E : Biequivalence B (Bicategory.ofStrict2Cat S)) :
    PseudonaturalAdjointEquiv
      ((P.comp (E.invFun.prod E.invFun)).comp (E.toFun.prod E.toFun)) P :=
  psNatAdjointEquivOfPointwise (unitBack P E)
    (fun a => mapAdj P (pair (point E.unit.symm a.1) (point E.unit.symm a.2)))

/-- Coherent forward tensor comparison `K ∘ (E.toFun × E.toFun) ≃ E.toFun ∘ T`
built from the counit-based `dMap` and `E.unit.symm`. -/
def forwardTensorMod (T : Bin B) (K : Bin (Bicategory.ofStrict2Cat S))
    (E : Biequivalence B (Bicategory.ofStrict2Cat S)) (χ : Compare T K E.toFun) :
    Compare T K E.toFun :=
  join (S := S) (pre (dMap T K E χ) (E.toFun.prod E.toFun)) (unitBackAdj (E.toFun.comp T) E)

/-- Pseudonatural interchange for `post E.toFun r.toFun` across `unitBack`:
`swapped (unitBack (E.toFun ∘ T) E) • ((post E.toFun r ⋆ (G × G)) ⋆ (F × F)) ≅ (post E.toFun r) • (unitBack (E.toFun ∘ T) E)`. -/
def unitInterchange (T : Bin B) (E : Biequivalence B (Bicategory.ofStrict2Cat S)) (r : Crossing T) :
    InvertibleModification
      ((swapped (unitBack (E.toFun.comp T) E)).vcomp
        (((post E.toFun r.toFun).whiskerR (E.invFun.prod E.invFun)).whiskerR (E.toFun.prod E.toFun)))
      ((post E.toFun r.toFun).vcomp (unitBack (E.toFun.comp T) E)) where
  hom := {
    app := fun a => (post E.toFun r.toFun).natInv
      (a := ((E.invFun.comp E.toFun).mapObj a.1, (E.invFun.comp E.toFun).mapObj a.2)) (b := a)
      (E.unit.invFun.app a.1, E.unit.invFun.app a.2)
    naturality := fun f =>
      (modInterchange (post E.toFun r.toFun) (double E.unit.invFun)).hom.naturality f
  }
  inv := {
    app := fun a => (post E.toFun r.toFun).natHom
      (a := ((E.invFun.comp E.toFun).mapObj a.1, (E.invFun.comp E.toFun).mapObj a.2)) (b := a)
      (E.unit.invFun.app a.1, E.unit.invFun.app a.2)
    naturality := fun f =>
      (modInterchange (post E.toFun r.toFun) (double E.unit.invFun)).inv.naturality f
  }
  inv_hom := fun a => (post E.toFun r.toFun).nat_hom_inv
    (a := ((E.invFun.comp E.toFun).mapObj a.1, (E.invFun.comp E.toFun).mapObj a.2)) (b := a)
    (E.unit.invFun.app a.1, E.unit.invFun.app a.2)
  hom_inv := fun a => (post E.toFun r.toFun).nat_inv_hom
    (a := ((E.invFun.comp E.toFun).mapObj a.1, (E.invFun.comp E.toFun).mapObj a.2)) (b := a)
    (E.unit.invFun.app a.1, E.unit.invFun.app a.2)

/-- Full braiding comparison `InvertibleModification` for `conjugate` with `forwardTensorMod`:
`(swapped χ') • (r₀ ⋆ (F × F)) ≅ (post F r) • χ'`. -/
def conjugateBraidMod (T : Bin B) (K : Bin (Bicategory.ofStrict2Cat S))
    (E : Biequivalence B (Bicategory.ofStrict2Cat S)) (χ : Compare T K E.toFun) (r : Crossing T) :
    InvertibleModification
      ((swapped (forwardTensorMod T K E χ).toFun).vcomp
        ((conjugate (S := S) T K E χ r).toFun.whiskerR (E.toFun.prod E.toFun)))
      ((post E.toFun r.toFun).vcomp (forwardTensorMod T K E χ).toFun) :=
  let dF := (dMap T K E χ).toFun.whiskerR (E.toFun.prod E.toFun)
  let rF := (conjugate (S := S) T K E χ r).toFun.whiskerR (E.toFun.prod E.toFun)
  let pF := ((post E.toFun r.toFun).whiskerR (E.invFun.prod E.invFun)).whiskerR (E.toFun.prod E.toFun)
  let uT := unitBack (E.toFun.comp T) E
  let uS := swapped (unitBack (E.toFun.comp T) E)
  let m1 := modAssoc uS (swapped dF) rF
  let m2 := modWhiskerLTrans uS (modWhiskerR (counitMod T K E χ r) (E.toFun.prod E.toFun))
  let m3 := modSymm (modAssoc uS pF dF)
  let m4 := modWhiskerRTrans (unitInterchange T E r) dF
  let m5 := modAssoc (post E.toFun r.toFun) uT dF
  modVcomp m5 (modVcomp m4 (modVcomp m3 (modVcomp m2 m1)))

/-- Braiding comparison `InvertibleModification` after unit normalization `normalIso`. -/
def normalizedBraidMod (T : Bin B) {M : GrayMonoid}
    (E : Biequivalence B M.homBicat)
    (χ : Compare T (tensor M) E.toFun)
    (r : Crossing T)
    (d : UnitTest M)
    (u : UnitCells (conjugate (S := M.hom2Cat) T (tensor M) E χ r)) :
    InvertibleModification
      ((swapped (forwardTensorMod T (tensor M) E χ).toFun).vcomp
        ((normal d (conjugate (S := M.hom2Cat) T (tensor M) E χ r) u).toFun.whiskerR (E.toFun.prod E.toFun)))
      ((post E.toFun r.toFun).vcomp (forwardTensorMod T (tensor M) E χ).toFun) :=
  let r₀ := conjugate (S := M.hom2Cat) T (tensor M) E χ r
  let mNorm := modWhiskerLTrans (swapped (forwardTensorMod T (tensor M) E χ).toFun)
    (modWhiskerR (modSymm (normalIso d r₀ u)) (E.toFun.prod E.toFun))
  modVcomp (conjugateBraidMod T (tensor M) E χ r) mNorm

/-- The GPS leg braiding comparison is an `InvertibleModification`! -/
def gpsBraidMod {T : GPSTricategory} {a : T.Obj} (u : WeakInput T a) :=
  normalizedBraidMod (loops T a) (M := strictPoint T a) (underlying u) (tensorComparison u)
    u.braid (gpsTest T a) (derivedUnits (gpsSplits u))

#print axioms forwardTensorMod
#print axioms conjugateBraidMod
#print axioms normalizedBraidMod
#print axioms gpsBraidMod
end ForwardMod

end TriDHTT.CransPowers.Adjoint.Transport.BraidMod
