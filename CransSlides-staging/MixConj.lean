import MixAssoc
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

variable {x y : A.Obj} {a b c d e : A.Hom x y}

theorem inverse {i j : A.Obj} {f g : A.Hom i j}
    (p : IsoA A a b) (q : IsoA A f g) (k : pack (A := A) p.hom = pack q.hom) :
    pack (A := A) p.inv = pack q.inv := by
  have s : pack (A := A) q.hom (.of p.hom) := k ▸ (show pack (A := A) p.hom (.of p.hom) from rfl)
  obtain ⟨u,v,r,t⟩ := p
  obtain ⟨w,z,l,m⟩ := q
  change Box.of (A := A) u = Box.of w at s
  cases s
  have h : v = z := by
    rw [← A.hom2Cat.vcomp_id v,← m,← A.hom2Cat.vcomp_assoc,r,A.hom2Cat.id_vcomp]
  exact congrArg (pack (A := A)) h

def conj (p : IsoA A a b) (q : IsoA A c d) (u : A.Hom2 b d) : A.Hom2 a c :=
  A.vcomp q.inv (A.vcomp u p.hom)

theorem conj_comp (p : IsoA A a b) (q : IsoA A c d) {f : A.Hom x y}
    (r : IsoA A e f) (v : A.Hom2 d f) (u : A.Hom2 b d) :
    A.vcomp (conj q r v) (conj p q u) = conj p r (A.vcomp v u) := by
  change A.hom2Cat.vcomp (A.hom2Cat.vcomp r.inv (A.hom2Cat.vcomp v q.hom))
    (A.hom2Cat.vcomp q.inv (A.hom2Cat.vcomp u p.hom)) =
    A.hom2Cat.vcomp r.inv (A.hom2Cat.vcomp (A.hom2Cat.vcomp v u) p.hom)
  rw [A.hom2Cat.vcomp_assoc,A.hom2Cat.vcomp_assoc,← A.hom2Cat.vcomp_assoc q.hom,
    q.hom_inv,A.hom2Cat.id_vcomp,A.hom2Cat.vcomp_assoc]

theorem conj_id (p : IsoA A a b) :
    conj p p (A.id₂ b) = A.id₂ a := by
  change A.hom2Cat.vcomp p.inv (A.hom2Cat.vcomp (A.hom2Cat.id₂ b) p.hom) = _
  rw [A.hom2Cat.id_vcomp,p.inv_hom]


theorem conj_trans {f : A.Hom x y} (p : IsoA A a b) (q : IsoA A c d)
    (s : IsoA A b e) (t : IsoA A d f) (u : A.Hom2 e f) :
    conj p q (conj s t u) = conj (isoA_trans A p s) (isoA_trans A q t) u := by
  change A.hom2Cat.vcomp q.inv (A.hom2Cat.vcomp
    (A.hom2Cat.vcomp t.inv (A.hom2Cat.vcomp u s.hom)) p.hom) =
    A.hom2Cat.vcomp (A.hom2Cat.vcomp q.inv t.inv)
      (A.hom2Cat.vcomp u (A.hom2Cat.vcomp s.hom p.hom))
  simp only [A.hom2Cat.vcomp_assoc]

theorem conj_image (p : IsoA A a b) (q : IsoA A c d) (u : A.Hom2 b d) :
    pack (conj p q u) = V (pack q.inv) (V (pack u) (pack p.hom)) := by
  unfold conj
  rw [pv,pv]

variable {z : A.Obj}
theorem conjL {f g : A.Hom y z} (p : IsoA A a b) (q : IsoA A c d)
    (v : A.Hom2 f g) (u : A.Hom2 b d) :
    A.hcomp v (conj p q u) =
    conj (isoA_whiskerL₁ A f p) (isoA_whiskerL₁ A g q) (A.hcomp v u) := by
  change A.hom2Cat.hcomp v (A.hom2Cat.vcomp q.inv (A.hom2Cat.vcomp u p.hom)) =
    A.hom2Cat.vcomp (A.hom2Cat.hcomp (A.hom2Cat.id₂ g) q.inv)
     (A.hom2Cat.vcomp (A.hom2Cat.hcomp v u) (A.hom2Cat.hcomp (A.hom2Cat.id₂ f) p.hom))
  rw [A.hom2Cat.interchange,A.hom2Cat.interchange,A.hom2Cat.id_vcomp,A.hom2Cat.vcomp_id]

theorem conjR {f g : A.Hom z x} (p : IsoA A a b) (q : IsoA A c d)
    (v : A.Hom2 b d) (u : A.Hom2 f g) :
    A.hcomp (conj p q v) u =
    conj (isoA_whiskerR₁ A p f) (isoA_whiskerR₁ A q g) (A.hcomp v u) := by
  change A.hom2Cat.hcomp (A.hom2Cat.vcomp q.inv (A.hom2Cat.vcomp v p.hom)) u =
    A.hom2Cat.vcomp (A.hom2Cat.hcomp q.inv (A.hom2Cat.id₂ g))
     (A.hom2Cat.vcomp (A.hom2Cat.hcomp v u) (A.hom2Cat.hcomp p.hom (A.hom2Cat.id₂ f)))
  rw [A.hom2Cat.interchange,A.hom2Cat.interchange,A.hom2Cat.id_vcomp,A.hom2Cat.vcomp_id]

theorem trivial_conj (p : IsoA A a b) (q : IsoA A c d) (u : A.Hom2 b d)
    (hp : pack (A := A) p.hom = I b) (hq : pack (A := A) q.hom = I d) :
    pack (conj p q u) = pack u := by
  have iq : pack (A := A) q.inv = I d := inverse q (isoA_id A d) hq
  rw [conj_image,iq,hp,I,I,← pv u,← pv]
  exact (vl rfl _).trans (vr u rfl)

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

