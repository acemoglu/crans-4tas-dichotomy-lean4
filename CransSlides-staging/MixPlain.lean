import MixEval
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

variable {x y z : A.Obj} {a b c : A.Hom x y} {f g : A.Hom y z}

/-- A cell that only transports an equality of its boundary arrows. -/
def Plain (u : A.Hom2 a b) : Prop := ∃ h : a = b, u = A.eqToHom₂ h
theorem Plain.eq {u v : A.Hom2 a b} (p : Plain u) (q : Plain v) : u = v := by
  obtain ⟨h,rfl⟩ := p
  obtain ⟨_,rfl⟩ := q
  rfl
theorem plainId (a : A.Hom x y) : Plain (A.id₂ a) := ⟨rfl,rfl⟩
theorem plainEq (h : a = b) : Plain (A.eqToHom₂ h) := ⟨h,rfl⟩
theorem plainV {u : A.Hom2 b c} {v : A.Hom2 a b} (p : Plain u) (q : Plain v) :
    Plain (A.vcomp u v) := by
  obtain ⟨rfl,rfl⟩ := p
  obtain ⟨rfl,rfl⟩ := q
  exact ⟨rfl,A.hom2Cat.id_vcomp _⟩
theorem plainH {u : A.Hom2 f g} {v : A.Hom2 a b} (p : Plain u) (q : Plain v) :
    Plain (A.hcomp u v) := by
  obtain ⟨rfl,rfl⟩ := p
  obtain ⟨rfl,rfl⟩ := q
  exact ⟨rfl,A.hom2Cat.hcomp_id _ _⟩
theorem eraseL {u : A.Hom2 b c} (p : Plain u) (v : A.Hom2 a b) :
    pack (A.vcomp u v) = pack v := by obtain ⟨_,rfl⟩ := p; exact vl _ _
theorem eraseR (u : A.Hom2 b c) {v : A.Hom2 a b} (q : Plain v) :
    pack (A.vcomp u v) = pack u := by obtain ⟨_,rfl⟩ := q; exact vr _ _
theorem plainInv (p : IsoA A a b) (h : Plain (A := A) p.hom) :
    Plain (A := A) p.inv := by
  obtain ⟨e,r⟩ := h
  exact ⟨e.symm,inj (inverse p (isoA_eq A e) (congrArg (pack (A := A)) r))⟩
theorem plainOf {u : A.Hom2 a b} {d : A.Hom x y} (h : pack u = I d) : Plain u := by
  have k : I d (.of u) := h ▸ (show pack u (.of u) from rfl)
  change Box.of (A := A) u = Box.of (A.id₂ d) at k
  cases k
  exact plainId _

variable {i j k l : List A.Obj}
def Clean (v : Hom1 A j k) (u : Hom1 A i j) := Plain (A := A) (eval_comp A v u).hom

def lift (f : A.Hom (foldObj A i) (foldObj A j)) : Hom1 A i j :=
  .step (Braid.id j) f (id1 A i)
theorem value (f : A.Hom (foldObj A i) (foldObj A j)) : eval A (lift f) = f :=
  (A.hom2Cat.id_comp₁ _).trans (A.hom2Cat.comp₁_id _)

theorem cleanL (f : A.Hom (foldObj A j) (foldObj A k)) (u : Hom1 A i j) :
    Clean (lift f) u := by
  apply plainOf (d := A.comp₁ (evalB A (Braid.id k)) (A.comp₁ f (eval A u)))
  change mu A (.step _ _ _) u = _
  rw [mu_s,mu_left,hh,hh]

theorem cleanR (v : Hom1 A j k) (f : A.Hom (foldObj A i) (foldObj A j)) :
    Clean v (lift f) := by
  induction v with
  | pure b =>
    unfold lift
    apply plainOf (d := A.comp₁ (evalB A b) (A.comp₁ f (eval A (id1 A i))))
    change mu A (.pure _) (.step _ _ _) = _
    rw [mu_ps,rightUnit]
    erw [identity,Braid.comp_id,hh]
  | step b u r ih =>
    obtain ⟨e,t⟩ := ih
    apply plainOf (d := A.comp₁ (evalB A b) (A.comp₁ u (eval A (comp1 A r (lift f)))))
    change mu A (.step _ _ _) _ = _
    rw [mu_s]
    unfold mu
    rw [t]
    erw [identity,hh,hh]


theorem clearH {p p' : Hom1 A j k} {q q' : Hom1 A i j}
    (s : Clean p q) (t : Clean p' q') (u : A.Hom2 (eval A p) (eval A p'))
    (v : A.Hom2 (eval A q) (eval A q')) :
    pack (freeHcomp u v) = H (pack u) (pack v) := by
  unfold freeHcomp
  exact (eraseL (plainInv _ t) _).trans ((eraseR _ s).trans (ph u v))

theorem plainF {p p' : Hom1 A j k} {q q' : Hom1 A i j}
    {u : A.Hom2 (eval A p) (eval A p')} {v : A.Hom2 (eval A q) (eval A q')}
    (s : Clean p q) (t : Clean p' q') (r : Plain u) (w : Plain v) :
    Plain (freeHcomp u v) := plainV (plainInv _ t) (plainV (plainH r w) s)

theorem clean_pre (f : A.Hom (foldObj A k) (foldObj A l))
    (g : Hom1 A j k) (u : Hom1 A i j) (h : Clean g u) :
    Clean (comp1 A (lift f) g) u := by
  have h' : Clean (comp1 A (id1 A k) g) u := (id_comp1 A g).symm ▸ h
  obtain ⟨e,t⟩ := h'
  apply plainOf (d := A.comp₁ (evalB A (Braid.id l))
    (A.comp₁ f (eval A (comp1 A (comp1 A (id1 A k) g) u))))
  change mu A (.step (Braid.id l) f (comp1 A (id1 A k) g)) u = _
  rw [mu_s]
  unfold mu
  rw [t]
  erw [identity,hh,hh]

theorem clean_idL (p : Hom1 A i j) : Clean (id1 A j) p := plainOf (mu_left A p)
theorem clean_idR (p : Hom1 A i j) : Clean p (id1 A i) := plainOf (mu_right A p)

theorem clean_post (p : Hom1 A k l) (f : A.Hom (foldObj A j) (foldObj A k))
    (u : Hom1 A i j) : Clean p (comp1 A (lift f) u) := by
  change Clean p (.step (Braid.id k) f (comp1 A (id1 A j) u))
  rw [id_comp1]
  induction p with
  | pure b =>
    apply plainOf (d := A.comp₁ (evalB A b) (A.comp₁ f (eval A u)))
    change mu A (.pure _) (.step _ _ _) = _
    rw [mu_ps,rightUnit]
    erw [identity,Braid.comp_id,hh]
  | step b v r ih =>
    obtain ⟨e,t⟩ := ih
    apply plainOf (d := A.comp₁ (evalB A b) (A.comp₁ v (eval A (comp1 A r (.step (Braid.id k) f u)))))
    change mu A (.step _ _ _) _ = _
    rw [mu_s]
    unfold mu
    rw [t]
    erw [identity,hh,hh]


theorem clean_end (p : Hom1 A k l) (f : A.Hom (foldObj A j) (foldObj A k))
    (u : Hom1 A i j) : Clean (comp1 A p (lift f)) u := by
  induction p with
  | pure b =>
    change Clean (.step (b.comp (Braid.id k)) f (id1 A j)) u
    apply plainOf (d := A.comp₁ (evalB A (b.comp (Braid.id k))) (A.comp₁ f (eval A u)))
    change mu A (.step _ _ _) u = _
    rw [mu_s,mu_left,hh,hh]
  | step b v r ih =>
    obtain ⟨e,t⟩ := ih
    apply plainOf (d := A.comp₁ (evalB A b) (A.comp₁ v (eval A (comp1 A (comp1 A r (lift f)) u))))
    change mu A (.step b v (comp1 A r (lift f))) _ = _
    rw [mu_s]
    unfold mu
    rw [t]
    erw [identity,hh,hh]

theorem plainTransport {p q : Hom1 A i j} (e : p = q) :
    Plain (A := A) ((core A).eqToHom₂ e) := by cases e; exact plainId _

theorem plainB {p q : Hom1 A i j} (e : p = q) :
    Plain (A := A) ((strict A).eqToHom₂ e) := plainTransport e

#print axioms cleanL
#print axioms cleanR
#print axioms clean_end
#print axioms clean_post

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

