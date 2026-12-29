import WeakGPS

/-! Recover the two single-variable slides from the cubical tensor.
The singleton representation forgets transports and reflects equality. -/
namespace TriDHTT.CransPowers.Adjoint.Transport.Raw
open Bridge
set_option autoImplicit false
inductive Box (A : GrayMonoid) : Type
  | of {x y : A.Obj} {f g : A.Hom x y} (t : A.Hom2 f g)

abbrev SetC (A : GrayMonoid) := Box A → Prop
variable {A : GrayMonoid}
def V (P Q : SetC A) : SetC A := fun z =>
  ∃ (x y : A.Obj) (f g h : A.Hom x y) (p : A.Hom2 g h) (q : A.Hom2 f g),
    P (.of p) ∧ Q (.of q) ∧ z = .of (A.vcomp p q)
def H (P Q : SetC A) : SetC A := fun z =>
  ∃ (x y w : A.Obj) (g h : A.Hom y w) (f k : A.Hom x y) (p : A.Hom2 g h) (q : A.Hom2 f k),
    P (.of p) ∧ Q (.of q) ∧ z = .of (A.hcomp p q)
def L (a : A.Obj) (P : SetC A) : SetC A := fun z =>
  ∃ (x y : A.Obj) (f g : A.Hom x y) (p : A.Hom2 f g),
    P (.of p) ∧ z = .of (A.whiskerL2 a p)

variable {x y z : A.Obj} {f g h : A.Hom x y}
def pack (t : A.Hom2 f g) : SetC A := fun z => z = .of t

theorem inj {u v : A.Hom2 f g} (e : pack u = pack v) : u = v := by
  have k : pack v (.of u) := e ▸ (show pack u (.of u) from rfl)
  change Box.of u = Box.of v at k
  cases k; rfl

theorem pv (u : A.Hom2 g h) (v : A.Hom2 f g) :
    pack (A.vcomp u v) = V (pack u) (pack v) := by
  funext b; apply propext; constructor
  · intro t; exact ⟨_,_,_,_,_,u,v,rfl,rfl,t⟩
  · rintro ⟨_,_,_,_,_,_,_,m,n,t⟩
    unfold pack at m n
    cases m; cases n; exact t

theorem ph {i j : A.Hom y z} (u : A.Hom2 i j) (v : A.Hom2 f g) :
    pack (A.hcomp u v) = H (pack u) (pack v) := by
  funext b; apply propext; constructor
  · intro t; exact ⟨_,_,_,_,_,_,_,u,v,rfl,rfl,t⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,m,n,t⟩
    unfold pack at m n
    cases m; cases n; exact t

theorem pl (a : A.Obj) (u : A.Hom2 f g) :
    pack (A.whiskerL2 a u) = L a (pack u) := by
  funext b; apply propext; constructor
  · intro t; exact ⟨_,_,_,_,u,rfl,t⟩
  · rintro ⟨_,_,_,_,_,m,t⟩
    unfold pack at m; cases m; exact t

theorem vl (e : g = h) (t : A.Hom2 f g) :
    pack (A.vcomp (A.eqToHom₂ e) t) = pack t := by
  cases e; exact congrArg (pack (A := A)) (A.hom2Cat.id_vcomp t)

theorem vr (t : A.Hom2 g h) (e : f = g) :
    pack (A.vcomp t (A.eqToHom₂ e)) = pack t := by
  cases e; exact congrArg (pack (A := A)) (A.hom2Cat.vcomp_id t)

theorem hl (e : y = z) (t : A.Hom2 f g) :
    pack (A.whiskerL₁ (A.eqToHom₁ e) t) = pack t := by
  cases e
  have k := congrArg (pack (A := A)) (A.hom2Cat.id_hcomp t)
  exact (vl _ _).symm.trans (k.trans (vr _ _))

theorem hr {z : A.Obj} (t : A.Hom2 f g) (e : z = x) :
    pack (A.whiskerR₁ t (A.eqToHom₁ e)) = pack t := by
  cases e
  have k := congrArg (pack (A := A)) (A.hom2Cat.hcomp_id_right t)
  exact (vl _ _).symm.trans (k.trans (vr _ _))

abbrev I (f : A.Hom x y) := pack (A.id₂ f)
theorem hh (u : A.Hom y z) (v : A.Hom x y) : H (I u) (I v) = I (A.comp₁ u v) := by
  exact (ph _ _).symm.trans (congrArg (pack (A := A)) (A.hom2Cat.hcomp_id u v))

theorem pre_id (u : A.Hom2 f g) : H (pack u) (I (A.id₁ x)) = pack u :=
  (ph _ _).symm.trans (hr u rfl)

theorem post_id (u : A.Hom2 f g) : H (I (A.id₁ y)) (pack u) = pack u :=
  (ph _ _).symm.trans (hl rfl u)

theorem pure {u : A.Hom2 f g} {p : A.Hom x y} (e : pack u = I p) :
    A.hom2Cat.IsEqToHom₂ u := by
  have k : I p (.of u) := e ▸ (show pack u (.of u) from rfl)
  change Box.of (A := A) u = Box.of (A.id₂ p) at k
  cases k
  exact ⟨rfl,rfl⟩

theorem skipL {u : A.Hom2 g h} {p : A.Hom x y} (e : pack u = I p) (v : A.Hom2 f g) :
    V (pack u) (pack v) = pack v := by
  obtain ⟨a,rfl⟩ := pure e
  exact (pv _ _).symm.trans (vl a v)

theorem skipR (v : A.Hom2 g h) {u : A.Hom2 f g} {p : A.Hom x y} (e : pack u = I p) :
    V (pack v) (pack u) = pack v := by
  obtain ⟨a,rfl⟩ := pure e
  exact (pv _ _).symm.trans (vr v a)

theorem castId (e : f = g) : pack (A.eqToHom₂ e) = I f := by cases e; rfl

def reframe {p q : A.Hom x y} (a : f = p) (b : g = q) (u : A.homBicat.Iso2 f g) :
    A.homBicat.Iso2 p q := by subst p; subst q; exact u
theorem reframe_image {p q : A.Hom x y} (a : f = p) (b : g = q) (u : A.homBicat.Iso2 f g) :
    pack (A := A) (reframe a b u).hom = pack u.hom := by subst p; subst q; rfl

variable (r : Crossing (tensor A)) {i j k : A.Obj}
abbrev R (x y : A.Obj) := r.toFun.app (x,y)
abbrev N (u : A.Hom x y) (v : A.Hom i j) :=
  r.toFun.natHom (a := (x,i)) (b := (y,j)) (u,v)

def slide (u : A.Hom x y) (v : A.Hom i j) :
    A.homBicat.Iso2 (A.comp₁ (R r y j) (A.G.interSrc u v))
      (A.comp₁ (A.G.interSrc v u) (R r x i)) :=
  ⟨N r u v,r.toFun.natInv (a := (x,i)) (b := (y,j)) (u,v),
    r.toFun.nat_inv_hom (a := (x,i)) (b := (y,j)) (u,v),
    r.toFun.nat_hom_inv (a := (x,i)) (b := (y,j)) (u,v)⟩

def m₁ (u : A.Hom x y) (i : A.Obj) :
    A.homBicat.Iso2 (A.comp₁ (R r y i) (A.whiskerR u i)) (A.comp₁ (A.whiskerL i u) (R r x i)) :=
  reframe (A := A) (congrArg (A.comp₁ _) (A.G.interSrc_id_right u i))
    (congrArg (fun t => A.comp₁ t _) (A.G.interSrc_id_left i u)) (slide r u (A.id₁ i))

def m₂ (x : A.Obj) (v : A.Hom i j) :
    A.homBicat.Iso2 (A.comp₁ (R r x j) (A.whiskerL x v)) (A.comp₁ (A.whiskerR v x) (R r x i)) :=
  reframe (A := A) (congrArg (A.comp₁ _) (A.G.interSrc_id_left x v))
    (congrArg (fun t => A.comp₁ t _) (A.G.interSrc_id_right v x)) (slide r (A.id₁ x) v)

theorem see₁ (u : A.Hom x y) (i : A.Obj) :
    pack (A := A) (m₁ r u i).hom = pack (N r u (A.id₁ i)) := reframe_image _ _ _
theorem see₂ (x : A.Obj) (v : A.Hom i j) :
    pack (A := A) (m₂ r x v).hom = pack (N r (A.id₁ x) v) := reframe_image _ _ _

abbrev D {p q : A.Hom i j} (a : A.Hom2 f g) (b : A.Hom2 p q) :=
  A.hcomp (A.whiskerR2 a j) (A.whiskerL2 x b)

theorem nat {p q : A.Hom i j} (a : A.Hom2 f g) (b : A.Hom2 p q) :
    V (H (pack (D b a)) (I (R r x i))) (pack (N r f p)) =
    V (pack (N r g q)) (H (I (R r y j)) (pack (D a b))) := by
  rw [← ph,← ph,← pv,← pv]
  exact congrArg (pack (A := A)) (r.toFun.nat_naturality (a := (x,i)) (b := (y,j))
    (f₁ := (f,p)) (f₂ := (g,q)) (a,b))

theorem dl (i : A.Obj) (a : A.Hom2 f g) :
    pack (D (A.id₂ (A.id₁ i)) a) = pack (A.whiskerL2 i a) := by
  unfold D
  have w : pack (A.whiskerR2 (A.id₂ (A.id₁ i)) y) = I (A.id₁ (A.tensor i y)) :=
    (congrArg (pack (A := A)) (A.G.whiskerR₃_id _ _)).trans
      (congrArg (I (A := A)) (A.G.whiskerR₂_id _ _))
  rw [ph,w]
  exact post_id _

theorem dr (i : A.Obj) (a : A.Hom2 f g) :
    pack (D a (A.id₂ (A.id₁ i))) = pack (A.whiskerR2 a i) := by
  unfold D
  have w : pack (A.whiskerL2 x (A.id₂ (A.id₁ i))) = I (A.id₁ (A.tensor x i)) :=
    (congrArg (pack (A := A)) (A.G.whiskerL₃_id _ _)).trans
      (congrArg (I (A := A)) (A.G.whiskerL₂_id _ _))
  rw [ph,w]
  exact pre_id _

theorem idle (x y : A.Obj) :
    pack (A := A) (N r (A.id₁ x) (A.id₁ y)) = I (R r x y) := by
  have h := r.toFun.nat_id (x,y)
  let b := A.G.compMap_id_eq x y
  let c := A.G.compMap_id_eq y x
  let t := R r x y
  change A.vcomp (A.hcomp (A.eqToHom₂ c) (A.id₂ t))
    (A.vcomp (A.eqToHom₂ (A.hom2Cat.id_comp₁ t).symm) (A.eqToHom₂ (A.hom2Cat.comp₁_id t))) =
    A.vcomp (N r (A.id₁ x) (A.id₁ y)) (A.hcomp (A.id₂ t) (A.eqToHom₂ b)) at h
  have k := congrArg (pack (A := A)) h
  have l : A.hcomp (A.eqToHom₂ c) (A.id₂ t) =
      A.eqToHom₂ (congrArg (fun p => A.comp₁ p t) c) :=
    A.hom2Cat.hcomp_eqToHom₂ c (Eq.refl t)
  have m : A.hcomp (A.id₂ t) (A.eqToHom₂ b) =
      A.eqToHom₂ (congrArg (A.comp₁ t) b) :=
    A.hom2Cat.hcomp_eqToHom₂ (Eq.refl t) b
  rw [l,m,vl,vl,vr,castId] at k
  exact k.symm.trans (congrArg (I (A := A)) (A.hom2Cat.comp₁_id t))

abbrev μ (p : A.Hom y z) (q : A.Hom x y) (u : A.Hom j k) (v : A.Hom i j) :=
  A.G.compMapCompInv p q u v

theorem mu_image (p : A.Hom y z) (q : A.Hom x y) (u : A.Hom j k) (v : A.Hom i j) :
    pack (A := A) (μ p q u v) =
    H (I (A.whiskerR p k)) (H (pack (A.inter q u)) (I (A.whiskerL x v))) := by
  unfold μ GrayCategory.compMapCompInv
  exact (vl _ _).trans ((vr _ _).trans ((ph _ _).trans (congrArg (H _) (ph _ _))))

theorem unitL (a : A.Obj) (u : A.Hom x y) :
    pack (A.inter (A.id₁ a) u) = I (A.whiskerL a u) := by
  have k := congrArg (pack (A := A)) (A.G.inter_id_left a u)
  refine (vl _ _).symm.trans (k.trans ?_)
  exact (castId _).trans (congrArg (I (A := A)) (A.G.interSrc_id_left a u))

theorem unitR (u : A.Hom x y) (a : A.Obj) :
    pack (A.inter u (A.id₁ a)) = I (A.whiskerR u a) := by
  have k := congrArg (pack (A := A)) (A.G.inter_id_right u a)
  refine (vl _ _).symm.trans (k.trans ?_)
  exact (castId _).trans (congrArg (I (A := A)) (A.G.interSrc_id_right u a))

theorem muL (p : A.Hom y z) (q : A.Hom x y) (u : A.Hom j k) (v : A.Hom i j)
    {d : A.Hom (A.tensor x j) (A.tensor y k)} (h : pack (A.inter q u) = I d) :
    pack (A := A) (μ p q u v) =
    I (A.comp₁ (A.whiskerR p k) (A.comp₁ d (A.whiskerL x v))) := by
  rw [mu_image,h,hh,hh]

theorem wr (i j : A.Obj) : A.whiskerR (A.id₁ i) j = A.id₁ (A.tensor i j) :=
  A.G.whiskerR₂_id i j
theorem wl (i j : A.Obj) : A.whiskerL i (A.id₁ j) = A.id₁ (A.tensor i j) :=
  A.G.whiskerL₂_id i j

theorem muCross (u : A.Hom x y) (v : A.Hom i j) :
    pack (A := A) (μ (A.id₁ y) u v (A.id₁ i)) = pack (A.inter u v) := by
  rw [mu_image,wr,wl,pre_id,post_id]

/-- Move both compositors to the opposite side by invertibility.
This form sees the forward Gray interchange in both variables. -/
theorem invertSquare {B : Bicategory} {a b c d : B.Obj}
    {g g' : B.Hom c d} {p : B.Hom a c} {q : B.Hom b d} {f f' : B.Hom a b}
    (s : B.Iso2 g g') (t : B.Iso2 f f')
    (m : B.Hom2 (B.comp₁ q f') (B.comp₁ g' p))
    (n : B.Hom2 (B.comp₁ q f) (B.comp₁ g p))
    (h : B.vcomp m (B.hcomp (B.id₂ q) t.hom) = B.vcomp (B.hcomp s.hom (B.id₂ p)) n) :
    B.vcomp (B.hcomp s.inv (B.id₂ p)) m = B.vcomp n (B.hcomp (B.id₂ q) t.inv) := by
  have e := congrArg (fun u => B.vcomp (B.hcomp s.inv (B.id₂ p))
    (B.vcomp u (B.hcomp (B.id₂ q) t.inv))) h
  rw [B.vcomp_assoc m,B.interchange,t.hom_inv,B.id_vcomp,B.hcomp_id,B.vcomp_id,
    B.vcomp_assoc,← B.vcomp_assoc (B.hcomp s.inv _),B.interchange,s.inv_hom,
    B.id_vcomp,B.hcomp_id,B.id_vcomp] at e
  exact e

theorem both {a b c d : SetC A} (h : a = b) (k : c = d) : V a c = V b d := by rw [h,k]

def body (p : A.Hom y z) (q : A.Hom x y) (u : A.Hom j k) (v : A.Hom i j) :
    A.Hom2 (A.comp₁ (R r z k) (A.comp₁ (A.G.interSrc p u) (A.G.interSrc q v)))
      (A.comp₁ (A.comp₁ (A.G.interSrc u p) (A.G.interSrc v q)) (R r x i)) :=
    A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
      (A.vcomp (A.whiskerL₁ (A.G.interSrc u p) (N r q v))
        (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _))
          (A.vcomp (A.whiskerR₁ (N r p u) (A.G.interSrc q v))
            (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm))))

theorem body_image (p : A.Hom y z) (q : A.Hom x y) (u : A.Hom j k) (v : A.Hom i j) :
    pack (body r p q u v) =
    V (H (I (A.G.interSrc u p)) (pack (N r q v)))
         (H (pack (N r p u)) (I (A.G.interSrc q v))) := by
  unfold body
  refine (vl _ _).trans ((pv _ _).trans ?_)
  exact both (ph _ _) ((vl _ _).trans ((vr _ _).trans (ph _ _)))


theorem paste (p : A.Hom y z) (q : A.Hom x y) (u : A.Hom j k) (v : A.Hom i j) :
    V (H (pack (μ u v p q)) (I (R r x i))) (pack (N r (A.comp₁ p q) (A.comp₁ u v))) =
    V (pack (body r p q u v))
      (H (I (R r z k)) (pack (μ p q u v))) := by
  let F := tensor A
  let G := swap F
  let a : (A.homBicat.prod A.homBicat).Obj := (x,i)
  let b : (A.homBicat.prod A.homBicat).Obj := (y,j)
  let c : (A.homBicat.prod A.homBicat).Obj := (z,k)
  let l : (A.homBicat.prod A.homBicat).Hom a b := (q,v)
  let m : (A.homBicat.prod A.homBicat).Hom b c := (p,u)
  have h := invertSquare (B := A.homBicat) (p := R r x i) (q := R r z k)
    (comp G m l) (comp F m l) _ _ (r.toFun.nat_comp m l)
  refine ((pv _ _).trans (congrArg (fun w => V w _) (ph _ _))).symm.trans
    ((congrArg (pack (A := A)) h).trans ((pv _ _).trans ?_))
  exact congrArg (V _) (ph _ _)

theorem lclean {a b c : A.Obj} {m n d : A.Hom b c} (f : A.Hom a b)
    {u : A.Hom2 m n} (h : pack u = I d) {g : A.Hom a c} (v : A.Hom2 g (A.comp₁ m f)) :
    V (H (pack u) (I f)) (pack v) = pack v := by
  rw [← ph]
  exact skipL ((ph _ _).trans ((congrArg (fun t => H t (I f)) h).trans (hh _ _))) v

theorem rclean {a b c : A.Obj} {m n d : A.Hom a b} (f : A.Hom b c)
    {u : A.Hom2 m n} (h : pack u = I d) {g : A.Hom a c} (v : A.Hom2 (A.comp₁ f n) g) :
    V (pack v) (H (I f) (pack u)) = pack v := by
  rw [← ph]
  exact skipR v ((ph _ _).trans ((congrArg (H (I f)) h).trans (hh _ _)))

theorem idL (p : A.Hom x y) : A.comp₁ (A.id₁ y) p = p := A.hom2Cat.id_comp₁ p
theorem idR (p : A.Hom x y) : A.comp₁ p (A.id₁ x) = p := A.hom2Cat.comp₁_id p
theorem leftS (i : A.Obj) (p : A.Hom x y) : A.G.interSrc (A.id₁ i) p = A.whiskerL i p :=
  A.G.interSrc_id_left i p
theorem rightS (p : A.Hom x y) (i : A.Obj) : A.G.interSrc p (A.id₁ i) = A.whiskerR p i :=
  A.G.interSrc_id_right p i

theorem repl {u u' : A.Hom x y} {v v' : A.Hom i j} (h : u = u') (k : v = v') :
    pack (A := A) (N r u v) = pack (N r u' v') := by cases h; cases k; rfl

theorem along₁ (p : A.Hom y z) (q : A.Hom x y) (i : A.Obj) :
    pack (A := A) (m₁ r (A.comp₁ p q) i).hom =
      V (H (I (A.whiskerL i p)) (pack (m₁ r q i).hom))
        (H (pack (m₁ r p i).hom) (I (A.whiskerR q i))) := by
  have h := paste r p q (A.id₁ i) (A.id₁ i)
  erw [lclean _ (muL _ _ _ _ (unitL i p)),rclean _ (muL _ _ _ _ (unitR q i))] at h
  erw [repl r rfl (idL _),body_image,leftS,rightS] at h
  rw [see₁,see₁,see₁]
  exact h

theorem along₂ (x : A.Obj) (u : A.Hom j k) (v : A.Hom i j) :
    pack (A := A) (m₂ r x (A.comp₁ u v)).hom =
      V (H (I (A.whiskerR u x)) (pack (m₂ r x v).hom))
        (H (pack (m₂ r x u).hom) (I (A.whiskerL x v))) := by
  have h := paste r (A.id₁ x) (A.id₁ x) u v
  erw [lclean _ (muL _ _ _ _ (unitR v x)),rclean _ (muL _ _ _ _ (unitL x u))] at h
  erw [repl r (idL _) rfl,body_image,rightS,leftS] at h
  rw [see₂,see₂,see₂]
  exact h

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

theorem mixed (u : A.Hom x y) (v : A.Hom i j) :
    V (H (pack (A.inter v u)) (I (R r x i)))
      (V (H (I (A.whiskerR v y)) (pack (m₁ r u i).hom))
        (V (H (pack (m₂ r y v).hom) (I (A.whiskerR u i)))
          (H (I (R r y j)) (pack (A.inter u v))))) =
    V (H (I (A.whiskerL j u)) (pack (m₂ r x v).hom))
      (H (pack (m₁ r u j).hom) (I (A.whiskerL x v))) := by
  have h := paste r u (A.id₁ x) (A.id₁ j) v
  have k := paste r (A.id₁ y) u v (A.id₁ i)
  erw [rclean _ (muL _ _ _ _ (unitL x (A.id₁ j)))] at h
  erw [lclean _ (muL _ _ _ _ (unitL i (A.id₁ y)))] at k
  erw [muCross,repl r (idR _) (idL _),body_image,leftS,leftS] at h
  erw [repl r (idL _) (idR _),muCross,body_image,rightS,rightS,va] at k
  erw [see₁,see₁,see₂,see₂,← k]
  exact h

theorem move₁_nat2 : ∀ {x x' : A.Obj} {u₁ u₂ : A.Hom x x'}
    (α : A.Hom2 u₁ u₂) (y : A.Obj),
    A.vcomp (A.whiskerR₁ (A.whiskerL2 y α) (R r x y)) (m₁ r u₁ y).hom =
      A.vcomp (m₁ r u₂ y).hom (A.whiskerL₁ (R r x' y) (A.whiskerR2 α y)) := by
  intro _ _ _ _ a y
  apply inj
  erw [pv,ph,pv,ph,see₁,see₁]
  have k := nat r a (A.id₂ (A.id₁ y))
  rw [dl,dr] at k
  exact k

#print axioms move₁_nat2

theorem move₂_nat2 : ∀ (x : A.Obj) {y y' : A.Obj} {v₁ v₂ : A.Hom y y'}
    (β : A.Hom2 v₁ v₂),
    A.vcomp (A.whiskerR₁ (A.whiskerR2 β x) (R r x y)) (m₂ r x v₁).hom =
      A.vcomp (m₂ r x v₂).hom (A.whiskerL₁ (R r x y') (A.whiskerL2 x β)) := by
  intro x _ _ _ _ a
  apply inj
  erw [pv,ph,pv,ph,see₂,see₂]
  have k := nat r (A.id₂ (A.id₁ x)) a
  rw [dr,dl] at k
  exact k

#print axioms move₂_nat2

theorem move₁_id : ∀ x y : A.Obj,
    A.hom2Cat.IsEqToHom₂ (m₁ r (A.id₁ x) y).hom := by
  intro x y
  exact pure ((see₁ r _ _).trans (idle r x y))

#print axioms move₁_id

theorem move₂_id : ∀ x y : A.Obj,
    A.hom2Cat.IsEqToHom₂ (m₂ r x (A.id₁ y)).hom := by
  intro x y
  exact pure ((see₂ r _ _).trans (idle r x y))

#print axioms move₂_id

theorem move₁_comp : ∀ {x x' x'' : A.Obj}
    (g : A.Hom x' x'') (f : A.Hom x x') (y : A.Obj),
    A.vcomp
        (A.eqToHom₂
          ((congrArg (fun z => A.comp₁ z (R r x y)) (A.G.whiskerL₂_comp y g f)).trans
            (A.hom2Cat.assoc₁ _ _ _)))
      (A.vcomp (m₁ r (A.comp₁ g f) y).hom
        (A.eqToHom₂
          ((A.hom2Cat.assoc₁ (R r x'' y) _ _).trans
            (congrArg (A.comp₁ (R r x'' y)) (A.G.whiskerR₂_comp g f y).symm)))) =
    A.vcomp (A.whiskerL₁ (A.whiskerL y g) (m₁ r f y).hom)
      (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _))
        (A.whiskerR₁ (m₁ r g y).hom (A.whiskerR f y))) := by
  intro _ _ _ g f y
  apply inj
  erw [vl,vr,pv,vl,ph,ph]
  exact along₁ r g f y

#print axioms move₁_comp

theorem move₂_comp : ∀ (x : A.Obj) {y y' y'' : A.Obj}
    (g : A.Hom y' y'') (f : A.Hom y y'),
    A.vcomp
        (A.eqToHom₂
          ((congrArg (fun z => A.comp₁ z (R r x y)) (A.G.whiskerR₂_comp g f x)).trans
            (A.hom2Cat.assoc₁ _ _ _)))
      (A.vcomp (m₂ r x (A.comp₁ g f)).hom
        (A.eqToHom₂
          ((A.hom2Cat.assoc₁ (R r x y'') _ _).trans
            (congrArg (A.comp₁ (R r x y'')) (A.G.whiskerL₂_comp x g f).symm)))) =
    A.vcomp (A.whiskerL₁ (A.whiskerR g x) (m₂ r x f).hom)
      (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _))
        (A.whiskerR₁ (m₂ r x g).hom (A.whiskerL x f))) := by
  intro x _ _ _ g f
  apply inj
  erw [vl,vr,pv,vl,ph,ph]
  exact along₂ r x g f

#print axioms move₂_comp

theorem move_interchange : ∀ {x x' y y' : A.Obj}
    (u : A.Hom x x') (v : A.Hom y y'),
    A.vcomp (A.whiskerR₁ (A.inter v u) (R r x y))
      (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
        (A.vcomp (A.whiskerL₁ (A.whiskerR v x') (m₁ r u y).hom)
          (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _))
            (A.vcomp (A.whiskerR₁ (m₂ r x' v).hom (A.whiskerR u y))
              (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
                (A.whiskerL₁ (R r x' y') (A.inter u v))))))) =
    A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)
      (A.vcomp (A.whiskerL₁ (A.whiskerL y' u) (m₂ r x v).hom)
        (A.vcomp (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _))
          (A.vcomp (A.whiskerR₁ (m₁ r u y').hom (A.whiskerL x v))
            (A.eqToHom₂ (A.hom2Cat.assoc₁ _ _ _).symm)))) := by
  intro _ _ _ _ u v
  apply inj
  erw [pv,vl,pv,vl,pv,vl,vl,pv,vl,vr,ph,ph,ph,ph,ph,ph]
  exact mixed r u v

#print axioms move_interchange


end TriDHTT.CransPowers.Adjoint.Transport.Raw
