import WeakAction
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

namespace TensorLeft
open Wire Coherent.Diamond
variable (A) (a l : List A.Obj) {i j : Nat} {u v : W}

theorem unit {x y : A.Obj} {f g : A.Hom x y} (t : A.Hom2 f g) :
    L A.unit (pack t) = pack t := by
  have k := congrArg (pack (A := A)) (A.G.id_whiskerL₃ t)
  exact (pl _ _).symm.trans ((hl _ _).symm.trans ((vl _ _).symm.trans
    (k.trans ((vr _ _).trans (hr _ _)))))

theorem riseS (i : Nat) (s : Bool) :
    S A (a.length+i) s (a ++ l) = L (foldObj A a) (S A i s l) := by
  induction a with
  | nil => rw [List.length_nil,Nat.zero_add]; exact (unit A _).symm
  | cons x a ih =>
    rw [List.length_cons,Nat.succ_add,List.cons_append,S_cons,ih]
    exact ll _ _ _

theorem riseU (i : Nat) (s : Bool) :
    U A (a.length+i) s (a ++ l) = L (foldObj A a) (U A i s l) := by
  induction a with
  | nil => rw [List.length_nil,Nat.zero_add]; exact (unit A _).symm
  | cons x a ih =>
    rw [List.length_cons,Nat.succ_add,List.cons_append,U_cons,ih]
    exact ll _ _ _

theorem far (n : Nat) {i j : Nat} (h : i+2 ≤ j) : (n+i)+2 ≤ n+j :=
  (Nat.add_assoc n i 2).symm ▸ Nat.add_le_add_left h n

theorem idx {n m : Nat} (d : n = i) (e : m = j) (h : n+2 ≤ m) (k : i+2 ≤ j) (s t : Bool) :
    C A h s t l = C A k s t l := by cases d; cases e; rfl

theorem riseC (h : i+2 ≤ j) (s t : Bool) :
    C A (far a.length h) s t (a ++ l) = L (foldObj A a) (C A h s t l) := by
  induction a with
  | nil =>
    refine (idx A l (Nat.zero_add i) (Nat.zero_add j) _ h s t).trans ?_
    exact (unit A _).symm
  | cons x a ih =>
    refine (idx A (x :: (a ++ l)) (Nat.succ_add a.length i) (Nat.succ_add a.length j) _
      (Nat.succ_le_succ (far a.length h)) s t).trans ?_
    rw [C_cons A (far a.length h),ih]
    exact ll _ _ _

def riseEdge (n : Nat) {u v : W} : Edge u v → Edge (shiftWord n u) (shiftWord n v)
  | @Edge.cut a b h t => .cut (a := shiftStep n a) (b := shiftStep n b) ⟨congrArg (n+·) h.1,h.2⟩ (shiftWord n t)
  | @Edge.swap a b h t => .swap (a := shiftStep n a) (b := shiftStep n b) (far n h) (shiftWord n t)
  | .under g e => .under (shiftStep n g) (riseEdge n e)

def rise (n : Nat) {u v : W} : Coherent.Diamond.Path u v → Coherent.Diamond.Path (shiftWord n u) (shiftWord n v)
  | .stop u => .stop (shiftWord n u)
  | .next e p => .next (riseEdge n e) (rise n p)

theorem riseWord (u : W) :
    I (evalWord A (shiftWord a.length u) (a ++ l)) =
    L (foldObj A a) (I (evalWord A u l)) := by
  induction u with
  | nil =>
    change I (A.id₁ (foldObj A (a ++ l))) = L _ (I (A.id₁ (foldObj A l)))
    rw [L_I,foldObj_append]
    exact congrArg (I (A := A)) (A.G.whiskerL₂_id _ _).symm
  | cons g u ih =>
    change I (A.comp₁ (evalStep A (a.length + g.1) g.2 (applyWord (shiftWord a.length u) (a ++ l)))
      (evalWord A (shiftWord a.length u) (a ++ l))) =
      L _ (I (A.comp₁ (evalStep A g.1 g.2 (applyWord u l)) (evalWord A u l)))
    rw [← hh,← hh,ih,applyWord_shift]
    have w := riseS A a (applyWord u l) g.1 g.2
    unfold S at w
    rw [w]
    exact ((congrArg (L _) (ph _ _).symm).trans (lh _ _ _)).symm

theorem riseSwap {b c : Step} (h : Far b c) (u : W) :
    see (edge A (a ++ l) (riseEdge a.length (.swap h u))) =
    L (foldObj A a) (see (edge A l (.swap h u))) := by
  refine (cross_pad A (a ++ l) none (a := shiftStep a.length b) (b := shiftStep a.length c)
    (far a.length h) (shiftWord a.length u)).trans ?_
  refine Eq.trans ?_ (cross_pad A l (some (foldObj A a)) h u).symm
  change H (C A (far a.length h) c.2 b.2 (applyWord (shiftWord a.length u) (a ++ l)))
    (I (evalWord A (shiftWord a.length u) (a ++ l))) = _
  rw [riseWord,applyWord_shift,riseC]; rfl

theorem riseStep (e : Edge u v) :
    see (edge A (a ++ l) (riseEdge a.length e)) = L (foldObj A a) (see (edge A l e)) := by
  induction e with
  | swap h t => exact riseSwap A a l h t
  | @cut b c h t =>
    have k : Opp (shiftStep a.length b) (shiftStep a.length c) := ⟨congrArg (a.length+·) h.1,h.2⟩
    refine (cut_image A (a ++ l) k (shiftWord a.length t)).trans ?_
    rw [cut_image,riseWord,applyWord_shift]
    change H (U A (a.length+c.1) c.2 _) _ = _
    rw [riseU]
    exact ((congrArg (L _) (ph _ _).symm).trans (lh _ _ _)).symm
  | @under b u v e ih =>
    erw [riseEdge,edge,edge,see_map,L_map,ih]
    change H (S A (a.length+b.1) b.2 (applyWord (shiftWord a.length u) (a ++ l))) _ = _
    rw [applyWord_shift,riseS]; rfl

theorem risePath (p : Coherent.Diamond.Path u v) :
    see (path A (a ++ l) (rise a.length p)) = L (foldObj A a) (see (path A l p)) := by
  induction p with
  | stop u => exact riseWord A a l u
  | next e p ih =>
    erw [rise,path,path,see_seq,L_seq,riseStep,ih]

theorem leftBasis : Side.left.basis a := by
  intro x y z b c
  obtain ⟨p,h⟩ := braid_witness A b c
  obtain ⟨q,k⟩ := braid_witness A (b.whiskerL a) (c.whiskerL a)
  refine k.trans ?_
  refine (compare_paths A (a ++ x) (shiftWord_append a.length b.word c.word).symm
    (appNF_shift a.length b.word c.word) q (rise a.length p)).trans ?_
  exact (risePath A a x p).trans ((congrArg (L _) h.symm).trans (pl _ _).symm)

#print axioms risePath
#print axioms leftBasis

end TensorLeft

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed


namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

namespace TensorRight
open Wire Coherent.Diamond
variable {x y z : A.Obj} {f g : A.Hom x y} (a : List A.Obj)
def R (P : SetC A) : SetC A := fun b =>
  ∃ (x y : A.Obj) (u v : A.Hom x y) (t : A.Hom2 u v),
     P (.of t) ∧ b = .of (A.whiskerR2 t (foldObj A a))

theorem pr (t : A.Hom2 f g) : pack (A.whiskerR2 t (foldObj A a)) = R a (pack t) := by
  funext b; apply propext; constructor
  · intro e; exact ⟨_,_,_,_,_,rfl,e⟩
  · rintro ⟨_,_,_,_,_,m,n⟩
    unfold pack at m
    cases m; exact n
theorem ri (f : A.Hom x y) : R a (I f) = I (A.whiskerR f (foldObj A a)) := by
  rw [I,← pr]
  exact congrArg (pack (A := A)) (A.G.whiskerR₃_id _ _)

theorem mid (b : A.Obj) (t : A.Hom2 f g) :
    L b (R a (pack t)) = R a (L b (pack t)) := by
  rw [← pr,← pl,← pl,← pr]
  have k := congrArg (pack (A := A)) (A.G.whisker_mid₃ b t (foldObj A a))
  exact (hr _ _).symm.trans ((vr _ _).symm.trans
    (k.symm.trans ((vl _ _).trans (hl _ _))))

theorem wi {i j : A.Obj} (f : A.Hom x y) (u : A.Hom i j) :
    pack (A.inter f (A.whiskerR u (foldObj A a))) = R a (pack (A.inter f u)) := by
  rw [← pr]
  have k := congrArg (pack (A := A)) (A.G.inter_whiskerR f u (foldObj A a))
  exact (hr _ _).symm.trans ((vr _ _).symm.trans
    (k.symm.trans ((vl _ _).trans (hl _ _))))

theorem reInter {i j m n : A.Obj} (f : A.Hom x y) (e : i = m) (d : j = n) (u : A.Hom i j) :
    pack (A.inter f (reidxA A e d u)) = pack (A.inter f u) := by cases e; cases d; rfl

theorem rh {p q : A.Hom y z} (u : A.Hom2 p q) (v : A.Hom2 f g) :
    R a (H (pack u) (pack v)) = H (R a (pack u)) (R a (pack v)) := by
  rw [← ph,← pr,← pr,← pr]
  exact Side.right.sh a u v

theorem seq {o : A.Obj} {p q r : Bundle A o} (u : Link p q) (v : Link q r) :
    R a (see (u.seq v)) = V (R a (see u)) (R a (see v)) := by
  cases u with
  | mk u => cases v with
    | mk v =>
      change R a (pack (A.vcomp u.inv v.inv)) = V (R a (pack u.inv)) (R a (pack v.inv))
      rw [← pr,← pr,← pr]
      exact (congrArg (pack (A := A)) (A.G.whiskerR₃_vcomp _ _ _)).trans (pv _ _)

theorem prefixMap {o : A.Obj} {p q : Bundle A o} (F : Op A) (u : Link p q) :
    R a (see (F.map u)) = H (R a (I (F.app p.1))) (R a (see u)) := by
  rw [see_map]
  cases u; exact rh _ _ _

variable (A) (l : List A.Obj) {i j : Nat}
theorem extendS (i : Nat) (s : Bool) (h : i + 1 < l.length) :
    S A i s (l ++ a) = R a (S A i s l) := by
  unfold S
  rw [evalStep_append_right A i s l a h,reI,ri]

theorem twiceR {p q : A.Hom x y} (u : A.Hom2 p q) (b : A.Obj) :
    right (A.tensor b (foldObj A a)) (pack u) = R a (right b (pack u)) := by
  rw [← rpack,← rpack,← pr]
  have k := congrArg (pack (A := A)) (A.G.whiskerR_comp₃ u b (foldObj A a))
  exact ((hl _ _).symm.trans ((vl _ _).symm.trans
    (k.trans ((vr _ _).trans (hr _ _))))).symm

theorem extendU (i : Nat) (s : Bool) (h : i + 1 < l.length) :
    U A i s (l ++ a) = R a (U A i s l) := by
  induction i generalizing l with
  | zero =>
    obtain _|⟨x,_|⟨y,l⟩⟩ := l
    · exact (Nat.not_succ_le_zero _ h).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)).elim
    rw [List.cons_append,List.cons_append,U_zero,U_zero,foldObj_append]
    exact twiceR A a _ _
  | succ i ih =>
    obtain _|⟨x,l⟩ := l
    · exact (Nat.not_succ_le_zero _ h).elim
    rw [List.cons_append,U_cons,U_cons,ih _ (Nat.lt_of_succ_lt_succ h)]
    exact mid _ _ _

theorem extendC (h : i+2 ≤ j) (s t : Bool) (k : j + 1 < l.length) :
    C A h s t (l ++ a) = R a (C A h s t l) := by
  induction i generalizing j l with
  | zero =>
    obtain _|_|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)).elim
    obtain _|⟨x,_|⟨y,l⟩⟩ := l
    · exact (Nat.not_succ_le_zero _ k).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ k)).elim
    have q : j + 1 < l.length := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ k)
    rw [List.cons_append,List.cons_append,C_zero,C_zero,evalStep_append_right A j _ l a q,
      reInter,wi]
  | succ i ih =>
    obtain _|j := j
    · exact (Nat.not_succ_le_zero _ h).elim
    obtain _|⟨x,l⟩ := l
    · exact (Nat.not_succ_le_zero _ k).elim
    rw [List.cons_append,C_cons A (Nat.le_of_succ_le_succ h),
      C_cons A (Nat.le_of_succ_le_succ h),ih _ _ (Nat.lt_of_succ_lt_succ k)]
    exact mid _ _ _

variable {u v : W}
theorem extendWord (h : Below (l.length - 1) u) :
    I (evalWord A u (l ++ a)) = R a (I (evalWord A u l)) := by
  induction u with
  | nil =>
    change I (A.id₁ (foldObj A (l ++ a))) = R a (I (A.id₁ (foldObj A l)))
    rw [ri,foldObj_append]
    exact congrArg (I (A := A)) (A.G.whiskerR₂_id _ _).symm
  | cons b u ih =>
    have k : Below (l.length - 1) u := fun g m => h g (List.mem_cons_of_mem _ m)
    have m : b.1 + 1 < (applyWord u l).length := by
      rw [applyWord_length]
      have := h b (List.mem_cons_self ..)
      omega
    change I (A.comp₁ (evalStep A b.1 b.2 (applyWord u (l ++ a))) (evalWord A u (l ++ a))) =
      R a (I (A.comp₁ (evalStep A b.1 b.2 (applyWord u l)) (evalWord A u l)))
    have d := extendS A a _ _ b.2 m
    unfold S at d
    rw [← hh,← hh,ih k,applyWord_right _ _ _ k,d]
    exact (rh _ _ _).symm

theorem extendStep (e : Edge u v) (h : Below (l.length - 1) u) :
    see (edge A (l ++ a) e) = R a (see (edge A l e)) := by
  induction e with
  | @cut b c k t =>
    have d : Below (l.length - 1) t := fun g m => h g (by simp [m])
    have m : c.1 + 1 < (applyWord t l).length := by
      rw [applyWord_length]
      have := h c (by simp)
      omega
    rw [cut_image,cut_image,extendWord A a l d,applyWord_right _ _ _ d,extendU A a _ _ _ m]
    exact (rh _ _ _).symm
  | @swap b c k t =>
    have d : Below (l.length - 1) t := fun g m => h g (by simp [m])
    have m : b.1 + 1 < (applyWord t l).length := by
      rw [applyWord_length]
      have := h b (List.mem_cons_self ..)
      omega
    refine (cross_pad A (l ++ a) none k t).trans ?_
    refine Eq.trans ?_ (congrArg (R a) (cross_pad A l none k t)).symm
    dsimp only [put]
    rw [extendWord A a l d,applyWord_right _ _ _ d,extendC A a _ k _ _ m]
    exact (rh _ _ _).symm
  | @under b u v e ih =>
    have d : Below (l.length - 1) u := fun g m => h g (List.mem_cons_of_mem _ m)
    have m : b.1 + 1 < (applyWord u l).length := by
      rw [applyWord_length]
      have := h b (List.mem_cons_self ..)
      omega
    erw [edge,edge,see_map,prefixMap,ih d]
    change H (S A b.1 b.2 (applyWord u (l ++ a))) _ = _
    rw [applyWord_right _ _ _ d,extendS A a _ _ _ m]; rfl

theorem guarded (n : Nat) (t : W) : Below n t ↔ Good (· < n) t := by
  induction t with
  | nil => exact ⟨fun _ => trivial,fun _ g m => nomatch m⟩
  | cons b t ih =>
    simp only [Below,List.mem_cons,forall_eq_or_imp,Good] at *
    exact and_congr_right fun _ => ih

theorem extendPath (p : Coherent.Diamond.Path u v) (h : Below (l.length - 1) u) :
    see (path A (l ++ a) p) = R a (see (path A l p)) := by
  induction p with
  | stop => exact extendWord A a l h
  | next e p ih =>
    have k := (guarded _ _).mpr (preserve _ e ((guarded _ _).mp h))
    erw [path,path,see_seq,seq,extendStep A a l e h,ih k]

theorem rightBasis : Side.right.basis a := by
  intro x y z b c
  obtain ⟨p,h⟩ := braid_witness A b c
  obtain ⟨q,k⟩ := braid_witness A (b.whiskerR a) (c.whiskerR a)
  have d : Below (x.length - 1) (b.word ++ c.word) := by
    have m : y.length = x.length := by rw [← c.target,applyWord_length]
    intro t r
    rcases List.mem_append.mp r with r|r
    · rw [← m]; exact b.valid t r
    · exact c.valid t r
  refine k.trans ((congrArg see (all_paths A (x ++ a) q p)).trans ?_)
  exact (extendPath A a x p d).trans ((congrArg (R a) h.symm).trans (pr _ _).symm)

#print axioms extendC
#print axioms extendPath
#print axioms rightBasis

end TensorRight

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed

namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

namespace Side
variable (s : Side) (a : List A.Obj) {x y z : List A.Obj}
theorem allBasis : s.basis a := by
  cases s
  · exact TensorLeft.leftBasis A a
  · exact TensorRight.rightBasis A a

theorem tensor_mu (g : Hom1 A y z) (f : Hom1 A x y) :
    mu A (s.arrow a g) (s.arrow a f) = pack (s.cell a (eval_comp A g f).hom) :=
  s.extension a (s.allBasis a) g f

theorem tensor_horizontal {g g' : Hom1 A y z} {f f' : Hom1 A x y}
    (v : A.Hom2 (eval A g) (eval A g')) (u : A.Hom2 (eval A f) (eval A f')) :
    A.vcomp ((core A).eqToHom₂ (s.compArrow a g' f')) (s.two a (freeHcomp v u)) =
      A.vcomp (freeHcomp (s.two a v) (s.two a u)) ((core A).eqToHom₂ (s.compArrow a g f)) :=
  s.two_horizontal a (s.allBasis a) v u

def tensorFunctor : Strict2Functor (strict A) (strict A) where
  mapObj := s.word a
  mapHom := s.arrow a
  mapHom2 := s.two a
  map_id₁ x := by
    cases s
    · exact whiskerL1_id A a x
    · exact whiskerR1_id A x a
  map_comp₁ := s.compArrow a
  map_id₂ := s.two_id a
  map_vcomp := s.two_vertical a
  map_hcomp := fun {_ _ _ _ _ _ _} v u => by
    have e := congrArg (pack (A := A)) (s.tensor_horizontal a v u)
    apply inj (A := A)
    exact (eraseL (plainTransport _) _).symm.trans (e.trans (eraseL (plainTransport _) _).symm)

#print axioms tensor_mu
#print axioms tensor_horizontal
#print axioms tensorFunctor
end Side

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed



/-! One-cell transport arguments adapted from the private proofs in
CransDichotomy.FreeAltCrans4Tas. The core here uses Mixed.strict. -/
namespace TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
open Coherent.FreeBraid hiding foldObj foldObj_append reidxA evalStep evalWord evalB
set_option autoImplicit false

variable {A : Braided}

namespace Cubical
theorem braid_whiskerL_nil {x y : List A.Obj} (b : Braid x y) :
    Braid.whiskerL [] b = b := by
  apply Braid.ext; exact shiftWord_zero b.word

theorem reidxA_of_eqToHom₁ {x₁ x₂ y₁ y₂ : A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (f : A.Hom x₁ y₁) (g : A.Hom x₂ y₂)
    (h : A.comp₁ (A.hom2Cat.eqToHom₁ hy) f = A.comp₁ g (A.hom2Cat.eqToHom₁ hx)) :
    reidxA A hx hy f = g := by
  cases hx; cases hy
  have h1 : A.comp₁ (A.id₁ y₁) f = f := A.hom2Cat.id_comp₁ f
  have h2 : A.comp₁ g (A.id₁ x₁) = g := A.hom2Cat.comp₁_id g
  exact h1.symm.trans (h.trans h2)

theorem reidx1_eq_conj_symm {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p : Hom1 A x₂ y₂) :
    comp1 A ((core A).eqToHom₁ hy) (reidx1 A hx.symm hy.symm p) =
    comp1 A p ((core A).eqToHom₁ hx) := by
  cases hx; cases hy
  exact (id_comp1 A p).trans (comp1_id A p).symm

theorem whiskerL1_nil {x y : List A.Obj} : (p : Hom1 A x y) →
    whiskerL1 A [] p = p
  | .pure b => congrArg Hom1.pure (braid_whiskerL_nil b)
  | .step b u rest => by
    change Hom1.step (Braid.whiskerL [] b)
      (reidxA A (foldObj_append A [] _).symm (foldObj_append A [] _).symm (A.whiskerL A.unit u))
      (whiskerL1 A [] rest) = Hom1.step b u rest
    have hu : reidxA A (foldObj_append A [] _).symm (foldObj_append A [] _).symm (A.whiskerL A.unit u) = u := by
      apply reidxA_of_eqToHom₁
      have h := A.G.id_whiskerL₂ u
      exact h
    rw [braid_whiskerL_nil, hu, whiskerL1_nil rest]

theorem whiskerR1_nil {x y : List A.Obj} : (p : Hom1 A x y) →
    whiskerR1 A p [] = reidx1 A (List.append_nil x).symm (List.append_nil y).symm p
  | .pure b => by
    have hsub : ∀ {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (b₁ : Braid x₁ y₁) (b₂ : Braid x₂ y₂),
        b₁.word = b₂.word → Hom1.pure b₁ = reidx1 A hx.symm hy.symm (Hom1.pure b₂) := by
      intro _ _ _ _ hx hy b₁ b₂ hw; cases hx; cases hy; exact congrArg Hom1.pure (Braid.ext hw)
    exact hsub (List.append_nil x) (List.append_nil y) (Braid.whiskerR b []) b rfl
  | .step b u rest => by
    have hsub : ∀ {x₀ x₀' x₁ x₂ y₁ y₂ z₁ z₂ : List A.Obj}
        (hx0 : x₀ = x₀') (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
        (b₁ : Braid y₁ z₁) (b₂ : Braid y₂ z₂)
        (u₁ : A.Hom (foldObj A x₁) (foldObj A y₁)) (u₂ : A.Hom (foldObj A x₂) (foldObj A y₂))
        (r₁ : Hom1 A x₀ x₁) (r₂ : Hom1 A x₀' x₂),
        b₁.word = b₂.word →
        reidxA A (congrArg (foldObj A) hx) (congrArg (foldObj A) hy) u₁ = u₂ →
        r₁ = reidx1 A hx0.symm hx.symm r₂ →
        Hom1.step b₁ u₁ r₁ = reidx1 A hx0.symm hz.symm (Hom1.step b₂ u₂ r₂) := by
      intro _ _ _ _ _ _ _ _ hx0 hx hy hz b₁ b₂ u₁ u₂ r₁ r₂ hbw hu hr
      cases hx0; cases hx; cases hy; cases hz
      have hb : b₁ = b₂ := Braid.ext hbw
      cases hb; cases hu; rw [hr]; rfl
    apply hsub (List.append_nil x) (List.append_nil _) (List.append_nil _) (List.append_nil y) _ _ _ _ _ _ rfl _ (whiskerR1_nil rest)
    rw [reidxA_trans]
    apply reidxA_of_eqToHom₁
    exact A.G.whiskerR_id₂ u

theorem whiskerL1_append (a b : List A.Obj) {x y : List A.Obj} : (p : Hom1 A x y) →
    whiskerL1 A (a ++ b) p =
      reidx1 A (List.append_assoc a b x).symm (List.append_assoc a b y).symm
        (whiskerL1 A a (whiskerL1 A b p))
  | .pure br => by
    have hsub : ∀ {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₂ = x₁) (hy : y₂ = y₁)
        (b₁ : Braid x₁ y₁) (b₂ : Braid x₂ y₂),
        b₁.word = b₂.word → Hom1.pure b₁ = reidx1 A hx hy (Hom1.pure b₂) := by
      intro _ _ _ _ hx hy b₁ b₂ hw; cases hx; cases hy; exact congrArg Hom1.pure (Braid.ext hw)
    apply hsub (List.append_assoc a b x).symm (List.append_assoc a b y).symm
    change shiftWord (a ++ b).length br.word = shiftWord a.length (shiftWord b.length br.word)
    rw [List.length_append, shiftWord_add]
  | .step br u rest => by
    have hsub : ∀ {x₀ x₀' x₁ x₂ y₁ y₂ z₁ z₂ : List A.Obj}
        (hx0 : x₀' = x₀) (hx : x₂ = x₁) (hy : y₂ = y₁) (hz : z₂ = z₁)
        (b₁ : Braid y₁ z₁) (b₂ : Braid y₂ z₂)
        (u₁ : A.Hom (foldObj A x₁) (foldObj A y₁)) (u₂ : A.Hom (foldObj A x₂) (foldObj A y₂))
        (r₁ : Hom1 A x₀ x₁) (r₂ : Hom1 A x₀' x₂),
        b₁.word = b₂.word →
        u₁ = reidxA A (congrArg (foldObj A) hx) (congrArg (foldObj A) hy) u₂ →
        r₁ = reidx1 A hx0 hx r₂ →
        Hom1.step b₁ u₁ r₁ = reidx1 A hx0 hz (Hom1.step b₂ u₂ r₂) := by
      intro _ _ _ _ _ _ _ _ hx0 hx hy hz b₁ b₂ u₁ u₂ r₁ r₂ hbw hu hr
      cases hx0; cases hx; cases hy; cases hz
      have hb : b₁ = b₂ := Braid.ext hbw
      cases hb; rw [hu, hr]; rfl
    apply hsub (List.append_assoc a b x).symm (List.append_assoc a b _).symm (List.append_assoc a b _).symm (List.append_assoc a b y).symm
      _ _ _ _ _ _ (by change shiftWord (a ++ b).length br.word = shiftWord a.length (shiftWord b.length br.word); rw [List.length_append, shiftWord_add]) _ (whiskerL1_append a b rest)
    rw [reidxA_whiskerL, reidxA_trans, reidxA_trans]
    have h1 : reidxA A (A.G.assoc₁ (foldObj A a) (foldObj A b) _) (A.G.assoc₁ (foldObj A a) (foldObj A b) _)
        (A.whiskerL (A.tensor (foldObj A a) (foldObj A b)) u) =
        A.whiskerL (foldObj A a) (A.whiskerL (foldObj A b) u) :=
      reidxA_of_eqToHom₁ _ _ _ _ (A.G.comp_whiskerL₂ (foldObj A a) (foldObj A b) u)
    have h2 : A.whiskerL (foldObj A (a ++ b)) u =
        reidxA A (congrArg (fun z => A.tensor z _) (foldObj_append A a b).symm)
                 (congrArg (fun z => A.tensor z _) (foldObj_append A a b).symm)
                 (A.whiskerL (A.tensor (foldObj A a) (foldObj A b)) u) := by
      have hsub2 : ∀ {w₁ w₂ : A.Obj} (hw : w₁ = w₂),
          A.whiskerL w₂ u = reidxA A (congrArg (fun z => A.tensor z _) hw) (congrArg (fun z => A.tensor z _) hw) (A.whiskerL w₁ u) := by
        intro _ _ hw; cases hw; rfl
      exact hsub2 (foldObj_append A a b).symm
    rw [h2, reidxA_trans, ← h1, reidxA_trans]

theorem whiskerR1_append {x y : List A.Obj} : (p : Hom1 A x y) → (a b : List A.Obj) →
    whiskerR1 A (whiskerR1 A p a) b =
      reidx1 A (List.append_assoc x a b).symm (List.append_assoc y a b).symm
        (whiskerR1 A p (a ++ b))
  | .pure br, a, b => by
    have hsub : ∀ {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₂ = x₁) (hy : y₂ = y₁)
        (b₁ : Braid x₁ y₁) (b₂ : Braid x₂ y₂),
        b₁.word = b₂.word → Hom1.pure b₁ = reidx1 A hx hy (Hom1.pure b₂) := by
      intro _ _ _ _ hx hy b₁ b₂ hw; cases hx; cases hy; exact congrArg Hom1.pure (Braid.ext hw)
    exact hsub (List.append_assoc x a b).symm (List.append_assoc y a b).symm _ _ rfl
  | .step br u rest, a, b => by
    have hsub : ∀ {x₀ x₀' x₁ x₂ y₁ y₂ z₁ z₂ : List A.Obj}
        (hx0 : x₀' = x₀) (hx : x₂ = x₁) (hy : y₂ = y₁) (hz : z₂ = z₁)
        (b₁ : Braid y₁ z₁) (b₂ : Braid y₂ z₂)
        (u₁ : A.Hom (foldObj A x₁) (foldObj A y₁)) (u₂ : A.Hom (foldObj A x₂) (foldObj A y₂))
        (r₁ : Hom1 A x₀ x₁) (r₂ : Hom1 A x₀' x₂),
        b₁.word = b₂.word →
        u₁ = reidxA A (congrArg (foldObj A) hx) (congrArg (foldObj A) hy) u₂ →
        r₁ = reidx1 A hx0 hx r₂ →
        Hom1.step b₁ u₁ r₁ = reidx1 A hx0 hz (Hom1.step b₂ u₂ r₂) := by
      intro _ _ _ _ _ _ _ _ hx0 hx hy hz b₁ b₂ u₁ u₂ r₁ r₂ hbw hu hr
      cases hx0; cases hx; cases hy; cases hz
      have hb : b₁ = b₂ := Braid.ext hbw
      cases hb; rw [hu, hr]; rfl
    apply hsub (List.append_assoc x a b).symm (List.append_assoc _ a b).symm (List.append_assoc _ a b).symm (List.append_assoc y a b).symm
      _ _ _ _ _ _ rfl _ (whiskerR1_append rest a b)
    rw [reidxA_whiskerR, reidxA_trans, reidxA_trans]
    have h1 : reidxA A (A.G.assoc₁ _ (foldObj A a) (foldObj A b)) (A.G.assoc₁ _ (foldObj A a) (foldObj A b))
        (A.whiskerR (A.whiskerR u (foldObj A a)) (foldObj A b)) =
        A.whiskerR u (A.tensor (foldObj A a) (foldObj A b)) :=
      reidxA_of_eqToHom₁ _ _ _ _ (A.G.whiskerR_comp₂ u (foldObj A a) (foldObj A b))
    have h2 : A.whiskerR u (foldObj A (a ++ b)) =
        reidxA A (congrArg (A.tensor _) (foldObj_append A a b).symm)
                 (congrArg (A.tensor _) (foldObj_append A a b).symm)
                 (A.whiskerR u (A.tensor (foldObj A a) (foldObj A b))) := by
      have hsub2 : ∀ {w₁ w₂ : A.Obj} (hw : w₁ = w₂),
          A.whiskerR u w₂ = reidxA A (congrArg (A.tensor _) hw) (congrArg (A.tensor _) hw) (A.whiskerR u w₁) := by
        intro _ _ hw; cases hw; rfl
      exact hsub2 (foldObj_append A a b).symm
    rw [h2, reidxA_trans, ← h1, reidxA_trans]

theorem whisker_mid1 (a : List A.Obj) {x y : List A.Obj} : (p : Hom1 A x y) → (b : List A.Obj) →
    whiskerR1 A (whiskerL1 A a p) b =
      reidx1 A (List.append_assoc a x b).symm (List.append_assoc a y b).symm
        (whiskerL1 A a (whiskerR1 A p b))
  | .pure br, b => by
    have hsub : ∀ {x₁ x₂ y₁ y₂ : List A.Obj} (hx : x₂ = x₁) (hy : y₂ = y₁)
        (b₁ : Braid x₁ y₁) (b₂ : Braid x₂ y₂),
        b₁.word = b₂.word → Hom1.pure b₁ = reidx1 A hx hy (Hom1.pure b₂) := by
      intro _ _ _ _ hx hy b₁ b₂ hw; cases hx; cases hy; exact congrArg Hom1.pure (Braid.ext hw)
    exact hsub (List.append_assoc a x b).symm (List.append_assoc a y b).symm _ _ rfl
  | .step br u rest, b => by
    have hsub : ∀ {x₀ x₀' x₁ x₂ y₁ y₂ z₁ z₂ : List A.Obj}
        (hx0 : x₀' = x₀) (hx : x₂ = x₁) (hy : y₂ = y₁) (hz : z₂ = z₁)
        (b₁ : Braid y₁ z₁) (b₂ : Braid y₂ z₂)
        (u₁ : A.Hom (foldObj A x₁) (foldObj A y₁)) (u₂ : A.Hom (foldObj A x₂) (foldObj A y₂))
        (r₁ : Hom1 A x₀ x₁) (r₂ : Hom1 A x₀' x₂),
        b₁.word = b₂.word →
        u₁ = reidxA A (congrArg (foldObj A) hx) (congrArg (foldObj A) hy) u₂ →
        r₁ = reidx1 A hx0 hx r₂ →
        Hom1.step b₁ u₁ r₁ = reidx1 A hx0 hz (Hom1.step b₂ u₂ r₂) := by
      intro _ _ _ _ _ _ _ _ hx0 hx hy hz b₁ b₂ u₁ u₂ r₁ r₂ hbw hu hr
      cases hx0; cases hx; cases hy; cases hz
      have hb : b₁ = b₂ := Braid.ext hbw
      cases hb; rw [hu, hr]; rfl
    apply hsub (List.append_assoc a x b).symm (List.append_assoc a _ b).symm (List.append_assoc a _ b).symm (List.append_assoc a y b).symm
      _ _ _ _ _ _ rfl _ (whisker_mid1 a rest b)
    rw [reidxA_whiskerR, reidxA_whiskerL, reidxA_trans, reidxA_trans]
    have h1 : reidxA A (A.G.assoc₁ (foldObj A a) _ (foldObj A b)) (A.G.assoc₁ (foldObj A a) _ (foldObj A b))
        (A.whiskerR (A.whiskerL (foldObj A a) u) (foldObj A b)) =
        A.whiskerL (foldObj A a) (A.whiskerR u (foldObj A b)) :=
      reidxA_of_eqToHom₁ _ _ _ _ (A.G.whisker_mid₂ (foldObj A a) u (foldObj A b))
    rw [← h1, reidxA_trans, reidxA_trans]

end Cubical

end TriDHTT.CransPowers.Adjoint.FreeAlt.Mixed
