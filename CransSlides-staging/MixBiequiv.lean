import MixUp
namespace TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
open Bridge FreeBraid Wire.Packed
set_option autoImplicit false

variable {A : BraidedGrayMonoid}

variable {x y : List A.Obj}
def cu (x : List A.Obj) : IsoA A (eval A (id1 A [foldObj A x]))
    (eval A (comp1 A (up x) (down x))) :=
  isoA_trans A (isoA_eq A (by rw [eval_up,eval_down]; exact invpath A (sing (foldObj A x))))
    (isoA_symm A (eval_comp A (up x) (down x)))

def cc (x : List A.Obj) : IsoA A (eval A (comp1 A (down x) (up x))) (eval A (id1 A x)) :=
  isoA_trans A (eval_comp A (down x) (up x))
    (isoA_eq A (by rw [eval_up,eval_down]; exact (invpath A (sing (foldObj A x)).symm).symm))

theorem cuPlain (x : List A.Obj) : Plain (A := A) (cu x).hom :=
  plainV (plainInv _ (show Clean (up x) (down x) from cleanL _ _)) (plainEq _)
theorem ccPlain (x : List A.Obj) : Plain (A := A) (cc x).hom :=
  plainV (plainEq _) (show Clean (down x) (up x) from cleanL _ _)
theorem cuiPlain (x : List A.Obj) : Plain (A := A) (cu x).inv := plainInv _ (cuPlain _)
theorem cciPlain (x : List A.Obj) : Plain (A := A) (cc x).inv := plainInv _ (ccPlain _)

macro "mix_end" : tactic =>
  `(tactic| (repeat' first
    | apply plainId
    | apply plainB
    | apply dnPlain
    | apply unPlain
    | apply plainF
    | apply cuPlain
    | apply ccPlain
    | apply cuiPlain
    | apply cciPlain
    | apply clean_idL
    | apply clean_idR
    | apply cleanL
    | apply cleanR
    | apply clean_end
    | apply clean_post
    | apply clean_pre
    | apply plainV
    | apply plainEq))


variable (A)
def counitU : InvertibleModification (PseudonaturalTrans.id (JE A))
    ((counitInv A).vcomp (counitTo A)) where
  hom := { app := fun x => (cu x).hom
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_end }
  inv := { app := fun x => (cu x).inv
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_end }
  inv_hom x := (cu x).inv_hom
  hom_inv x := (cu x).hom_inv

def counitC : InvertibleModification ((counitTo A).vcomp (counitInv A))
    (PseudonaturalTrans.id (Pseudofunctor.id (B A))) where
  hom := { app := fun x => (cc x).hom
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_end }
  inv := { app := fun x => (cc x).inv
           naturality := fun _ => by apply Plain.eq (A := A) <;> mix_end }
  inv_hom x := (cc x).inv_hom
  hom_inv x := (cc x).hom_inv

def counitEquiv : PseudonaturalAdjointEquiv (JE A) (Pseudofunctor.id (B A)) where
  toFun := counitTo A
  invFun := counitInv A
  unit := counitU A
  counit := counitC A
  triangle_left x := by apply Plain.eq (A := A) <;> mix_end
  triangle_right x := by apply Plain.eq (A := A) <;> mix_end

def homBiequiv : Biequivalence A.homBicat (B A) where
  toFun := J A
  invFun := E A
  unit := unitEquiv A
  counit := counitEquiv A

#print axioms counitEquiv
#print axioms homBiequiv

end TriDHTT.CransPowers.Coherent.FreeAlt.Mixed

