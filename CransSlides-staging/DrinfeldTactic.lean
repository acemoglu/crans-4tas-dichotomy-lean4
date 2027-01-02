import Lean
import WeakPastingTactic

/-!
# Tactics for pastings with half-braidings

This file adapts the tactics `path_eq`, `paste_nf`, `slide` and `slide_rw` of
`WeakPastingTactic` to atoms that depend on objects. The cells `h.R y`,
`(h.hex y z).hom`, `(h.move v).hom` of a half-braiding and `(f.cell y).hom` of a 1-cell
of the centre are brought to a normal form in which every object argument is
right-associated without units and every argument `v` of `move` is a whiskered atom.

The adapted tactics are `dpath_eq`, `dpaste_nf`, `dslide` and `dslide_rw`. They only build
proof terms from the lemmas of `WeakPasting`, `WeakPastingTactic` and `DrinfeldHalf`, which
the kernel checks.
-/

namespace TriDHTT.CransPowers.Adjoint.Drinfeld
open Bridge Transport Transport.Pasting Transport.NormCoh
set_option autoImplicit false

namespace Tac
open Lean Meta Elab Tactic

initialize registerTraceClass `dslide

/-- Rewriting rules for the normal form. -/
def rules : List Name :=
  [``W_castL, ``W_castR, ``W_idL, ``W_idR, ``W_preW, ``W_postW, ``W_preC, ``W_postC, ``W_wL, ``W_wR,
   ``W_vcomp, ``W_hcomp, ``W_id, ``W_cast, ``W_J, ``pv_assoc, ``W_W,
   ``oL_vcomp, ``oR_vcomp, ``oL_id, ``oR_id, ``oL_cast, ``oR_cast, ``oL_hcomp, ``oR_hcomp,
   ``oL_unit, ``oR_unit, ``oL_eq, ``oR_eq,
   ``W_topV, ``W_HL, ``W_HR, ``W_H,
   ``Ctx.assoc, ``Ctx.one_comp, ``Ctx.comp_one, ``Ctx.arr_comp, ``Ctx.arr_cast,
   ``Ctx.comp_unit, ``Ctx.unit_comp, ``Ctx.comp_unit', ``Ctx.unit_comp',
   ``Ctx.L_comp, ``Ctx.R_comp, ``Ctx.L_id, ``Ctx.R_id, ``Ctx.L_cast, ``Ctx.R_cast,
   ``Ctx.L_unit, ``Ctx.R_unit,
   ``Ctx.arr_act, ``Ctx.arr_interSrc, ``Ctx.arr_interTgt,
   ``W_uL, ``W_uR, ``W_uR', ``eqIso_hom, ``eqIso_inv,
   ``arr_assocApp, ``arr_assoc₂, ``act_eq, ``mul_eq, ``tensor_assoc, ``tensor_unitL, ``tensor_unitR, ``eq_self,
   ``homL_id, ``homR_id, ``homL_cast, ``homR_cast, ``homL_comp, ``homR_comp, ``hom_id_comp, ``hom_comp_id,
   ``W_interL, ``W_interR, ``W_interL', ``W_interR',
   ``W_interInvL, ``W_interInvR, ``W_interInvL', ``W_interInvR',
   ``inter_LcL, ``inter_LcR, ``inter_RcL, ``inter_RcR,
   ``interInv_LcL, ``interInv_LcR, ``interInv_RcL, ``interInv_RcR]

/-- Rules proved with the tactic itself, used as soon as they are available. -/
def lateRules : List Name :=
  [`W_interCL, `W_interCR, `W_interInvCL, `W_interInvCR].map
    (`TriDHTT.CransPowers.Adjoint.Transport.Pasting ++ ·)

/-- The simplifier context, and extra rules with the shape of the cells that they expand. -/
structure Cfg where
  ctx : Simp.Context
  sigs : List (List Name × Name)
  /-- Normal forms that have been computed already. -/
  cache : IO.Ref (Std.HashMap Expr Simp.Result)

/-- The shape of a cell: its whiskers and the constants at its head. -/
def sig : Nat → Expr → List Name
  | 0, _ => []
  | n + 1, u =>
    let args := u.getAppArgs
    match u.getAppFn.constName? with
    | some ``GrayMonoid.whiskerL2 | some ``GrayCore.whiskerL₃ => `L :: sig n args.back!
    | some ``GrayMonoid.whiskerR2 | some ``GrayCore.whiskerR₃ =>
      `R :: sig n args[args.size - 2]!
    | some ``Bicategory.Iso2.hom => `hom :: sig n args.back!
    | some ``Bicategory.Iso2.inv => `inv :: sig n args.back!
    | some h => [h]
    | none => []

/-- The shape of the cell on the left side of a rule `W l (pack u) r = …`. -/
def ruleSig? (n : Name) : MetaM (Option (List Name)) := do
  forallTelescope (← inferType (mkConst n)) fun _ ty => do
    let some (_, x, _) := ty.eq? | return none
    let (``W, #[_, _, X, _]) := x.getAppFnArgs | return none
    let (``Raw.pack, #[_, _, _, _, _, u]) := X.getAppFnArgs | return none
    return some (sig 20 u)

/-- Bookkeeping definitions that are always unfolded. -/
def unfolds : List Name :=
  [``chain, ``Transport.flip, ``send, ``comp, ``unitor, ``Replace.horizontal, ``Replace.ident,
   ``Frames.preI, ``Frames.postI, ``GrayCategory.compMapCompHom, ``GrayCategory.compMapCompInv,
   ``Bicategory.assoc, ``Bicategory.leftUnitor, ``Bicategory.rightUnitor]

/-- When the ambient Gray monoid is an explicit pair, unfold its operations to those of the
Gray category, so that all terms have one shape. -/
def flat (M : Expr) (e : Expr) : MetaM Expr := do
  if M.isFVar then return e
  let some (G, o) ← (do
    let (``GrayMonoid.mk, #[G, o]) := (← whnfR M).getAppFnArgs | return none
    return some (G, o)) | return e
  let env ← getEnv
  Meta.transform e (pre := fun e => do
    let some n := e.getAppFn.constName? | return .continue
    unless (``GrayMonoid).isPrefixOf n do return .continue
    let args := e.getAppArgs
    if args.isEmpty then return .continue
    unless args[0]! == M do return .continue
    if n == ``GrayMonoid.G then return .visit (mkAppN G args[1:])
    if n == ``GrayMonoid.o then return .visit (mkAppN o args[1:])
    if (getReducibilityStatusCore env n) == .reducible then
      if let some e' ← delta? e then return .visit e'.headBeta
    return .continue)

/-- Add a rule, instantiated at the ambient Gray monoid. -/
def addRule (M : Expr) (s : SimpTheorems) (n : Name) (prio : Nat := 1000) : MetaM SimpTheorems := do
  let info ← getConstInfo n
  match info.type with
  | .forallE _ d _ _ =>
    if d.isConstOf ``GrayMonoid && info.levelParams.isEmpty && !M.isFVar then
      let pf := mkApp (mkConst n) M
      let pf ← mkExpectedTypeHint pf (← flat M (← inferType pf))
      s.add (.other n) #[] pf (prio := prio)
    else s.addConst n (prio := prio)
  | _ => s.addConst n (prio := prio)

def simpCtx (M : Expr) (extra : Array Name) : MetaM Cfg := do
  let mut s : SimpTheorems := {}
  for n in rules do
    let late := [``W_vcomp, ``W_hcomp, ``W_H]
    s ← addRule M s n (if late.contains n then 500 else 1000)
  for n in lateRules do
    if (← getEnv).contains n then s ← addRule M s n
  for n in unfolds.toArray ++ extra do
    let info ← getConstInfo n
    if ← isProp info.type then s ← addRule M s n
    else s ← s.addDeclToUnfold n
  let mut sigs := []
  for n in extra do
    let info ← getConstInfo n
    if ← isProp info.type then
      if let some g ← ruleSig? n then sigs := (g, n) :: sigs
  let ctx ← Simp.mkContext (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
  return { ctx, sigs, cache := ← IO.mkRef {} }

def chain : Nat → Expr → List Expr
  | 0, e => [e]
  | n + 1, e => match e.getAppFnArgs with
    | (``Raw.V, #[_, a, b]) => a :: chain n b
    | _ => [e]

/-- Apply a lemma at a given ambient Gray monoid. -/
def mkM (M : Expr) (n : Name) (xs : Array Expr) : MetaM Expr :=
  mkAppM' (mkApp (mkConst n) M) xs

/-- The head constant after unfolding abbreviations, but not projections. -/
def headR : Nat → Expr → MetaM (Option Name)
  | 0, _ => return none
  | n + 1, e => do
    let some h := e.getAppFn.constName? | return none
    if (← getProjectionFnInfo? h).isSome then return some h
    unless ← isReducible h do return some h
    let some e' ← unfoldDefinition? e | return some h
    headR n e'.headBeta

/-- An object whisker on the outside of a cell. -/
def peel? (u : Expr) : MetaM (Option (Bool × Expr × Expr)) := do
  let args := u.getAppArgs
  match u.getAppFn.constName? with
  | some ``GrayMonoid.whiskerL2 => return some (true, args[1]!, args.back!)
  | some ``GrayMonoid.whiskerR2 => return some (false, args.back!, args[args.size - 2]!)
  | some ``GrayCore.whiskerL₃ => return some (true, args[4]!, args.back!)
  | some ``GrayCore.whiskerR₃ => return some (false, args.back!, args[args.size - 2]!)
  | _ => return none

/-- Rules that may have to be applied up to unfolding of the boundaries. -/
def forced : List (Name × Name) :=
  [(``Strict2CatCore.vcomp, ``W_vcomp), (``Strict2CatCore.hcomp, ``W_hcomp),
   (``Strict2Cat.eqToHom₂, ``W_cast), (``Strict2CatCore.id₂, ``W_id),
   (``Bicategory.vcomp, ``W_vcomp), (``Bicategory.hcomp, ``W_hcomp),
   (``Bicategory.id₂, ``W_id),
   (``GPSTricategoryData.vcomp₃, ``W_vcomp), (``GPSTricategoryData.hcomp₃, ``W_hcomp),
   (``GPSTricategoryData.id₃, ``W_id),
   (``GrayMonoid.vcomp, ``W_vcomp), (``GrayMonoid.hcomp, ``W_hcomp),
   (``GrayMonoid.eqToHom₂, ``W_cast), (``GrayMonoid.id₂, ``W_id),
   (``Strict2Cat.whiskerL, ``W_wL), (``Strict2Cat.whiskerR, ``W_wR),
   (``PseudonaturalTrans.natHom, ``W_assocHom), (``PseudonaturalTrans.natInv, ``W_assocInv)]

/-- The heads of compound cells. -/
def compound : List Name :=
  [``Strict2CatCore.vcomp, ``Bicategory.vcomp, ``GPSTricategoryData.vcomp₃,
   ``Strict2CatCore.hcomp, ``Bicategory.hcomp, ``GPSTricategoryData.hcomp₃,
   ``Strict2CatCore.id₂, ``Bicategory.id₂, ``GPSTricategoryData.id₃, ``Strict2Cat.eqToHom₂]

def compoundHead? (u : Expr) : MetaM (Option Name) := do
  let some h := u.getAppFn.constName? | return none
  if compound.contains h then return some h
  let some h ← headR 20 u | return none
  if compound.contains h then return some h else return none

/-- The outermost object whisker of a 1-cell. -/
def peel₁? (f : Expr) : Option (Bool × Expr × Expr) :=
  let args := f.getAppArgs
  match f.getAppFn.constName? with
  | some ``GrayMonoid.whiskerL => some (true, args[1]!, args.back!)
  | some ``GrayCore.whiskerL₂ => some (true, args[4]!, args.back!)
  | some ``GrayMonoid.whiskerR | some ``GrayCore.whiskerR₂ =>
    some (false, args.back!, args[args.size - 2]!)
  | _ => none

/-- Is a 1-cell an identity (0), a cast (1) or a composite (2)? -/
def kind₁ (f : Expr) : MetaM (Option Nat) := do
  match ← headR 20 f with
  | some ``Strict2CatCore.id₁ | some ``Bicategory.id₁ => return some 0
  | some ``Strict2CatCore.eqToHom₁ => return some 1
  | some ``Strict2CatCore.comp₁ | some ``Bicategory.comp₁ => return some 2
  | _ => return none

/-- Unfold abbreviations until the head is an operation of the Gray monoid. -/
def expose (f : Expr) : MetaM Expr := do
  match f.getAppFn.constName? with
  | some h =>
    if (``GrayMonoid).isPrefixOf h || (``Strict2CatCore).isPrefixOf h || (``Bicategory).isPrefixOf h
      then return f
    if let some g ← delta? f then
      if (getReducibilityStatusCore (← getEnv) h) == .reducible then return ← whnfCore g
    return f
  | none => return f

/-- Push object whiskers into an identity, a cast or a composite of 1-cells. -/
def push₁ (M : Expr) : Nat → Expr → MetaM (Option (Expr × Expr))
  | 0, _ => return none
  | n + 1, f => do
    let some (left, a, g) := peel₁? f | return none
    let mut g := g
    let mut p₀ : Option Expr := none
    if (← kind₁ g).isNone then
      let some (g', p) ← push₁ M n g | return none
      g := g'
      p₀ := some (← mkM M (if left then ``arr_congrL else ``arr_congrR) #[a, p])
    g ← expose g
    let args := g.getAppArgs
    let at_ (xs : Array Expr) : Array Expr := if left then #[a] ++ xs else xs ++ #[a]
    let k ← kind₁ g
    let one := at_ #[args.back!]
    let q ← if k == some 0 then mkM M (if left then ``arrL_id else ``arrR_id) one
      else if k == some 1 then mkM M (if left then ``arrL_cast else ``arrR_cast) one
      else mkM M (if left then ``arrL_comp else ``arrR_comp) (at_ #[args[args.size - 2]!, args.back!])
    let some (_, _, y) := (← instantiateMVars (← inferType q)).eq? | return none
    let q ← match p₀ with
      | some p => mkEqTrans p q
      | none => pure q
    return some (← flat M y.getAppArgs.back!, q)

/-- A name of this namespace. -/
def drin (s : Name) : Name := `TriDHTT.CransPowers.Adjoint.Drinfeld ++ s

/-- Is a cell `e.hom` or `e.inv`? -/
def isoParts? (u : Expr) : Option (Bool × Expr) :=
  match u.getAppFn.constName? with
  | some ``Bicategory.Iso2.hom | some ``Strict2Cat.Iso2.hom => some (true, u.appArg!)
  | some ``Bicategory.Iso2.inv | some ``Strict2Cat.Iso2.inv => some (false, u.appArg!)
  | _ => none

/-- Expand an interchanger whose 1-cells are not atoms. -/
def pushInter (M u : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some (dir, e) := isoParts? u then
    unless e.isAppOf (`TriDHTT.CransPowers.Adjoint.Drinfeld.HalfBraiding.move) do return none
    let h := e.getAppArgs[2]!
    let v := e.appArg!
    let pv ← push₁ M 40 v
    let v' ← expose ((pv.map (·.1)).getD v)
    let nm (s s' : Name) : Name := `TriDHTT.CransPowers.Adjoint.Drinfeld ++ (if dir then s else s')
    let q ← match ← kind₁ v' with
      | some 0 => mkAppM (nm `move_one `move_one') #[h, v'.getAppArgs.back!]
      | some 1 => mkAppM (nm `move_cast `move_cast') #[h, v'.getAppArgs.back!]
      | some 2 =>
        let args := v'.getAppArgs
        mkAppM (nm `move_two `move_two') #[h, args[args.size - 2]!, args.back!]
      | _ => return none
    let q ← match pv with
      | some (_, p) => mkEqTrans (← mkAppM (nm `move_congr `move_congr') #[h, p]) q
      | none => pure q
    let some (_, _, y) := (← instantiateMVars (← inferType q)).eq? | return none
    return some (← flat M y.getAppArgs.back!, q)
  let some h ← headR 20 u | return none
  let inv ← if h == ``GrayCategory.inter then pure false
    else if h == ``GrayCategory.interInv then pure true else return none
  let args := u.getAppArgs
  let a₀ := args[args.size - 2]!
  let b₀ := args.back!
  let refl (f : Expr) : MetaM Expr := do mkEqRefl (← mkAppOptM ``Ctx.arr #[M, none, none, f])
  let pa ← push₁ M 40 a₀
  let pb ← push₁ M 40 b₀
  let a ← expose ((pa.map (·.1)).getD a₀)
  let b ← expose ((pb.map (·.1)).getD b₀)
  let pre ← if pa.isNone && pb.isNone then pure none else
    pure (some (← mkM M (if inv then ``interInv_congr else ``inter_congr)
      #[← (pa.map (·.2)).getDM (refl a₀), ← (pb.map (·.2)).getDM (refl b₀)]))
  let kind := kind₁
  let after (q : Expr) : MetaM Expr := match pre with
    | some p => mkEqTrans p q
    | none => pure q
  let two (f : Expr) : Array Expr := #[f.getAppArgs[f.getAppArgs.size - 2]!, f.getAppArgs.back!]
  let finish (n : Name) (xs : Array Expr) : MetaM (Option (Expr × Expr)) := do
    let q ← mkM M n xs
    let some (_, _, y) := (← instantiateMVars (← inferType q)).eq? | return none
    return some (y.getAppArgs.back!, ← after q)
  let split (n : Name) (xs : Array Expr) : MetaM (Option (Expr × Expr)) := do
    let G ← flat M (mkApp (mkConst ``GrayMonoid.G) M)
    let q ← mkM M ``pack_congr #[← mkAppM n (#[G] ++ xs)]
    let some (_, _, y) := (← instantiateMVars (← inferType q)).eq? | return none
    return some (y.getAppArgs.back!, ← after q)
  match ← kind a, ← kind b with
  | some 0, _ => finish (if inv then ``flat_interInvL₁ else ``flat_interL₁) #[a.getAppArgs.back!, b]
  | _, some 0 => finish (if inv then ``flat_interInvR₁ else ``flat_interR₁) #[a, b.getAppArgs.back!]
  | some 1, _ => finish (if inv then ``flat_interInvL else ``flat_interL) #[a.getAppArgs.back!, b]
  | _, some 1 => finish (if inv then ``flat_interInvR else ``flat_interR) #[a, b.getAppArgs.back!]
  | some 2, _ => split (if inv then ``GrayCategory.interInv_comp_left
      else ``GrayCategory.inter_comp_left) (two a ++ #[b])
  | _, some 2 => split (if inv then ``GrayCategory.interInv_comp_right
      else ``GrayCategory.inter_comp_right) (#[a] ++ two b)
  | _, _ => return none

/-- Push object whiskers into a compound cell. The result `(u', p)` has a compound head and
`p : pack u = pack u'`. -/
def pushW (M : Expr) : Nat → Expr → MetaM (Option (Expr × Expr))
  | 0, _ => return none
  | n + 1, u => do
    let some (left, a, v) ← peel? u | do
      if (← compoundHead? u).isSome then
        let pk ← mkM M ``Raw.pack #[u]
        return some (u, ← mkEqRefl pk)
      return ← pushInter M u
    let some (v', p) ← pushW M n v | return none
    let p₁ ← mkM M (if left then ``oL_congr else ``oR_congr) #[a, p]
    let some h ← compoundHead? v' | return none
    let args := v'.getAppArgs
    let two := #[args[args.size - 2]!, args.back!]
    let one := #[args.back!]
    let at_ (xs : Array Expr) : Array Expr := if left then #[a] ++ xs else xs ++ #[a]
    let q ← if [``Strict2CatCore.vcomp, ``Bicategory.vcomp, ``GPSTricategoryData.vcomp₃].contains h then
        mkM M ``pack_congr #[← mkM M (if left then ``oL_vcomp else ``oR_vcomp) (at_ two)]
      else if [``Strict2CatCore.hcomp, ``Bicategory.hcomp, ``GPSTricategoryData.hcomp₃].contains h then
        mkM M (if left then ``oL_hcomp else ``oR_hcomp) (at_ two)
      else if h == ``Strict2Cat.eqToHom₂ then
        mkM M ``pack_congr #[← mkM M (if left then ``oL_cast else ``oR_cast) (at_ one)]
      else
        mkM M ``pack_congr #[← mkM M (if left then ``oL_id else ``oR_id) (at_ one)]
    let some (_, _, y) := (← instantiateMVars (← inferType q)).eq? | return none
    return some (y.getAppArgs.back!, ← mkEqTrans p₁ q)

/-- A quick test before unification: the named squares in a rule occur in the target. -/
def shapeOk (sq : List Name) : Nat → Expr → Expr → Bool
  | 0, _, _ => true
  | n + 1, x, e =>
    match x.getAppFn.constName?, e.getAppFn.constName? with
    | some h, some k =>
      if h != k then !(sq.contains h)
      else
        let xs := x.getAppArgs
        let es := e.getAppArgs
        xs.size != es.size || (List.zip xs.toList es.toList).all fun (a, b) =>
          match a.getAppFn.constName? with
          | some c => if sq.contains c || c == ``Bicategory.Iso2.hom || c == ``Bicategory.Iso2.inv
              then b.getAppFn.constName? == some c && shapeOk sq n a b else true
          | none => true
    | some h, none => !(sq.contains h)
    | none, _ => true

/-- Does the cell on the left side of a rule have the shape of the cell `u`? -/
def cellShape (sq : List Name) (x u : Expr) : Bool :=
  let rec go : Nat → Expr → Expr → Bool
    | 0, _, _ => true
    | n + 1, a, b =>
      let as := a.getAppArgs
      let bs := b.getAppArgs
      match a.getAppFn.constName? with
      | some ``GrayMonoid.whiskerL2 => go n as.back! bs.back!
      | some ``GrayMonoid.whiskerR2 =>
        if bs.size < 2 then true else go n as[as.size - 2]! bs[bs.size - 2]!
      | some ``Bicategory.Iso2.hom | some ``Bicategory.Iso2.inv => go n as.back! bs.back!
      | _ => shapeOk sq 6 a b
  match x.getAppFnArgs with
  | (``W, #[_, _, X, _]) => match X.getAppFnArgs with
    | (``Raw.pack, #[_, _, _, _, _, v]) => go 10 v u
    | _ => true
  | _ => true

/-- Merge object whiskers into at most one on each side. `pack u = pack u'`. -/
def mergeW (M : Expr) : Nat → Expr → MetaM (Option (Expr × Expr))
  | 0, _ => return none
  | n + 1, u => do
    let some (left, a, v) ← peel? u | return none
    -- merge below first
    let (v, p₀) ← match ← mergeW M n v with
      | some (v', p) => pure (v', some (← mkM M (if left then ``oL_congr else ``oR_congr) #[a, p]))
      | none => pure (v, none)
    let some (left', b, t) ← peel? v | do
      let some p := p₀ | return none
      let some (_, _, y) := (← instantiateMVars (← inferType p)).eq? | return none
      return some (y.getAppArgs.back!, p)
    unless left == left' do
      let some p := p₀ | return none
      let some (_, _, y) := (← instantiateMVars (← inferType p)).eq? | return none
      return some (y.getAppArgs.back!, p)
    let q ← if left then mkM M ``oL_L #[a, b, t] else mkM M ``oR_R #[t, b, a]
    let some (_, _, y) := (← instantiateMVars (← inferType q)).eq? | return none
    let q ← match p₀ with
      | some p => mkEqTrans p q
      | none => pure q
    return some (y.getAppArgs.back!, q)

/-- Apply a basic rule to one layer, with full unfolding. -/
def force? (c : Cfg) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let (``W, #[M, l, X, r]) := e.getAppFnArgs | return none
  let (``Raw.pack, #[_, _, _, _, _, u]) := X.getAppFnArgs | return none
  let sq := (c.sigs.flatMap (·.1)).filter (fun n => n != `L && n != `R && n != `hom && n != `inv) ++
    [``Frames.seq, ``Frames.idle, ``Frames.fork, ``Frames.reassoc, ``Frames.reassocInv,
     ``Frames.onFrames, ``Frames.onBase]
  if !c.sigs.isEmpty then
    if let some (u', p) ← mergeW M 8 u then
      let g := sig 20 u'
      if c.sigs.any (·.1 == g) then
        let pf ← mkM M ``W_pack #[l, r, p]
        let e' ← mkAppM ``W #[l, ← mkM M ``Raw.pack #[u'], r]
        for (g', n) in c.sigs do
          if g == g' then
            let pf' ← mkConstWithFreshMVarLevels n
            let (xs, _, ty) ← forallMetaTelescope (← inferType pf')
            let some (_, x, y) := ty.eq? | continue
            unless cellShape sq x u' do continue
            if ← isDefEq x e' then
              let q ← mkEqTrans pf (← instantiateMVars (mkAppN pf' xs))
              return some (← instantiateMVars y, q)
  let g := sig 20 u
  for (g', n) in c.sigs do
    if g == g' then
      let pf ← mkConstWithFreshMVarLevels n
      let (xs, _, ty) ← forallMetaTelescope (← inferType pf)
      let some (_, x, y) := ty.eq? | continue
      unless cellShape sq x u do continue
      if ← isDefEq x e then
        return some (← instantiateMVars y, ← instantiateMVars (mkAppN pf xs))
  if (← peel? u).isSome || (← pushInter M u).isSome then
    let some (u', p) ← pushW M 8 u | return none
    let pf ← mkM M ``W_pack #[l, r, p]
    return some (← mkAppM ``W #[l, ← mkM M ``Raw.pack #[u'], r], pf)
  let some h := u.getAppFn.constName? | return none
  if h == ``PseudonaturalTrans.natHom || h == ``PseudonaturalTrans.natInv then
    unless (u.find? (·.isConstOf ``GrayCategory.assocEquiv)).isSome do return none
  for (k, n) in forced do
    if k == h then
      let pf ← mkConstWithFreshMVarLevels n
      let (xs, _, ty) ← forallMetaTelescope (← inferType pf)
      let some (_, x, y) := ty.eq? | return none
      if ← isDefEq x e then
        return some (← instantiateMVars y, ← instantiateMVars (mkAppN pf xs))
  return none

/-- Two terms are the same up to abbreviations, or they are the same operation with the same
explicit arguments, so that only the implicit boundaries may differ by unfolding. -/
def sameN : Nat → Expr → Expr → MetaM Bool
  | 0, a, b => withReducible (isDefEq a b)
  | n + 1, a, b => do
    if a == b then return true
    if ← withReducible (isDefEq a b) then return true
    let some h := a.getAppFn.constName? | return false
    unless b.getAppFn.constName? == some h && a.getAppNumArgs == b.getAppNumArgs do return false
    let info ← getFunInfoNArgs a.getAppFn a.getAppNumArgs
    let as := a.getAppArgs
    let bs := b.getAppArgs
    let mut seen := false
    for i in [0:info.paramInfo.size] do
      if info.paramInfo[i]!.isExplicit then
        seen := true
        unless ← sameN n as[i]! bs[i]! do return false
    if seen then isDefEq a b else return false

def same (a b : Expr) : MetaM Bool := sameN 8 a b

/-! ### Canonical whiskers -/

/-- The right side of an equation of contexts `arr f = arr g`, as the 1-cell `g`. -/
def rhsArr (M p : Expr) : MetaM Expr := do
  let some (_, _, y) := (← instantiateMVars (← inferType p)).eq? | throwError "dslide: canon"
  flat M y.getAppArgs.back!
/-- The right side of an equation `pack u = pack v`, as the cell `v`. -/
def rhsCell (M p : Expr) : MetaM Expr := rhsArr M p

/-- Is an object a tensor, the unit, or an atom? -/
inductive ObjView
  | tensor (a b : Expr) | unit | atom
def objView (a : Expr) : ObjView :=
  let args := a.getAppArgs
  match a.getAppFn.constName? with
  | some ``GrayMonoid.tensor => .tensor args[1]! args[2]!
  | some ``GrayCore.comp₁ => .tensor args[4]! args[5]!
  | some ``GPSTricategoryData.comp₁ => .tensor args[4]! args[5]!
  | some ``GrayMonoid.unit => .unit
  | some ``GrayCore.id₁ => .unit
  | _ => .atom

/-- The names of the lemmas for whiskered 1-cells or for whiskered 2-cells. -/
structure Names where
  congrL : Name
  congrR : Name
  splitL : Name
  splitR : Name
  swap : Name
  unitL : Name
  unitR : Name
def names₁ : Names := ⟨``arr_congrL, ``arr_congrR, ``Ctx.L_split, ``Ctx.R_split, ``Ctx.R_L,
  ``Ctx.L_unit, ``Ctx.R_unit⟩
def names₂ : Names := ⟨``oL_congr, ``oR_congr, ``oL_split, ``oR_split, ``oR_L, ``oL_unit, ``oR_unit⟩

/-- A term together with a proof that it equals the original one; `none` for no change. -/
abbrev Step := Expr × Option Expr
def Step.trans (p : Option Expr) (q : Option Expr) : MetaM (Option Expr) := do
  match p, q with
  | none, q => return q
  | p, none => return p
  | some p, some q => return some (← mkEqTrans p q)

def whisk₁ (M : Expr) (two left : Bool) (a f : Expr) : MetaM Expr := do
  if two then flat M (← mkAppM' (mkApp (mkConst
      (if left then ``GrayMonoid.whiskerL2 else ``GrayMonoid.whiskerR2)) M) (if left then #[a, f] else #[f, a]))
  else flat M (← mkAppM' (mkApp (mkConst
      (if left then ``GrayMonoid.whiskerL else ``GrayMonoid.whiskerR)) M) (if left then #[a, f] else #[f, a]))

/-- Whisker the canonical cell `f` by the object `a` on the left. -/
def pushL (M : Expr) (two : Bool) : Nat → Expr → Expr → MetaM Step
  | 0, _, _ => throwError "dslide: canon"
  | n + 1, a, f => do
    let N := if two then names₂ else names₁
    match objView a with
    | .atom => return (← whisk₁ M two true a f, none)
    | .unit => return (f, some (← mkM M N.unitL #[f]))
    | .tensor b c =>
      let q ← mkM M N.splitL #[b, c, f]
      let (g, p₁) ← pushL M two n c f
      let p₁ ← p₁.mapM fun p => mkM M N.congrL #[b, p]
      let (h, p₂) ← pushL M two n b g
      return (h, ← Step.trans (some q) (← Step.trans p₁ p₂))

/-- Whisker the canonical cell `f` by the object `c` on the right. -/
def pushR (M : Expr) (two : Bool) : Nat → Expr → Expr → MetaM Step
  | 0, _, _ => throwError "dslide: canon"
  | n + 1, f, c => do
    let N := if two then names₂ else names₁
    let pl ← if two then peel? f else pure (peel₁? f)
    match pl with
    | some (true, a, g) =>
      let q ← mkM M N.swap #[a, g, c]
      let (h, p) ← pushR M two n g c
      let p ← p.mapM fun p => mkM M N.congrL #[a, p]
      return (← whisk₁ M two true a h, ← Step.trans (some q) p)
    | _ =>
      match objView c with
      | .atom => return (← whisk₁ M two false c f, none)
      | .unit => return (f, some (← mkM M N.unitR #[f]))
      | .tensor b d =>
        let q ← mkM M N.splitR #[f, b, d]
        let (g, p₁) ← pushR M two n f b
        let p₁ ← p₁.mapM fun p => mkM M N.congrR #[d, p]
        let (h, p₂) ← pushR M two n g d
        return (h, ← Step.trans (some q) (← Step.trans p₁ p₂))


/-! ### Objects inside atoms

An atomic 1-cell `h.R y` or an atomic 2-cell `(h.hex y z).hom` depends on objects, which
have to be put in right-associated form without units. -/

/-- Product of two normal objects. -/
def objMul (M : Expr) : Nat → Expr → Expr → MetaM (Expr × Expr)
  | 0, _, _ => throwError "dslide: object"
  | n + 1, x, y => do
    match objView x with
    | .unit => return (y, ← mkM M ``tensor_unitL #[y])
    | .tensor a b => do
      let q ← mkM M ``tensor_assoc #[a, b, y]
      let (z, p) ← objMul M n b y
      let t := mkApp (mkApp (mkConst ``GrayMonoid.tensor) M) a
      return (mkApp t z, ← mkEqTrans q (← mkCongrArg t p))
    | .atom => do
      let t := mkApp (mkApp (mkApp (mkConst ``GrayMonoid.tensor) M) x) y
      match objView y with
      | .unit => return (x, ← mkM M ``tensor_unitR #[x])
      | _ => return (t, ← mkEqRefl t)

/-- Right-associated form of an object, with a proof. -/
def objNf (M : Expr) : Nat → Expr → MetaM (Expr × Expr)
  | 0, _ => throwError "dslide: object"
  | n + 1, x => do
    match objView x with
    | .tensor a b => do
      let (a', p) ← objNf M n a
      let (b', q) ← objNf M n b
      let (z, r) ← objMul M 200 a' b'
      let t := mkApp (mkConst ``GrayMonoid.tensor) M
      let h ← mkCongr (← mkCongrArg t p) q
      return (z, ← mkEqTrans h r)
    | _ => return (x, ← mkEqRefl x)

/-- Families of atoms that depend on objects, with the positions of these objects. -/
def families : List (Name × List Nat) :=
  let n := `TriDHTT.CransPowers.Adjoint.Drinfeld
  [(n ++ `HalfBraiding.R, [3]), (n ++ `HalfBraiding.S, [3]), (n ++ `HalfBraiding.cup, [3]),
   (n ++ `HalfBraiding.capInv, [3]), (n ++ `HalfBraiding.hex, [3, 4]), (n ++ `Mor.cell, [4])]

/-- Normalize the objects in `e`, where `wrap e` is the surrounding set or context. -/
def normArgs (M : Expr) (wrap : Expr → MetaM Expr) (e : Expr) : MetaM Step := do
  let some h := e.getAppFn.constName? | return (e, none)
  let some (_, ks) := families.find? (·.1 == h) | return (e, none)
  let mut cur := e
  let mut prf : Option Expr := none
  for k in ks do
    let args := cur.getAppArgs
    if k ≥ args.size then return (e, none)
    let y := args[k]!
    let (y', p) ← objNf M 40 y
    if y == y' then continue
    if ← withReducible (isDefEq y y') then continue
    let fn := cur.getAppFn
    let F ← withLocalDeclD `t (← inferType y') fun t => do
      mkLambdaFVars #[t] (← wrap (mkAppN fn (args.set! k t)))
    let q ← mkCongrArg F p
    let old := (mkApp F y).headBeta
    let new := (mkApp F y').headBeta
    let q ← mkExpectedTypeHint q (← mkEq old new)
    prf ← Step.trans prf (some q)
    cur := mkAppN fn (args.set! k y')
  return (cur, prf)

def moveName : Name := `TriDHTT.CransPowers.Adjoint.Drinfeld.HalfBraiding.move

/-- The canonical form of a 1-cell: left whiskers, then right whiskers, by atomic objects. -/
def canon₁ (M : Expr) : Nat → Expr → MetaM Step
  | 0, f => return (f, none)
  | n + 1, f => do
    match peel₁? f with
    | none => do
      if let some h := f.getAppFn.constName? then
        if h == ``GrayMonoid.id₁ || h == ``Strict2CatCore.id₁ || h == ``Bicategory.id₁ then
          let (a, p) ← objNf M 40 f.appArg!
          if a == f.appArg! then return (f, none)
          if ← withReducible (isDefEq a f.appArg!) then return (f, none)
          let q ← mkM M ``arr_id_congr #[p]
          return (← rhsArr M q, some q)
      if f.isAppOf (drin `Mor.hom) && f.appArg!.isAppOf (drin `castMor) then
        let q ← mkAppM (drin `arr_castMor) #[f.appArg!.appArg!]
        let g ← rhsArr M q
        let q ← mkExpectedTypeHint q (← mkEq (← mkAppOptM ``Ctx.arr #[M, none, none, f])
          (← mkAppOptM ``Ctx.arr #[M, none, none, g]))
        return (g, some q)
      let (g, p) ← normArgs M (fun e => mkAppOptM ``Ctx.arr #[M, none, none, e]) f
      if g.isAppOf (drin `HalfBraiding.R) then
        if let .unit := objView g.appArg! then
          let q ← mkAppM (drin `arr_R_unit) #[g.getAppArgs[2]!]
          return (← rhsArr M q, ← Step.trans p (some q))
      return (g, p)
    | some (left, a, g) =>
      let (g', p) ← canon₁ M n g
      let p ← p.mapM fun p => mkM M (if left then ``arr_congrL else ``arr_congrR) #[a, p]
      let (h, q) ← if left then pushL M false 40 a g' else pushR M false 40 g' a
      let p ← Step.trans p q
      if p.isNone then return (f, none)
      return (h, p)

/-- Pull whiskers out of an interchanger. -/
def interN (M : Expr) (inv : Bool) : Nat → Expr → Expr → MetaM Step
  | 0, _, _ => throwError "dslide: canon"
  | n + 1, x, y => do
    match peel₁? y, peel₁? x with
    | some (false, d, y₁), _ =>
      let q ← mkM M (if inv then ``interInv_wR else ``inter_wR) #[x, y₁, d]
      let (t, p) ← interN M inv n x y₁
      let p ← p.mapM fun p => mkM M ``oR_congr #[d, p]
      return (← whisk₁ M true false d t, ← Step.trans (some q) p)
    | _, some (true, a, x₁) =>
      let q ← mkM M (if inv then ``interInv_wL else ``inter_wL) #[a, x₁, y]
      let (t, p) ← interN M inv n x₁ y
      let p ← p.mapM fun p => mkM M ``oL_congr #[a, p]
      return (← whisk₁ M true true a t, ← Step.trans (some q) p)
    | _, some (false, c, x₁) =>
      let q ← mkM M (if inv then ``interInv_wM else ``inter_wM) #[x₁, c, y]
      let (t, p) ← interN M inv n x₁ (← whisk₁ M false true c y)
      return (t, ← Step.trans (some q) p)
    | _, _ =>
      return (← flat M (← mkM M (if inv then ``GrayMonoid.interInv else ``GrayMonoid.inter) #[x, y]), none)

/-- Move right whiskers of a canonical 1-cell to the outside. -/
def outR (M : Expr) : Nat → Expr → MetaM Expr
  | 0, f => return f
  | n + 1, f => do
    -- collect left whiskers, then rebuild below the right ones
    let rec go : Nat → List Expr → Expr → MetaM Expr
      | 0, _, g => return g
      | k + 1, ls, g => do
        match peel₁? g with
        | some (true, a, h) => go k (a :: ls) h
        | some (false, c, h) => whisk₁ M false false c (← go k ls h)
        | none => ls.foldlM (fun acc a => whisk₁ M false true a acc) g
    go (n + 1) [] f

/-- Canonical form of the core of a cell. -/
def canonCore (M u : Expr) : MetaM Step := do
  if let some (dir, e) := isoParts? u then
    let fn := u.getAppFn.constName?.get!
    if e.isAppOf moveName then
      let (_, p) ← canon₁ M 40 e.appArg!
      let some p := p | return (u, none)
      let h := e.getAppArgs[2]!
      let q ← mkAppM (drin (if dir then `move_congr else `move_congr')) #[h, p]
      return (← rhsCell M q, some q)
    let wrap (e : Expr) : MetaM Expr := do
      mkAppM' (mkApp (mkConst ``Raw.pack) M) #[← mkAppM fn #[e]]
    let (e', p) ← normArgs M wrap e
    if e'.isAppOf (drin `HalfBraiding.hex) then
      let args := e'.getAppArgs
      if let .unit := objView args[3]! then
        let q ← mkAppM (drin (if dir then `hex_unL else `hex_unL')) #[args[2]!, args[4]!]
        return (← rhsCell M q, ← Step.trans p (some q))
      if let .unit := objView args[4]! then
        let q ← mkAppM (drin (if dir then `hex_unR else `hex_unR')) #[args[2]!, args[3]!]
        return (← rhsCell M q, ← Step.trans p (some q))
    if p.isNone then return (u, none)
    return (← mkAppM fn #[e'], p)
  let some h ← headR 20 u | return (u, none)
  let inv ← if h == ``GrayCategory.inter then pure false
    else if h == ``GrayCategory.interInv then pure true else return (u, none)
  let args := u.getAppArgs
  let x := args[args.size - 2]!
  let y := args.back!
  let (x', px) ← canon₁ M 40 x
  let (y', py) ← canon₁ M 40 y
  let isId (f : Expr) : Bool := match f.getAppFn.constName? with
    | some h => h == ``GrayMonoid.id₁ || h == ``Strict2CatCore.id₁ || h == ``Bicategory.id₁
    | none => false
  if isId x' || isId y' then
    let r (f : Expr) : MetaM Expr := do mkEqRefl (← mkAppOptM ``Ctx.arr #[M, none, none, f])
    let p₀ ← mkM M (if inv then ``interInv_congr else ``inter_congr)
      #[← px.getDM (r x), ← py.getDM (r y)]
    let q ← if isId x' then
        mkM M (if inv then ``flat_interInvL₁ else ``flat_interL₁) #[x'.appArg!, y']
      else mkM M (if inv then ``flat_interInvR₁ else ``flat_interR₁) #[x', y'.appArg!]
    return (← rhsCell M q, some (← mkEqTrans p₀ q))
  if px.isNone && py.isNone && (peel₁? x').isNone then
    -- only right whiskers of `y` can be moved
    let hasR := ((peel₁? y').any fun p => !p.1) || (y'.find? fun e =>
      e.isConstOf ``GrayMonoid.whiskerR || e.isConstOf ``GrayCore.whiskerR₂).isSome
    unless hasR do return (u, none)
  let yR ← outR M 40 y'
  let (y'', q) ← canon₁ M 40 yR
  unless ← same y'' y' do throwError "dslide: canon {y''} {y'}"
  let q ← q.mapM mkEqSymm
  let py ← Step.trans py q
  let refl (f : Expr) : MetaM Expr := do mkEqRefl (← mkAppOptM ``Ctx.arr #[M, none, none, f])
  let px ← px.getDM (refl x)
  let py ← py.getDM (refl y)
  let p₀ ← mkM M (if inv then ``interInv_congr else ``inter_congr) #[px, py]
  let (t, p) ← interN M inv 80 x' yR
  return (t, ← Step.trans (some p₀) p)

/-- The canonical form of a cell. -/
def canon₂ (M : Expr) : Nat → Expr → MetaM Step
  | 0, u => return (u, none)
  | n + 1, u => do
    match ← peel? u with
    | none =>
      let (v, p) ← canonCore M u
      let some p := p | return (u, none)
      -- the result may have right whiskers outside left ones
      let (w, q) ← rewhisk 80 v
      return (w, ← Step.trans (some p) q)
    | some (left, a, g) =>
      let (g', p) ← canon₂ M n g
      let p ← p.mapM fun p => mkM M (if left then ``oL_congr else ``oR_congr) #[a, p]
      let (h, q) ← if left then pushL M true 40 a g' else pushR M true 40 g' a
      let p ← Step.trans p q
      if p.isNone then return (u, none)
      return (h, p)
where
  /-- Normalize whiskers only. -/
  rewhisk : Nat → Expr → MetaM Step
  | 0, u => return (u, none)
  | n + 1, u => do
    match ← peel? u with
    | none => return (u, none)
    | some (left, a, g) =>
      let (g', p) ← rewhisk n g
      let p ← p.mapM fun p => mkM M (if left then ``oL_congr else ``oR_congr) #[a, p]
      let (h, q) ← if left then pushL M true 40 a g' else pushR M true 40 g' a
      let p ← Step.trans p q
      if p.isNone then return (u, none)
      return (h, p)

/-- Is a 1-cell visibly a composite? -/
def isComp₁ (f : Expr) : Bool :=
  match f.getAppFn.constName? with
  | some h => h == ``GrayMonoid.comp₁ || h == ``Strict2CatCore.comp₁ || h == ``Bicategory.comp₁
  | none => false

/-- Does a context still contain a composite 1-cell? -/
def hasComp₁ (e : Expr) : Bool :=
  (e.find? fun t => t.isAppOfArity ``Ctx.arr 4 && isComp₁ t.appArg!).isSome

/-- Canonical form of a context. -/
def canonCtx (M : Expr) : Nat → Expr → MetaM Step
  | 0, e => return (e, none)
  | n + 1, e => do
    match e.getAppFnArgs with
    | (``Ctx.comp, #[_, a, b]) =>
      let (a', p) ← canonCtx M n a
      let (b', q) ← canonCtx M n b
      if p.isNone && q.isNone then return (e, none)
      let p ← p.getDM (mkEqRefl a)
      let q ← q.getDM (mkEqRefl b)
      return (mkApp3 (mkConst ``Ctx.comp) M a' b', some (← mkM M ``ctx_congr #[p, q]))
    | (``Ctx.arr, #[_, _, _, f]) =>
      if isComp₁ f then
        -- a composite that the simplifier missed because of its boundaries
        let args := f.getAppArgs
        let g := args[args.size - 2]!
        let h := args.back!
        let q ← mkM M ``Ctx.arr_comp #[g, h]
        let q ← mkExpectedTypeHint q (← mkEq e (← mkAppM ``Ctx.comp #[
          ← mkAppOptM ``Ctx.arr #[M, none, none, g], ← mkAppOptM ``Ctx.arr #[M, none, none, h]]))
        let some (_, _, y) := (← instantiateMVars (← inferType q)).eq? | throwError "dslide: canon"
        let (z, p) ← canonCtx M n y
        return (z, ← Step.trans (some q) p)
      let (f', p) ← canon₁ M 40 f
      let some p := p | return (e, none)
      return (← mkAppOptM ``Ctx.arr #[M, none, none, f'], some p)
    | _ => return (e, none)

/-- Canonical form of a layer. -/
def canonLayer (M e : Expr) : MetaM Step := do
  match e.getAppFnArgs with
  | (``W, #[_, l, X, r]) =>
    let (l', p) ← canonCtx M 400 l
    let (r', q) ← canonCtx M 400 r
    let (X', t) ← match X.getAppFnArgs with
      | (``Raw.pack, #[_, _, _, _, _, u]) => do
        let (u', t) ← canon₂ M 40 u
        match t with
        | none => pure (X, none)
        | some t => pure (← mkAppM' (mkApp (mkConst ``Raw.pack) M) #[u'], some t)
      | _ => pure (X, none)
    if p.isNone && q.isNone && t.isNone then return (e, none)
    let p ← p.getDM (mkEqRefl l)
    let q ← q.getDM (mkEqRefl r)
    let t ← t.getDM (mkEqRefl X)
    return (mkApp4 (mkConst ``W) M l' X' r', some (← mkM M ``W_congr3 #[p, t, q]))
  | (``J, #[_, c]) =>
    let (c', p) ← canonCtx M 400 c
    let some p := p | return (e, none)
    return (mkApp2 (mkConst ``J) M c', some (← mkM M ``J_congr #[p]))
  | _ => canonCtx M 400 e

/-- Canonical form of a chain of layers or of a context. -/
def canonAll (M : Expr) : Nat → Expr → MetaM Step
  | 0, e => return (e, none)
  | n + 1, e => do
    match e.getAppFnArgs with
    | (``Raw.V, #[_, a, b]) =>
      let (a', p) ← canonLayer M a
      let (b', q) ← canonAll M n b
      if p.isNone && q.isNone then return (e, none)
      let p ← p.getDM (mkEqRefl a)
      let q ← q.getDM (mkEqRefl b)
      return (mkApp3 (mkConst ``Raw.V) M a' b',
        some (← mkCongr (← mkCongrArg (mkApp (mkConst ``Raw.V) M) p) q))
    | _ => canonLayer M e

/-- The ambient Gray monoid of a set or a context. -/
def ambient? (e : Expr) : Option Expr :=
  match e.getAppFnArgs with
  | (``Raw.V, #[M, _, _]) | (``W, #[M, _, _, _]) | (``J, #[M, _]) | (``Ctx.comp, #[M, _, _])
  | (``Ctx.arr, #[M, _, _, _]) | (``Raw.pack, #[M, _, _, _, _, _]) => some M
  | _ => none

/-- Simplify, then apply the basic rules layer by layer. -/
def nfLoop (c : Cfg) (e : Expr) : MetaM Simp.Result := do
  let (r, _) ← simp e c.ctx
  let mut cur ← instantiateMVars r.expr
  let mut res : Simp.Result := { r with expr := cur }
  for _ in [0:200] do
    let L := chain 400 cur
    let mut hit := false
    for i in [0:L.length] do
      if let some (y, p) ← force? c L[i]! then
        -- congruence under the prefix and before the tail
        let M := L[i]!.getAppArgs[0]!
        let y ← flat M y
        let tail := L.drop (i + 1)
        let mk (l : List Expr) : Option Expr := l.foldr (init := none) fun a b =>
          match b with
          | none => some a
          | some b => some (mkApp3 (mkConst ``Raw.V) M a b)
        let mut q := p
        let mut z := y
        if let some T := mk tail then
          q ← mkAppM ``block #[p, T]
          z := mkApp3 (mkConst ``Raw.V) M y T
        for a in (L.take i).reverse do
          q ← mkCongrArg (mkApp2 (mkConst ``Raw.V) M a) q
          z := mkApp3 (mkConst ``Raw.V) M a z
        res ← res.mkEqTrans { expr := z, proof? := some q }
        let (r', _) ← simp z c.ctx
        cur ← instantiateMVars r'.expr
        res ← res.mkEqTrans { r' with expr := cur }
        hit := true
        break
    unless hit do break
  return res

/-- An interchanger with an identity 1-cell below object whiskers. -/
def flatInter (e : Expr) : Bool :=
  let bad (f : Expr) : Bool :=
    let rec core : Nat → Expr → Bool
      | 0, _ => false
      | n + 1, f => match peel₁? f with
        | some (_, _, g) => core n g
        | none => match f.getAppFn.constName? with
          | some h => h == ``GrayMonoid.id₁ || h == ``Strict2CatCore.id₁ || h == ``Bicategory.id₁
          | none => false
    core 40 f
  (e.find? fun t => match t.getAppFn.constName? with
    | some h => (h == ``GrayCategory.inter || h == ``GrayCategory.interInv ||
        h == ``GrayMonoid.inter || h == ``GrayMonoid.interInv) &&
        t.getAppNumArgs ≥ 2 && (bad t.getAppArgs.back! || bad t.getAppArgs[t.getAppNumArgs - 2]!)
    | none => false).isSome

/-- Is there an identity 1-cell or an identity 2-cell below object whiskers? -/
def hasUnit (e : Expr) : Bool :=
  let isId (f : Expr) : Bool := match f.getAppFn.constName? with
    | some h => h == ``GrayMonoid.id₁ || h == ``Strict2CatCore.id₁ || h == ``Bicategory.id₁ ||
        h == ``GrayMonoid.id₂ || h == ``Strict2CatCore.id₂
    | none => false
  let rec core : Nat → Expr → Bool
    | 0, _ => false
    | n + 1, f => isId f ||
      (match f.getAppFn.constName? with
      | some h =>
        let args := f.getAppArgs
        if args.size < 2 then false
        else if h == ``GrayMonoid.whiskerL || h == ``GrayMonoid.whiskerL2 then core n args.back!
        else if h == ``GrayMonoid.whiskerR || h == ``GrayMonoid.whiskerR2 then
          core n args[args.size - 2]! else false
      | none => false)
  (e.find? fun t => (t.isAppOfArity ``Ctx.arr 4 && (core 40 t.appArg!) && !isId t.appArg!) ||
    (t.isAppOfArity ``Ctx.comp 3 && ((t.appArg!.isAppOfArity ``Ctx.arr 4 && isId t.appArg!.appArg!) ||
      (t.appFn!.appArg!.isAppOfArity ``Ctx.arr 4 && isId t.appFn!.appArg!.appArg!))) ||
    (t.isAppOfArity ``Raw.pack 6 && core 40 t.appArg!)).isSome

/-- Normal form with a proof, without the cache. -/
def nfRaw (c : Cfg) (e : Expr) : MetaM Simp.Result := do
  let e ← match ambient? e with
    | some M => flat M e
    | none => pure e
  let mut res ← nfLoop c e
  for _ in [0:4] do
    let some M := ambient? res.expr | break
    let again := hasComp₁ res.expr
    let (z, p) ← canonAll M 400 res.expr
    let some p := p | break
    res ← res.mkEqTrans { expr := z, proof? := some p }
    unless again || flatInter z || hasUnit z do break
    res ← res.mkEqTrans (← nfLoop c z)
  return res

/-- Normal form with a proof. -/
def nf (c : Cfg) (e : Expr) : MetaM Simp.Result := do
  let e ← instantiateMVars e
  if let some r := (← c.cache.get)[e]? then return r
  let r ← nfRaw c e
  c.cache.modify (·.insert e r)
  return r

def atoms : Nat → Expr → List Expr
  | 0, e => [e]
  | n + 1, e => match e.getAppFnArgs with
    | (``Ctx.comp, #[_, a, b]) => atoms n a ++ atoms n b
    | (``Ctx.one, _) => []
    | _ => [e]

structure Layer where
  M : Expr
  l : List Expr
  cell : Expr
  src : Expr
  tgt : Expr
  r : List Expr
  whole : Expr
  deriving Inhabited

def layer? (e : Expr) : Option Layer :=
  match e.getAppFnArgs with
  | (``W, #[M, l, X, r]) => match X.getAppFnArgs with
    | (``Raw.pack, #[_, _, _, f, g, u]) =>
      some { M, l := atoms 200 l, cell := u, src := f, tgt := g, r := atoms 200 r, whole := e }
    | _ => none
  | _ => none

def sameList : List Expr → List Expr → MetaM Bool
  | [], [] => return true
  | a :: as, b :: bs => do if ← same a b then sameList as bs else return false
  | _, _ => return false

/-- Remove `p` from the front. -/
def dropPre : List Expr → List Expr → MetaM (Option (List Expr))
  | [], bs => return some bs
  | a :: as, b :: bs => do if ← same a b then dropPre as bs else return none
  | _, _ => return none

def dropSuf (s l : List Expr) : MetaM (Option (List Expr)) := do
  if l.length < s.length then return none
  let n := l.length - s.length
  if ← sameList (l.drop n) s then return some (l.take n) else return none

def isUnitArr (e : Expr) : Bool :=
  match e.getAppFnArgs with
  | (``Ctx.arr, #[_, _, _, f]) =>
    match f.getAppFn.constName? with
    | some n => n == ``GrayMonoid.id₁ || n == ``Strict2CatCore.id₁ || n == ``Bicategory.id₁
    | none => false
  | _ => false

def mkArr (M f : Expr) : MetaM Expr := mkAppOptM ``Ctx.arr #[M, none, none, f]

/-- The atomic factors of a 1-cell. -/
def arrows (c : Cfg) (M f : Expr) : MetaM (List Expr) := do
  let e ← mkArr M f
  let r ← nf c e
  return (atoms 200 r.expr).filter fun a => !isUnitArr a

def mkCtx (M : Expr) : List Expr → MetaM Expr
  | [] => return mkApp (mkConst ``Ctx.one) M
  | [a] => return a
  | a :: as => do return mkApp3 (mkConst ``Ctx.comp) M a (← mkCtx M as)

def mkV (M a b : Expr) : Expr := mkApp3 (mkConst ``Raw.V) M a b

def mkChain (M : Expr) : List Expr → Expr
  | [] => M
  | [a] => a
  | a :: as => mkV M a (mkChain M as)

def isJ? (e : Expr) : Option Expr :=
  match e.getAppFnArgs with
  | (``J, #[_, c]) => some c
  | _ => none

/-- A proof of `c = l ⋄ arr f ⋄ r`, by normalizing the right side. -/
def edge? (c : Cfg) (d : Expr) (A : Expr) (f : Expr) : MetaM (Option Expr) := do
  let args := A.getAppArgs
  let e ← mkAppM ``Ctx.comp #[args[1]!, ← mkAppM ``Ctx.comp #[← mkArr args[0]! f, args[3]!]]
  let r ← nf c e
  if ← withReducible (isDefEq r.expr d) then return some (← mkEqSymm (← r.getProof))
  -- the boundaries of a chain agree, so unfolding may only be needed in indices
  if (atoms 200 r.expr).length == (atoms 200 d).length then
    if ← isDefEq r.expr d then
      return some (← mkExpectedTypeHint (← mkEqSymm (← r.getProof)) (← mkEq d e))
  return none

/-- Remove identity layers from a chain. -/
def dropJ (c : Cfg) (M : Expr) : List Expr → MetaM (List Expr × Expr)
  | [] => throwError "dslide: empty chain"
  | [a] => return ([a], ← mkEqRefl a)
  | a :: as => do
    let (as', p) ← dropJ c M as
    let p ← mkCongrArg (mkApp2 (mkConst ``Raw.V) M a) p
    let b := as'.head!
    match isJ? a, isJ? b with
    | some d, some _ =>
      let q ← mkM M ``J_J #[← mkEqRefl d]
      if ← withReducible (isDefEq a b) then return (as', ← mkEqTrans p q)
      return (a :: as', p)
    | some d, none =>
      let some B := layer? b | return (a :: as', p)
      let some h ← edge? c d b B.tgt | return (a :: as', p)
      let tail := as'.tail!
      let q ← if tail.isEmpty then mkM M ``J_V #[B.cell, h]
        else mkM M ``J_V' #[B.cell, h, mkChain M tail]
      return (as', ← mkEqTrans p q)
    | none, some d =>
      let some A := layer? a | return (a :: as', p)
      let some h ← edge? c d a A.src | return (a :: as', p)
      let tail := as'.tail!
      let q ← if tail.isEmpty then mkM M ``V_J #[A.cell, h]
        else mkM M ``V_J' #[A.cell, h, mkChain M tail]
      return (a :: tail, ← mkEqTrans p q)
    | none, none => return (a :: as', p)

/-- Normal form of a set, as a chain without identity layers. -/
def nfC (c : Cfg) (M e : Expr) : MetaM (Expr × Expr) := do
  let r ← nf c e
  let (l, p) ← dropJ c M (chain 400 r.expr)
  return (mkChain M l, ← mkEqTrans (← r.getProof) p)

/-- Restate `pf : x = y` between the normal forms of `x` and `y`. -/
def nfEq (c : Cfg) (M pf : Expr) : MetaM (Expr × Expr × Expr) := do
  let some (_, x, y) := (← instantiateMVars (← inferType pf)).eq? | throwError "dslide: not an equation"
  let (x', px) ← nfC c M x
  let (y', py) ← nfC c M y
  return (x', y', ← mkEqTrans (← mkEqSymm px) (← mkEqTrans pf py))

/-- Swap two adjacent layers, if they are independent. -/
def swap? (c : Cfg) (A B : Layer) : MetaM (Option (Expr × Expr × Expr)) := do
  let M := A.M
  let f ← arrows c M A.src
  let k ← arrows c M B.tgt
  -- `A` on the left
  if let some x ← dropPre A.l B.l then
    if let some mid ← dropPre f x then
      if let some y ← dropPre mid A.r then
        if let some z ← dropPre k y then
          if ← sameList z B.r then
            let pf ← mkM M ``exch #[← mkCtx M A.l, A.cell, B.cell, ← mkCtx M mid, ← mkCtx M B.r]
            let (x, y, pf) ← nfEq c M pf
            if ← withReducible (isDefEq x (mkV M A.whole B.whole)) then
              if let [b', a'] := chain 200 y then return some (b', a', pf)
  -- `A` on the right
  if let some x ← dropPre B.l A.l then
    if let some mid ← dropPre k x then
      if let some y ← dropPre mid B.r then
        if let some z ← dropPre f y then
          if ← sameList z A.r then
            let pf ← mkEqSymm (← mkM M ``exch
              #[← mkCtx M B.l, B.cell, A.cell, ← mkCtx M mid, ← mkCtx M A.r])
            let (x, y, pf) ← nfEq c M pf
            if ← withReducible (isDefEq x (mkV M A.whole B.whole)) then
              if let [b', a'] := chain 200 y then return some (b', a', pf)
  return none

/-- Lift an equality of tails under a prefix. -/
def underPre (M : Expr) : List Expr → Expr → MetaM Expr
  | [], p => return p
  | a :: as, p => do mkCongrArg (mkApp2 (mkConst ``Raw.V) M a) (← underPre M as p)

/-- Move the layer at position `i` up to position `j ≤ i`. -/
def bubble (c : Cfg) (M : Expr) (L : List Expr) (j : Nat) :
    Nat → MetaM (Option (List Expr × Expr))
  | 0 => do return some (L, ← mkEqRefl (mkChain M L))
  | i + 1 => do
    if i + 1 ≤ j then return some (L, ← mkEqRefl (mkChain M L))
    let some A := layer? L[i]! | return none
    let some B := layer? L[i + 1]! | return none
    let some (b', a', p) ← swap? c A B | return none
    let tail := L.drop (i + 2)
    let p ← if tail.isEmpty then pure p else mkAppM ``swap_tail #[p, mkChain M tail]
    let p ← underPre M (L.take i) p
    let L' := L.take i ++ [b', a'] ++ tail
    let some (L'', q) ← bubble c M L' j i | return none
    return some (L'', ← mkEqTrans p q)

/-- Bring to position `j` a layer equal to `b`. -/
def fetch (c : Cfg) (M : Expr) (L : List Expr) (j : Nat) (b : Expr) :
    MetaM (Option (List Expr × Expr)) := do
  let some B := layer? b | do
    if j < L.length then
      if ← same L[j]! b then return some (L, ← mkEqRefl (mkChain M L))
    return none
  for i in [j:L.length] do
    let some A := layer? L[i]! | continue
    if ← same A.cell B.cell then
      if let some (L', p) ← bubble c M L j i then
        if ← withReducible (isDefEq L'[j]! b) then return some (L', p)
  return none

/-- `mkChain (K ++ T) = V (mkChain K) (mkChain T)`. -/
def splitChain (M : Expr) (T : Expr) : List Expr → MetaM Expr
  | [] => throwError "dslide: empty block"
  | [a] => mkEqRefl (mkV M a T)
  | a :: as => do
    let p ← splitChain M T as
    let p ← mkCongrArg (mkApp2 (mkConst ``Raw.V) M a) p
    mkEqTrans p (← mkAppM ``unassoc #[a, mkChain M as, T])

def showLayer (e : Expr) : MetaM MessageData := do
  match layer? e with
  | some a =>
    let f (e : Expr) : Expr := if e.isApp then e.appArg! else e
    return m!"{a.l.map f} | {a.cell} | {a.r.map f}"
  | none => return m!"{e}"

structure Key where
  /-- the equation -/
  pf : Expr
  /-- is it an equation of sets? -/
  set : Bool
  deriving Inhabited

def Key.symm (k : Key) : MetaM Key := do
  return { k with pf := ← mkEqSymm k.pf }

/-- The equation inside a context. -/
def Key.at_ (M : Expr) (k : Key) (l r : Expr) : MetaM Expr :=
  mkM M (if k.set then ``set_in else ``pack_in) #[k.pf, l, r]

def mkKey (h : Expr) : MetaM Key := do
  let some (ty, _, _) := (← whnfR (← instantiateMVars (← inferType h))).eq? | throwError "dslide: not an equation"
  if ty.getAppFn.constName? == some ``Raw.SetC || (← whnfR ty).isForall then
    return { pf := h, set := true }
  else
    return { pf := h, set := false }

/-- Whisker a key by objects until its cell is `b`. -/
def reach (M b cell : Expr) : Nat → Key → MetaM (Option Key)
  | 0, _ => return none
  | n + 1, k => do
    if ← same b cell then return some k
    if k.set then return none
    let some (left, a, u) ← peel? b | return none
    let some k ← reach M u cell n k | return none
    if left then
      return some { k with pf := ← mkM M (if k.set then ``underSL else ``underL) #[a, k.pf] }
    else
      return some { k with pf := ← mkM M (if k.set then ``underSR else ``underR) #[k.pf, a] }

/-- Equations saying that two cells are inverse. -/
def inverses : List Name :=
  [``GrayCategory.inter_comp_inv, ``GrayCategory.inter_inv_comp,
   ``Bicategory.Iso2.hom_inv, ``Bicategory.Iso2.inv_hom,
   ``Pseudofunctor.mapComp_hom_inv, ``Pseudofunctor.mapComp_inv_hom,
   ``Pseudofunctor.mapId_hom_inv, ``Pseudofunctor.mapId_inv_hom,
   ``PseudonaturalTrans.nat_hom_inv, ``PseudonaturalTrans.nat_inv_hom,
   ``BicatAdjEquiv.unit_hom_inv, ``BicatAdjEquiv.unit_inv_hom,
   ``BicatAdjEquiv.counit_hom_inv, ``BicatAdjEquiv.counit_inv_hom,
   ``InvertibleModification.hom_inv, ``InvertibleModification.inv_hom]

/-- Find an equation in the list that says that `t` after `s` is an identity. -/
def inverseAtom? (t s : Expr) : MetaM (Option Expr) := do
  let some ht ← headR 20 t | return none
  let some hs ← headR 20 s | return none
  for n in inverses do
    let pf ← mkConstWithFreshMVarLevels n
    let (xs, _, ty) ← forallMetaTelescope (← inferType pf)
    let some (_, lhs, _) := ty.eq? | continue
    let args := lhs.getAppArgs
    if args.size < 2 then continue
    let a := args[args.size - 2]!
    let b := args.back!
    unless a.getAppFn.constName? == some ht && b.getAppFn.constName? == some hs do continue
    if ← withReducible (isDefEq a t) then
      let b ← instantiateMVars b
      if ← withReducible (isDefEq b s) then
        return some (← instantiateMVars (mkAppN pf xs))
    -- the boundaries may differ by unfolding
    if ← same t.getAppArgs.back! s.getAppArgs.back! then
      if ← isDefEq a t then
        if ← isDefEq (← instantiateMVars b) s then
          return some (← instantiateMVars (mkAppN pf xs))
  return none

/-- A proof that `t` after `s` is an identity. -/
def inverse? (M t s : Expr) : Nat → MetaM (Option Expr)
  | 0 => return none
  | n + 1 => do
    match ← peel? t, ← peel? s with
    | some (l, a, t'), some (l', a', s') =>
      if l == l' then
        if ← same a a' then
          let some h ← inverse? M t' s' n | return none
          return some (← mkM M (if l then ``cancelL else ``cancelR) #[a, h])
      return none
    | some _, none => return none
    | none, some _ => return none
    | none, none =>
      if let some h ← inverseAtom? t s then return some h
      if t.isAppOf ``Pseudofunctor.mapHom2 && s.isAppOf ``Pseudofunctor.mapHom2 then
        let some h ← inverseAtom? t.appArg! s.appArg! | return none
        return some (← mkM M ``map_cancel #[t.getAppArgs[2]!, h])
      return none

/-- Cancel one pair of inverse layers. -/
def cancelOne (c : Cfg) (M : Expr) (L : List Expr) :
    MetaM (Option (List Expr × Expr)) := do
  for i in [0:L.length] do
    let some A := layer? L[i]! | continue
    for j in [i + 1:L.length] do
      let some B := layer? L[j]! | continue
      let some h ← inverse? M A.cell B.cell 6 | continue
      -- state the boundary as it occurs in the chain
      let h ← mkExpectedTypeHint h (← flat M (← mkEq (← mkM M ``GrayMonoid.vcomp #[A.cell, B.cell])
        (← mkM M ``GrayMonoid.id₂ #[B.src])))
      let some (L', p) ← bubble c M L (i + 1) j | continue
      let some B' := layer? L'[i + 1]! | continue
      unless ← sameList A.l B'.l do continue
      unless ← sameList A.r B'.r do continue
      let ab := A.whole.getAppArgs
      let q ← mkM M ``W_cancel #[ab[1]!, ab[3]!, h]
      let some (_, _, d) := (← instantiateMVars (← inferType q)).eq? | continue
      let r ← nf c d
      let q ← mkEqTrans q (← r.getProof)
      let tail := L'.drop (i + 2)
      let mut q := q
      unless tail.isEmpty do
        let e₁ ← mkAppM ``unassoc #[L'[i]!, L'[i + 1]!, mkChain M tail]
        let e₂ ← mkAppM ``block #[q, mkChain M tail]
        q ← mkEqTrans e₁ e₂
      q ← underPre M (L'.take i) q
      let (L'', p') ← dropJ c M (L'.take i ++ [r.expr] ++ tail)
      return some (L'', ← mkEqTrans p (← mkEqTrans q p'))
  return none

def cancelAll (c : Cfg) (M : Expr) : Nat → List Expr → MetaM (List Expr × Expr)
  | 0, L => return (L, ← mkEqRefl (mkChain M L))
  | n + 1, L => do
    match ← cancelOne c M L with
    | none => return (L, ← mkEqRefl (mkChain M L))
    | some (L', p) =>
      let (L'', q) ← cancelAll c M n L'
      return (L'', ← mkEqTrans p q)

/-- `nfEq`, with inverse pairs cancelled. -/
def nfEqC (c : Cfg) (M pf : Expr) : MetaM (Expr × Expr × Expr) := do
  let (x, y, p) ← nfEq c M pf
  let (x', px) ← cancelAll c M 40 (chain 200 x)
  let (y', py) ← cancelAll c M 40 (chain 200 y)
  return (mkChain M x', mkChain M y', ← mkEqTrans (← mkEqSymm px) (← mkEqTrans p py))

/-- The inverse `s` of an invertible cell `t`, with a proof that `t` after `s` is an identity. -/
def invert? (M t : Expr) : Nat → MetaM (Option Expr)
  | 0 => return none
  | n + 1 => do
    if let some (l, a, t') ← peel? t then
      let some h ← invert? M t' n | return none
      return some (← mkM M (if l then ``cancelL else ``cancelR) #[a, h])
    let some ht ← headR 20 t | return none
    for n in inverses do
      let pf ← mkConstWithFreshMVarLevels n
      let (xs, _, ty) ← forallMetaTelescope (← inferType pf)
      let some (_, lhs, _) := ty.eq? | continue
      let args := lhs.getAppArgs
      if args.size < 2 then continue
      let a := args[args.size - 2]!
      unless a.getAppFn.constName? == some ht do continue
      if ← withReducible (isDefEq a t) then
        return some (← instantiateMVars (mkAppN pf xs))
    return none

/-- Multiply an equation `K ++ [t] = Y` on the right by the inverse of the layer `t`. -/
def dropLast (c : Cfg) (M : Expr) (ks : List Expr) (pf : Expr) :
    MetaM (Option (List Expr × Expr × Expr)) := do
  if ks.length < 2 then return none
  let t := ks.getLast!
  let some T := layer? t | return none
  let some h ← invert? M T.cell 8 | return none
  -- `h : vcomp cell s = id`
  let some (_, lhs, _) := (← instantiateMVars (← inferType h)).eq? | return none
  let s := lhs.getAppArgs.back!
  let args := t.getAppArgs
  let S ← mkAppM ``W #[args[1]!, ← mkAppM' (mkApp (mkConst ``Raw.pack) M) #[s], args[3]!]
  let pf ← mkCongrArg (← withLocalDeclD `z (← inferType S) fun z => mkLambdaFVars #[z] (mkV M z S)) pf
  let (x, y, pf) ← nfEqC c M pf
  return some (chain 200 x, y, pf)

/-- Multiply an equation `t :: K = Y` on the left by the inverse of the layer `t`. -/
def dropFirst (c : Cfg) (M : Expr) (ks : List Expr) (pf : Expr) :
    MetaM (Option (List Expr × Expr × Expr)) := do
  if ks.length < 2 then return none
  let t := ks.head!
  let some T := layer? t | return none
  let some h ← invert? M T.cell 8 | return none
  let some (_, lhs, _) := (← instantiateMVars (← inferType h)).eq? | return none
  let s := lhs.getAppArgs.back!
  let args := t.getAppArgs
  let S ← mkAppM ``W #[args[1]!, ← mkAppM' (mkApp (mkConst ``Raw.pack) M) #[s], args[3]!]
  let pf ← mkCongrArg (mkApp2 (mkConst ``Raw.V) M S) pf
  let (x, y, pf) ← nfEqC c M pf
  return some (chain 200 x, y, pf)

/-- Move the layer at position `i` to the end of a chain. -/
def sink (c : Cfg) (M : Expr) (L : List Expr) (i : Nat) :
    Nat → MetaM (Option (List Expr × Expr))
  | 0 => return none
  | n + 1 => do
    if i + 1 ≥ L.length then return some (L, ← mkEqRefl (mkChain M L))
    let some (L', p) ← bubble c M L i (i + 1) | return none
    let some (L'', q) ← sink c M L' (i + 1) n | return none
    return some (L'', ← mkEqTrans p q)

/-- Bring all layers of `ks` to the front of `L`; on failure report the bad position. -/
def fetchAll (c : Cfg) (M : Expr) (L ks : List Expr) :
    MetaM (Sum (List Expr × Expr) Nat) := do
  let mut cur := L
  let mut prf ← mkEqRefl (mkChain M L)
  let mut j := 0
  for k in ks do
    let some (L', p) ← fetch c M cur j k | return .inr j
    prf ← mkEqTrans prf p
    cur := L'
    j := j + 1
  return .inl (cur, prf)

/-- Match the left side of an equation at the front of `L`. Up to `miss` layers that are missing
are moved to the other side as inverses. -/
def matchKey (c : Cfg) (M : Expr) (L : List Expr) :
    Nat → Nat → List Expr → Expr → Expr → MetaM (Option (List Expr × Expr))
  | 0, _, _, _, _ => return none
  | n + 1, miss, ks, y, pf => do
    match ← fetchAll c M L ks with
    | .inl (cur, prf) =>
      let tail := cur.drop ks.length
      let ys := chain 200 y
      if tail.isEmpty then
        return some (ys, ← mkEqTrans prf pf)
      let T := mkChain M tail
      let p1 ← splitChain M T ks
      let p2 ← mkAppM ``block #[pf, T]
      let p3 ← mkEqSymm (← splitChain M T ys)
      return some (ys ++ tail, ← mkEqTrans prf (← mkEqTrans p1 (← mkEqTrans p2 p3)))
    | .inr i =>
      trace[dslide] "missing layer {i}: {← showLayer ks[i]!}"
      if miss == 0 then return none
      if let some (ks', q) ← sink c M ks i 100 then
        let some (ks, y, pf) ← dropLast c M ks' (← mkEqTrans (← mkEqSymm q) pf) | return none
        return ← matchKey c M L n (miss - 1) ks y pf
      if let some (ks', q) ← bubble c M ks 0 i then
        let some (ks, y, pf) ← dropFirst c M ks' (← mkEqTrans (← mkEqSymm q) pf) | return none
        return ← matchKey c M L n (miss - 1) ks y pf
      let some (ks, y, pf) ← dropLast c M ks pf | return none
      matchKey c M L n (miss - 1) ks y pf

/-- A proof that a chain of layers has at most one element. -/
def subPf₁ (M a : Expr) : MetaM Expr := do
  let some A := layer? a | throwError "dslide: not a layer {a}"
  let args := a.getAppArgs
  mkM M ``sub_W #[args[1]!, A.cell, args[3]!]
def subPf (M : Expr) : List Expr → MetaM Expr
  | [] => throwError "dslide: empty chain"
  | [a] => subPf₁ M a
  | a :: as => do mkM M ``sub_V #[← subPf₁ M a, ← subPf M as]

/-- Distribute a context over a chain that is an actual cell. -/
def distr (M l r : Expr) : List Expr → Expr → MetaM (List Expr × Expr)
  | [], _ => throwError "dslide: empty chain"
  | [a], _ => do
    let x ← mkAppM ``W #[l, a, r]
    return ([x], ← mkEqRefl x)
  | a :: as, ok => do
    let sa ← subPf₁ M a
    let sb ← subPf M as
    let p ← mkM M ``ok_dist #[sa, sb, ok, l, r]
    let (bs, q) ← distr M l r as (← mkM M ``ok_tail #[sa, sb, ok])
    let x ← mkAppM ``W #[l, a, r]
    let q ← mkCongrArg (mkApp2 (mkConst ``Raw.V) M x) q
    return (x :: bs, ← mkEqTrans p q)

/-- Prove an equation of objects by simplification. -/
def objEq? (c : Cfg) (M a b : Expr) : MetaM (Option Expr) := do
  if ← same a b then return some (← mkEqRefl a)
  let p ← flat M (← mkEq a b)
  let (r, _) ← simp p c.ctx
  if r.expr.isTrue then return some (← mkOfEqTrue (← r.getProof))
  return none

/-- A proof that a context is one actual 1-cell. -/
def arrPf (c : Cfg) (M : Expr) : List Expr → MetaM (Option (Expr × Expr × Expr))
  | [] => return none
  | [a] => do
    let (``Ctx.arr, #[_, x, y, f]) := a.getAppFnArgs | return none
    return some (x, y, ← mkM M ``isArr_one #[f])
  | a :: as => do
    let some (x', y', p) ← arrPf c M as | return none
    let (``Ctx.arr, #[_, y, z, f]) := a.getAppFnArgs | return none
    let some e ← objEq? c M y' y | return none
    return some (x', z, ← mkM M ``isArr_cons #[f, p, e])

/-- The context `l ⋄ arr f ⋄ r` of a layer. -/
def bdCtx (M a f : Expr) : MetaM Expr := do
  let args := a.getAppArgs
  mkAppM ``Ctx.comp #[args[1]!, ← mkAppM ``Ctx.comp #[← mkArr M f, args[3]!]]

/-- A proof `Bdy chain src tgt`, together with the target context. -/
def okChain (c : Cfg) (M : Expr) : List Expr → MetaM (Option (Expr × Expr))
  | [] => return none
  | [a] => do
    let some A := layer? a | return none
    let s ← bdCtx M a A.src
    let r ← nf c s
    let some (_, _, p) ← arrPf c M (atoms 200 r.expr) | return none
    let p ← mkM M ``isArr_eq #[← r.getProof, p]
    let args := a.getAppArgs
    return some (← mkM M ``bdy_layer #[args[1]!, A.cell, args[3]!, p], ← bdCtx M a A.tgt)
  | a :: as => do
    let some (hY, d) ← okChain c M as | return none
    let some A := layer? a | return none
    let r ← nf c (← bdCtx M a A.src)
    let r' ← nf c d
    unless ← withReducible (isDefEq r.expr r'.expr) do return none
    let h ← mkEqTrans (← r.getProof) (← mkEqSymm (← r'.getProof))
    let args := a.getAppArgs
    return some (← mkM M ``bdy_cons #[args[1]!, A.cell, args[3]!, hY, h], ← bdCtx M a A.tgt)

/-- The equation of a key in a context, between normal forms. -/
def Key.inCtx (c : Cfg) (M : Expr) (k : Key) (l r : Expr) :
    MetaM (Expr × Expr × Expr) := do
  let one := mkApp (mkConst ``Ctx.one) M
  if !k.set || (l == one && r == one) then return ← nfEqC c M (← Key.at_ M k l r)
  let (x, y, pf) ← nfEqC c M (← Key.at_ M k one one)
  let some (h, _) ← okChain c M (chain 200 x) | throwError "dslide: a key is not an actual cell"
  let ok ← mkM M ``Bdy.ok #[h]
  let ok' ← mkM M ``ok_eq #[pf, ok]
  let (_, dx) ← distr M l r (chain 200 x) ok
  let (_, dy) ← distr M l r (chain 200 y) ok'
  let mid ← mkM M ``set_in #[pf, l, r]
  nfEqC c M (← mkEqTrans (← mkEqSymm dx) (← mkEqTrans mid dy))

/-- Use a key whose right side starts with the layer `b`. -/
def useKey (c : Cfg) (M : Expr) (L : List Expr) (b : Expr) (strict : Bool) (key : Key) :
    MetaM (Option (List Expr × Expr)) := do
  let one := mkApp (mkConst ``Ctx.one) M
  let (_, y, _) ← nfEqC c M (← Key.at_ M key one one)
  let some B := layer? b | return none
  let some K := layer? (chain 200 y).head! | return none
  let some key ← reach M B.cell K.cell 6 key | return none
  let (_, y, _) ← nfEqC c M (← Key.at_ M key one one)
  let some K := layer? (chain 200 y).head! | return none
  unless ← same B.cell K.cell do return none
  let some l ← dropSuf K.l B.l | return none
  let some r ← dropPre K.r B.r | return none
  let (x, y, pf) ← key.inCtx c M (← mkCtx M l) (← mkCtx M r)
  matchKey c M L 40 (if strict then 0 else 40) (chain 200 x) y pf

/-- All ways to bring a layer of `R` to the front. -/
def fronts (c : Cfg) (M : Expr) (R : List Expr) : MetaM (List (List Expr × Expr)) := do
  let mut out := []
  for j in [0:R.length] do
    if let some r ← bubble c M R 0 j then out := out ++ [r]
  return out

/-- Rewrite with a key, one of whose layers on the left is the first layer of `L`. -/
def useKeyL (c : Cfg) (M : Expr) (L : List Expr) (miss : Nat) (key : Key) :
    MetaM (Option (List Expr × Expr)) := do
  let one := mkApp (mkConst ``Ctx.one) M
  let some B := layer? L.head! | return none
  let (x, _, _) ← nfEqC c M (← Key.at_ M key one one)
  let ks := chain 200 x
  for m in [0:min ks.length (miss + 1)] do
    let some K := layer? ks[m]! | continue
    let some key ← reach M B.cell K.cell 6 key | continue
    let (x, _, _) ← nfEqC c M (← Key.at_ M key one one)
    let ks := chain 200 x
    if m ≥ ks.length then continue
    let some K := layer? ks[m]! | continue
    unless ← same B.cell K.cell do continue
    let some l ← dropSuf K.l B.l | continue
    let some r ← dropPre K.r B.r | continue
    let (x, y, pf) ← key.inCtx c M (← mkCtx M l) (← mkCtx M r)
    if let some z ← matchKey c M L 40 miss (chain 200 x) y pf then return some z
  return none

/-- Rewrite with a key anywhere in a chain, with as few missing layers as possible. -/
def rwKey (c : Cfg) (M : Expr) (L : List Expr) (key : Key) (misses : List Nat := [0, 1, 2, 3, 4, 5]) :
    MetaM (Option (List Expr × Expr)) := do
  for miss in misses do
    for k in [key, ← key.symm] do
      for j in [0:L.length] do
        for (S, p) in ← fronts c M (L.drop j) do
          if let some (S', q) ← useKeyL c M S miss k then
            let q ← underPre M (L.take j) (← mkEqTrans p q)
            let L' := L.take j ++ S'
            let (L₁, q₁) ← dropJ c M L'
            let (L'', q') ← cancelAll c M 40 L₁
            return some (L'', ← mkEqTrans q (← mkEqTrans q₁ q'))
  return none

def slideCore (c : Cfg) (M : Expr) : Nat → List Expr → List Expr → List Key → MetaM Expr
  | 0, _, _, _ => throwError "dslide: out of fuel"
  | n + 1, L, R, keys => do
    if L.isEmpty || R.isEmpty then throwError "dslide: empty chains"
    if L.length == 1 && R.length == 1 then
      if ← withReducible (isDefEq L.head! R.head!) then return ← mkEqRefl L.head!
    let fs ← fronts c M R
    if L.length > 1 && R.length > 1 then
      for (R', r) in fs do
        if let some (L', p) ← fetch c M L 0 R'.head! then
          let q ← slideCore c M n L'.tail! R'.tail! keys
          let q ← mkCongrArg (mkApp2 (mkConst ``Raw.V) M L'.head!) q
          return ← mkEqTrans p (← mkEqTrans q (← mkEqSymm r))
    for strict in [true, false] do
      for (R', r) in fs do
        for i in [0:keys.length] do
          let k := keys[i]!
          for k in [k, ← k.symm] do
            if let some (L', p) ← useKey c M L R'.head! strict k then
              let (L₁, p₁) ← dropJ c M L'
              let (L'', p') ← cancelAll c M 40 L₁
              let q ← slideCore c M n L'' R' (keys.eraseIdx i)
              return ← mkEqTrans p (← mkEqTrans p₁ (← mkEqTrans p' (← mkEqTrans q (← mkEqSymm r))))
    if L.length == R.length then
      let mut ok := true
      for (a, b) in L.zip R do
        if ok then ok ← isDefEq a b
      if ok then
        let x := mkChain M L
        return ← mkExpectedTypeHint (← mkEqRefl x) (← mkEq x (mkChain M R))
    for i in [0:keys.length] do
      if let some (L', p) ← rwKey c M L keys[i]! [0] then
        return ← mkEqTrans p (← slideCore c M n L' R (keys.eraseIdx i))
      if let some (R', p) ← rwKey c M R keys[i]! [0] then
        return ← mkEqTrans (← slideCore c M n L R' (keys.eraseIdx i)) (← mkEqSymm p)
    for i in [0:keys.length] do
      if let some (L', p) ← rwKey c M L keys[i]! [1, 2, 3, 4] then
        return ← mkEqTrans p (← slideCore c M n L' R (keys.eraseIdx i))
      if let some (R', p) ← rwKey c M R keys[i]! [1, 2, 3, 4] then
        return ← mkEqTrans (← slideCore c M n L R' (keys.eraseIdx i)) (← mkEqSymm p)
    let ls ← L.mapM showLayer
    let rs ← R.mapM showLayer
    throwError "dslide: stuck, {keys.length} keys left\nleft:{indentD (MessageData.joinSep ls "\n")}\nright:{indentD (MessageData.joinSep rs "\n")}"

/-- Turn the goal into an equation between whiskered sets. -/
def topGoal (g : MVarId) : MetaM (MVarId × Expr × Expr × Expr) := g.withContext do
  let some (ty, u, v) := (← whnfR (← instantiateMVars (← g.getType))).eq? | throwError "dslide: goal is not an equation"
  let isSet := ty.getAppFn.constName? == some ``Raw.SetC || (← whnfR ty).isForall
  let g' ← if isSet then do
      let [g'] ← g.applyConst ``set_top | throwError "dslide: goal"
      pure g'
    else do
      unless ty.getAppFn.constName? == some ``GrayMonoid.Hom2 do
        throwError "dslide: the goal is not an equation of 2-cells of a Gray monoid"
      let args := ty.getAppArgs
      let W' (t : Expr) : MetaM Expr := do
        let X ← mkAppOptM ``Raw.pack #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, t]
        let one := mkApp (mkConst ``Ctx.one) args[0]!
        mkAppM ``W #[one, X, one]
      let new ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← W' u) (← W' v))
      g.assign (← mkAppOptM ``pack_top
        #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, u, v, new])
      pure new.mvarId!
  let some (_, x, y) := (← instantiateMVars (← g'.getType)).eq? | throwError "dslide: goal"
  let M := x.getAppArgs[0]!
  return (g', M, x, y)

syntax dslideUnf := " using " ident,+
syntax (name := dpathEq) "dpath_eq" (dslideUnf)? : tactic
syntax (name := dpasteNf) "dpaste_nf" (dslideUnf)? : tactic
syntax (name := dslideTac) "dslide" (" [" term,* "]")? (dslideUnf)? : tactic
/-- `dslide_rw [h₁, …] then [k₁, …]` rewrites the left side with the equations `hᵢ`, in order,
and then proves the goal like `dslide [k₁, …]`. -/
syntax (name := dslideRw) "dslide_rw" " [" term,* "]" (" then" " [" term,* "]")? (dslideUnf)? : tactic

def unfNames (s : Option (TSyntax ``dslideUnf)) : TacticM (Array Name) := do
  match s with
  | some s => match s with
    | `(dslideUnf| using $ids,*) => ids.getElems.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
    | _ => return #[]
  | none => return #[]

/-- Prove an equation of 1-cells of a Gray monoid by normalizing both sides. -/
@[tactic dpathEq] def evalPathEq : Tactic := fun stx => do
  match stx with
  | `(tactic| dpath_eq $[$u]?) => do
    let names ← unfNames u
    let g ← getMainGoal
    g.withContext do
      let some (ty, a, b) := (← whnfR (← instantiateMVars (← g.getType))).eq? | throwError "dpath_eq: goal"
      unless ty.getAppFn.constName? == some ``GrayMonoid.Hom do throwError "dpath_eq: goal"
      let M := ty.getAppArgs[0]!
      let c ← simpCtx M names
      let ra ← nf c (← mkArr M a)
      let rb ← nf c (← mkArr M b)
      let mid ← if ← withReducible (isDefEq ra.expr rb.expr) then mkEqRefl ra.expr
        else do
          unless isUnitArr ra.expr && isUnitArr rb.expr do
            throwError "dpath_eq: {ra.expr}\nis not\n{rb.expr}"
          let some h ← objEq? c M ra.expr.appArg!.appArg! rb.expr.appArg!.appArg!
            | throwError "dpath_eq: {ra.expr}\nis not\n{rb.expr}"
          mkM M ``arr_id_congr #[h]
      let p ← mkEqTrans (← ra.getProof) (← mkEqTrans mid (← mkEqSymm (← rb.getProof)))
      g.assign (← mkM M ``arr_inj #[p])
      replaceMainGoal []
  | _ => throwUnsupportedSyntax

syntax (name := darrEq) "darr_eq" (dslideUnf)? : tactic

/-- Prove an equation `arr f = arr g` by normalizing both sides. The endpoints may differ by
associativity and unit laws of objects. -/
@[tactic darrEq] def evalArrEq : Tactic := fun stx => do
  match stx with
  | `(tactic| darr_eq $[$u]?) => do
    let names ← unfNames u
    let g ← getMainGoal
    g.withContext do
      let some (_, a, b) := (← whnfR (← instantiateMVars (← g.getType))).eq? | throwError "darr_eq: goal"
      let some M := ambient? a | throwError "darr_eq: goal"
      let c ← simpCtx M names
      let ra ← nf c a
      let rb ← nf c b
      unless ← isDefEq ra.expr rb.expr do throwError "darr_eq: {ra.expr}\nis not\n{rb.expr}"
      g.assign (← mkEqTrans (← ra.getProof) (← mkEqSymm (← rb.getProof)))
      replaceMainGoal []
  | _ => throwUnsupportedSyntax

@[tactic dpasteNf] def evalPasteNf : Tactic := fun stx => do
  match stx with
  | `(tactic| dpaste_nf $[$u]?) => do
    let names ← unfNames u
    let g ← getMainGoal
    let (g', M, x, y) ← topGoal g
    g'.withContext do
      let c ← simpCtx M names
      let (x', px) ← nfC c M x
      let (y', py) ← nfC c M y
      let new ← mkFreshExprSyntheticOpaqueMVar (← mkEq x' y')
      g'.assign (← mkEqTrans px (← mkEqTrans new (← mkEqSymm py)))
      replaceMainGoal [new.mvarId!]
  | _ => throwUnsupportedSyntax

@[tactic dslideTac] def evalSlide : Tactic := fun stx => do
  match stx with
  | `(tactic| dslide $[[$ts,*]]? $[$u]?) => do
    let names ← unfNames u
    let g ← getMainGoal
    let (g', M, x, y) ← topGoal g
    g'.withContext do
      let c ← simpCtx M names
      let keys ← match ts with
        | some ts => ts.getElems.toList.mapM fun t => do mkKey (← elabTerm t.raw none)
        | none => pure []
      let (x', px) ← nfC c M x
      let (y', py) ← nfC c M y
      let (L, qx) ← cancelAll c M 40 (chain 200 x')
      let (R, qy) ← cancelAll c M 40 (chain 200 y')
      let p ← slideCore c M 200 L R keys
      let p ← mkEqTrans qx (← mkEqTrans p (← mkEqSymm qy))
      g'.assign (← mkEqTrans px (← mkEqTrans p (← mkEqSymm py)))
      replaceMainGoal []
  | _ => throwUnsupportedSyntax

@[tactic dslideRw] def evalSlideRw : Tactic := fun stx => do
  match stx with
  | `(tactic| dslide_rw [$ts,*] $[then [$us,*]]? $[$u]?) => do
    let names ← unfNames u
    let g ← getMainGoal
    let (g', M, x, y) ← topGoal g
    g'.withContext do
      let c ← simpCtx M names
      let keys ← match us with
        | some us => us.getElems.toList.mapM fun t => do mkKey (← elabTerm t.raw none)
        | none => pure []
      let (x', px) ← nfC c M x
      let (y', py) ← nfC c M y
      let mut (L, qx) ← cancelAll c M 40 (chain 200 x')
      let mut (R, qy) ← cancelAll c M 40 (chain 200 y')
      for t in ts.getElems do
        let k ← mkKey (← elabTerm t.raw none)
        if let some (L', q) ← rwKey c M L k then
          L := L'
          qx ← mkEqTrans qx q
        else if let some (R', q) ← rwKey c M R k then
          R := R'
          qy ← mkEqTrans qy q
        else
          let ls ← L.mapM fun a => (showLayer a : TacticM MessageData)
          let rs ← R.mapM fun a => (showLayer a : TacticM MessageData)
          throwErrorAt t "dslide_rw: no match\nleft:{indentD (MessageData.joinSep ls "\n")}\nright:{indentD (MessageData.joinSep rs "\n")}"
      let p ← slideCore c M 200 L R keys
      let p ← mkEqTrans qx (← mkEqTrans p (← mkEqSymm qy))
      g'.assign (← mkEqTrans px (← mkEqTrans p (← mkEqSymm py)))
      replaceMainGoal []
  | _ => throwUnsupportedSyntax
end Tac
end TriDHTT.CransPowers.Adjoint.Drinfeld
