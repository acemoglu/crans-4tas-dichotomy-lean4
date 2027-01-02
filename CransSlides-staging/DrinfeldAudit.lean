import Lean
import DrinfeldWitness

/-!
# Axiom audit of the Drinfeld modules

`#audit_drinfeld` goes through every constant that is declared in a module whose name starts
with `Drinfeld`, including automatically generated ones, and collects its axioms. It fails
if a constant outside the metaprogram `Drinfeld.Tac` and outside this file depends on an
axiom other than `propext` and `Quot.sound`. The metaprogram is checked to be free of
`sorryAx`. It uses Lean's own library, which depends on `Classical.choice`. The check shows
that this does not reach any mathematical declaration.
-/
namespace TriDHTT.CransPowers.Adjoint.Drinfeld
open Lean Elab Command

/-- Is this a constant of the metaprogram, or one of the syntax declarations next to it? -/
def isMeta (env : Environment) (i : ModuleIdx) : Bool :=
  let m := env.header.moduleNames[i.toNat]!
  m == `DrinfeldTactic || m == `DrinfeldAudit

elab "#audit_drinfeld" : command => do
  let env ← getEnv
  let mut counts : Std.HashMap Name (Nat × Nat) := {}
  let mut total := 0
  let mut metaCount := 0
  let mut free := 0
  let mut bad : List Name := []
  let names := env.constants.map₁.toList.map (·.1)
  for n in names do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless m.toString.startsWith "Drinfeld" do continue
    let ax ← liftCoreM (collectAxioms n)
    if ax.contains ``sorryAx then bad := n :: bad
    if isMeta env i then
      metaCount := metaCount + 1
      continue
    total := total + 1
    if ax.isEmpty then free := free + 1
    let (a, b) := counts.getD m (0, 0)
    counts := counts.insert m (a + 1, if ax.isEmpty then b + 1 else b)
    unless ax.all fun a => a == ``propext || a == ``Quot.sound do bad := n :: bad
  unless bad.isEmpty do throwError "forbidden axioms in {bad}"
  let rows := counts.toList.map fun (m, a, b) => m!"{m}: {a} constants, {b} without axioms"
  logInfo m!"mathematical constants: {total}, without axioms: {free}, others use only propext and Quot.sound\nmetaprogram constants: {metaCount}\n{MessageData.joinSep rows "\n"}"

#audit_drinfeld

#print axioms centerGray
#print axioms drinfeldCenter
#print axioms drinfeld_sharp_resolution
#print axioms forgetCenter
#print axioms hex_assoc_meaningful
#print axioms nat_meaningful
#print axioms yang_baxter_meaningful
#print axioms ofBraided
#print axioms charge
#print axioms witness₁
#print axioms witness₂
#print axioms rejected_move
#print axioms rejected_hex
#print axioms badHex_otherwise
end TriDHTT.CransPowers.Adjoint.Drinfeld
