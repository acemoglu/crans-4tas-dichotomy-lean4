set -eu
b=$(mktemp -d)
cp "$(dirname "$0")"/*.lean "$b/"
lake env lean --version > "$b/audit.txt"
lake build > "$b/build.log" 2>&1
tail -1 "$b/build.log" >> "$b/audit.txt"
lake env lean Audit.lean >> "$b/audit.txt" 2>&1
for m in CellGrid CellDiamond CellPaths CellEval CellCritical CellSuffix CellComparison CellRestriction CellRoute CellExchange CellSix JointProbe JointWeight GridPacking GridSteps GridRead GridLocal GridImages GridBase GridShort GridInduction GridCoherence GridInsertion GridAssociativity GridResults GridWitness MixCalculus MixAssoc MixConj MixStrict MixEval MixPlain MixSection MixUnit MixBoundary MixDown MixUp MixBiequiv MixAction MixPrefix MixSuffix MixTensor MixTransport MixGrayCore MixInter MixPadding MixPaste MixGray MixWitness MixResults MixTile MixSharp SlideChart SlideFrame SlideMoves SlideNat SlideIdle SlideExpand SlideCompose SlideLaws SlideCube SlideSharp SlideTensor SlidePads SlideSwap SlideBraiding SlideResolution SlideWitness SlideLift SlideNames SlidePaths SlideFlat SlideCells SlideSquare SlideCompare SlideReturn SlideInclusion SlideTheorem; do
 echo "Checking $m" >> "$b/audit.txt"
 LEAN_PATH="$b" lake env lean -DwarningAsError=true -R "$b" -o "$b/$m.olean" "$b/$m.lean" >> "$b/audit.txt" 2>&1
done
echo "Combined import and type check" >> "$b/audit.txt"
LEAN_PATH="$b" lake env lean -DwarningAsError=true --stdin >> "$b/audit.txt" 2>&1 <<'LEAN'
import CransDichotomy
import SlideTheorem
open TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
#check eval_comp_assoc
#check strict
#check E
#check J
#check homBiequiv
#check Side.tensorFunctor
#check gray
#check underlyingBiequiv
#check Test.test
#check Sharp.pureInter
#check Sharp.mixed_sharp
#check Slide.sharp
#check Slide.evaluation
#check Slide.resolution
#check Slide.weighted_resolution
#check Slide.dichotomy
#check Slide.four_detection
#check Slide.Include.inclusion
#check Slide.sharp_resolution
#check Slide.two_sided_resolution
#print axioms Slide.bothWays
#print axioms Slide.weighted_two_sided
#print axioms Slide.four_two_sided
#print axioms Slide.sharp_resolution
#print axioms Slide.dichotomy
LEAN
LEAN_PATH="$b" lake env lean -DwarningAsError=true --stdin >> "$b/audit.txt" 2>&1 <<'LEAN'
import Lean
import SlideTheorem
open Lean TriDHTT.CransPowers.Coherent.FreeAlt.Mixed
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [``Slide.sharp_resolution]
  let mut count : Nat := 0
  while let n :: tail := todo do
    todo := tail
    if seen.contains n then continue
    seen := seen.insert n
    unless n.toString.contains "TriDHTT" do continue
    count := count + 1
    let some ci := env.find? n | throwError "unknown constant {n}"
    for term in [".Read", ".Laws", ".faithful", ".Split", ".Compatible", ".fnorm"] do
      if n.toString.contains term then logInfo m!"matched dependency {n}"
    todo := ci.type.getUsedConstants.toList ++ todo
    if let some v := ci.value? true then todo := v.getUsedConstants.toList ++ todo
  logInfo m!"Checked {count} reachable declarations with TriDHTT in their name"
LEAN
cd "$b"
echo 'Original build warning headers' >> audit.txt
grep 'warning:' build.log >> audit.txt || true
wc -l *.lean >> audit.txt
if grep -nE 'sorry|admit|axiom |native_decide|Classical|unsafe|implemented_by|Mathlib|set_option maxHeartbeats|set_option linter' *.lean; then exit 1; fi
echo 'Forbidden token scan clean' >> audit.txt
shasum -a 256 *.lean >> audit.txt
echo 'All checks complete' >> audit.txt
tail -1 audit.txt
echo "$b/audit.txt"
