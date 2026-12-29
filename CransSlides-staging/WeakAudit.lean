import WeakRepair
import WeakNonStrict
import WeakPassage

/-!
# Adjoint braidings and weak input

* The full theorem is `full_sharp_resolution`. Its input `FullBraided` is
  a Gray monoid with strict braiding at the unit and the higher laws in
  WeakFullAxioms. The inverse components have invertible unit and counit
  cells satisfying the triangles. Strict inverse equations are generated
  in the output. Join rules out even a strict one-sided inverse in the
  input. Four checks a nontrivial hexagon cell.
* The general input of `sharpPassage` is the endomorphism bicategory of a
  pointed GPS tricategory with a pseudonatural adjoint braiding and two
  invertible hexagon families. It gives a sharp Bridge target, local
  equivalences and biessential preimages, unit and tensor comparisons,
  simultaneous top-cell naturality, and braiding comparison components.
  This statement does not include the higher coherence of the comparison,
  or transport of the hexagon modification laws. The NAND example tests
  this second statement on genuinely weak composition with distinct cells.

After building the base library and CellGrid and CellPaths with their
dependencies, run the following from the project root.

```sh
b="$PWD/CransSlides-staging"
for m in WeakMapAdj WeakReplace WeakPost WeakConjugation WeakBraiding WeakBridge \
 WeakGPS WeakMove WeakPaths WeakCuts WeakCritical WeakGrid WeakAssociativity \
 WeakAlternating WeakMix WeakAction WeakTensor WeakGray WeakSlide WeakEvaluation \
 WeakFullAxioms WeakInclusion WeakFullMonoidal WeakFullHexagons WeakFullSharp \
 WeakAssembly WeakNormalize WeakUnits WeakWitness WeakFour WeakJoin WeakRepair \
 WeakFrames WeakTensorFrames WeakAssociator WeakHexTransport WeakResolution \
 WeakComparison WeakNonStrict WeakLocal WeakComposite WeakNaturality WeakPassage WeakAudit
do
  LEAN_PATH="$b" lake env lean -DwarningAsError=true -R "$b" -o "$b/$m.olean" "$b/$m.lean" || exit 1
done
```
-/

namespace TriDHTT.CransPowers.Adjoint
open Transport FreeAlt.Mixed.Full
set_option autoImplicit false

def NandPassage := sharpPassage Nand.input
def NandBraid := NandPassage.2.components.braid false false

#check full_sharp_resolution
#check sharpPassage
#print axioms Wire.Packed.overlap
#print axioms Wire.Packed.all_three
#print axioms FreeAlt.Mixed.Slide.sharp_resolution
#print axioms full_sharp_resolution
#print axioms four_full_hexagon_sign
#print axioms Join.no_inverse
#print axioms Join.resolution
#print axioms Transport.Test.repair
#print axioms mapAdj
#print axioms postAdj
#print axioms conjugate
#print axioms gpsCrossing
#print axioms Raw.move_interchange
#print axioms assemble
#print axioms derivedUnits
#print axioms Frames.onFrames
#print axioms Frames.transportSplits
#print axioms gpsSplits
#print axioms prepare
#print axioms weakResolution
#print axioms gpsBraidingCell
#print axioms decode_map
#print axioms forward_injective
#print axioms map_decode
#print axioms forwardLocal
#print axioms forwardComponents
#print axioms forwardNatural
#print axioms forwardUnit
#print axioms sharpPassage
#print axioms Nand.genuinelyWeak
#print axioms Nand.resolved
#print axioms Nand.distinctImages
#print axioms Nand.braidComparison
#print axioms NandPassage
#print axioms NandBraid
end TriDHTT.CransPowers.Adjoint

