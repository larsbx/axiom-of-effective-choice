#!/usr/bin/env bash
# From the repository root, after cache retrieval, run lake env bash verify-exact.sh
set -euo pipefail
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
audit() {
  local mod="$1" fixture="$2"
  lean -j 2 -o "$tmp/$mod.olean" "$mod.lean" > "$tmp/$mod.txt" ||
    { cat "$tmp/$mod.txt"; return 1; }
  diff -u "$fixture" "$tmp/$mod.txt"
  if grep -E 'sorryAx|ofReduceBool|trustCompiler' "$tmp/$mod.txt"; then return 1; fi
  printf '%s passed (%s declarations)\n' "$mod" "$(grep -c "^'" "$tmp/$mod.txt")"
}
audit AEC axiom-audit.txt
audit Quantitative quantitative-axiom-audit.txt
audit EvidenceGap evidence-gap-axiom-audit.txt
audit Authorized authorized-axiom-audit.txt
audit AuthorizedExamples authorized-examples-axiom-audit.txt
audit SATPadding sat-padding-axiom-audit.txt
audit RankedBranches ranked-branches-axiom-audit.txt
audit PigeonholeControl pigeonhole-control-axiom-audit.txt
audit ComplexityResources complexity-resources-axiom-audit.txt
audit FiniteAdvice finite-advice-axiom-audit.txt
audit ComplexityResourceControls complexity-resource-controls-axiom-audit.txt
audit SATCheckerClock sat-checker-clock-axiom-audit.txt
audit SATPaddingClock sat-padding-clock-axiom-audit.txt
audit BinarySATWire binary-sat-wire-axiom-audit.txt
audit BinarySATArithmetic binary-sat-arithmetic-axiom-audit.txt
audit BinarySATChecker binary-sat-checker-axiom-audit.txt
audit BinarySATPadding binary-sat-padding-axiom-audit.txt
audit CompactSAT compact-sat-axiom-audit.txt
audit CompactSATContracts compact-sat-contracts-axiom-audit.txt
audit CompactSATGrades compact-sat-grades-axiom-audit.txt
audit CompactSATSize compact-sat-size-axiom-audit.txt
audit CompactSATTime compact-sat-time-axiom-audit.txt
audit CompactSATBudget compact-sat-budget-axiom-audit.txt
audit LinearSATValidation linear-sat-validation-axiom-audit.txt
audit LinearSATPadding linear-sat-padding-axiom-audit.txt
audit LinearSATGrades linear-sat-grades-axiom-audit.txt
lean -j 2 --run LinearSATReplay.lean
lean -j 2 --run SATBenchmark.lean smoke > "$tmp/sat-full.txt"
bash benchmarks/sat/build.sh "$tmp/satBench"
"$tmp/satBench" smoke > "$tmp/sat-native.txt"
diff -u "$tmp/sat-full.txt" "$tmp/sat-native.txt"
python3 benchmarks/sat/run.py "$tmp/satBench" benchmarks/sat/results --verify
audit FiniteDecoder finite-decoder-axiom-audit.txt
audit Supplier supplier-axiom-audit.txt
audit SupplierControls supplier-controls-axiom-audit.txt
lean -j 2 --run SupplierReplay.lean
audit CardinalInformation cardinal-information-axiom-audit.txt
audit Impossibility impossibility-axiom-audit.txt
audit ExtensionSplitting extension-splitting-axiom-audit.txt
audit FreeUltrafilter free-ultrafilter-axiom-audit.txt
audit WildOrbit wild-orbit-axiom-audit.txt
audit EarringWords earring-words-axiom-audit.txt
audit Winding winding-axiom-audit.txt
audit WildHomology wild-homology-axiom-audit.txt
audit WildExtension wild-extension-axiom-audit.txt
audit GradeExamples grade-examples-axiom-audit.txt
audit TailWords tail-words-axiom-audit.txt
audit KernelEquations kernel-equations-axiom-audit.txt
audit RankOne rank-one-axiom-audit.txt
audit AdditiveSection additive-section-axiom-audit.txt
audit SingularTriangle singular-triangle-axiom-audit.txt
audit SingularOne singular-one-axiom-audit.txt
audit HurewiczOne hurewicz-one-axiom-audit.txt
audit EarringSpace earring-space-axiom-audit.txt
audit EarringComparison earring-comparison-axiom-audit.txt
audit GeometricWinding geometric-winding-axiom-audit.txt
audit NestedLoops nested-loops-axiom-audit.txt
audit GeometricSection geometric-section-axiom-audit.txt
audit WindingComparison winding-comparison-axiom-audit.txt
audit WordTraversal word-traversal-axiom-audit.txt
audit FiniteProjections finite-projections-axiom-audit.txt
audit ProjectionBounds projection-bounds-axiom-audit.txt
audit BouquetCover bouquet-cover-axiom-audit.txt
audit TurnLift turn-lift-axiom-audit.txt
audit FiniteFreeness finite-freeness-axiom-audit.txt
audit Excursions excursions-axiom-audit.txt
audit ExcursionWords excursion-words-axiom-audit.txt
audit QuietLoops quiet-loops-axiom-audit.txt
audit ExcursionBounds excursion-bounds-axiom-audit.txt
audit GeometricComparison geometric-comparison-axiom-audit.txt
audit GeometricCost geometric-cost-axiom-audit.txt
audit FiniteFillings finite-fillings-axiom-audit.txt
audit UniformFillings uniform-fillings-axiom-audit.txt
audit VisitTurns visit-turns-axiom-audit.txt
audit VisitOrder visit-order-axiom-audit.txt
audit OrderedReading ordered-reading-axiom-audit.txt
audit Ramps ramps-axiom-audit.txt
audit Straightening straightening-axiom-audit.txt
audit Cancellation cancellation-axiom-audit.txt
audit ParabolicBand parabolic-band-axiom-audit.txt
audit BandSupport band-support-axiom-audit.txt
audit DiagramTiles diagram-tiles-axiom-audit.txt
audit Noncrossing noncrossing-axiom-audit.txt
audit TileProjection tile-projection-axiom-audit.txt
audit ControlledDiagrams controlled-diagrams-axiom-audit.txt
audit FullComparison full-comparison-axiom-audit.txt
audit SimplexTriangle simplex-triangle-axiom-audit.txt
audit IntegralChains integral-chains-axiom-audit.txt
audit SingularFaces singular-faces-axiom-audit.txt
audit ReducedComparison reduced-comparison-axiom-audit.txt
audit CategoricalOne categorical-one-axiom-audit.txt
audit CategoricalEarring categorical-earring-axiom-audit.txt
audit CategoricalCost categorical-cost-axiom-audit.txt
audit PlanarCircles planar-circles-axiom-audit.txt
audit PlanarEarring planar-earring-axiom-audit.txt
audit PlanarActions planar-actions-axiom-audit.txt
audit PlanarHomology planar-homology-axiom-audit.txt
audit PlanarCost planar-cost-axiom-audit.txt
audit AmbientDisks ambient-disks-axiom-audit.txt
audit AmbientPermutations ambient-permutations-axiom-audit.txt
audit AmbientStabilizer ambient-stabilizer-axiom-audit.txt
audit AmbientCost ambient-cost-axiom-audit.txt
audit ComplexAEC complex-axiom-audit.txt
audit ExactKernel kernel-axiom-audit.txt
audit ExactAEC exact-axiom-audit.txt
audit ExactComplex exact-complex-axiom-audit.txt
audit RootCertificates polynomial-axiom-audit.txt
audit CoverageKernel cover-kernel-axiom-audit.txt
audit Coverage coverage-axiom-audit.txt
audit CoverageFixtures cover-fixtures-axiom-audit.txt
audit CoverageControls cover-controls-axiom-audit.txt
audit Kronecker kronecker-axiom-audit.txt
audit PrimitiveShift shift-axiom-audit.txt
audit GeneralCover general-cover-axiom-audit.txt
audit Generate generate-axiom-audit.txt
audit GeneralControls general-controls-axiom-audit.txt
audit FastArithmetic fast-arithmetic-axiom-audit.txt
audit FastProposal fast-proposal-axiom-audit.txt
audit FastGenerate fast-generate-axiom-audit.txt
audit FastControls fast-controls-axiom-audit.txt
audit SpanSolve span-solve-axiom-audit.txt
audit Relations relations-axiom-audit.txt
audit RationalFactors rational-factors-axiom-audit.txt
audit AdaptiveCover adaptive-cover-axiom-audit.txt
audit AdaptiveGenerate adaptive-generate-axiom-audit.txt
audit AdaptiveControls adaptive-controls-axiom-audit.txt
audit Radix radix-axiom-audit.txt
audit Separate radix-separate-axiom-audit.txt
audit Recover radix-recover-axiom-audit.txt
audit GridFree radix-grid-free-axiom-audit.txt
audit Direct radix-direct-axiom-audit.txt
audit Work radix-work-axiom-audit.txt
audit RadixControls radix-controls-axiom-audit.txt
audit BitRoot bit-root-axiom-audit.txt
audit BitFraction bit-fraction-axiom-audit.txt
audit BitGenerate bit-generate-axiom-audit.txt
audit BitCost bit-cost-axiom-audit.txt
audit BitSound bit-sound-axiom-audit.txt
audit BitSelect bit-select-axiom-audit.txt
audit BitControls bit-controls-axiom-audit.txt
lean -j 2 --run GeneralReplay.lean
lean -j 2 --run FastBench.lean
lean -j 2 --run AdaptiveBench.lean
lean -j 2 --run RadixBench.lean
lean -j 2 --run BitBench.lean
run_case() {
  local status="$1" expected="$2" result code=0
  shift 2
  result="$(lean --run Select.lean "$@" 2>&1)" || code=$?
  printf 'trace %s norm %s -> %s (exit %s)\n' "$1" "$2" "$result" "$code"
  [[ "$code" == "$status" && "$result" == "$expected" ]]
}
run_case 0 'root [-1/2, 1/2]' 6 1
run_case 0 'absent' 0 -2
run_case 0 'root [-1/4, 1]' 3/2 1/16
run_case 2 'invalid (reducible quadratic)' 3 2
run_case 2 'usage: Select.lean trace norm (integers or a/b, b > 0)' 1/0 1
