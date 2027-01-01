# Axiom of Effective Choice

[AEC.lean](AEC.lean) formalizes selection with certificates in Lean 4. A solution supplies a single rule in an admitted class and a checked certificate at each well-formed input. The module proves certificate and obstruction soundness and shows that certified reductions compose.

The unrestricted schema is equivalent to ordinary family choice at the specified Lean universe levels. Presented finite menus admit a scan. For least-element selection, the finite-prefix obstruction is proved directly, and the indexed result specifies the encoding or diagonal hypotheses it uses. The two-point example rules out an equivariant selector for the swap. The equivalence extension proves that a unique accepted witness is preserved under equivalences that preserve acceptance.

## Symmetry and invariance

An admitted equivalence transports both witnesses and accepted witness–certificate pairs. Its action on pairs projects to its action on witnesses. An invariant selector must choose a value fixed by every admitted automorphism at the same input. The general obstruction allows a different automorphism to move each candidate.

When orbit representatives and equivalences from the representatives are given as data, a family of common fixed witnesses at the representatives is equivalent to a certified selector with invariant witnesses. The corresponding statement for common fixed pairs characterizes invariance of the entire certificate. Uniqueness of the certified witness suffices for witness invariance. If each selected witness has at most one accepted certificate, its certificate is invariant as well. A unit witness with two interchangeable Boolean certificates demonstrates why certificate invariance requires a separate argument.

[Quantitative.lean](Quantitative.lean) proves that the smallest orbit gives the exact number of external mark values needed to select equivariantly. For finite nonempty output spaces the minimum fixed width is the ceiling of its binary logarithm. [EvidenceGap.lean](EvidenceGap.lean) realizes every gap of $k$ bits with one witness and $2^k$ interchangeable certificates. See the [model and its limits](DISTILLATION.md#how-much-information-breaks-a-symmetry).

[Authorized.lean](Authorized.lean) characterizes which permitted mark spaces admit equivariant selection and proves the exact minimum width. [AuthorizedExamples.lean](AuthorizedExamples.lean) shows that requiring a full ranking instead of a certificate name can add arbitrarily many bits. See the [policy assumptions and bounds](DISTILLATION.md#what-if-the-policy-restricts-the-marks).

[FiniteDecoder.lean](FiniteDecoder.lean) builds an equivariant decoder or returns a blocking mark. [Supplier.lean](Supplier.lean) checks scoped grants and revocations and finds an authorized scheme within a bit budget. See the [authority assumptions and exact guarantees](DISTILLATION.md#who-may-supply-a-mark-and-how-do-we-decode-it) and [executable replay](SupplierReplay.lean).

[CardinalInformation.lean](CardinalInformation.lean) and [Impossibility.lean](Impossibility.lean) prove a sharp cardinal threshold and classify five disjoint grades. [GradeExamples.lean](GradeExamples.lean) exercises all five, including split and nonsplit extensions, free ultrafilters and the Hawaiian earring in a countable word model. See [the classification](DISTILLATION.md#when-is-selection-absolutely-impossible).

The [Hawaiian earring development](DISTILLATION.md#singular-homology-and-additive-sections)
proves that the winding map admits an additive section in the
[word model](AdditiveSection.lean) and independently in
[integral singular homology](GeometricSection.lean) of the shrinking
wedge. [HurewiczOne.lean](HurewiczOne.lean) proves the degree-one
comparison with based loops. [WordTraversal.lean](WordTraversal.lean)
realizes every coherent word by a continuous loop. [FullComparison.lean](FullComparison.lean)
proves that reading a loop gives a group isomorphism with the coherent
word group. It induces a permutation-equivariant isomorphism on integral
singular homology that preserves winding. [ControlledDiagrams.lean](ControlledDiagrams.lean)
constructs finite fillings with only finitely many possible maps on each
fixed circle, giving the equicontinuity needed by [UniformFillings.lean](UniformFillings.lean).
[GeometricCost.lean](GeometricCost.lean) proves that the exact
minimum number of external marks is the continuum for both all-ones
lifts and additive sections under circle permutations. See the
[geometric proof and the separation argument](DISTILLATION.md#what-can-symmetry-rule-out-on-the-geometric-earring).

[CategoricalOne.lean](CategoricalOne.lean) identifies the path presentation
naturally with Mathlib’s integral singular homology functor in degree one.
[CategoricalEarring.lean](CategoricalEarring.lean) connects this isomorphism
to `integralEquiv` and computes winding by applying the functor to each
circle projection. [CategoricalCost.lean](CategoricalCost.lean) transfers
the additive splitting and both continuum thresholds to the categorical
group. See the [proof and library interfaces](DISTILLATION.md#categorical-singular-homology-in-degree-one).

[PlanarEarring.lean](PlanarEarring.lean) proves that the shrinking wedge
is homeomorphic to the union of circles with center and radius $1/(i+1)$
on the real axis in the complex plane. [PlanarHomology.lean](PlanarHomology.lean)
transports winding and circle permutations through Mathlib’s singular
homology functor. [PlanarCost.lean](PlanarCost.lean) proves the additive
splitting and exact continuum costs for this planar space. See the
[homeomorphism and its action on winding](DISTILLATION.md#the-planar-hawaiian-earring).

Which permutations extend to the whole plane? [Only the identity](DISTILLATION.md#ambient-circle-permutations).
Every plane homeomorphism preserving this earring fixes each circle
setwise. [AmbientCost.lean](AmbientCost.lean) proves that restricting to
extendible permutations reduces the minimum alphabet for both an all-ones
lift and an additive section from the continuum to one mark (zero bits).

The [Riemann proof research roadmap](ROADMAP.md) tracks certificate cost,
spectral symmetry and transport between analytic proof routes.

## Verification

The module compiles on Lean 4.36.0 with warnings treated as errors. The [axiom audit](axiom-audit.txt) records the transitive dependencies of all 41 named declarations. Thirty-one have no axiom dependencies, including the 11 symmetry declarations. Nine use `propext`, with seven of those also using `Quot.sound`. Only `AEC.ZFCBoundary.ordinaryChoice_classical` uses `Classical.choice`. The equivalence with ordinary family choice uses the stated premises of its two implications.

Run the same kernel checks and compare the output from the repository root.

```sh
lean --version
lean -j 2 -o /tmp/AEC.olean AEC.lean > /tmp/aec-axiom-audit.txt
diff -u axiom-audit.txt /tmp/aec-axiom-audit.txt
```

## Complex square roots

[ComplexAEC.lean](ComplexAEC.lean) applies certified selection to the action of field automorphisms on `ℂ`. Complex conjugation fixes `−1` and moves every square root of it. Over any specified domain, a certified square-root selector commuting with field automorphisms between points of that domain exists exactly when every input `z` has a square root in `ℚ(z)`. The selector uses the first passing rational expression in a fixed enumeration. Its verifier requires the exact square equation.

The [complex axiom audit](complex-axiom-audit.txt) records 15 more declarations. Each depends transitively on `propext`, `Classical.choice`, and `Quot.sound`. The 41 core receipts are identical to the symmetry milestone. The extension uses Mathlib at the commit pinned in [lakefile.toml](lakefile.toml). The selector is formalized using classical exact tests on complex inputs.

```sh
lake exe cache get Mathlib.Analysis.Complex.Polynomial.Basic Mathlib.FieldTheory.Galois.Infinite Mathlib.RingTheory.AlgebraicIndependent.Adjoin Mathlib.Algebra.MvPolynomial.Equiv Mathlib.Data.Finsupp.Encodable Mathlib.Tactic.NormNum
lake build AEC
lake env lean -j 2 ComplexAEC.lean > /tmp/aec-complex-audit.txt
diff -u complex-axiom-audit.txt /tmp/aec-complex-audit.txt
```

## Executable algebraic selection

For a quadratic input with minimal polynomial `X² − tX + n`, run the exact
selector on its trace and norm. A result `[a,b]` means `a + b z` for the
distinguished root `z`. The same code works for either conjugate. The
[distillation](DISTILLATION.md) explains why the procedure is complete.

```sh
lake build ExactKernel
lake env lean --run Select.lean 6 1       # root [-1/2, 1/2]
lake env lean --run Select.lean 0 -2      # absent
lake env lean --run Select.lean 3 2       # reducible, exit 2
```

[ExactKernel.lean](ExactKernel.lean) runs with Std alone. [ExactAEC.lean](ExactAEC.lean)
packages the validated rule as an AEC solution and [ExactComplex.lean](ExactComplex.lean)
connects it to the fixed-root criterion. This replaces classical search on the
quadratic fragment. The original proof for arbitrary complex domains remains intact.

### Certifying a failed polynomial search

For general algebraic generators, [RootCertificates.lean](RootCertificates.lean)
gives the original local proof format. [CoverageKernel.lean](CoverageKernel.lean)
checks a list of root certificates and a polynomial identity that excludes
unlisted field roots. [Coverage.lean](Coverage.lean) derives the coverage
premise and proves the absence verdict under the minimal-polynomial hypothesis.
The [worked quartic example](DISTILLATION.md#when-can-a-failed-scan-prove-absence)
explains why the result over the degree-two field is decisive.

```bash
lake build Coverage CoverageFixtures CoverageControls
python coverage_producer.py '[-2,0,1]' '[[0,-1],[],[1]]' > /tmp/CoverReplay.lean
lake env lean /tmp/CoverReplay.lean
python test_coverage.py
```

The Python commands use SymPy 1.14.0. The Lean checks use the committed
[fixtures](CoverageFixtures.lean) and [negative controls](CoverageControls.lean)
without invoking Python. A rejected cover and a failed local search give
`unknown`, which leaves the mathematical question open. The general absence
theorem requires a genuine minimal polynomial. A computed verdict by itself
does not discharge that premise.

### Complete search for algebraic generators

[Kronecker.lean](Kronecker.lean) verifies arbitrary rational irreducibility
certificates by signed-divisor interpolation. [PrimitiveShift.lean](PrimitiveShift.lean)
shows how a rational shift separates every root outside the field.
[GeneralCover.lean](GeneralCover.lean) proves that every nonzero specialized
target has a checkable cover, including all multiplicities needed for divisibility.

[Generate.lean](Generate.lean) provides two executable searches. Given a valid
monic presentation, `AEC.RootCert.select` returns a certified root or proves
absence, including for constant and zero targets. For a nonzero target,
`generateCover` returns a full cover. Both try ordered hints first and then
enumerate finite evidence. Enumeration is provably terminating and can be
impractically slow. The Python search above retains its finite limits.

```bash
lake build GeneralControls
lake env lean --run GeneralReplay.lean
```

[GeneralControls.lean](GeneralControls.lean) includes the shifted quartic for
`Y² − 3` over `ℚ(√2)`. [GeneralReplay.lean](GeneralReplay.lean) exercises the
search, including altered identities and an unhinted zero equation.
See the [proof and assumptions](DISTILLATION.md#how-can-we-certify-every-algebraic-input).

### Accelerated certificate generation

[FastGenerate.lean](FastGenerate.lean) adds `AEC.RootCert.Fast.generate`,
`Fast.generateCover` and `Fast.select`. Pass `{}` for the default search
budget. These routines try exact arithmetic first and invoke the exhaustive
search on a miss. The original validity and nonzero-target premises still apply.
For bounded work alone, use `Fast.evidence?` or `Fast.cover?`.
Here `none` means unknown. For `Fast.select`, `none` proves absence.

```bash
lake build FastControls
lake env lean -j2 --run FastBench.lean --bench
```

See the [algorithm, proof boundaries and benchmark](DISTILLATION.md#how-can-we-find-certificates-efficiently)
and the [recorded medians](fast-benchmark.csv). A capped baseline reports only
the elapsed time for the first 8,192 trials.

### Adaptive generation without exhaustive proof search

Use [AdaptiveGenerate.lean](AdaptiveGenerate.lean) for an unhinted total search.
It widens the fast proposal limits, checks bounded field coordinates and
constructs full covers by rational elimination and interpolation. The proof
of termination works even if every fast proposal misses.

| Entry point in `AEC.RootCert.Adaptive` | Assumption | Result |
|---|---|---|
| `generate low p h` | `Valid low` | Checked evidence, including for the zero target |
| `select low p h` | `Valid low` | A fixed root expression or certified absence |
| `generateCover low p h` | `NonzeroInput low p` | A checked cover of every field root |
| `round low p k`, `coverRound low p k` | None | One round only. A miss is inconclusive |

```bash
lake build AdaptiveControls
lake env lean -j2 --run AdaptiveBench.lean --bench
```

See the [completeness argument](DISTILLATION.md#how-can-we-avoid-enumerating-proofs)
and [stress measurements](adaptive-benchmark.csv). The arithmetic search can
still be costly in field degree, coefficient height and interpolation grid size.

### Selection without Cartesian arithmetic grids

[Direct.lean](Direct.lean) exports `AEC.RootCert.Radix.select low p h`.
It checks short root proposals and Eisenstein exclusions before using the
complete [separating shift search](GridFree.lean). Both paths avoid the
coordinate tuples and interpolation grids from #7. The old interfaces
remain available for comparison.

- `Radix.select` requires `Valid low`. It returns a checked root expression
  or proves absence, including correct handling of the zero equation.
- `Radix.generateCover` requires `NonzeroInput low p` and returns a menu
  covering all field roots. The coverage guarantee is a Lean theorem about
  this computation. Keep the input and computation when relying on an empty menu.
- `Radix.direct` and `Radix.stage` can return an inconclusive outer `none`.
  A successful stage with an empty list certifies absence for a valid input.

```bash
lake build RadixControls
lake env lean -j2 --run RadixBench.lean --bench
```

[Explicit bounds](DISTILLATION.md#what-work-is-bounded) cover probe counts,
scalar scans and elimination projections. A single integer sample can still
be large. There is no polynomial bit-time guarantee.

### Polynomial bit bound for a family of radicals

[BitSelect.lean](BitSelect.lean) adds a bounded generator for dense
$Y^n-aX^k$ and a total selector for arbitrary equations.

- `AEC.RootCert.Bit.bounded low p` returns `.found w`, `.absent` or
  `.unknown`. Use `Bit.decode w` to obtain the existing polynomial certificate.
  A failed rational norm test certifies absence for the given presentation.
- `Bit.certified_bound` proves a decisive answer within an explicit
  degree-nine bit-cost polynomial on `Supported` inputs. In particular,
  $n\mid k$, $\gcd(n,\deg m)=1$ and either $k=0$ or $m(0)\ne0$ suffice.
  The bound counts generation of the raw witness in the stated model.
- `Bit.select low p h` retains the general guarantee on a valid presentation
  and delegates **unknown** to #8. Polynomial bit complexity for the
  unrestricted selector remains open.

See the [cost model and completeness proof](DISTILLATION.md#when-is-the-cost-polynomial-in-the-original-input)
and [paired measurements](bit-benchmark.csv).

```bash
lake build BitControls
lake env lean -j2 --run BitBench.lean --bench
```

### Reproduce the audits

Run from the repository root in Bash with the pinned toolchain.

```bash
mapfile -t imports < <(sed -n 's/^import \(Mathlib[^ ]*\)$/\1/p' *.lean | sort -u)
lake exe cache get "${imports[@]}"
lake env bash verify-exact.sh
```

The original exact-root extension covers 83 project declarations and five standard
library probes. Separate fixtures cover the polynomial coverage extension. The older 41 core and 15 complex receipts are unchanged.
See the [audit table](DISTILLATION.md#what-the-audit-shows) for the dependency breakdown.

The 115 receipts cover 1,810 entries, including 72 for the accelerator,
115 for the adaptive generator, 76 for single-evaluation recovery, 125
for the bit-bounded generator, 36 for quantitative symmetry, 31 for authorized marking,
72 for supplier authority and finite decoding, 169 for cardinal information and impossibility,
247 for singular homology and additive sections, 109 for the geometric
comparison and information cost, 22 for finite fillings and their limits,
117 for the proof of injectivity, 122 for the categorical comparison,
96 for the planar comparison, 51 for the complexity controls and 41 for
ambient permutations and their costs.
The 75 coverage entries
include 14 generated verdicts, 12 successful coverage checks and 14 controls.
Use `python check_coverage.py` for an additional exact-arithmetic cross-check
on 50 targets. This optional check has no role in the Lean proof.
