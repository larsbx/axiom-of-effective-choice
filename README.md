# Axiom of Effective Choice

[AEC.lean](AEC.lean) formalizes selection with certificates in Lean 4. A solution supplies a single rule in an admitted class and a checked certificate at each well-formed input. The module proves certificate and obstruction soundness and shows that certified reductions compose.

The unrestricted schema is equivalent to ordinary family choice at the specified Lean universe levels. Presented finite menus admit a scan. For least-element selection, the finite-prefix obstruction is proved directly, and the indexed result specifies the encoding or diagonal hypotheses it uses. The two-point example rules out an equivariant selector for the swap. The equivalence extension proves that a unique accepted witness is preserved under equivalences that preserve acceptance.

## Symmetry and invariance

An admitted equivalence transports both witnesses and accepted witness–certificate pairs. Its action on pairs projects to its action on witnesses. An invariant selector must choose a value fixed by every admitted automorphism at the same input. The general obstruction allows a different automorphism to move each candidate.

When orbit representatives and equivalences from the representatives are given as data, a family of common fixed witnesses at the representatives is equivalent to a certified selector with invariant witnesses. The corresponding statement for common fixed pairs characterizes invariance of the entire certificate. Uniqueness of the certified witness suffices for witness invariance. If each selected witness has at most one accepted certificate, its certificate is invariant as well. A unit witness with two interchangeable Boolean certificates demonstrates why certificate invariance requires a separate argument.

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
