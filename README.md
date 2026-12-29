# Axiom of Effective Choice

[AEC.lean](AEC.lean) formalizes selection with certificates in Lean 4. A solution supplies a single rule in an admitted class and a checked certificate at each well-formed input. The module proves certificate and obstruction soundness and shows that certified reductions compose.

The unrestricted schema is equivalent to ordinary family choice at the specified Lean universe levels. Presented finite menus admit a scan. For least-element selection, the finite-prefix obstruction is proved directly, and the indexed result specifies the encoding or diagonal hypotheses it uses. The two-point example rules out an equivariant selector for the swap. The equivalence extension proves that a unique accepted witness is preserved under equivalences that preserve acceptance.

## Verification

The module compiles on Lean 4.36.0 with warnings treated as errors. The [axiom audit](axiom-audit.txt) records the transitive dependencies of all 30 named declarations. Twenty have no axiom dependencies. Nine use `propext`, with seven of those also using `Quot.sound`. Only `AEC.ZFCBoundary.ordinaryChoice_classical` uses `Classical.choice`. The equivalence with ordinary family choice uses the stated premises of its two implications.

Run the same kernel checks and compare the output from the repository root.

```sh
lean --version
lean -j 2 -o /tmp/AEC.olean AEC.lean > /tmp/aec-axiom-audit.txt
diff -u axiom-audit.txt /tmp/aec-axiom-audit.txt
```
