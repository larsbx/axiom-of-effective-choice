# Effective choice in Riemann proof research

This roadmap starts with the certified selector and symmetry results in the
[distillation](DISTILLATION.md#what-can-effective-choice-add-to-the-riemann-proofs).
A work item is complete when it names the input and admissible choices,
supplies replayable evidence, and records the assumptions and cost of the
selection. These milestones concern the mathematical constructions exposed
by the proofs.

| Milestone | Home | Evidence to produce |
| --- | --- | --- |
| Measure the cost of selecting a residual witness | [Arakelov N6](https://github.com/larsbx/arakelov-hodge-index/pull/17), with the general finite selector contract in AEC | Start with the widths straddling $\log 2$ and the unconditional short-strip control. Measure cutoff size, candidate attempts, precision, certificate size, and verified margin. Extend the first-prime benchmark to the full defect with rigorous enclosures and moment-spanning lifts. |
| Identify canonical spectral data and the cost of choosing coordinates | AEC symmetry and cardinal information | Model the basis-change action on a harmonic eigenspace. Compare the projector, unit vectors and ordered bases. Determine what is fixed and what extra marks suffice under the full unitary action and under arithmetic subgroups that preserve the supplied data. |
| Transport evidence between formulations | AEC certified reductions | Use $\zeta$, a primitive Dirichlet character and the automorphic $L$-function of $\Delta$ as controls. Pin conventions for Euler factors, completions and critical lines. Prove the transport of zero multiplicities and the relevant witness certificate. Use a ramified twist as a control for omitted local factors. |
| Reconstruct each decisive proof step | Mathematical exposition in AEC | Start with the object forced by a hypothetical off-line zero. Trace the nonvanishing, size or sign certificate, and the contradiction. Attach each step to an exact statement and source revision. Identify existence proofs whose choices still lack a uniform implementation. |

## Upstream pins

- The Alpöge–Claude edition and independent checks anchor the classical and
  Dirichlet cases. [Sutherland's RH and Dirichlet GRH verification](https://math.mit.edu/~drew/grh/)
- The Dedekind comparison uses OpenAI commit **0a7d702ba75d** and the
  corresponding independent audit. [Dedekind RH verification](https://math.mit.edu/~drew/erh/)
- The higher-rank Hodge comparison uses **constantterm/gln at 2e2c0bfdd88e**,
  including the checked standard and Rankin–Selberg result.
  [Grand RH verification](https://math.mit.edu/~drew/gln/)
- The separate arithmetic tensor curve comparison uses **openai/math at
  a2bbc6fd79ca59f967fa6599169d1e688ca75185**. Its Grand RH challenge is stated
  for incomplete Euler products. The manuscript's harmonic multiplicity
  claim is tracked as its own comparison target.
  [Pinned scope and formal challenge](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/389.md)
