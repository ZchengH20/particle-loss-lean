# When Entanglement Persistence Meets Fragility under Particle Loss

**Zicheng Han, Wanchen Zhang, and Xiande Zhang** · [Read the paper (PDF)](paper/manuscript.pdf)

How many particles can a quantum state lose while its surviving subsystems remain entangled? This repository accompanies the paper with Lean 4 proofs of selected steps connecting particle loss, branch overlaps, and combinatorial covering.

本仓库收录论文及其部分结果的 Lean 4 证明，包括丢失阈值的覆盖计数、偏转置的纠缠判据，以及一个六粒子码例。

## What is verified?

| Module | Results |
| --- | --- |
| [LossProfile](ParticleLoss/LossProfile.lean) | Exact thresholds for a family of overlap sets, covering and packing bounds, and the counting argument for the single-loss dimension bound. |
| [QuantumCertificates](ParticleLoss/QuantumCertificates.lean) | Purity inequalities under explicit hypotheses, a negative-partial-transpose certificate for maximally correlated matrices, and the endpoint of the appendix eigenvalue formula. |
| [ExampleSix](ParticleLoss/ExampleSix.lean) | An explicit length-six ternary code with four words. Every pair agrees at exactly one site, and every site is witnessed by a pair. |

The [verification log](Verification.txt) records successful checks of 19 results and lists their axiom dependencies. The full rigidity theorem, the quantum lifting theorem for split-threshold Armstrong codes, and the final dimension formulas remain to be formalized.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan), then run these commands from the directory containing `lakefile.toml`. The project pins Lean 4.33.0 and the mathlib revision.

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

To check just the six-site example with Lean 4.33.0, run `lean ParticleLoss/ExampleSix.lean`. This example uses only the Lean standard library.
