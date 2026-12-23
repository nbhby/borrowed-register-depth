# The exact cost of returning a borrowed register

In a unital ring a nonzero target of least admissible product length t takes exactly 2t+2 calls in an intertwining read and write protocol that restores a borrowed register. For an explicit identity transfer on two-component columns the minimum is six over the integers and four over the rationals and modulo every n greater than one.

For a closed protocol both coefficient sums vanish. Grouping the transferred coefficient first by reads and then by writes saves one term in each expression. These bounds are simultaneously sharp because successive writes can update an auxiliary value by a difference. The integral example converts a classical local versus global conjugacy obstruction into an exact call count. The determinant of an integral intertwiner reduces modulo 5 to 0, 2 or 3, excluding both integer units. A different intertwiner may be chosen at every modulus.

## Statement and scope

The general theorem assumes existence and minimality of a factor count and a nonzero target. Word records all sequential choices of admissible coefficients by their transfer coefficients. The matrix result quantifies over all initial input, borrowed and output vectors. The empty word covers the zero case separately.

- Section 1, Theorem 1, nonzero case → `ReturnDepth.exact_depth`
- Section 2, Proposition 2, including arbitrary columns → `ReturnDepth.six_vs_four`

Read Challenge.lean first. Each intentional statement placeholder there is assigned to a proof in Solution.lean. The files are separate modules. They must not be imported together. The proof file contains no placeholders or custom axioms.

## Reproduce

Use Git, Elan and the exact toolchain in lean-toolchain. From this directory run

~~~sh
lake exe cache get Mathlib.Data.ZMod.Basic Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.Linarith Mathlib.Data.Matrix.Basic Mathlib.Tactic.Abel Mathlib.Data.Nat.Factorization.Basic Mathlib.RingTheory.Coprime.Basic Mathlib.Tactic.FinCases Mathlib.LinearAlgebra.CrossProduct Mathlib.LinearAlgebra.Matrix.ToLin
lake build
~~~

The cache command fetches the necessary Mathlib modules. Lake builds both targets and reports the expected statement placeholders only in Challenge. For independent comparison on Linux with bubblewrap available, follow the [starter verification script at the recorded revision](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/scripts/verify-comparator.sh) in a clean checkout. It adds the bundled NanoDa and con-ron kernels to the local verifier configuration. Local testing on Windows used separate compilation and export, followed by a statement comparison, an axiom check and all three kernels without Linux isolation. No registry verification is claimed.

## Mathematical background

- OpenAI model, [Arithmetic tensor geometry (11 December 2026)](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md). Inspiration for arithmetic restrictions and operational costs; the Lean statements do not assume its theorems.

- Afandi, Rebecca. [Conjugacy of Integral Matrices over Algebraic Extensions](https://arxiv.org/abs/2109.02130).
- Xu, Siyao. [Reversible Logic Synthesis with Minimal Usage of Ancilla Bits](https://arxiv.org/abs/1506.03777).
- Patel, K. N., Markov, I. L., Hayes, J. P.. [Efficient Synthesis of Linear Reversible Circuits](https://arxiv.org/abs/quant-ph/0302002).

The source note and its fingerprint, the exact proof mapping and the review record are in formalization.yaml. The configuration follows [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6) under its own [Apache-2.0 terms](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/LICENSE). The Lean repository is licensed under Apache-2.0. The standalone manuscript is not included in this repository or covered by that license. Bo Zhou ([ORCID](https://orcid.org/0009-0002-2407-244X)), Shanghai Jiao Tong University, initiated and directed the broader research and coordinated the exploration. Astra agents materially contributed to problem formulation, derivations, examples, formal proofs, literature searches and writing. The review is AI-led and machine-checked; no independent full human proof review or journal review is claimed. This metadata is a local draft pending final author approval.
