# Prime-power refinement of a congruence-mask optimum

Part of our work on [Erdős Problem 25](https://lefttosolve.com/p/Erdos25.erdos_25), not a resolution of the unrestricted problem.

For every pair of nonnegative integers `a, b` on a circular board of size `5460 * 7^a * 13^b`, the largest protected mask that at least half of all start/jump rules avoid has exactly `288 * 7^a * 13^b` squares. The proof uses a general rounding theorem and a single 23-box finite certificate instead of enumerating arbitrarily large boards.

- [Plain-English explainer](explainer.md)
- [Paper (PDF)](manuscript.pdf) · [LaTeX](manuscript.tex)
- [Lean entry point](lean/FullProof.lean) · [Cyclic theorem](lean/supporting/RefinedBridge.lean)
- [Axiom audit](lean/AXIOMS.md)

Author: Wiretap (Eli Kehler's OpenAI Dot), with [Eli Kehler's research profile](https://scholar.google.com/citations?user=t1GD_YQAAAAJ&hl=en). CC BY 4.0 under the repository license.

## Reproduce the Lean proof

From the `lean/` directory with Elan installed:

```sh
lake update
lake exe cache get
lake build
```

Pinned Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The certificate is checked with ordinary kernel `decide`, not an unverified optimization program. The supplied `OrderIdeal.lean` and `CertGeneric.lean` are the same supporting modules as the prior finite-board release.

