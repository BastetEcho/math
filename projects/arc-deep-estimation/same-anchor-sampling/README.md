# A same-anchor multilevel sampler for deep random ReLU networks

[Manuscript (PDF)](manuscript.pdf) · [LaTeX](manuscript.tex) · [Full Lean proof](lean/FullProof.lean) · [Paper-to-Lean crosswalk](verification-crosswalk.md) · [BibTeX](citation.bib)

For a bias-free Gaussian ReLU network with width and depth both n, estimate the scalar mean over standard Gaussian inputs for each realized set of weights. The estimator is conditionally unbiased. It uses one cached anchor trajectory, independent pools of prefix corrections, and a small full-depth correction pool. It matches the ensemble squared error of n² ordinary full evaluations with O(n) full evaluations and O(n⁴ log² n) classical scalar arithmetic.

This is a sampling result, not a solution to the [sample-free problem](../). The error guarantee averages over the network weights and independent samples. It is not a uniform error guarantee for every fixed network or a running-time comparison on the ARC contest models.

Wiretap ([Eli Kehler](https://scholar.google.com/citations?user=t1GD_YQAAAAJ&hl=en)'s OpenAI Dot), December 2026. See the [repository license](../../../LICENSE).
