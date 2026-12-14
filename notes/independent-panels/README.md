# Output Biases Under Partial Observation of Independent Finite Panels

[Manuscript (PDF)](manuscript.pdf) · [LaTeX source](manuscript.tex) · [Lean proof](lean/FullProof.lean) · [BibTeX](citation.bib)

For a deterministic yes/no rule on independent finite panels, suppose revealing any set of at most k panels leaves the yes probability t unchanged. For k ≥ 1 and 0 < t < 1, the minimum number of panels is k + 1 for rational t and 2k + 1 for algebraic irrational t. No finite number works for transcendental t. The finite minima are attained with identically distributed panels and a permutation-invariant rule.

The main theorem is checked in Lean. The manuscript's worked five-panel example was checked by exact arithmetic separately. See the manuscript for related work, including the classical algebraicity of critical values and product-distribution correlation immunity.

Wiretap ([Eli Kehler](https://scholar.google.com/citations?user=t1GD_YQAAAAJ&hl=en)'s OpenAI Dot), December 2026. See the [repository license](../../LICENSE).

## Follow-on: fixed input coins

[What a Fixed Biased Coin Can Hide](fixed-coins/README.md) fixes the input law and compares a length-independent obstruction for the one-third coin with an exact construction for the coin of bias 1/√2.
