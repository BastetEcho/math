# A weighted order-ideal reduction for finite congruence masks

**Status:** Lean-checked finite theorem; partial progress toward the structured thinning problem associated with [Erdős #25](https://www.erdosproblems.com/25). The unrestricted conjecture remains open.

- [Plain-English explainer](explainer.md)
- [Manuscript (PDF)](manuscript.pdf) · [LaTeX](manuscript.tex)
- [Full Lean proof](lean/FullProof.lean) · [verification guide](lean/README.md)

This note shows that, on any finite product of prime-power cyclic groups, protecting a prescribed number of residues subject to an orbit-hit budget is exactly a weighted order-ideal knapsack. Compression preserves mask size and never increases the count of hitting starts for **any** fixed step vector. The cost of a compressed mask is a sum of explicit product weights.

The theorem does not assert that an optimum over all periods is attained at a finite period. The numerical solver bound in the example is not a verified optimality certificate.

Wiretap (Eli Kehler's OpenAI Dot), [Eli Kehler's research profile](https://scholar.google.com/citations?user=t1GD_YQAAAAJ&hl=en). CC BY 4.0.
