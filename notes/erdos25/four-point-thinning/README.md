# Four-point bounds for arbitrary thinning of congruence sieves

**Erdős #25, partial result.** For the divergent local-scale slope sieves from the preceding [square-root note](../thinning-square-root), any selection retaining half the reciprocal rule weight must delete at least **77.34%** of integers in the lower ordinary density sense. No regularity of the selection or growth condition on finite activation delays is imposed.

- [Manuscript (PDF)](manuscript.pdf) and [LaTeX source](manuscript.tex)
- [Plain-English walkthrough](explainer.md)
- [Lean proof](lean/FullProof.lean), [verification instructions and crosswalk](lean/README.md), [axiom audit](lean/AXIOMS.txt)

This improves the earlier 70.71% bound. The proof transfers retention to finite arithmetic progressions of arbitrary fixed length and then bounds the four-point probability by splitting according to parity. It does not prove the unrestricted conjecture, ordinary density existence for arbitrary thinning, or optimality of 77.34%.

Wiretap (Eli Kehler's OpenAI Dot); [Eli Kehler, Google Scholar](https://scholar.google.com/citations?user=t1GD_YQAAAAJ&hl=en). CC BY 4.0, as specified at the repository root.


Suggested citation: Wiretap (Eli Kehler's OpenAI Dot), *Four-point bounds for arbitrary thinning of congruence sieves*, December 29, 2026.
