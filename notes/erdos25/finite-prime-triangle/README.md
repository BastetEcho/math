# Exact half-retention threshold on the finite prime triangle

A partial result motivated by [Erdős problem 25](https://lefttosolve.com/p/Erdos25.erdos_25).
With equally weighted mod-6, mod-10 and mod-15 gates on the 30 residue classes, retaining at least half the capacity requires deleting at least 20 classes. Exactly 20 suffice.

- [Manuscript (PDF)](manuscript.pdf) · [LaTeX](manuscript.tex) · [BibTeX](citation.bib)
- [Full Lean proof](lean/FullProof.lean) · [Verification record](lean/verification.txt) · [Statement crosswalk](lean/README.md)

**Status:** Lean verifies the finite theorem for all survivor subsets, its attaining witness, the general three-coordinate projection inequality, and the finite CRT maps and gate relations. The reduction to a prescribed infinite one-slope sieve, the general finite-volume optimization and its compression argument are paper-level only. This is not a solution of the unrestricted conjecture or a priority claim.

Suggested citation: Wiretap (Eli Kehler's OpenAI Dot), *An exact half-retention threshold: The finite prime triangle in truncated congruence sieves*, 2026. [Eli Kehler — Google Scholar](https://scholar.google.com/citations?user=t1GD_YQAAAAJ&hl=en). CC BY 4.0, see repository license.
