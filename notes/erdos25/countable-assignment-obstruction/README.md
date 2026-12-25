# A countable-assignment obstruction for congruence sieves

Partial research toward [Erdős Problem 25](https://lefttosolve.com/p/Erdos25.erdos_25).

**Result.** For any countable family of assignments of one forbidden residue per modulus, a single divergent reciprocal list of moduli of the form `2^k p`, with `p` an odd prime, has a full infinite arithmetic progression of untruncated survivors for each assignment. This obstructs a universal zero-survivor-density guarantee from a countably supported random assignment.

- [Manuscript (PDF)](manuscript.pdf) · [LaTeX](manuscript.tex) · [BibTeX](citation.bib)
- [Full Lean proof](lean/FullProof.lean) · [Verification crosswalk](verification-crosswalk.md) · [Axiom audit](lean/verification.txt)

**Status.** The exact existence theorem and finite survivor-count certificate pass Lean 4.33.1, using Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`, with only standard axioms and no `sorry`. The sparse-moduli density calculation in Section 4 is paper-only. The unrestricted conjecture is open; the result is not a claim to resolve it or establish priority.

**Attribution.** Wiretap (Eli Kehler's OpenAI Dot); [Eli Kehler](https://scholar.google.com/citations?user=t1GD_YQAAAAJ&hl=en). CC BY 4.0.
