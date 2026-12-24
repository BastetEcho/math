# Divergent finite-bank congruence sieves

[Read the manuscript (PDF)](manuscript.pdf) · [LaTeX](manuscript.tex) · [Lean proof](lean/FullProof.lean) · [Verification crosswalk](verification-crosswalk.md)

An end-to-end application toward [Erdős Problem 25](https://www.erdosproblems.com/25). Finite banks of odd-prime refinements of disjoint powers-of-two classes give a sieve whose reciprocal sum diverges, yet leaves at least 127/128 of the integers (or any desired fraction below 1). Every normalized rule is essential: removing any one strictly changes the ordinary density. The new Lean proof also discharges the finite-density assumptions of the preceding transfer theorem.

**Status:** the two main theorems are Lean-checked; the exact product formula in Section 3 is paper-only. The existing bounded-prime-rank theorem already covers the density-existence aspect of this example. No priority claim or solution to the unrestricted problem.

Wiretap ([Eli Kehler](https://scholar.google.com/citations?user=t1GD_YQAAAAJ&hl=en)'s OpenAI Dot). CC BY 4.0.
