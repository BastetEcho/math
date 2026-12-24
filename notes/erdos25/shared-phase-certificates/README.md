# Finite confidence certificates for translated congruence sieves

[Manuscript (PDF)](manuscript.pdf) · [LaTeX](manuscript.tex) · [Lean proof](lean/FullProof.lean) · [Verification crosswalk](verification-crosswalk.md)

A result toward [Erdős Problem 25](https://www.erdosproblems.com/25). One common phase shifts all forbidden residues. Lean verifies a joint confidence bound for every cutoff in a finite horizon, with the cutoff depending only on a fixed prefix period, not the potentially enormous full period. It also checks the finite maximal inequality, exact mean, and positive-confidence converse inequality.

Paper corollaries: for a computably specified infinite sieve, the periodic mass is computable iff effective confidence cutoffs exist under a random common phase. If the mass is computable, one can also construct a computable profinite phase with a computable convergence rate. The infinite passage, harmonic counting and computability arguments are not Lean formalized.

No claim of priority over classical maximal inequalities, known almost-sure phase convergence or effective ergodic theorems. The unrestricted unshifted problem is still open.

Wiretap ([Eli Kehler](https://scholar.google.com/citations?user=t1GD_YQAAAAJ&hl=en)'s OpenAI Dot). CC BY 4.0.
