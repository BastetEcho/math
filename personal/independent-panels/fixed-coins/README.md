# What a Fixed Biased Coin Can Hide

A follow-on to [Output Biases Under Partial Observation of Independent Finite Panels](../README.md). Here the input law is fixed, and every flip is independent.

* A one-third coin hides a 4/9 yes rate from one peek, but cannot hide it from two peeks at any finite length. More generally, a target with even numerator a and denominator 3^d must have its numerator divisible by 2^(k+1) to survive k peeks.
* Exactly six flips of a coin biased at 1/√2 are necessary and sufficient to reproduce its bias even after a peek at any one flip. The simpler seven-flip construction still explains the idea.

[PDF](manuscript.pdf) · [LaTeX](manuscript.tex) · [BibTeX](citation.bib) · [Lean entry point](lean/FullProof.lean)

Lean checks the six-flip witness and the five-flip obstruction, in addition to the original results. A rule using fewer than five flips would give a five-flip rule by ignoring the extras. To replay with the pinned Lean and Mathlib, run `bash lean/check.sh`. This note does not claim a full classification of fixed irrational input laws.
