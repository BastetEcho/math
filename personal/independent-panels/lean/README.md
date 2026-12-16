# Lean verification

[FullProof.lean](FullProof.lean) contains the three main statements:
`minimum_rational`, `minimum_irrational_algebraic`, and `transcendental_impossible`. The lower bounds allow different finite alphabets and laws; the upper bounds also prove permutation invariance and identical distributions in [PanelUpperBounds.lean](Supporting/PanelUpperBounds.lean).

Run `bash check.sh` with Git, Bash, and [elan](https://github.com/leanprover/elan). The first run fetches the pinned Mathlib cache. Set `MATHLIB_DIR` to reuse a built checkout at the pinned revision.

- Lean v4.33.1
- Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`
- Standard axioms only: `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`.
