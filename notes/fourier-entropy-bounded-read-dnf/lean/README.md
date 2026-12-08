# Lean verification

This directory contains the full formal proof of the Fourier entropy–influence bound for signed bounded-read DNFs on a biased product cube.

The entry point is [`FullProof.lean`](FullProof.lean). The theorem is
`BoundedReadFourier.bounded_read_dnf_fourier_entropy_influence`, and its full statement is
`BoundedReadFourier.FullStatement` in [`FourierEntropy.lean`](Supporting/FourierEntropy.lean). It quantifies over every read cap, marginal floor, dimension, clause count, and admissible signed DNF. The proof has no clause-width or output-bias restriction.

The supporting definitions and lemmas are in [`Supporting/`](Supporting/).

## Run the check

With Git, Bash, and [elan](https://github.com/leanprover/elan) installed, run this from this directory:

```sh
bash check.sh
```

The first run fetches the pinned Mathlib checkout and its build cache. To reuse a built checkout at the same commit, set `MATHLIB_DIR=/absolute/path/to/mathlib4`. The script builds the proof modules into a fresh temporary directory, treats warnings as errors, and checks the final axiom listing.

- Lean: [v4.33.1](https://github.com/leanprover/lean4/releases/tag/v4.33.1)
- Mathlib: [`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474)
- Final axiom audit: `propext`, `Classical.choice` (printed as `choice`), and `Quot.sound`. No `sorryAx`.
