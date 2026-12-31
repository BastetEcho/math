# Verification

With Lean 4.33.1 and the pinned mathlib revision in lakefile.toml:

```sh
lake update
lake exe cache get
lake build
```

`FullProof.lean` is the single entry point. Its supporting modules contain the previous standalone order-ideal proof, the independently checked finite certificate batches, and the CRT transfer. The package requires only mathlib.

The principal statements live in namespace `PrimeDigit.Compression`:

| Manuscript | Lean declaration |
|---|---|
| Orbit as equal-size digit blocks | `orbitHit_eq_block`, `productStarts_eq` |
| Axis compression and simultaneous downset | `simultaneous_downset`, `downset_occupiedStarts` |
| Theorem 1, size and per-step guarantee | `productOrbitCompression` |
| Theorem 1, explicit local weight | `localRankCost_eq`, `productHitCount_rank_cost` |
| Theorem 1, feasibility iff | `orbit_mask_knapsack_feasible_iff` |

Theorem 2 is the actual cyclic-board theorem `Board5460.cyclic_optimum`. The proof crosswalk is:

| Manuscript | Lean declaration |
|---|---|
| Enclosing box and mandatory axes | `Board5460.enclosing`, `Board5460.axes_cost_formula` |
| Completion threshold and exclusion | `Board5460.completion_lower`, `Board5460.reject_cell`, `Board5460.check_sound` |
| Cover all possible enclosing boxes | `Board5460.classify` |
| Integer certificates and upper bound | `Board5460.cert0` through `cert20`, `Board5460.certificates_ok`, `Board5460.upper_bound` |
| Attaining ideal | `Board5460.witness_ok`, `Board5460.witness_down` |
| Product-to-cyclic transfer | `Board5460CRT.crt_injective`, `crt_surjective`, `hit_transfer` |
| Exact cyclic optimum | `Board5460.cyclic_optimum` |

The finite computations use ordinary kernel-checked `decide`, not `native_decide`, an external solver, or a machine-computation axiom. The unrestricted Erdős conjecture and the infinite approximation cutoff are not claimed.
