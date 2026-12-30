# Verification

With Lean 4.33.1 and the pinned mathlib revision in lakefile.toml:

```sh
lake update
lake exe cache get
lake build
```

FullProof.lean is self-contained apart from mathlib, and includes the earlier prime-digit thinning lemmas needed for this proof.

The principal statements live in namespace `PrimeDigit.Compression`:

| Manuscript | Lean declaration |
|---|---|
| Orbit as equal-size digit blocks | `orbitHit_eq_block`, `productStarts_eq` |
| Axis compression and simultaneous downset | `simultaneous_downset`, `downset_occupiedStarts` |
| Theorem 1, size and per-step guarantee | `productOrbitCompression` |
| Theorem 1, explicit local weight | `localRankCost_eq`, `productHitCount_rank_cost` |
| Theorem 1, feasibility iff | `orbit_mask_knapsack_feasible_iff` |

The final theorem applies directly to a dependent finite product of prime-power cyclic groups, including repeated prime coordinates; its orbit allows a separate multiplier in each coordinate. For distinct primes this is precisely the ordinary cyclic progression under CRT. The CRT interpretation itself is not a separately checked direct isomorphism in this note.

The numerical optimization example is not part of the formal upper-bound theorem. The infinite cutoff and unrestricted Erdős conjecture are not claimed.
