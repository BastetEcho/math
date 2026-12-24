# Statement-to-Lean crosswalk

**Checked with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.** The checked source is [FullProof.lean](lean/FullProof.lean). The paper's analytical application in Section 4 is **paper-only**, not represented by an axiom or an unchecked proof.

| Manuscript object | Lean object | Scope |
|---|---|---|
| Positive integers through X, count, normalized count, ordinary density | `points`, `fraction`, `HasDensity` | Counts [1,X], not [0,X]; real quotient, explicit epsilon definition |
| Full sieve E and retained subsieve E_J | `deleted`, `retained` | q is positive, q ≤ n; one exact remainder per q; retained rule iff g(q) ≤ J |
| Lemma 1 | `gate_card`, `gate_cost` | All residues normalized in manuscript; Lean also allows an out-of-range residue (empty gate) |
| Theorem 1 | `finite_gate_bound`, `omitted_bound`, `divisor_gate_density` | Divisor compatibility implies gate membership; finite tail sums bound omitted count; density follows under (H) |
| Theorem 2(1) | `grouped_bound`, `grouped_density_transfer` | Arbitrary scale-dependent group predicates B; each finite omitted group charged once |
| Theorem 2(2) | `tail_density_transfer` | Collective-tail predicate and uniform small-count bound; no sum over group costs |
| Theorem 3 | `power_gate_density`, `tail_power_gate_density` | Same divisibility, exact integer powers, compatible residue; actual activation is q ≤ n. Uniform gate-count bounds are hypotheses |
| Section 4 | Not checked | Uses the cited coherent interval estimate, Ford's theorem, Mertens' theorem, and elementary asymptotic arguments. This application is not part of the Lean verification claim. |

The statements use exact remainder equality `n % q = r q`, equivalent to the manuscript's usual congruence for normalized remainders. The explicit (H) hypotheses `hρ` and `hlim` are the retained natural densities and convergence of their values. In the finite-bank case these hold by the elementary eventual periodicity argument in the manuscript; that supporting fact is not independently formalized here. The finite-tail sum hypothesis `htail` is written as a uniform bound over all finite sets of late indices (equivalent to summability for nonnegative costs). The collective count hypothesis `hsmall` directly corresponds to the displayed uniform limit, including every cutoff. Lean's `X=0` case imposes no extra restriction since the count is zero.

The audit printed the axiom dependencies for each of the ten named results, all drawing only on `propext`, `Classical.choice` (printed `choice`), and `Quot.sound`. No `sorry` or custom axioms.

Reproduce from an initialized Mathlib checkout at the specified revision:

```sh
lake exe cache get
lake env lean /path/to/lean/FullProof.lean
```

The numerical power-gap constructions and the unrestricted Erdős 25 conjecture are not included in the claim of a machine-checked proof.
