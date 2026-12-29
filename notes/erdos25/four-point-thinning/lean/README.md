# Verification

Lean 4.33.1; Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`.

From this directory:

```sh
lake update
lake exe cache get
lake env lean FullProof.lean
```

The standalone source includes the earlier slope-sieve estimates and the new progression arguments. See `AXIOMS.txt` for the audit.

| Manuscript | Lean declarations in namespace `Thinning` |
|---|---|
| Lemma 1: arbitrary fixed progression length | `clippedOrbitProgressionBound`, `finiteThinningProgressionStep`, `localThinningProgressionBound` |
| Lemma 2: two four-point inequalities | `fourSetParityUpper`, `fourSetComplementUpper`, `fourSetNormalized`, `fourProgressionNormalized` |
| Exact rational bound and Theorem 1 | `fourPointMargin`, `prefixFourMargin`, `localThinningHalfFourPointCore`, `localThinningHalfFourPoint` |

The key conclusions are about an arbitrary retained subset of the base sieve, limsup of reciprocal retention, and actual activated lower ordinary deletion density. The proof does not assume a finite common period for the infinite retained sieve.

