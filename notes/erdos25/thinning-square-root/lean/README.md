# Verification

Lean 4.33.1; Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

From this directory:

```sh
lake update
lake exe cache get
lake env lean FullProof.lean
```

The single standalone source contains the published local-scale proof followed by the new thinning argument. See [AXIOMS.txt](AXIOMS.txt) for the printed audit. The main declarations have only standard Lean axioms (propext, Classical.choice, Quot.sound), not sorryAx.

## Paper-to-Lean crosswalk

| Paper component | Lean declaration(s) |
| --- | --- |
| Theorem 1, harmonic retention and actual lower density | Thinning.localThinningSquareRoot |
| Direct square-root lower bound | Thinning.localThinningLowerDensity |
| Uniform pair-profile reciprocal errors | ShrinkingBands.localProfilePrefixError, localProfileUniformError, Thinning.profileWeightBound |
| Cyclic two-point clipping bound | Thinning.clippedProfileBound |
| Exact orbit count in a common integer period | Thinning.hitOutsideOrbitAverage |
| Finite thinning and mean-square transfer | Thinning.finiteClippedRetention, bankMissBound, bankVarianceUpper, finiteThinningStep |
| Finite periodic prefix limits and activated lower density | Thinning.prefixDensityLimit, lowerDensityFromPrefixLimit, clippedLimit |
| Sharp residue profiles | Thinning.profileRetentionRatio, profileThinningSharp |

The formal hypotheses are those of the paper's local scale schedule for modulus 1 (and also modulus d for the sharp example). The limsup inequality is expressed by eventual upper bounds with arbitrary positive error; the direct lower-density theorem takes a lower bound on limsup via frequent inequalities. Counts use [0,X). Activation thresholds are arbitrary naturals, which includes the usual condition that they are at least the moduli. No density-existence claim is made for arbitrary thinning.
