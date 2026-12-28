# Verification

Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

From this directory:

```sh
lake update
lake exe cache get
lake env lean FullProof.lean
```

The standalone file compiled successfully. All 139 printed axiom audits use only the standard Lean axioms (propext, Classical.choice, Quot.sound); none uses sorryAx. See [AXIOMS.txt](AXIOMS.txt). The file includes the earlier density proof and the local-scale extension.

| Paper component | Lean declaration(s), namespace ShrinkingBands |
| --- | --- |
| Theorem 1, hypotheses and density | PolynomialWindowTests, polynomialBandDensityDichotomy |
| Exact reciprocal equivalence | polynomialReciprocalCriterion |
| More general summable-error hypothesis | LocalScaleSchedule, localBandDensityDichotomy |
| Finite separation, weighted discrepancy, width | LocalSeparation, localRotationDiscrepancy, localWeightedRotation, localDyadicBandWidthBound |
| Cell cancellation, compatible gcd cap | localRefinedCellError, localSmallBlockCovarianceBound, compatibleBlockLocalCap, localLargeBlockCovarianceBound |
| Uniform covariance and summability | localUnifiedOffBlockCovarianceBound, localDyadicCovarianceBound, polynomialLocalSchedule, localUniformCovariance |
| Actual activated densities | localSummableBandDensity, localDivergentBandDensity |

The formal theorem explicitly requires the automatic eventual inequalities 1 ≤ k, k^4 < 2^k, and 2m ≤ 2^k, in addition to the three finite tests in the manuscript. The arbitrary activation threshold uses natural numbers and is at least the modulus. Integer prefixes count [0,X). Section 3's asymptotic conditions and illustrative Liouville example are paper-level corollaries, not separate formal declarations. No unrestricted solution is claimed.
