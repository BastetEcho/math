# Verification

Toolchain: Lean 4.33.1; Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

From this directory:

```sh
lake update
lake exe cache get
lake env lean FullProof.lean
```

The standalone file compiled successfully; all 120 printed axiom audits use only standard Lean axioms (propext, Classical.choice, Quot.sound), with no sorryAx. See [AXIOMS.txt](AXIOMS.txt).

## Paper-to-Lean crosswalk

| Paper component | Lean declaration(s) (namespace ShrinkingBands) |
| --- | --- |
| Theorem 1, both qualitative branches | finiteTypeBandDensityDichotomy, finiteTypeDivergentBandDensity, finiteTypeSummableBandDensity |
| Reciprocal-width equivalence and discrepancy | finiteTypeReciprocalCriterion, finiteTypeDiscrepancy, weightedProfileProgression, dyadicBandWidthBound |
| Exact common-divisor expansion and refined cell estimate | exactGcdWeightedExpansion, labelCellMass, refinedCellError, smallBlockCovarianceBound |
| Large common-divisor estimate | compatibleBlockPairCard, compatibleBlockGcdPower, largeBlockCovarianceBound |
| Summable block covariance | unifiedOffBlockCovarianceBound, dyadicOffBlockCovarianceBound, uniformSlopeOffCovariance |
| Finite bank and activated counts | prefixMean, prefixVarianceBound, divergentPrefixMean, accessibleSurvivorLeBank, accessibleSurvivorSmall |

The main formal statement uses a natural-number modular profile, integer finite-type exponent at least 1 (represented by a natural number), real slope in [0,1), arbitrary dyadic interval endpoints, and a finite natural activation threshold at least the modulus. It counts on [0,X), as does the paper. It does not assume the covariance estimate or the discrepancy bound as hypotheses. The illustrative slope and power-width specializations and ordinary-to-logarithmic-density implication are paper corollaries, not separate formal declarations. No quantitative rate for the activated headcount is claimed.
