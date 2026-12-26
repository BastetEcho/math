# Verification

Lean v4.33.1; Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

From this directory:

```sh
lake update
lake exe cache get
lake env lean FullProof.lean
```

The standalone file was compiled against that exact Mathlib checkout. All 54 printed axiom audits list only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or additional axioms.

## Paper-to-Lean crosswalk

| Manuscript section | Lean declaration |
|---|---|
| Theorem 1, exact equivalence | `ShrinkingBands.classicalBrjunoExact` |
| Fixed modular profile | `ShrinkingBands.classicalBrjunoProfileCriterion` |
| Both non-Brjuno obstructions | `ShrinkingBands.classicalNonBrjunoObstructions` |
| Dyadic charge and classical logarithmic sum | `ShrinkingBands.dyadicClassicalBrjunoIff` |
| Reciprocal error for an actual block | `ShrinkingBands.dyadicBandRationalBound` |
| Summable approximation errors | `ShrinkingBands.approximationWidthCriterion` |
| Empty gap and narrow tooth band | `ShrinkingBands.epochGapMassZero`, `ShrinkingBands.epochToothMassLower` |
| Summability on actual moduli, not only block totals | `ShrinkingBands.actualReciprocalBlocksIff` |

The main theorem's explicit hypotheses are strict increase, initial denominator 1, two-step growth, coprimality, the consecutive-denominator approximation bound, and non-equality to the rational approximants. These are exactly the assumptions of the paper theorem. Standard continued fractions satisfy them after removing a repeated initial denominator; the implementation of continued fractions itself is not included in this Lean file. The theorem does not assert density in the divergent reciprocal case.
