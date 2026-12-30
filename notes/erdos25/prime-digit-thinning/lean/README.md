# Verification

Lean 4.33.1, mathlib pinned to commit 0df444a360eaa60ab8c11dca51a86af692955474. Run `lake exe cache get` and then `lake env lean FullProof.lean` in this directory. The source is standalone relative to mathlib, including predecessor results. Printed axiom reports are in AXIOMS.txt.

## Statement crosswalk

- `Thinning.localThinningPrimeDigit`: Theorem 1, with the original local-scale hypotheses, arbitrary retention, and arbitrary activation function.
- `PrimeDigit.idealC_eq`: exact constant in the retention curve.
- `Thinning.localThinningHalfPrimeDigit`: numerical 94.24% lower bound.
- `Thinning.localThinningSharpPointLower`: lower bound 67/70 at retention 272/525.
- `Thinning.localThinningExactClipBound`: finite-prefix clipped transfer.
- `PrimeDigit.highMean_levels`, `binaryHigh`, `oddHigh`, `robustHigh`: equations (2) and the high-average bound.
- `PrimeDigit.supportToMoment`, `smallMoment`, `allTail`, `crtMoments`, `combinedMoment`: equation (3) and uniform CRT tensorization.
- `PrimeDigit.params`, `prefixClipBound`: finite parameter choices and clipping margin.

The theorem is not an assertion of unrestricted logarithmic density existence.
