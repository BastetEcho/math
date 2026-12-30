# Verification

Lean 4.33.1, mathlib pinned to commit 0df444a360eaa60ab8c11dca51a86af692955474. Run `lake exe cache get` and `lake env lean FullProof.lean` in this directory. The source is standalone relative to mathlib, including predecessor results. Printed axiom reports are in AXIOMS.txt.

## Statement crosswalk

Theorem 1:
- `Thinning.localThinningPrimeDigit`: r=8.
- `Thinning.localThinningSeventhDigit`: r=7.
- `Thinning.localThinningFifteenHalfDigit`: r=15/2.
- `PrimeDigit.idealC_eq`, `PrimeDigit.Seven.idealC_eq`, `PrimeDigit.FifteenHalf.idealC_eq`: exact constants.
- `Thinning.localThinningHalfPrimeDigit`: rounded 94.24% lower bound.
- `Thinning.localThinningSharpPointLower`, `localThinningNinetyLower`, `localThinningThirtyTwoThirtyFiveLower`: lower guarantees at the three exact retention levels.

Theorem 2:
- `Thinning.profileMaskCap`: arbitrary finite mask has the stated retention and upper deletion bound.
- `PrimeDigit.hitCount_crt`: exact product count.
- `PrimeDigit.box30_counts`, `box210_counts`, `box420_counts`, `box5460_counts`: exact mask counts.
- `Thinning.ninetyPointConstruction`, `thirtyTwoThirtyFivePointConstruction`, `sharpPointConstruction`: the three matching retention and ordinary density limits.
- `Thinning.halfPointConstruction`: upper deletion cap at retention strictly above 1/2.

Shared proof techniques:
- `Thinning.localThinningExactClipBound`: clipped finite-profile transfer (1).
- `PrimeDigit.highMean_levels`, `binaryHigh`, `oddHigh`, `robustHigh`: finite support estimates (2).
- `PrimeDigit.supportToMoment`, `smallMoment`, `allTail`, `crtMoments`, `combinedMoment`: moment bounds and tensorization (3). The namespaces `PrimeDigit.Seven` and `PrimeDigit.FifteenHalf` verify the corresponding exponents using the same finite channel.
- `PrimeDigit.params`, `prefixClipBound`: parameter and clipping choices, with corresponding versions in the two new namespaces.

No theorem here asserts unrestricted logarithmic density existence or exact optimality at half retention.
