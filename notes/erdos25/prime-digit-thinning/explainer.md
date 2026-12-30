# Three places where the best possible answer is known

Imagine rules that cross numbers off the number line. A rule with modulus q carries weight 1/q, and fires only after its activation time. In our local-scale slope family, we can throw away rules however we like, but keeping enough weight forces us to cross off most integers.

| Retained weight | Best guaranteed deletion |
| ---: | ---: |
| 139/300 (46.33%) | 9/10 (90%) |
| 83/175 (47.43%) | 32/35 (91.43%) |
| 272/525 (51.81%) | 67/70 (95.71%) |

These are exact, not estimates. The proof rules out a better survivor fraction even for an arbitrary thinning. The matching examples use masks modulo 30, 210 and 420.

The mod-30 example is particularly simple. Protect integers that are even, divisible by 3, and lie in any three chosen residues modulo 5. This is exactly one tenth of the integers. Keep every rule whose progression misses those three protected residues modulo 30. The retained fraction of reciprocal weight is exactly 139/300; the other nine tenths are eventually deleted in the density sense.

Why do primes matter? A step divisible by 2 reveals a parity digit; a step divisible by 4 reveals two binary digits. Each prime's contribution acts independently through the Chinese remainder theorem. The proof bounds what any mask can achieve, prime by prime, then combines the bounds. Different power exponents give three exact points.

At half retention, we have a checked bracket: between 94.24% and 94.73% is the best guarantee. The upper example protects 288 residues modulo 5460. We haven't proved the exact half-retention optimum yet. Nor have we settled the unrestricted Erdős #25 conjecture, which asks whether logarithmic density always exists.
