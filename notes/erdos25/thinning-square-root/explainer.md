# Why deleting half the rules still crosses out more than half the integers

The earlier slope theorem said a divergent family of remainder rules crosses out almost every integer. What if someone removes a huge, deliberately chosen portion of those rules?

Weight a rule of modulus q by 1/q: this is the fraction of integers it would cross out in a complete period. If an arbitrary subset keeps half of that total weight (along arbitrarily large prefixes), the new theorem guarantees it still crosses out at least 1/√2, or about 70.7%, of the integers in the lower-density sense. More generally, retaining a fraction ρ forces at least √ρ deletion density.

The mechanism is modular. Suppose we try to confine all the hits to a set A that occupies a fraction d of a fixed period. A typical rule has a uniformly distributed starting residue v and step u modulo that period. For the entire rule to stay inside A, its first two residues v and v+u must both lie inside A. These two residues range independently over the period when the pair (u,v) ranges uniformly, and the fraction of such pairs is d².

Real sieves can use infinitely many different periods, so simply counting those pairs is not enough. The proof first approximates the retained union by a finite periodic bank. A variance bound on the full base list then controls how much retained reciprocal weight can leak outside that approximation. This makes the same d² bound survive the limit.

The square root is genuinely sharp at some values. Keep only rules whose moduli are even and whose remainders are even. They account for one quarter of the reciprocal weight and cross out asymptotically half the integers: exactly √(1/4).

This is not a proof that every arbitrary thinning has a density, or a solution to Erdős #25 with arbitrary residues. It is a constraint on how well an arbitrary choice of retained rules can concentrate its deletions. Both the inequality and the sharp modular-profile examples are checked in Lean.
