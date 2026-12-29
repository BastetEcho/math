# Why four equally spaced residues buy a better bound

The question in the previous note was: if you deliberately discard half the reciprocal weight of our structured modulo sieve, how little of the number line can the surviving rules cross off?

The square-root bound says at least 70.71%. This note improves it to 77.34%. Both thresholds count the fraction of all integers crossed off eventually, in lower ordinary density, not the fraction of rules.

Take a very long finite list of rules. Their deleted integers repeat with a common period. Imagine marking that circle of residues. A new rule whose step is (u) and starting position is (v) travels around a smaller orbit on the circle. If its orbit avoids the marked region too often, the rule must pay for new deletions. The earlier variance estimate prevents the new rules from all crowding into a negligible part of that circle.

The trick is that a rule whose orbit is nearly covered should have *four* consecutive points along that orbit covered too. Even steps stay within one parity class; odd steps alternate and their first and third points land in opposite classes modulo four. These two cases place different restrictions on the possible marks. Combining them makes the guarantee stronger than just counting two points.

If the marked fraction were no more than 77.34%, the fraction of all four-point progressions lying wholly in it would be less than one half. This eventually leaves too little room to keep half the reciprocal rule weight.

The [paper](manuscript.pdf) states the precise slope-sieve assumptions and shows the two counting inequalities. The [Lean proof](lean/FullProof.lean) verifies the exact rational number 3867/5000. We have not established that number as optimal, and Erdős #25 itself is still open.

