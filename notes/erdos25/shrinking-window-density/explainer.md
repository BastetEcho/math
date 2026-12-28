# Why the sizes of the windows matter

Imagine crossing out integers with remainder rules. A rule might cross out numbers that leave remainder 3 when divided by 7, but only once you reach 7. Erdős Problem 25 asks whether the survivors always settle to a logarithmic density, no matter how the residues are chosen.

Our particular family chooses the remainder by multiplying the modulus by an irrational number, such as the golden-ratio conjugate, and taking the integer part. The fractional part is a ticket. For each doubling block of moduli, you choose any interval of tickets to accept, perhaps an empty interval. You can also require a fixed modular profile for the moduli and their remainders.

Here is what we can now prove. If the total widths of the intervals are finite, the fraction crossed out settles to the limit from the finite periodic sieves. If the widths add up to infinity and the slope satisfies a finite-type Diophantine bound, almost every integer in the accessible congruence class is crossed out. The intervals need not be nested or shrink monotonically. You may even postpone activation of each rule by an arbitrary finite amount.

The important step is that the rules are not independent. Two moduli can share factors, and their effects can overlap or exclude each other. After grouping pairs by common divisor and remainder, positive and negative correlations cancel in aggregate. The proof needs a sharp approximation on only the larger of two blocks, and the resulting errors are summable across scales. A sufficiently large finite bank then covers arbitrarily nearly all of the accessible class, even after activation delays.

For example, one can use only even moduli and still cross out almost every integer by combining two remainder profiles. Pairwise coprimality is not needed.

[Read the paper](manuscript.pdf) | [Lean proof](lean/FullProof.lean)

The unrestricted problem allows unrelated residues rather than a common slope. It is still open.
