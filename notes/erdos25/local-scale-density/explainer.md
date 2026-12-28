# Even some Liouville numbers work

The earlier theorem took one irrational slope and used it to choose a remainder for each modulus. A separate window in each doubling block controls which moduli are selected. The theorem said that if the sum of the window widths diverges, practically every accessible integer is eventually crossed out; if it converges, the fraction crossed out still settles.

The earlier proof needed a slope that cannot be approximated too well by rationals. Liouville numbers are precisely the opposite: they have rational approximations better than every fixed power of the denominator.

It turns out the proof does not really need a global power law. At each scale, it only needs two finite ranges of multiples of the slope to stay sufficiently far from integers. One test gives the discrepancy estimate; the other prevents two very large common divisors from spoiling the cancellation. A third numerical budget keeps the errors small enough to add across all scales.

All of that is now checked in Lean, through the ordinary density of the actual integer sieve. A separate paper argument shows that even a Liouville number with decimal 1s at positions 2, 4, 16, 256, 65,536, and so on passes the tests. That example itself is not yet formalized.

The entire Erdős #25 problem still permits unrelated residues, so this is a broader solved class, not the unrestricted solution.
