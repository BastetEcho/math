# The bigger circle doesn't help (for these primes)

Imagine a circular board with 5,460 squares. A rule picks a starting square and a jump length and keeps jumping forever around the circle. We want to protect as many squares as we can, while requiring at least half of all the starting-square/jump-length combinations never to touch any protected square.

Our earlier [exact finite result](../order-ideal-masks/) found that 288 squares is the best possible, or about 5.27% of the board. The larger the board, the more possible arrangements you can try. So does making the board seven times bigger let you protect a larger *fraction*?

**No. And multiplying by 7 or 13 any number of times never changes that fraction.** For example, the optimum on 38,220 squares is 2,016, even if we rearrange every protected square. Repeating the old solution attains that number, and the new proof rules out every possible improvement.

The trick is to represent squares by their remainders modulo prime powers. Once the masks have been arranged in digit order, rounding up each row to whole blocks of seven or thirteen gives a smaller board without losing the protected fraction. That rounding can make the mask a little more expensive, but only by a controlled amount. We checked that protecting one extra square on the base board costs more than that rounding allowance. Twenty-three finite cases, together with the general inequality, settle all those infinitely many board sizes.

This does **not** prove that 5.27% is the best fraction over every board size. The question of what happens when additional primes are introduced (or other prime powers grow) remains open. It also does not settle Erdős #25, which concerns the long-run behavior of infinite congruence sieves. It gives an exact benchmark without having to stop at one finite size.

[PDF with the proof](manuscript.pdf) · [Lean](lean/FullProof.lean)

