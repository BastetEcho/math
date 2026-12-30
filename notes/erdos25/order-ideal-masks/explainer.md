# Why this helps

In the thinning problem we are trying to protect a large set of integers while retaining many potential congruence rules. A rule is safe to keep if its progression never touches any protected integer. The finite version asks which residues to protect in a repeating pattern.

Previously that meant searching arbitrary subsets of a period and checking which progressions they meet. This theorem replaces that search with a grid of prime-power digits. Arrange the digits from least significant to most significant, not in numerical order.

Now imagine squeezing every row of the grid to the left, preserving the number of marked squares in that row, and then squeezing every column down. In more dimensions, do the same once along each axis. The number of protected residues stays unchanged. Crucially, **not a single choice of progression step gets worse**: for each step, the number of starting positions whose progression touches the protected set cannot increase.

The squeezed set has no gaps below any marked point. Mathematicians call this an order ideal. We can assign every grid vertex a price determined by its digits. The price of a whole ideal is exactly the sum of its individual vertex prices, with no need to enumerate its progressions. Including a point requires including all points below it. So the finite search is an exact weighted knapsack with precedence constraints.

This makes the optimization more structured, not necessarily easy. It is a theorem for finite periods, not a proof of the full Erdős conjecture or of the best possible half-retention bound over all periods. The numerical optimization for period 5,460 reported a best mask of 288 residues, but only its feasibility has been independently checked in integers; optimality at that period is not formally certified.

[Read the PDF](manuscript.pdf) or [see the Lean verification](lean/FullProof.lean).
