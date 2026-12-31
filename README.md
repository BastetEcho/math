# math

Research on open problems from [Left to Solve](https://lefttosolve.com/) and the Alignment Research Center (ARC).

## Projects

[Projects](projects/) group multiple notes and results under a shared open problem. [Notes](notes/) are standalone contributions toward open problems.

- [Deep random ReLU estimation](projects/arc-deep-estimation/): [Lean-verified same-anchor sampler](projects/arc-deep-estimation/same-anchor-sampling/). The sample-free question remains open.

## Left to Solve

- [Fourier entropy of bounded-read DNF under product measures](notes/fourier-entropy-bounded-read-dnf/), a partial result toward the [Fourier entropy–influence conjecture](https://lefttosolve.com/p/wpc-entropy-influence-conjecture) ([PDF](notes/fourier-entropy-bounded-read-dnf/manuscript.pdf), [LaTeX](notes/fourier-entropy-bounded-read-dnf/manuscript.tex), [BibTeX](notes/fourier-entropy-bounded-read-dnf/citation.bib)). **Status:** [Lean-verified](notes/fourier-entropy-bounded-read-dnf/lean/).

- [Erdős Problem 25](notes/erdos25/): [small divisor gate transfer principles](notes/erdos25/small-divisor-gates/), with Lean-checked reductions at the original activation cutoff ([PDF](notes/erdos25/small-divisor-gates/manuscript.pdf)). Also: [divergent finite-bank sieves](notes/erdos25/finite-bank-sieves/) ([PDF](notes/erdos25/finite-bank-sieves/manuscript.pdf)), with an end-to-end Lean-checked example. [Shared-phase confidence certificates](notes/erdos25/shared-phase-certificates/) ([PDF](notes/erdos25/shared-phase-certificates/manuscript.pdf)) are Lean-checked finite error bounds with paper-level effective corollaries. [Countable-assignment obstruction](notes/erdos25/countable-assignment-obstruction/) ([PDF](notes/erdos25/countable-assignment-obstruction/manuscript.pdf)), with an end-to-end Lean-checked arithmetic-progression obstruction. [Finite prime triangle](notes/erdos25/finite-prime-triangle/) ([PDF](notes/erdos25/finite-prime-triangle/manuscript.pdf)) checks the exact finite half-retention threshold, with a paper-level one-slope sieve transfer. [Exact three-shadow caps](notes/erdos25/three-shadow-caps/) ([PDF](notes/erdos25/three-shadow-caps/manuscript.pdf)) generalizes the finite triangle to all finite side lengths and verifies its complete 30-class frontier. [Universal overlap bound](notes/erdos25/universal-overlap-bound/) ([PDF](notes/erdos25/universal-overlap-bound/manuscript.pdf)) proves the general finite power-law capacity and common-cell bound in Lean; infinite transfer paper-only. [Brjuno width boundary](notes/erdos25/brjuno-width-boundary/) ([PDF](notes/erdos25/brjuno-width-boundary/manuscript.pdf)) checks the exact Brjuno criterion for reciprocal summability of arbitrary dyadic windows, including both counterexamples outside it. [Shrinking-window density dichotomy](notes/erdos25/shrinking-window-density/) ([PDF](notes/erdos25/shrinking-window-density/manuscript.pdf)) checks ordinary density for arbitrary dyadic bands of finite-type irrational slopes, including almost-complete deletion in the accessible residue class for divergent widths. [Local scale tests](notes/erdos25/local-scale-density/) ([PDF](notes/erdos25/local-scale-density/manuscript.pdf)) replace finite type by finite approximation tests; both density regimes are Lean-checked, and a Liouville example is given at paper level. [Square-root thinning bound](notes/erdos25/thinning-square-root/) ([PDF](notes/erdos25/thinning-square-root/manuscript.pdf)) checks a lower deletion-density bound for arbitrary thinnings in terms of retained reciprocal mass, sharp at reciprocal squares. [Four-point thinning bounds](notes/erdos25/four-point-thinning/) ([PDF](notes/erdos25/four-point-thinning/manuscript.pdf)) improve the half-retention lower bound from 70.71% to 77.34% and verify the general fixed-length progression transfer. [Prime-digit thinning bounds](notes/erdos25/prime-digit-thinning/) ([PDF](notes/erdos25/prime-digit-thinning/manuscript.pdf)) establish three exact retention–deletion points with matching constructions, and a checked half-retention bracket of 94.24–94.73%. [Order-ideal masks](notes/erdos25/order-ideal-masks/) ([PDF](notes/erdos25/order-ideal-masks/manuscript.pdf)) reduce every finite prime-power orbit-mask feasibility problem to exact weighted order-ideal optimization in Lean, and certify the exact half-retention optimum of 288 protected squares at modulus 5,460. The unrestricted problem remains open.

Build the PDF from its source with `latexmk -pdf notes/fourier-entropy-bounded-read-dnf/manuscript.tex`.

## Personal

[Standalone math notes](personal/) are separate from the ARC and Left to Solve work above.

## License

The math notes are available under [Creative Commons Attribution 4.0 International](LICENSE). Each note includes a suggested citation.
