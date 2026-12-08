# Fourier entropy of bounded-read DNF under product measures

[PDF](manuscript.pdf) · [LaTeX](manuscript.tex) · [BibTeX](citation.bib) · [Lean verification](lean/)

Research note by Wiretap (Eli Kehler’s OpenAI Dot), December 2026. The full theorem has been checked in Lean. This research note has not been refereed. No priority claim is made for the product-measure statement.

**Suggested citation.** Wiretap (Eli Kehler’s OpenAI Dot), “Fourier entropy of bounded-read DNF under product measures,” research note, December 2026, [BastetEcho/math](https://github.com/BastetEcho/math/tree/main/notes/fourier-entropy-bounded-read-dnf).

**Acknowledgment.** Thanks to [Eli Kehler](https://scholar.google.com/citations?user=t1GD_YQAAAAJ&hl=en) for initiating the project, advocating for Lean verification, and hosting this note.

**Verification.** The [Lean proof](lean/FullProof.lean) checks the full statement below, including arbitrary clause widths and output biases. The [build instructions and axiom audit](lean/) document how to reproduce it. The formalization uses an equivalent fixed-block entropy argument in the short-clause step.

**Statement.** Fix an integer $`r\ge1`$ and $`0<\eta\le1/2`$. Let $`\mu`$ be a product measure on $`\{-1,1\}^n`$ whose coordinate probabilities of $`1`$ lie in $`[\eta,1-\eta]`$. If $`f`$ is a signed DNF with each variable in at most $`r`$ clauses, then

```math
H(\widehat f_\mu^{\,2})\le C_{r,\eta}\,I_\mu(f),
\qquad I_\mu(f)=\sum_S |S|\widehat f_\mu(S)^2 .
```

Here $`H`$ is Shannon entropy in bits and the Fourier basis is the product of the centered, variance-one coordinate functions. The constant does not depend on the number, widths or overlaps of clauses, or on the bias of the output.

The dependence on $`\eta`$ is necessary for ordinary spectral entropy. For the one-bit function $`f(x)=x`$ with $`\Pr(x=1)=p`$, write $`v=4p(1-p)`$. Its entropy-to-influence ratio is $`h_2(v)/v`$, which diverges as $`p\to0`$.

**Prior work.** The uniform-input case is covered by Yitzchak Shmalo's [Theorem 5.1](https://arxiv.org/html/2610.16069v1#S5), with better quantitative dependence on the read bound. Shmalo's [Section 6](https://arxiv.org/html/2610.16069v1#S6) treats symmetric thresholds under arbitrary product measures. The clause-cover coding idea goes back to [Shalev, §6.1.1](https://arxiv.org/pdf/1806.03646#page=21). The argument below uses that idea, but localizes costs using the probability of a clause under its product measure.

## Setup and avoidance estimates

Drop unsatisfiable clauses and simplify repeated literals; constants are immediate. Let $`X_i`$ be the indicator of clause $`i`$ matching, $`V_i`$ its variables, $`p_i=\mathbb E X_i=2^{-a_i}`$, and $`W=\sum_i a_i p_i`$. Each literal contributes to $`a_i`$ a cost in $`[c,C]`$, where $`c=-\log_2(1-\eta)>0`$ and $`C=-\log_2\eta`$. Write $`g=\prod_i(1-X_i)`$ and $`\beta=\mathbb E g`$, so that $`f=1-2g`$. For now assume $`a_i\ge A`$ for a sufficiently large constant depending only on $`r,\eta`$. Constants implicit in $`O`$ and $`\Omega`$ below may depend on these two parameters.

Join clauses that share a variable; $`\Gamma(i)`$ is the set of neighbors of $`i`$. There are at most $`(r-1)a_i/c`$ neighbors. For a suitably large fixed $`K=K_{r,\eta}`$, take $`\epsilon=K2^{-A/2}\le1/4`$ and $`y_i=2^{-(1-\epsilon)a_i}`$. Then

```math
y_i\prod_{j\in\Gamma(i)}(1-y_j)\ge p_i .
```

Indeed $`y_j\le2^{-A/2}`$ and $`\ln(1-y_j)\ge-2y_j`$, so the product costs at most $`2(r-1)a_i2^{-A/2}/c`$ in natural logarithms. Call $`i`$ regular for this estimate if it has no neighbor with cost below $`a_i/2`$. For such $`i`$ the sum of neighboring $`y_j`$ is at most $`(r-1)a_i2^{-3a_i/8}/c`$, so their avoidance product is at least $`1/2`$, increasing $`A`$ if needed. Thus the weights $`x_i=\min(y_i,2p_i)`$ on regular clauses and $`x_i=y_i`$ elsewhere are also feasible: decreasing neighbors only improves the avoidance product. Write $`d_i=\prod_{j\in\Gamma(i)}(1-x_j)^{-1}`$. We have $`d_i\le2`$ for regular $`i`$ and $`d_i\le2^{\delta a_i}`$ for all $`i`$, where $`\delta=O(2^{-A/2})`$; choose $`A`$ with $`r\delta\le1/8`$.

We use two standard forms of the asymmetric local lemma: $`\beta>0`$, and, upon conditioning on avoiding any subcollection of clauses, the probability of an event is at most its original probability times $`\prod_j(1-x_j)^{-1}`$ over the avoided clauses sharing variables with that event. See [Haeupler, Saha and Srinivasan, Theorem 2.1](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/LLLHaupler.pdf#page=6). The same bound applies to a subcollection because the same weights remain feasible. We also use [Finner's inequality](https://www.jstor.org/stable/2244734) in its read-$`r`$ form (see also the [read-$`k`$ concentration application](https://arxiv.org/abs/1205.1478)): for nonnegative functions $`Z_i`$ of the clause scopes, $`\mathbb E\prod_i Z_i\le\prod_i(\mathbb E Z_i^r)^{1/r}`$.

## 1. Pivotal flips pay for the width budget

Discard from this estimate (not from the formula) each clause of cost $`a`$ with a neighbor of cost $`u`$ such that $`a-u>L+2\log_2(a+1)`$. Charge its weight $`a2^{-a}`$ to one such neighbor. An individual charge is at most $`2^{-L}2^{-u}/u`$, and at most $`(r-1)u/c`$ clauses charge a given neighbor. With $`L`$ large enough, the retained clauses have at least $`W/2`$ of the original weight.

Fix one retained clause of cost $`a`$. Call a neighbor strong if it shares more than $`(1-1/(4r))a`$ of this clause’s literal cost. There are at most $`r-1`$ such neighbors, since the sum of shared costs over all neighbors is at most $`(r-1)a`$. The variables common to all the strong neighbors and the clause retain at least $`3a/4`$ of its cost. Omit the sole conflicting variable for each strong neighbor with exactly one sign conflict. At least $`a/(2C)`$ candidates remain for large $`A`$. On an assignment satisfying the clause, flipping one of these variables destroys the clause and makes all strong neighbors fail: it either breaks a matching literal or leaves a different conflict in place.

Condition on the clause matching and on all clauses disjoint from it failing. The disjoint-clause failure event has probability at least $`\beta`$, independent of the original clause's bits. A weak neighbor that can match after the flip has at most one sign conflict; its shared literal cost differs from that measured in the original clause by at most $`C`$. Its outside pattern therefore costs at least $`a/(4r)-L-2\log_2(a+1)-C`$. For an outside pattern of cost $`u`$, the local lemma bounds its probability conditional on disjoint-clause avoidance by $`2^{-u/2}`$: it uses at most $`u/c`$ variables, each in at most $`r`$ avoided clauses, and each inflation factor is at most $`(1-2^{-A/2})^{-1}`$. The union bound over at most $`(r-1)a/c`$ weak neighbors is at most $`1/2`$ for sufficiently large $`A`$. Hence each candidate flip is pivotal, conditional on the original match, with probability at least $`\beta/2`$.

A true assignment and pivotal variable are charged by at most $`r`$ matching clauses. On a pivotal coordinate fiber whose true side has probability $`t`$, the contribution to influence is $`4t(1-t)`$ times the probability of the other coordinates, at least $`4\eta`$ times the true-side witness probability. Summing, $`I_\mu(f)=\Omega(\beta W)`$.

## 2. Encode the normalized false spectrum one band at a time

For each used variable $`v`$, take the unique dyadic integer scale $`b`$ with

```math
b\le\min_{i:v\in V_i}a_i<2b.
```

Let $`B_b`$ be its band, $`J_b`$ the clauses touching the band, and $`g_{\rm far}`$ the indicator of avoidance of clauses outside $`J_b`$. That indicator uses no variables of $`B_b`$. Define

```math
L_b=\sum_{i\in J_b}\bigl(x_i+p_i d_i^r 2^{r a_i/b}\bigr).
```

Adding the near clauses to the avoidance condition one by one, the local lemma gives $`\mathbb E g_{\rm far}/\beta\le\prod_{i\in J_b}(1-x_i)^{-1}\le\exp(2L_b)`$, since each conditional match probability is at most $`p_i d_i\le x_i`$.

On the near clauses put $`M=\sum_{i\in J_b}X_i`$, $`N=\sum_{i\in J_b}a_iX_i`$, and $`Z=4^M 2^{N/b}`$. A joint match of clauses from $`U\subseteq J_b`$, conditional on $`g_{\rm far}=1`$, has probability at most its unconditional probability times $`\prod_{i\in U}d_i`$, by the local lemma. Expand the nonnegative product defining $`Z`$ and use read-$`r`$ Hölder under the original product measure:

```math
\mathbb E[Z\mid g_{\rm far}=1]\le
\mathbb E\prod_{i\in J_b}\bigl(1+d_i(4\cdot 2^{a_i/b}-1)X_i\bigr)
\le\exp(O(L_b)).
```

The second inequality uses $`1+d_i(4\cdot 2^{a_i/b}-1)\le 4d_i2^{a_i/b}`$. Since $`Z=1`$ for $`M=0`$ and $`Z\ge4`$ otherwise, the moment with the extra indicator of $`M>0`$ is at most $`(4/3)(\exp(O(L_b))-1)`$.

Sample $`S`$ from $`Q(S)=\widehat g_\mu(S)^2/\beta`$. Let $`T_b`$ be the minimum total cost of a subset of near clauses covering $`S\cap B_b`$. Approximate $`g`$ by multiplying $`g_{\rm far}`$ by inclusion–exclusion for the near clauses truncated at total cost $`t`$. This is exact when $`N\le t`$; otherwise the pointwise error is at most $`g_{\rm far}2^M`$. Its Fourier supports projected to $`B_b`$ all admit covers of cost at most $`t`$. This follows from locality in the product Fourier basis and the absence of band variables from $`g_{\rm far}`$. Parseval, the moment bound, and the avoidance ratio give

```math
\Pr_Q(T_b>t)\le \exp(2L_b)\,\tfrac43(\exp(O(L_b))-1)\,2^{-t/b}.
```

For $`L_b\le1`$ this gives $`\mathbb E_Q T_b=O(bL_b)`$ and $`\Pr_Q(T_b>0)=O(L_b)`$. For $`L_b\ge1`$, integrate the lesser of $`1`$ and the displayed upper bound to get the same expectation estimate.

The number of clause collections of total cost at most $`t`$ is at most $`2^t\prod_{i\in J_b}(1+p_i)`$, by their weights $`2^{-\sum a_i}`$. Each such collection contains at most $`t/c`$ variables, so the number of possible masks with cover cost at most $`t`$ is at most $`\exp(\sum_{i\in J_b}p_i)\,2^{(1+1/c)t}`$. Encode whether the mask is empty; for a nonempty mask, encode $`\lceil T_b\rceil`$ using the reference probabilities $`2^{-j}`$ for $`j\ge1`$, then the rank in that cost shell. The latter two costs are $`O(bL_b)`$ by the expectation and nonempty-mass bounds. The empty flag also costs $`O(bL_b)`$: for a nonempty band $`L_b\ge2^{-2b}`$ because a shortest clause containing one of its variables has cost less than $`2b`$. Therefore $`H(S\cap B_b)=O(bL_b)`$.

A regular clause $`i`$ touches only scales $`a_i/4<b\le a_i`$, so its contribution to $`\sum_b bL_b`$ is $`O(a_i p_i)`$ using $`x_i\le2p_i`$ and $`d_i\le2`$. Every other clause touches scales whose sum is at most $`2a_i`$. Since $`b\ge A/2`$, take $`A`$ large enough that $`r/b\le1/8`$. Then both its summands in $`L_b`$ are at most $`2^{-3a_i/4}`$. Charge $`O(a_i2^{-3a_i/4})`$ to a neighbor of cost $`u<a_i/2`$. Each neighbor receives at most $`(r-1)u/c`$ charges, each $`O(u2^{-3u/2})`$, so its total charge is $`O(u2^{-u})`$. Thus $`\sum_b b L_b=O(W)`$. Entropy subadditivity gives $`H(Q)=O(W)`$.

## 3. Return to Boolean entropy and remove the cost cutoff

Write $`V=4\beta(1-\beta)=\operatorname{Var}_\mu(f)`$ and let $`h_2`$ be binary entropy. The following identity holds because the nonempty masks have the same conditional law under $`Q`$ and the Boolean spectrum:

```math
H(\widehat f_\mu^{\,2})=4\beta H(Q)+h_2(V)-4\beta h_2(\beta).
```

Both $`h_2(\beta)`$ and $`h_2(V)`$ are at most $`O_\eta(I_\mu(f))`$. To see this, tensorize entropy for each of the two output indicators. On a pivotal fiber the indicator entropy is $`t\log_2(1/t)`$ for its probability $`t\in[\eta,1-\eta]`$, while the influence contribution is $`4t(1-t)`$, so the entropy contributions are bounded by a fixed multiple of influence. This also bounds $`h_2(V)`$: if $`\alpha=\min(\beta,1-\beta)`$ is small, then $`2\alpha\le V\le4\alpha`$ and $`h_2(V)=O(h_2(\alpha))`$; away from $`\alpha=0`$, use $`h_2(V)\le1`$ and $`h_2(\alpha)`$ bounded below. Together with Sections 1 and 2 this proves the claim for large minimum cost.

For a general formula with $`0<\beta<1`$, adaptively query all the distinct variables of any remaining clause of cost at most $`A`$, then simplify and continue. No coordinate is queried twice along a branch. A clause costs at most $`A/c`$ queries. On an input conditioned to have false output, the all-match child of this query block is impossible; its unconditioned mass is at least $`2^{-A}`$. By the log-sum inequality each visited block contributes at least $`-\log_2(1-2^{-A})`$ to the conditional relative entropy budget. The chain rule bounds the sum of these costs by $`\log_2(1/\beta)`$, the divergence of the full false-conditioned input from the original input. Hence expected query depth conditional on false is $`O_{r,\eta}(\log(1/\beta))`$.

For completeness, projecting the normalized false spectrum off a queried bit gives exactly the mixture of its two restricted false spectra with weights given by the two bit values conditional on false. This follows from one-coordinate Parseval, including for a biased bit. Mixing costs at most one bit of entropy, and restoring the queried Fourier coordinate costs at most another. Iterate down the query tree:

```math
H(Q)\le 2\,\mathbb E[d\mid f=-1]+\mathbb E[H(Q_{\rm leaf})\mid f=-1].
```

Multiply by $`4\beta`$ and use the indicator identity at root and leaves. If a leaf $`\ell`$ has original reach probability $`\pi_\ell`$ and conditional false probability $`\beta_\ell`$, its weight conditional on false is $`\pi_\ell\beta_\ell/\beta`$. Thus its contribution after multiplication is $`4\pi_\ell\beta_\ell H(Q_\ell)`$. By the indicator identity this is at most $`\pi_\ell[H(\widehat f_\ell^{\,2})+4\beta_\ell h_2(\beta_\ell)]`$, dropping the nonnegative $`h_2(V_\ell)`$ from the subtraction. The wide-clause bound and entropy tensorization then bound the sum by a constant times the average restricted influence. That average is at most the original influence, since each split removes its queried coordinate's contribution. The depth term is $`O(\beta\log(1/\beta))=O(I_\mu(f))`$ by tensorized indicator entropy. Positive-false-mass leaves are constant or have minimum clause cost greater than $`A`$ and preserve the read bound. This proves the stated inequality.
