# Sample-free estimation for deep random ReLU networks

**Goal.** Given the realized weights of a random ReLU network, estimate its average output over Gaussian inputs without evaluating it on sampled inputs. Match the accuracy of ordinary Monte Carlo at comparable or lower arithmetic cost when the depth grows with the width.

The setting comes from [Wu et al., Appendix D](https://arxiv.org/html/2605.05179v3#A4). Our concrete benchmark is a bias-free network with width and depth both n, Gaussian He initialization, and an independent scalar readout. The target is the mean for each realized network, not the (zero) mean across networks; squared error is averaged over the random weights.

## Results

- [Same-anchor multilevel sampling](same-anchor-sampling/): use one cached full trajectory and many inexpensive prefix evaluations to match the error of n² ordinary full passes. This is still a sampler. It does not solve the sample-free problem.

The distinction matters: faster sampling shows which variation is cheap to estimate, but removing samples requires computing the corresponding conditional input means from the weights.
