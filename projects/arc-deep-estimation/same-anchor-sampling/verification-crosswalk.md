# Paper-to-Lean verification

The headline theorem is [`AnchorSampling.same_anchor_sampler`](lean/FullProof.lean). Its statement quantifies over one positive integer pool constant M, then every n ≥ 16 and every deterministic anchor with squared norm n. `deterministic_anchor_exists` checks that the anchor requirement can be met.

| Statement or step in the paper | What the formalization checks |
|---|---|
| Independent Gaussian He layers, independent scalar readout, standard Gaussian inputs | `heLaw` in [TrajectoryDrift](lean/Supporting/TrajectoryDrift.lean), `pathLaw` in [PathLaw](lean/Supporting/PathLaw.lean), `readoutLaw` in [Readout](lean/Supporting/Readout.lean), and `stdInputLaw` in [BenchmarkPair](lean/Supporting/BenchmarkPair.lean). The path law is a finite iterated product of the actual layer law. `path_pushforward` uses the same layer for both paths in a pair, not independent copies of the network. |
| One fixed anchor, cached full output, same sampled input in each difference, denominator-zero convention | [CachedProxy](lean/Supporting/CachedProxy.lean) defines the actual ratio from prefixes of one fixed path. Lean real division by zero is zero. [PrefixPath](lean/Supporting/PrefixPath.lean) and [PathSplit](lean/Supporting/PathSplit.lean) verify the shared path and its lawful decomposition; `telescopeTerms` subtracts the two proxies at the same input. |
| Conditional unbiasedness and independent level pools of the stated sizes | `estimate`, `realizationMean`, and `estimator_unbiased` in [FullProof](lean/FullProof.lean). The concrete product sample law is [ActualPools](lean/Supporting/ActualPools.lean); [TelescopePools](lean/Supporting/TelescopePools.lean) checks the fixed-weight mean and exact centered MSE, not just an identity of the ideal means. |
| Angular contraction, radial drift, and matching lengths at a split | [TrajectoryDrift](lean/Supporting/TrajectoryDrift.lean), [RadialTrajectory](lean/Supporting/RadialTrajectory.lean), [OneSidedTrajectory](lean/Supporting/OneSidedTrajectory.lean), [AnchorSplit](lean/Supporting/AnchorSplit.lean). [AnchorExtinction](lean/Supporting/AnchorExtinction.lean) bounds weighted lost test energy, not just the probability of anchor death. |
| Base, middle, and final correction bounds for the same actual network | `actual_base_variance` in [NetworkBase](lean/Supporting/NetworkBase.lean) and `actual_middle_variance` and `actual_terminal_variance` in [NetworkError](lean/Supporting/NetworkError.lean), followed by [SamplerBounds](lean/Supporting/SamplerBounds.lean). These include integrability, shared prefix/suffix transport, and the terminal branch where the anchor has died. |
| Actual ordinary n²-sample benchmark; ensemble comparison | `ordinary_is_unbiased_and_actual_risk` in [FullProof](lean/FullProof.lean) identifies the baseline variance with its ensemble centered MSE. [BenchmarkTheta](lean/Supporting/BenchmarkTheta.lean) and [OrdinaryRisk](lean/Supporting/OrdinaryRisk.lean) check the bounds. `same_anchor_sampler` compares the two ensemble risks, not simply their rates. |
| Largest dyadic split, arithmetic and full evaluations | [SamplerCost](lean/Supporting/SamplerCost.lean) and [DyadicCost](lean/Supporting/DyadicCost.lean) check exact finite budgets and imply the asymptotic bounds. The scalar budget charges the stated classical operation model to the memoized algorithm in the paper; no executable performance or wall-clock benchmark is claimed. |

## Rebuild

From `lean/`, with Elan and the pinned toolchain:

```sh
lake update
lake exe cache get
lake build
```

Lean 4.33.1; Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The main theorem's axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. No sample-free estimator or optimality lower bound is claimed.
