# How much data does multicalibration need?

Imagine a weather forecast that says “70% chance of rain.” Across days with that forecast, it should rain about 70% of the time. We'd also like the forecast to hold up on winter days, in coastal towns, and across other groups that can overlap. That's the idea behind **multicalibration**.

How many training examples do we need as we add more groups and ask for smaller errors? Collina, Lu, Noarov and Roth ask this in [§5 of *The Sample Complexity of Multicalibration*](https://arxiv.org/abs/2604.21923). The question also connects to [systematic human error in AI oversight](https://resolution.org/post/obstacles-to-scalable-oversight#systematic-human-error), where mistakes can cluster across related questions.

## The logarithmic transition

Write $L=\log_2(1/\varepsilon)$. Under the common-sample-size convention, the exponent is two for $M=o(L)$. For $M=\lfloor cL\rfloor$, every fixed $c>0$ forces an exponent **strictly above two**. For $0<c<1$, the cell upper bound also keeps it strictly below three. The exact exponent in this transition remains open.

[Adaptive threshold trees](Adaptive.md) give a lower sample exponent strictly above $2+0.18697c$ for $0<c\le1$. At $M=\lfloor L\rfloor$, the lower exponent therefore exceeds **2.18697**.

At $M=\lfloor L\rfloor$, [a two-stage learner](Critical.md) improves the sample upper bound to $O(\varepsilon^{-3}/L)$. It uses a pilot sample to choose where to refine the forecast grid. A counting argument on the membership patterns limits how many other places can need fine forecasts. Throughout $M=L+o(L)$ the upper bound is $o(\varepsilon^{-3})$, with a saving that depends on the distance from $L$.

[Comparison codes](Comparison.md) explains the finite reduction behind the exponent question and the Fibonacci obstruction for parity encodings in message order.

For $M/L\to\infty$ the lower limit of the sample exponent is at least three. For $M\ge5000L^3$ and $0<\varepsilon\le2^{-32}$ the lower bound matches the additive upper bound up to absolute constants, giving

$$
\Theta\left(\varepsilon^{-3}+\varepsilon^{-2}\log M\right).
$$

[Transition.md](Transition.md) explains the checked inequalities and why the reciprocal-distance score removes the logarithmic loss. [Proof.md](Proof.md) develops the baseline comparisons, estimates and sample-size conventions. The lower bounds allow the successful sample size to depend on the distribution.

The additive upper rate follows from [Noarov and Roth, Theorem 3.1](https://arxiv.org/pdf/2606.20557#page=12) with unrestricted interval hints. [Collina, Lu, Noarov and Roth](https://arxiv.org/pdf/2601.05245) obtained cubic-logarithmic group counts in the online setting using Walsh functions. The constructions here address the batch setting. Priority has not been established.

## Check the Lean code

The project pins Lean and mathlib to 4.19.0. With [elan](https://lean-lang.org/install/) installed, run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

If macOS rejects the native cache executable with a `__DATA_CONST` error, run the downloader through the Lean interpreter after fetching the packages.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.MeasureTheory.Integral.Bochner.Basic Mathlib.Order.PiLex Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.BigOperators
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the dependencies of the results below. The expected axioms are `propext`, `Classical.choice`, and `Quot.sound`. The original [Calibration.lean](Calibration.lean) also checks separately with the standard library.

## Lean theorem index

All names below are in the `MC` namespace. The proofs give explicit finite inequalities. The limiting rates in the note follow by interpreting those inequalities.

| Result | Theorem | Supporting arguments |
| --- | --- | --- |
| Adaptive lower bound | [Tree.adaptiveLower and Tree.slope](AdaptiveLower.lean) | [Certificate](Bellman.lean), [growth](Renewal.lean), [leaf counts](Leaves.lean), [comparisons](Adaptive.lean) |
| Crossover upper bound | [Critical.criticalPopulation](CriticalRate.lean) | [Grid](CriticalGrid.lean), [pilot](CriticalPilot.lean), [packing and minimax](Critical.lean), [expert game](CriticalGame.lean), [two-stage learner](CriticalBound.lean) |
| Wider window | [Critical.windowChoice](CriticalWindow.lean) | [Scaled parameters](CriticalRate.lean) |
| Comparison codes | [Critical.criticalDichotomy](CriticalTransfer.lean) | [Extraction](CriticalCode.lean), [lower bound](CriticalLower.lean) |
| Parity obstruction | [Parity.parityBarrier and Parity.spectralBarrier](CriticalParity.lean) | Conditional means and Fibonacci growth |
| Nonlinear encodings | [Parity.localityBarrier](CriticalLocal.lean) | [Pair averaging and random pairs](CriticalPairs.lean) |
| Logarithmic group budgets | [Threshold.powerLaw and Threshold.logarithmic](Transition.lean) | [Exact threshold digits](Threshold.lean) |
| Sharp additive lower bound | [Reciprocal.sharp](Sharp.lean) | [Sine scores](Waves.lean), [correction](Reciprocal.lean), [clipped loss](Clipped.lean) |
| Intermediate budgets | [Reciprocal.intermediate](Transition.lean) | [Reciprocal.tradeoff](Sharp.lean) |
| Additive sample bound | [populationBound](Population.lean) | [Grid response, expert weights, concentration and the mixture](Multicalibration.lean) |
| Membership cells | [populationCells](Population.lean) | [Variance and empty cells](Cells.lean), [signed tests and ECE](Equivalence.lean) |
| Fixed group count | [Fixed.fixedUpper](Menus.lean), [Fixed.fixedLower](Fixed.lean) | [Likelihood transfer and prefix counting](Lower.lean) |
| Common sample size | [commonSize](Common.lean) | Two Bernoulli means with one constant group |
| Large group counts | [manyGroups and removeLog](Large.lean) | Hidden coordinates and group totals |
| Staircase bound | [Digit.lower and Digit.groupSize](Concatenate.lean) | [Random prefix signs](Digits.lean), [counting compatible instances](Staircase.lean) |
| Growing groups and explicit cubic bound | [Digit.growing and Digit.cubic](Rates.lean) | Choice of digit width and length |

For $k=2^M-1$, the fixed-budget theorems bound $T^{k+2} ε^{2k}$ above and below by positive constants depending on $M$. A successful size may depend on the distribution. In the common-size theorem, the same size must work on both instances.

The upper bounds use independent draws from a probability space with measurable membership cells and bounded measurable labels. The lower bounds permit independent training randomness and a finite output alphabet chosen after sampling. Each distinct prediction value corresponds to one output index. The development is noncomputable and does not provide an executable learner. The interpretation of the paper's definitions and the optional runtime optimization remain outside the checked statements.
