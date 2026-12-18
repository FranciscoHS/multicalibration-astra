# How much data does multicalibration need?

Imagine a weather forecast that says “70% chance of rain.” Across days with that forecast, it should rain about 70% of the time. We'd also like the forecast to hold up on winter days, in coastal towns, and across other groups that can overlap. That's the idea behind **multicalibration**.

How many training examples do we need as we add more groups and ask for smaller errors? Collina, Lu, Noarov and Roth ask this in [§5 of *The Sample Complexity of Multicalibration*](https://arxiv.org/abs/2604.21923). The question also connects to [systematic human error in AI oversight](https://resolution.org/post/obstacles-to-scalable-oversight#systematic-human-error), where mistakes can cluster across related questions.

## Main claim

For $M$ groups and target error $ε$, the Lean proof gives a sample bound of

$$
O\left(\frac{1}{ε^3}+\frac{\log(2M)}{ε^2}\right).
$$

The key idea is to test every way of assigning a plus or minus sign to the errors at different forecast values. Counting these tests makes the cost of checking more groups additive. For a wide range of group counts, the leading term stays the same.

This is a research draft for review. The exact rate when the group count is proportional to $\log(1/ε)$ remains open here.

For a lower bound, a single randomly chosen bit position per comparison trial suffices. Writing $L=\log_2(1/ε)$, the resulting construction uses at most $4096L^3+1$ groups and forces at least $10^{-14}/(Lε)^3$ samples when $0<ε≤1/11000000000$. [Proof.md](Proof.md) explains the construction, other regimes, and the two sample-size conventions.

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
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.MeasureTheory.Integral.Bochner.Basic Mathlib.Order.PiLex Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.BigOperators
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the dependencies of the results below. The expected axioms are `propext`, `Classical.choice`, and `Quot.sound`. The original [Calibration.lean](Calibration.lean) also checks separately with the standard library.

## Lean theorem index

All names below are in the `MC` namespace. The proofs give explicit finite inequalities. The limiting rates in the note follow by interpreting those inequalities.

| Result | Theorem | Supporting arguments |
| --- | --- | --- |
| Additive sample bound | [populationBound](Population.lean) | [Grid response, expert weights, concentration and the mixture](Multicalibration.lean) |
| Membership cells | [populationCells](Population.lean) | [Variance and empty cells](Cells.lean), [signed tests and ECE](Equivalence.lean) |
| Fixed group count | [Fixed.fixedUpper](Menus.lean), [Fixed.fixedLower](Fixed.lean) | [Likelihood transfer and prefix counting](Lower.lean) |
| Common sample size | [commonSize](Common.lean) | Two Bernoulli means with one constant group |
| Large group counts | [manyGroups and removeLog](Large.lean) | Hidden coordinates and group totals |
| Staircase bound | [Digit.lower and Digit.groupSize](Concatenate.lean) | [Random prefix signs](Digits.lean), [counting compatible instances](Staircase.lean) |
| Growing groups and explicit cubic bound | [Digit.growing and Digit.cubic](Rates.lean) | Choice of digit width and length |

For $k=2^M-1$, the fixed-budget theorems bound $T^{k+2} ε^{2k}$ above and below by positive constants depending on $M$. A successful size may depend on the distribution. In the common-size theorem, the same size must work on both instances.

The upper bounds use independent draws from a probability space with measurable membership cells and bounded measurable labels. The lower bounds permit independent training randomness and a finite output alphabet chosen after sampling. Each distinct prediction value corresponds to one output index. The development is noncomputable and does not provide an executable learner. The interpretation of the paper's definitions and the optional runtime optimization remain outside the checked statements.
