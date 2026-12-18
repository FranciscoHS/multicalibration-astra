# How much data does multicalibration need?

Imagine a weather forecast that says “70% chance of rain.” Across days with that forecast, it should rain about 70% of the time. We'd also like the forecast to hold up on winter days, in coastal towns, and across other groups that can overlap. That's the idea behind **multicalibration**.

How many training examples do we need as we add more groups and ask for smaller errors? Collina, Lu, Noarov and Roth ask this in [§5 of *The Sample Complexity of Multicalibration*](https://arxiv.org/abs/2604.21923). The question also connects to [systematic human error in AI oversight](https://resolution.org/post/obstacles-to-scalable-oversight#systematic-human-error), where mistakes can cluster across related questions.

## Main claim

For $M$ groups and target error $ε$, the proposed proof gives a sample bound of

$$
O\left(\frac{1}{ε^3}+\frac{\log(2M)}{ε^2}\right).
$$

The key idea is to test every way of assigning a plus or minus sign to the errors at different forecast values. Counting these tests makes the cost of checking more groups additive. For a wide range of group counts, the leading term stays the same.

This is a research draft for review. The exact rate when the group count is proportional to $\log(1/ε)$ remains open here.

## What's in this repository?

- [Proof.md](Proof.md) gives the argument. Start with §1 for the main bound. Sections 2–5 cover lower bounds and why the paper's definition of sample size matters.
- [Calibration.lean](Calibration.lean) checks seven supporting lemmas about sign choices, mixing adjacent predictions, and comparing digits. The statistical arguments and the full theorems remain hand proofs.

## Check the Lean code

With [Lean installed via elan](https://lean-lang.org/install/), run this from the repository root.

```sh
lean Calibration.lean
```

The toolchain file selects Lean 4.19.0. Only the standard library is needed. A successful check exits silently.
