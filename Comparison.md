# The encoding question behind the sample exponent

The [upper bound](Critical.md) uses the fact that expensive forecasts would force well-separated membership patterns. We can keep more information from that argument. The witnesses also give scores that compare one pattern with an entire ordered list.

Write $L=\log_2(1/\varepsilon)$. The conjecture under the common-size convention is that $M=\lfloor cL\rfloor$ gives limiting sample exponent $2+\min(c,1)$ for every fixed $c>0$. The finite results below reduce that conjecture to the existence of comparison codes. **We do not know whether the codes exist.**

## The geometric object

Take $m$ distinct $N$-bit membership patterns $x_i$ and put them at locations $s_i\in[0,D]$ at least one unit apart. For each pivot $i$, we need two linear scores on the bits. Each has sum of absolute coefficients at most $B$. The minus score is at most $-1$ on its pivot and the plus score is at least $1$ there. Away from the pivot both scores satisfy

$$
\operatorname{sign}(s_i-s_j) f_i^\pm(x_j)\ge \frac1{1+|s_i-s_j|}.
$$

That is [Critical.Code](CriticalCode.lean). A constant bit can supply an intercept. The slots are real. Replacing them by their floors preserves their order, and doubling the scores covers the change in the denominator. The two versions therefore agree at the level of exponents.

The central question is whether, in every sufficiently large dimension $N$, we can use $D=2^N$ and have

$$
\log_2 m=N-o(N),\qquad \log_2 B=o(N).
$$

### Why such a code would make learning hard

Use one context per pattern, uniformly distributed. Its mean label is

$$
t_i=\tfrac14+s_i/(2D)+\theta_i\delta,\qquad
\theta_i\in\{-1,1\},\qquad\delta=256 NB\varepsilon.
$$

For $64D\delta\le1$ the perturbations preserve order. Given a forecast $v$, use a nearest true mean as pivot and select its plus or minus score according to the side of the forecast. Multiply by four. A distant context can have a small comparison score, since its forecast error is already large. The resulting product of score and signed error is nonnegative everywhere and at least $\delta$ whenever the absolute error reaches $\delta$.

Consequently, a calibrated predictor must identify most hidden signs. The [counting argument](Transition.md#2-a-common-reduction-to-recovering-bits) converts this into a sample bound. [Critical.codeLower](CriticalLower.lean) checks

$$
m\log(8/7)\le\log 9+\log T+16T(256 NB\varepsilon)^2
$$

for any sufficient positive sample budget $T$ with at least $N$ groups. The logarithms in this inequality are natural. The formal lower bound tests finite experiments with an independent training seed and allows a different successful sample size for each distribution.

### Why statistical hardness requires such a code

Take $E=2^N$ and $U\ge1$ with $NU\le E$ and $192U^3\le E^2$. If the population guarantee at accuracy $1/E$ fails for two batches of size $n$ with $nU\ge10^6 E^3$, [Critical.necessaryCode](CriticalRate.lean) gives a code with

$$
D=E/U,\qquad B=16U,\qquad m>E/(16U^3).
$$

The proof extracts one witness in each of a separated set of expensive cells, and uses the grid points immediately to its left and right for the two scores. Dividing witness locations by the coarse mesh gives unit separation. A grid point near one witness is at distance at most one mesh plus the distance between witnesses from any other witness. This yields exactly the reciprocal score requirement.

[Critical.criticalDichotomy](CriticalTransfer.lean) combines the alternatives. In the hard case the same code gives, for $M\ge N$ and a finer accuracy $\varepsilon$,

$$
E\le 2^{37} T N^2 U^5 \varepsilon^2
$$

provided $2^{18}EN\varepsilon\le1$, $2048 U^3\le E$ and $2048 U^3(1+\log(1/\varepsilon))\le E$. These finite hypotheses include the cost of allowing successful sample sizes to vary.

### Interpreting the limits

If the cubic exponent holds at $c=1$, take $U=2^{\gamma N}$ for arbitrarily small fixed $\gamma>0$. A learner at the indicated size would contradict that exponent for large $N$. The extracted codes therefore have arbitrarily small relative losses in both log size and log cost. Taking $\gamma$ to zero sufficiently slowly gives the requested family.

Conversely, given such a family, take $N=\min(M,\lfloor L\rfloor)-o(L)$ small enough that $2^{14}2^NNB\varepsilon\le1$. For example, subtract 16 plus the ceiling of the running maximum of $\log_2(j B_j)$ over smaller positive dimensions, filling any missing initial dimensions with trivial codes. This subtraction is sublinear. The finite lower bound then forces exponent at least $2+\min(c,1)$ because $m$ grows exponentially while $NB$ is subexponential in $L$. The cell and additive upper bounds give the reverse inequality. These limiting deductions and the identification with the paper's minimax definition are outside the Lean statements.

## Why parity bits do not suffice in message order

Suppose we encode every $n$-bit message using $d$ parity bits, allowing complements, and compare the messages in their original binary order. [Parity.parityBarrier](CriticalParity.lean) shows that the score range must obey

$$
F_{\max(0,2n-d)}\le 2(d+1) B,
$$

where $F_0=0,F_1=1$ are the initial Fibonacci numbers. Here even a bound on the absolute score values suffices. Only the plus score, unit margin at the pivot, and correct strict signs elsewhere are required. Thus $d=n+o(n)$ forces exponential cost. An arbitrary reordering of the codewords is outside the conclusion.

The proof groups the Walsh characters in the score by their least significant participating bit. Every position must occur, since otherwise the average scores on its two halves would agree even for a cut between those halves. With $d$ characters there are at least $2n-d$ positions represented exactly once.

At such a position, the change in the conditional average on descending the binary tree equals the absolute value of one coefficient, up to sign. On a subtree entirely on one side of the pivot, the mean has to dominate the sum of those remaining absolute coefficients. Lean proves this by recursively bounding both extremes of the score. Choose a pivot that alternates directions at the singly represented positions. Each reversal forces the accumulated absolute coefficients to grow by at least their value two reversals earlier. The resulting Fibonacci growth is the obstruction.

[Parity.spectralBarrier](CriticalParity.lean) generalizes the argument to any common Walsh spectrum, including nonlinear scores with sparse expansions. This still leaves dense nonlinear features and unrestricted orders open.

## Two ways to find a simpler order inside a complicated one

**Fix some bits.** Suppose each of at most $Cn$ output features is an arbitrary function of at most $k$ input bits. Select positions so that no feature involves two selected bits. To do so, first keep the positions occurring in at most $2Ck$ features. Counting incidences shows that at least half the positions remain. Choose a maximal subset of those positions with no shared features. Each chosen position accounts for at most $2Ck^2+1$ remaining positions, including itself.

Fixing the unselected bits to zero leaves every feature constant or dependent on just one bit. [Parity.localityBarrier](CriticalLocal.lean) checks that for some $m$,

$$
n\le 2m(2Ck^2+1),\qquad F_m\le 2(m+1)B.
$$

For fixed $C,k$ this rules out subexponential range. The numerical constant differs from the exploratory argument, since the formal proof uses a maximal set.

**Average pairs.** Inside each of $2^m$ consecutive blocks choose two points. At each pivot block use the score for the later chosen point. The sum of the two scores on its own block is at least one, since the earlier point contributes positively. All other blocks keep the correct sign. If the coordinatewise sums of the two encoded points are affine combinations of the same $m$ parity features, the parity bound applies to the sums. The absolute range is at most twice the original range.

[Parity.pairBarrier](CriticalPairs.lean) verifies this argument, allowing an arbitrary number of common characters. The same file checks two probability bounds. With $R$ disjoint candidate pairs per block and $b$ independent blocks, the probability of missing a usable pair in at least one block is at most

| Model | Usable pair | Failure bound |
| --- | --- | --- |
| Append $r$ independent fair bits to each word | The appended bits are complementary | $b\exp(-R2^{-r})$ |
| Retain each word independently with probability $p$ | Both words survive | $b\exp(-Rp^2)$ |

To apply these bounds to binary messages, split by the first $m$ bits and pair complementary suffixes within each block. Then $b=2^m$ and $R=2^{n-m-1}$. Each usable pair has a constant coordinate sum outside the prefix, so its sum vector depends affinely on the prefix bits. For example, with $r=o(n)$ appended random bits, choose suffix length $r+\lceil\log_2 n\rceil+3$. The failure probability is at most $2^n e^{-4n}$, and the remaining prefix has length $n-o(n)$. For random pruning use suffix length $\lceil 2\log_2(1/p)+\log_2 n\rceil+3$. The pairing and limiting deductions here explain how to apply the two checked finite lemmas.
