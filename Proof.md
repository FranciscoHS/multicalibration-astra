# How many groups make multicalibration statistically hard?

The [critical-budget learner](Critical.md) sharpens the upper bound at logarithmic group counts. [Comparison codes](Comparison.md) explains the remaining geometric question.

Research note • 18 December 2026 • Partial solution

This note uses Definitions 2, 5 and 6 of Collina, Lu, Noarov and Roth, [The Sample Complexity of Multicalibration](https://arxiv.org/abs/2604.21923) (CLNR), and addresses the last question in §5. Priority has not been established. In particular, the upper bound uses standard finite-expert techniques. The lower bound builds on CLNR's staircase construction.

## Results

The [transition supplement](Transition.md) strengthens the digit estimates of §§2–3 by controlling only errors large enough to affect decoding.

Write $S(ε,M)$ for minimax sample complexity at success probability 2/3 with at most $M≥1$ binary groups, bounded labels in $[0,1]$, randomized finite-output predictors and unnormalized group mean ECE. Write $L=\log_2(1/ε)$. As $ε→0$,

$$
S(ε,M) \le C ε^{-2}\min\{2^M, ε^{-1}+\log(2M)\}.
$$

In particular the factor multiplying $ε^{-3}$ can be constant throughout the subpolynomial growing-group regime asked about in §5. This does **not** make $S$ independent of $M$ uniformly over all budgets.

* For $M/L→∞$, the lower bound is $ε^{-3+o(1)}$. Thus for $M/L→∞$ and $\log M=O(1/ε)$, the exponent is exactly 3 in the limit.
* For $M=\lfloor cL\rfloor$ with fixed $c>0$, the lower exponent is strictly above two. Its exact value is open.
* For $M≥5000L^3$ the sharp rate is $Θ(ε^{-3}+ε^{-2}\log M)$.
* For $M≥4096L^3+1$ the lower bound improves to $10^{-14} ε^{-3}/L^3$ for all sufficiently small $ε$.
* If $\log M≥1/ε$, the rate is $Θ(ε^{-2}\log M)$.
* For fixed $M$, §5 gives the exact exponent $2(2^M-1)/(2^M+1)$ under the literal Definition 6, versus 2 under the usual common-size convention.
* For diverging $M=o(L)$ the exponent is 2 by the cell upper bound and the packing argument in §4. The transition at $M=Θ(L)$ is unresolved.

## 1. Additive group cost

This upper rate also follows from [Noarov and Roth, Theorem 3.1](https://arxiv.org/pdf/2606.20557#page=12) with the full interval as the hint.

For a predictor $Q$, let
$$
B_{g,v}=\mathbb E[g(X) Q_X(v)(v-Y)],\qquad
E(Q)=\max_g\sum_v |B_{g,v}|.
$$
The empty family is trivial. On the grid $V=\{0,1/K,\ldots,1\}$, use experts $e=(g,s)$ for every group and every sign vector $s:V→\{-1,1\}$. There are $N=|G|2^{K+1}$ experts. Write
$$
z_e(x,y,q)=g(x)\sum_v q(v)s(v)(v-y).
$$
Then $E(Q)=\max_e\mathbb E z_e(X,Y,Q_X)$ exactly. This uses one group for the entire sign vector.

Initialize weights at 1. On round $t$, normalize to probabilities $p_e$ and compute for each possible context $x$ the scores
$$
A(v)=\sum_e p_e g(x)s(v).
$$
If $A(1)≤0$ use 1. Otherwise scan left from 1 until the first negative score. If none exists use 0. A negative score gives adjacent grid points $u,u+1/K$ with scores $-a<0,b≥0$. Put probabilities $b/(a+b),a/(a+b)$ on them. Call this rule $Q_t$. For every label the weighted payoff is nonpositive in the endpoint cases and in the crossing case equals
$$
\frac{ab}{(a+b)K}≤1/K.
$$
Only now observe the fresh example and set $Z_{te}=z_e(X_t,Y_t,Q_{t,X_t})$. Multiply each weight by $\exp(η Z_{te})$. No prediction draws are needed.

For clarity, these are the two concentration steps. By Hoeffding's lemma on $[-1,1]$ applied to the distribution $p$ on experts, the log total weight increases by at most $η/K+η^2/2$ each round. Comparing its final value to each expert gives
$$
\max_e T^{-1}\sum_t Z_{te}≤1/K+\sqrt{2\log N/T}
$$
with $η=\sqrt{2\log N/T}$. Separately, writing $μ_{te}$ for the conditional expectation before example $t$, conditional Hoeffding and a union bound give simultaneously with probability at least 2/3
$$
T^{-1}\sum_t(μ_{te}-Z_{te})≤\sqrt{2\log(3N)/T}.
$$
Indeed the centered increments have conditional range of length at most 2. Return $\bar Q=T^{-1}\sum_t Q_t$ as a mixture, not the mean of the numerical predictions. Its population payoffs are exactly the averages of $μ_{te}$ for each realized history by independence. Take $K=\lceil 2/ε\rceil$, $T=\lceil32\log(3N)/ε^2\rceil$.

The exponential expert set is optional. For each group the unnormalized weight factors over grid coordinates as $\prod_v\exp(η s(v) H_{g,v})$, where $H$ is its cumulative bucket bias sum. Its total is $\prod_v 2\cosh(η H_{g,v})$ and its conditional mean sign at $v$ is $\tanh(η H_{g,v})$. [Factor.lean](Factor.lean) proves both identities by factoring the sum over signs. The resulting unnormalized scores differ from normalized scores by a common positive factor, which cancels in the response. Both Lean learners use the same scan, so even ties give the same answer.

### Cost of the additive learner

Let $d=K+1$. For each of the $d$ scores we recompute every group's product. This costs $M(7d+16)$ operations per score in [Cost.lean](Cost.lean). Tabulate the scores before scanning. The scan uses at most $K+2$ comparisons. Reserving one negation and a dense blend gives a response budget of
$$
R=dM(7d+16)+(K+2)+1+5d.
$$
For each example we evaluate the current policy twice, once on the example and once at a requested prediction context. Updating the table costs $4Md$ and mixing the new prediction into the running average costs $5d$. For a list of length $n$, `Fast.optimized` proves equality to the enumerated learner at that context and a bound of $n(2R+4Md+5d)$. `Fast.guaranteeFast` transfers the finite sampling guarantee.

This accounting charges one unit for real arithmetic, an exponential evaluation, a membership gate or a score comparison. It treats register reads and supplied constants as free and assumes the previous table and mixture are available at each stage. The bound concerns this arithmetic schedule. It excludes bit complexity, memory management, sampling and the separate two-stage learner.

### Estimates used in Lean

The checked learner uses $η=ε/12$, $K=\lceil 2/ε\rceil$ and a slightly larger sample constant. For $|x|≤1$, $e^x≤1+x+x^2$. The total expert weight after $n$ rounds is therefore at most $N\exp(n(η/K+η^2))$. For each expert the conditional exponential moment of $η(μ_{te}-Z_{te})$ is at most $\exp(4η^2)$ by the same estimate, since $2η≤1$. The expected sum of the corresponding cumulative exponentials is at most $N\exp(4nη^2)$. Markov and the wealth bound give population payoff at most $1/K+6η$ simultaneously when $2\log(3N)≤nη^2$, with failure probability at most $1/3$.

For the other upper bound, predict the empirical label mean in each membership cell, with zero on empty cells. Write $p_i$ for the population mass and $y_i$ for the population label total of a cell, and $P_i,Y_i$ for their empirical versions. The predicted mean $v_i$ satisfies $P_iv_i=Y_i$ even on empty cells. Thus
$$
|p_iv_i-y_i|≤|p_i-P_i|+|y_i-Y_i|.
$$
The sum of these bounds controls every group ECE, even if predictions coincide. For either statistic, the sum over cells of the variances of the unnormalized sample totals is at most $n$, since each observation contributes in only one cell and lies in $[0,1]$. For $d$ cells, applying $2t|x|≤x^2+t^2$ to the centered totals bounds the expected combined deviation of the normalized statistics by $(n+dt^2)/(nt)$. Take $t=6/ε$ and $nε^2≥36d$, then apply Markov.

Both learners can use just the group membership vector and a fresh Bernoulli bit of mean $Y$ for each example. Conditional expectation preserves all the bucket biases of every fixed predictor. The Lean proof integrates this randomization at each independent draw, so the results also cover arbitrary measurable labels in $[0,1]$.

## 2. A small family for comparing digits

For $b≥1$, order the $b$-bit words lexicographically, most significant bit first. We construct $4096b^3$ binary functions. For every comparison word $y$, a linear combination $F_y(x)$ of those functions is zero at equality, lies in $[1,2]$ for $x<y$ and in $[-2,-1]$ for $x>y$. The sum over columns of the largest absolute coefficient over **all** $y$ is at most $6b$.

In one trial, draw a uniform position $I$ and independent fair signs $r_p$ for the prefixes of length $I-1$. Use the same signs for both words and put

$$
Z(x,y)=r_{x_{<I}}r_{y_{<I}}(y_I-x_I).
$$

For $x<y$, positions before the first difference give zero. At the first difference the signs are identical and the bit difference is one. At later positions the prefixes differ, so the product has mean zero. Thus $\mathbb E Z(x,y)=1/b$. Also $|Z|≤1$ and $Z(y,x)=-Z(x,y)$ pointwise.

Take $R=1024b^3$ independent trials. There exists a realization such that, simultaneously for every ordered pair,
$$
\mathbb E Z-\bar Z≤6η,\qquad η=1/(32b).
$$
Indeed, the exponential moment of $η(\mathbb E Z-Z)$ is at most $\exp(4η^2)$ by the quadratic estimate in §1. Summing the product moments over $4^b≤\exp(2Rη^2)$ pairs gives an expected sum at most $\exp(6Rη^2)$. Some realization attains at most that value. Reversing the pair bounds the other tail. Hence $F_y(x)=(3b/2)\bar Z(x,y)$ has the claimed margins.

Each trial uses just four groups. They indicate the four possible values of $(r_{x_{<I}},x_I)$. For the column indexed by $(s,d)$, the coefficient is
$$
\frac{3b}{2R}s\,r_{y_{<I}}(y_I-d).
$$
Its absolute value never exceeds $3b/(2R)$. Summing over the four columns and all trials gives $6b$. This uniform bound lets different prediction buckets use different comparisons.

## 3. Concatenation and decoding

Use $r$ consecutive digits for $m=2^{br}$ ordered contexts. Give digit $j$ weight $4^{r-j}$ for $1≤j≤r$. A first difference with weight $w$ dominates the remaining magnitude $≤2(w-1)/3$, so the signed margin is at least one. Add a constant group. For a cut with nonempty left side, let $y$ be its last left context. Twice the comparison to $y$ plus one has margin at least one on both sides, including $y$. For an empty left side use the constant $-1$. The group count and coefficient envelope are bounded by

$$
M_0=4096rb^3+1,\qquad B=1+4b\,4^r.
$$

Let $X$ be uniform on $1,\ldots,m$ and let $Y$ be Bernoulli with means
$$
t_i=c_i+δθ_i,\qquad c_i=1/4+(i-1/2)/(2m),\qquad θ_i∈\{-1,1\},
\qquad δ=64Bε≤1/(8m).
$$
The means increase and lie in $[1/4,3/4]$. For each prediction $v$ take the cut whose left side consists of the $i$ with $t_i≤v$. Its coefficients satisfy $\sum_g\sup_v |c_{vg}|≤B$. Thus
$$
\mathbb E|V-t_X|≤\sum_{v,g}c_{vg} B_{g,v}≤B E(Q).
$$

### Counting compatible instances

Write $a_i=\mathbb E[V\mid X=i]$ for a fixed fitted predictor. On every instance where it succeeds, $\sum_i |a_i-t_i|≤mδ/64$. Its success indicator is therefore bounded above by
$$
\prod_i \exp(1/64-|a_i-c_i-δθ_i|/δ).
$$
At least one of the two possible means at each coordinate is distance $δ$ or more from $a_i$. Summing over all bit strings gives at most $[e^{1/64}(1+e^{-1})]^m≤(7/4)^m$ compatible instances. This count also bounds the sum of success probabilities after averaging over an independent training seed.

For clarity, let $H$ be a finite hypothesis set and $C$ an upper bound on this sum for each sample list. Suppose each hypothesis has some successful size $1≤n≤T$. Relative to the unshifted experiment, a one-sample Bernoulli likelihood ratio has second moment at most $\exp(16δ^2)$ since the reference means are in $[1/4,3/4]$. For a success probability $f$ conditional on the observed list, $0≤f≤1$. Cauchy–Schwarz gives $\mathbb E_0 f≥(4/9)\exp(-16Tδ^2)$ at the chosen size. Summing over hypotheses and then bounding by the sum over all $T$ possible sizes yields
$$
4|H|≤9TC\exp(16Tδ^2).
$$
The Lean proof derives the same transfer inequality by induction on the sample list. The argument permits the successful size to depend on the unknown distribution.

Here $|H|=2^m$ and $C=(7/4)^m$, so
$$
m\log(8/7)≤\log 9+\log T+65536T(Bε)^2.
$$

### Choosing parameters

Let $L=\log_2(1/ε)$. For $0<ε≤1/11000000000$, set $r=1$ and take $b$ maximal with $10000·2^b bε≤1$. Then $16≤b≤L$, $B≤17b$ and $40000·2^b bε≥1$. If $T(bε)^3$ is small, $\log T≤3(b+16)\log 2$, which is absorbed by the left side since $2^b≥128(b+16)$. The checked conclusion for at most $4096L^3+1$ groups is
$$
1≤10^{14}T(Lε)^3.
$$

For the growing-group regime, fix any $b≥16$ and take $r≥1$ maximal with $10000·2^{(b+2)r} bε≤1$. This is possible for all sufficiently small $ε$ at fixed $b$. The checked inequality uses at most $4096b^2L+1$ groups and gives
$$
1≤[10^{14}T(2^{b+2}b)^3]^{b+2} ε^{3b}.
$$
If $M/L→∞$, every such fixed $b$ eventually fits. The exponents $3b/(b+2)$ approach three. The upper bound supplies the matching limiting exponent when $\log M=O(1/ε)$.

## 4. Very large budgets and the convention on sample size

Use $M-1$ independent uniform signs $X_j$, groups $(1+X_j)/2$ and the constant. Under hidden index $j$, the label mean is $1/2+8ε X_j$ for $ε≤1/32$. Success implies for every $k$
$$
|\mathbb E[X_k V]-8ε 1\{k=j\}|≤3ε
$$
by subtracting the constant bias from twice a group bias. Thus the largest correlation identifies $j$. The same prefix count, comparing to fair labels, gives $CTε^2+\log T≥c\log(M-1)$, yielding the claimed matching lower bound when $\log M≥1/ε$.

The checked variant uses $M$ signs and just the $M$ coordinate groups. For distinct hidden indices $i,j$, the population label totals in group $i$ differ by $4ε$. A predictor successful for both would put its predicted total within $ε$ of each, which is impossible. The counting bound with $C=1$ gives $\log M≤\log 9+\log T+1024Tε^2$. If $\log M≥1/ε$ and $ε≤1/32$, then $\log M≤4100Tε^2$.

**Correction concerning small budgets.** For the usual common-sample-size definition, one constant group gives $Ω(ε^{-2})$ by testing two Bernoulli means. Under the literal instance-wise infimum of Definition 6 that argument alone is invalid. With one group a learner can even enumerate an $ε$-net of constant predictions via the sample size, giving $O(1/ε)$! For a growing number of groups one can avoid this problem as follows.

For any fixed integer $k≥2$ with $k≤M$, use $k$ disjoint singleton groups of mass $1/k$. Success forces each predicted conditional mean to be within $kε$ of the true mean. Pack a cube of side $a$ centered at $1/2$ with spacing $3kε$. A direct likelihood bound yields the useful estimate below. Under fair labels let $L_θ$ be the likelihood ratio of $T$ observations for a packing point. Then $\mathbb E_0 L_θ^2≤\exp(Ta^2)$. For each point choose a successful size $n_θ≤T$. Let $A_θ$ be correct decoding from that prefix. Using a common independent seed for each prefix, $\sum_θ P_0(A_θ)≤T$ since the decoder returns only one point per prefix. Cauchy–Schwarz gives $P_0(A_θ)≥(4/9)\exp(-Ta^2)$. Take $a=1/(2\sqrt T)$ to obtain $T≥c_k ε^{-2k/(k+2)}$ (if the cube is too small to pack, $T≥c_k ε^{-2}$ already). Thus the exponent is 2 for **diverging** $M=o(L)$ by taking arbitrarily large fixed $k$. For bounded $M$ the two sample-size conventions must be distinguished.

## 5. Exact fixed-budget exponent under the literal Definition 6

For each **fixed** $M≥1$ put $k=2^M-1$. Then under the paper's instance-wise first-success convention,
$$
S(ε,M)=Θ_M(ε^{-2k/(k+2)}).
$$
Constants here depend on $M$. This result is about the definition, not an implementable way to choose the right sample size from data. Under the standard common-size convention the answer for fixed $M$ is $Θ_M(ε^{-2})$.

### Lower bound

Use all $k$ nonzero binary membership patterns as contexts with uniform masses, and the $M$ coordinate groups. Order the patterns $x$ by $w·x/(\mathbf 1·x)$ for a vector $w$ making the ratios distinct. Such a vector exists because normalized patterns are distinct and only finitely many proper hyperplanes are forbidden. Every cut in this order is realized with unit margin by a rescaling of $(w-t\mathbf 1)·x$ for a threshold $t$ strictly in the gap. This includes exterior cuts. Taking the maximum absolute coefficient for each coordinate over the finitely many signed cuts and summing gives a finite constant $B_M$ independent of $ε$.

The Lean construction chooses weights in $[1/4,1/2)$ and uses the distinct ratios themselves as centers with a sufficiently small perturbation radius. Equivalently, one can proceed as follows. Choose strictly increasing Bernoulli centers $c_i=1/4+i/(2(k+1))$. Vary each independently in an interval of length $a=1/(4(k+1)\sqrt T)$ about its center. The order never changes. By the cut argument in §3, success forces every predicted conditional mean to be within $kB_M ε$ of its true mean. Pack with mesh $3kB_M ε$ in each interval. Under the unshifted centers the second moment of each likelihood ratio is at most $\exp(C T a^2)$ by the Bernoulli chi-squared formula. The prefix counting argument in §4 therefore gives
$$
T≥c_M (a/ε)^k,
$$
which rearranges to the claimed exponent. The packing count uses $1+\lfloor a/(3kB_M ε)\rfloor≥a/(3kB_M ε)$, so also covers tiny intervals.

### Upper bound

The following construction uses a fixed number of codes for every cell, regardless of its mass. Fix an integer $m≥1$, let $k=2^M-1$, $N=(32m)^k$, and put
$$
R=3(1+2^M)/\sqrt N.
$$
For each nonzero membership cell let $p$ be its population mass and $v∈[0,1]$ its conditional label mean, using zero if the mass vanishes. Encode the pair by
$$
h=\lfloor p/R\rfloor,\qquad
\left(h\bmod 4,\ \lfloor (h+1)vm\rfloor\bmod (8m)\right).
$$
There are $32m$ codes per cell. Assign the $N$ possible tuples bijectively to sample sizes $N,\ldots,2N-1$. The tuple of true population codes determines a single size before sampling. The learner reads the tuple from its sample size.

Let $P$ be the empirical cell mass and $Y'$ the sum of labels in the cell divided by the **total** sample size. Simultaneously for all cells, with probability at least $2/3$,
$$
|P-p|≤R,\qquad |Y'-pv|≤R.
$$
Indeed, the sum of the expected absolute deviations of the two statistics over all cells is at most $(1+2^M)/\sqrt N$ by the variance estimate in §1. Apply Markov. The learner chooses any $(p',v')$ with $p'≥0$, $0≤v'≤1$, matching code and satisfying the two empirical tolerances. It returns $v'$ on the cell, using zero if no pair exists or on the zero pattern.

On the good event the true pair qualifies. Any two qualifying pairs have $|p-p'|≤2R$, hence their levels differ by at most three. Equality modulo four makes the levels identical. Next,
$$
p|v-v'|≤|pv-p'v'|+|p-p'|≤4R.
$$
Since $hR≤p$ and $|v-v'|≤1$, we have $(h+1)|v-v'|≤5$. The two integer indices in the second code therefore differ by less than $8m$. They are equal, giving $p|v-v'|≤R/m$ since $p<(h+1)R$. Summing over the $k$ cells bounds every group ECE by $kR/m$.

Choosing $m$ of order $ε^{-2/(k+2)}$ with a sufficiently large constant depending on $M$ gives $kR/m≤ε$. Thus $2N=O_M(ε^{-2k/(k+2)})$. The code assignment is fixed independently of the distribution. Only the existential choice of a successful sample size uses the true population.

## Scope of verification

The [theorem index](README.md#lean-theorem-index) links the checked finite inequalities used for each rate. Both upper bounds integrate over arbitrary probability spaces with measurable labels and measurable membership cells. For the lower bounds, Lean constructs finite Bernoulli experiments and permits an independent training seed and a sample-dependent finite output alphabet. Output indices represent distinct prediction values in the application. Positive sample sizes are used throughout.

[Paper.lean](Paper.lean) models [CLNR Definitions 1 and 2](https://arxiv.org/pdf/2604.21923#page=12) for mean calibration with binary groups. A trained predictor has one finite set of real values in $[0,1]$ shared across contexts. `encoded` preserves each atom under an injective numbering of those values. The maximum over a nonempty family is at most $ε$ exactly when every group passes. [Families.lean](Families.lean) proves that removing duplicate groups preserves this test and that an undersized family, even an empty one, can be padded with zero groups for $ε≥0$. The padding result concerns the error test. The learner receives indexed groups.

For [Definitions 5 and 6](https://arxiv.org/pdf/2604.21923#page=13), the algorithm sees the raw sample, an independent seed and a fresh Bernoulli bit of mean $y$ for each label $y$. This bit can be generated from the label by private randomness. Sampling uses iterated integrals. We require measurable prediction atoms for every history and seed, integrable seed losses for every history, and integrability at each sampling step. `bias_integrable` verifies that the population biases are well defined. Only membership cells and labels have measurability assumptions on the data source. These choices specify the formal model. Equivalence with every possible product-space formulation is outside the claim.

The two sample complexities take values in the natural numbers with infinity for an empty success set. `literal_iff` allows a different positive size up to the budget for each instance. `common_iff` requires one such size for all instances. `order` compares them. `strict_example` illustrates the distinction on an abstract success predicate.

[PaperUpper.lean](PaperUpper.lean) lifts the fixed-group construction to the literal definition and the additive bound to the common-size definition. [PaperLower.lean](PaperLower.lean) reduces a successful learner on finite binary data to the lower-bound experiment, preserving the sampling law and independent seed. On these instances the extra bit equals the label almost surely. The regression identity is proved for finite Bernoulli experiments. The resulting endpoints are the literal fixed-group lower bound and the common-size lower bound for one group.

The limiting statements above interpret finite inequalities. Priority is a literature question. The exact rate for $M=Θ(L)$ remains open here.
