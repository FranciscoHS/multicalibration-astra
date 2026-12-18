# How many groups make multicalibration statistically hard?

Research note • 18 December 2026 • Partial solution

This note uses Definitions 2, 5 and 6 of Collina, Lu, Noarov and Roth, [The Sample Complexity of Multicalibration](https://arxiv.org/abs/2604.21923) (CLNR), and addresses the last question in §5. Priority has not been established. In particular, the upper bound uses standard finite-expert techniques. The lower bound builds on CLNR's staircase construction.

## Results

Write $S(ε,M)$ for minimax sample complexity at success probability 2/3 with at most $M≥1$ binary groups, bounded labels in $[0,1]$, randomized finite-output predictors and unnormalized group mean ECE. Write $L=\log_2(1/ε)$. As $ε→0$,

$$
S(ε,M) \le C ε^{-2}\min\{2^M, ε^{-1}+\log(2M)\}.
$$

In particular the factor multiplying $ε^{-3}$ can be constant throughout the subpolynomial growing-group regime asked about in §5. This does **not** make $S$ independent of $M$ uniformly over all budgets.

* For $M/L→∞$, the lower bound is $ε^{-3+o(1)}$. Thus for $M/L→∞$ and $\log M=O(1/ε)$, the exponent is exactly 3 in the limit.
* For $M≥C L^3\log(2L)$ the lower bound improves to $c ε^{-3}/L^6$.
* If $\log M≥1/ε$, the rate is $Θ(ε^{-2}\log M)$.
* For fixed $M$, §5 gives the exact exponent $2(2^M-1)/(2^M+1)$ under the literal Definition 6, versus 2 under the usual common-size convention.
* For diverging $M=o(L)$ the exponent is 2 by the cell upper bound and the packing argument in §4. The transition at $M=Θ(L)$ is unresolved.

## 1. Additive group cost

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
If $A(0)≥0$ use 0. Otherwise if $A(1)≤0$ use 1. Otherwise take adjacent grid points $u,u+1/K$ with scores $-a<0,b≥0$. Put probabilities $b/(a+b),a/(a+b)$ on them. Call this rule $Q_t$. For every label the weighted payoff is nonpositive in the endpoint cases and in the crossing case equals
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

The exponential expert set is optional. For each group the unnormalized weight factors over grid coordinates as $\prod_v\exp(η s(v) H_{g,v})$, where $H$ is its cumulative bucket bias sum. Its total is $\prod_v 2\cosh(η H_{g,v})$ and its conditional mean sign at $v$ is $\tanh(η H_{g,v})$. This gives polynomial arithmetic cost.

For the other upper bound, predict empirical means on the at most $2^M$ membership cells, using zero on empty cells. ECE is bounded by population-weighted absolute cell error. For mass $p>0$ and count $J$ the conditional expected absolute error is at most $1/\sqrt{J+1}$ by variance for positive counts and boundedness otherwise. Use $\mathbb E[1/(J+1)]≤1/((T+1)p)$ by binomial expansion, Jensen, Cauchy–Schwarz and Markov.

## 2. A small family for comparing digits

For every $b≥1$ we construct $O(b^3\log(2b))$ binary functions on $b$-bit digits, including the constant. For each fixed digit $y$, their linear span contains a score $F_y(x)$ zero at equality, of sign $\operatorname{sgn}(x-y)$ otherwise and magnitude between 1 and 2 off the diagonal. Each coefficient admits a bound independent of $y$ with sum $O(b^2)$ over columns. This last uniformity is essential because the maximizing sign may change with the prediction bucket.

Assign independent fair signs $r_p$ to all internal nodes (binary prefixes) of the depth-$b$ tree. Put
$$
U_i(x)=\sum_{j=1}^b 1\{x_j=i\}r_{x_{<j}},\qquad
Z(x,y)=U_1(x)U_0(y)-U_0(x)U_1(y).
$$
The expectation is exactly $\operatorname{sgn}(x-y)$ since only the first differing position contributes. The diagonal is identically zero. Also $|Z|≤2b^2$ and $\mathbb E Z^2≤12 b^2$ by Cauchy–Schwarz and the fourth moment bound $3b^2$ for a sum of at most $b$ independent signs. Bernstein's inequality for $R=C b^3$ independent copies gives failure probability at most $2\exp(-cR/b^2)$ for deviation over $1/4$ at each pair. A union bound over $4^b$ pairs proves existence. Multiply their average by $4/3$.

Encode each $U_i(x)+b$ by its binary bits. In each copy the coefficient multiplying either $U_i(x)$ is bounded by $4b/(3R)$ in absolute value. Expanding in bits costs at most $O(b)$ in summed coefficient bounds including the offset. Summing over copies proves the claimed envelope.

## 3. Concatenation and decoding

Use $d=br$ bits for $m=2^d$ ordered contexts in $r$ consecutive digits. Take separate digit groups, sharing a constant. For comparison with a fixed context $y$, sum digit scores with weights $4^{r-j}$ for $j=1,\ldots,r$ from most to least significant. A first difference with weight $w$ dominates the remaining magnitude $≤2(w-1)/3$, so the signed margin is at least 1. Total group count is at most $C r b^3\log(2b)$ and the summed envelope at most $B=C_0 b^2 4^r$. For any cut between adjacent contexts add the comparisons to both neighbors. This gives margin at least 1 everywhere. For exterior cuts use a signed constant. Enlarge $C_0$ to include this factor of two.

Let $X$ be uniform on $1,\ldots,m$ and let $Y$ be Bernoulli with means
$$
t_i=1/4+(i-1/2)/(2m)+δθ_i,\qquad θ_i∈\{-1,1\},\quad δ=64B ε≤1/(8m).
$$
The means increase and lie in $[1/4,3/4]$. For each prediction $v$ choose a signed cut score matching the sign of $v-t_i$ wherever nonzero. Its coefficients $c_{vg}$ have $\sum_g\sup_v|c_{vg}|≤B$. Thus
$$
\mathbb E|V-t_X|≤\sum_{v,g}c_{vg} B_{g,v}≤B E(Q).
$$
Decode each bit by the majority side of the known center under $Q_i$ with fixed tie rules. A wrong bit costs at least $δ/2$ in conditional expected error. Hence success implies Hamming error at most $m/32$.

Here is a detail about CLNR Definition 6. The first successful sample size may depend on the unknown distribution. Use a code of size $\exp(Ω(m))$ and minimum distance greater than $m/8$ by greedy packing (a Hamming ball of radius $m/8$ has size at most $2^{m h_2(1/8)}$, with $h_2$ binary entropy). Nearest-codeword decoding succeeds on the good event. If every instance has some successful size at most $T$, give the decoder that size as side information along with $T$ samples. Its extra entropy is at most $\log T$. Under a uniform codeword prior the information in the samples is at most $C T δ^2$ by comparison to the product law with all shifts zero, using Bernoulli KL bounded by chi-squared. Independent learner randomness adds no information. Fano therefore gives
$$
C T δ^2+\log T≥c m
$$
for large $m$. Whenever $m≫L$, this proves $S≥c' m/(B^2 ε^2)$, since the logarithm of the proposed lower bound is $O(L)$. No monotonicity of the learner's success probability was used.

### Choosing parameters

Take $b→∞$, $b=o(L)$ and $C L b^2\log(2b)≤M$. This is possible whenever $M/L→∞$. Set
$$
r=\left\lfloor\frac{L-2\log_2 b-C_1}{b+2}\right\rfloor
$$
with sufficiently large absolute $C_1$. Then $mBε≤1/512$, $br=L-o(L)$ and $\log B=o(L)$. Substitution gives the cubic limiting exponent. For the explicit polylogarithmic result set $r=1$, $b=\lfloor L-2\log_2 L-C_1\rfloor$. Then $m=Θ(ε^{-1}/L^2)$ and $B=O(L^2)$.

## 4. Very large budgets and the convention on sample size

Use $M-1$ independent uniform signs $X_j$, groups $(1+X_j)/2$ and the constant. Under hidden index $j$, the label mean is $1/2+8ε X_j$ for $ε≤1/32$. Success implies for every $k$
$$
|\mathbb E[X_k V]-8ε 1\{k=j\}|≤3ε
$$
by subtracting the constant bias from twice a group bias. Thus the largest correlation identifies $j$. The same side-information argument, comparing to fair labels, gives $CTε^2+\log T≥c\log(M-1)$, yielding the claimed matching lower bound when $\log M≥1/ε$.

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

Choose strictly increasing Bernoulli centers $c_i=1/4+i/(2(k+1))$. Vary each independently in an interval of length $a=1/(4(k+1)\sqrt T)$ about its center. The order never changes. By the cut argument in §3, success forces every predicted conditional mean to be within $kB_M ε$ of its true mean. Pack with mesh $3kB_M ε$ in each interval. Under the unshifted centers the second moment of each likelihood ratio is at most $\exp(C T a^2)$ by the Bernoulli chi-squared formula. The prefix counting argument in §4 therefore gives
$$
T≥c_M (a/ε)^k,
$$
which rearranges to the claimed exponent. The packing count uses $1+\lfloor a/(3kB_M ε)\rfloor≥a/(3kB_M ε)$, so also covers tiny intervals.

### Upper bound

Pad to $M$ groups and use the same $k$ nonzero membership cells in a fixed order. The zero pattern affects no bias. Fix a large integer $T$ to be chosen. Use sample sizes in $[T,2T]$ to index tuples of menus, one menu per cell. A menu is a finite set of candidate predictions. At the indexed size, on each cell predict the menu entry closest to its empirical mean, taking zero for an empty cell's empirical mean.

Here is a common list of menus. Include the singleton zero for cells of mass $p≤ε/(2k)$. For every dyadic $q=1,1/2,1/4,\ldots$ down to the last $q>ε/(2k)$, target masses $q/2<p≤q$. Form the uniform grid with $J=\lceil 2kq/ε\rceil$ intervals. Split its points by their integer index modulo
$$
D_q=\left\lceil 8J A_k/\sqrt{Tq}\right\rceil+1
$$
and include each nonempty residue class as a separate menu. Here $A_k$ is a sufficiently large constant. There are at most
$$
1+\sum_q D_q≤C_k\left(1+\log(1/ε)+1/(ε\sqrt T)\right)
$$
menus by geometric summation. Thus $T=\lceil C'_k ε^{-2k/(k+2)}\rceil$ with sufficiently large constant ensures at most $T$ tuples for all sufficiently small $ε$. Assign each tuple a distinct sample size in the indicated interval. This assignment depends only on the accuracy and group budget.

For each distribution, select the tuple containing the closest grid point to each non-negligible cell mean at its appropriate scale. This determines **one size before sampling**. The chosen point is within $1/(2J)≤ε/(4kq)$ of the mean. At that size the empirical mean is within $A_k/\sqrt{Tq}$ of the truth on all those cells simultaneously with probability at least 2/3, by the expected absolute error bound in §1, Markov and a union bound. Distinct entries of the selected menu are separated by at least $8A_k/\sqrt{Tq}+1/J$, so the empirical selection returns exactly the desired point. Total mass-weighted absolute error on nonzero cells is at most $ε$, proving success. The learner needs no knowledge of the distribution at any given size. The existential quantifier on the size does all the work.

## Scope of verification

The companion [Lean file](Calibration.lean) checks finite sign maximization and counting, existence of a grid crossing, the crossing payoff inequality, and domination of the lower digits in integer units. All other reasoning, including concentration, statistical reductions and asymptotics, is a hand proof. The main open issue is sharp small-budget interpolation, especially $M=Θ(L)$.
