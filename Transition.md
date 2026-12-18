# The logarithmic transition in batch multicalibration

The [critical-budget learner](Critical.md) sharpens the upper bound at logarithmic group counts. [Comparison codes](Comparison.md) explains the remaining geometric question.

Let $L=\log_2(1/\varepsilon)$ and let $M$ be the number of binary groups allowed. How many groups are needed to make the sample exponent larger than two? **Every positive multiple of $L$ suffices.** At the other end, $5000L^3$ groups suffice for a cubic lower bound without a logarithmic loss.

This note develops the two constructions used to prove these statements in Lean. [Proof.md](Proof.md) gives the underlying model, earlier estimates and sample-size conventions. We write $\log$ for the natural logarithm.

## 1. Results and scope

Let $S(\varepsilon,M)$ denote minimax sample complexity at success probability $2/3$ for unnormalized mean-ECE multicalibration. Use one common sample size unless stated otherwise. The lower bounds also allow a different successful size for every distribution, as in [Collina, Lu, Noarov and Roth, Definition 6](https://arxiv.org/pdf/2604.21923#page=13).

For $M=\lfloor cL\rfloor$ with $c>0$, write $\alpha_-$ and $\alpha_+$ for the lower and upper limits of $\log S/\log(1/\varepsilon)$. Then

$$
2+\sup_{q\in\mathbb N,\ q\ge5}
(\log_2 q-2)\min\left\{\frac c{q-1},\frac1{1+\log_2 q}\right\}
\ \le\ \alpha_-\ \le\ \alpha_+\ \le\ \min(2+c,3).
$$

For example, $q=10$ yields $\alpha_-\ge 2+0.14688c$ throughout $0<c\le1$. The [adaptive construction](Adaptive.md) strengthens this to $\alpha_->2+0.18697c$ on that interval. In particular, when $0<c<1$ every subsequential exponent lies strictly between two and three. The limit's existence and exact value are open here.

For $0<\varepsilon\le2^{-32}$ and $M\ge5000L^3$, [MC.Reciprocal.sharp](Sharp.lean) gives

$$
\varepsilon^{-3}+\varepsilon^{-2}\log M\le 10^{17}T
$$

for any sufficient sample budget $T$. Together with the [additive upper bound](Population.lean), this gives the joint rate up to absolute constants in this range. The constants are conservative.

The upper rate follows from [Noarov and Roth, Theorem 3.1](https://arxiv.org/pdf/2606.20557#page=12) using unrestricted interval hints. The cell upper bound is in [CLNR §5](https://arxiv.org/pdf/2604.21923#page=39). The staircase method builds on CLNR. Their [online paper, §4](https://arxiv.org/pdf/2601.05245) already achieves cubic-logarithmic group counts using subsampled Walsh functions. Here the batch proof uses prefix signs for uniform comparison and a trigonometric score for nearby errors. Priority is unestablished.

**What Lean checks.** [MC.Reciprocal.sufficient](Sharp.lean) requires a learner for each finite context space and indexed group family of size at most $M$. The test distributions have uniform contexts and arbitrary Bernoulli means. [MC.Digit.universal](Concatenate.lean) allows the successful size to depend on those means. [MC.Learner](Lower.lean) permits independent training randomness and a sample-dependent finite forecast alphabet. A general multicalibration guarantee must also work on these finite instances, indexing each distinct forecast value once. Repeated groups have no effect. Lean checks the finite inequalities below. The minimax and limiting interpretations use these facts.

## 2. A common reduction to recovering bits

Let $X$ be uniform on $m$ ordered contexts indexed from $0$ to $m-1$. Given $X=i$, draw a Bernoulli label of mean

$$
t_i=c_i+\delta\theta_i,\qquad
c_i=\tfrac14+\frac{i+1/2}{2m},\quad
\theta_i\in\{-1,+1\},\quad 0<\delta\le\frac1{8m}.
$$

Then $t_i\in[1/4,3/4]$ and $t_j-t_i\ge 2\delta(j-i)$ for $j>i$. For a realized predictor $Q$, let $V\sim Q_i$ given $X=i$, and put

$$
B_{g,v}=\frac1m\sum_i g(i)Q_i(v)(v-t_i),
\qquad E(Q)=\max_g\sum_v|B_{g,v}|.
$$

Suppose a fixed binary family represents a score $F_v(i)=\sum_g a_{vg}g(i)$ with $\sum_g\sup_v|a_{vg}|\le B$. The coefficients may depend on the true means. The groups must be chosen before the hidden bits. Expanding the expectation gives

$$
\mathbb E[(V-t_X)F_V(X)]
=\sum_{v,g}a_{vg} B_{g,v}\le B E(Q).
$$

The first construction below certifies $|v-t_i|\le(v-t_i)F_v(i)$. For the second, it suffices to certify

$$
\ell_\delta(v-t_i)\le(v-t_i)F_v(i),\qquad
\ell_\delta(e)=\delta\,\mathbf1\{|e|\ge\delta\}. \tag{1}
$$

To see why, put $\delta=64B\varepsilon$. Success implies $\sum_i D_i(\theta_i)\le m\delta/64$ for $D_i(s)=\mathbb E_{V\sim Q_i}\ell_\delta(V-c_i-\delta s)$. For any prediction, at least one of the two possible means is at distance at least $\delta$. Hence $D_i(+1)+D_i(-1)\ge\delta$. Summing the following bound on success over bit strings factors the sum across coordinates,

$$
\mathbf1\{E(Q)\le\varepsilon\}
\le\prod_i \exp(1/64-D_i(\theta_i)/\delta).
$$

Each coordinate contributes at most $e^{1/64}(1+e^{-1/2})\le7/4$. Thus at most $(7/4)^m$ instances are compatible with any one fitted predictor. This proof appears in [Clipped.lean](Clipped.lean). The full absolute-error version in [Staircase.lean](Staircase.lean) uses the distance of each predicted conditional mean to the two possible means.

For each hidden string choose a successful size $n_\theta\le T$. Under the reference law with means $c_i$, the one-example likelihood ratio for $\theta$ has second moment at most $\exp(16\delta^2)$. Cauchy–Schwarz gives reference success probability at least $(4/9)e^{-16T\delta^2}$ at the chosen size. An independent training seed leaves the likelihood ratio unchanged. At each size, summing over strings gives at most $(7/4)^m$ by the pointwise count. Summing over sizes and relaxing constants yields

$$
m\log(8/7)\le\log 9+\log T+16T\delta^2. \tag{2}
$$

[Lower.lean](Lower.lean) proves the likelihood transfer by induction. [MC.absorb](Sharp.lean) handles the prefix cost directly. When $B\ge1$ and $m\ge128\max(1,1+\log(1/\varepsilon))$, (2) implies $m\le 2097152T(B\varepsilon)^2$.

## 3. Exact threshold digits

Fix an alphabet size $q\ge5$. Order $m=q^r$ contexts lexicographically by their $r$ base-$q$ digits, most significant first. Use a constant group and the $r(q-1)$ groups $\mathbf1\{x_j\le a\}$ for $a=0,\ldots,q-2$. Interpret thresholds at $-1$ and $q-1$ as zero and one.

For a comparison word $y$, let

$$
f_j(x,y)=\mathbf1\{x_j\le y_j-1\}+\mathbf1\{x_j\le y_j\}-1.
$$

It takes values $+1,0,-1$ according as $x_j<y_j$, $x_j=y_j$, $x_j>y_j$. Put $A_y(x)=\sum_{j=1}^r2^{r-j}f_j(x,y)$. At the first differing digit of weight $w$, the tail is bounded by $w-1$, so $A_y$ has unit signed margin and is zero at equality.

Take $y$ to be the last word with $t_y\le v$ and use $F_v=2A_y+1$. If there is no such word use $-1$. Each threshold column at position $j$ has absolute coefficient at most $2\cdot2^{r-j}$. The constant column has absolute coefficient at most $1+2(2^r-1)$. Thus $B=2q2^r$ suffices. This gives the full absolute-error certificate in §2.

For $M=\lfloor cL\rfloor$, let $l=\log(1/\varepsilon)$ and

$$
p=\min\left(\frac{c}{(q-1)\log 2},\frac1{\log(2q)}\right),\qquad
r=\lfloor pl\rfloor-12.
$$

When $pl\ge\max(48,512/p)$, [Transition.lean](Transition.lean) checks that the group count fits, $512mB\varepsilon\le1$ and $m$ is large enough to absorb the prefix cost. Then

$$
(q/4)^r\le 8388608 q^2 T\varepsilon^2.
$$

[MC.Threshold.powerLaw](Transition.lean) proves that for each fixed $q$ and $c$ there are positive $C,\varepsilon_0$ with $T\ge C(1/\varepsilon)^{2+p\log(q/4)}$ for $0<\varepsilon\le\varepsilon_0$. The Lean parameter $b$ is $q-1$. Optimizing over fixed alphabets gives the bound in §1.

## 4. A score that costs less far from the cut

The full absolute-error certificate asks for unit margin everywhere. For (1), a mistake many grid steps away already incurs a large residual. A score decaying as the reciprocal of distance is enough.

Let $m=2^{br}$ with positive integers $b,r$. For each prediction $v$, let $k$ count the means at most $v$, so $0\le k\le m$. Define $d=2(k-i)-1$. This odd integer is twice the signed distance from the context to the cut. For $0\le j<m$ put

$$
a_j=\frac{(2j+1)\pi}{2m},\qquad
A_k(i)=\frac{1}{2m}\sum_{j=0}^{m-1}\sin(d a_j).
$$

**Finite sine identity.** At $x=d\pi/(2m)$, multiplying the sine sum by $2\sin x$ telescopes to $1-\cos(2mx)=2$. Since $0<|x|<\pi$ and $|\sin x|\le |x|$, the score has the sign of $d$ and $4dA_k(i)\ge1$. This is [MC.Waves.margin](Waves.lean). The finite sum replaces the continuous integral in the preliminary argument.

**Binary columns.** Draw $j$ uniformly and toss a fair coin. In one branch, sample a column of signs with means $\cos(2ia_j)$ and use coefficient $\sin((2k-1)a_j)$. In the other branch, sample signs with means $\sin(2ia_j)$ and use coefficient $-\cos((2k-1)a_j)$. Conditional on $j$ and the coin, the signs can be independent across contexts. The sine subtraction formula gives expectation $A_k(i)$. Each term lies in $[-1,1]$.

With $N=400rb^3$ trials, the [simultaneous exponential-moment estimate](Digits.lean) at $\eta=1/(12b)$ gives a realization with empirical scores $S_k(i)$ satisfying

$$
|S_k(i)-A_k(i)|\le\rho=1/(2b)
$$

for every context and cut. The estimate uses both signs of each of the $m(m+1)$ tests. Each sampled sign column is the difference of two binary indicators. The $2N$ columns have total coefficient envelope at most two.

**Sign correction.** The [concatenated digit construction](Concatenate.lean) gives $4096rb^3+1$ groups, scores $H_v$ satisfying $|v-t_i|\le H_v(i)(v-t_i)$, and coefficient envelope $1+4b4^r$. Use

$$
F_v(i)=8(S_k(i)+\rho H_v(i)).
$$

The correction covers the full approximation error after multiplication by the residual. Its inclusion gives total envelope at most

$$
8(2+\rho(1+4b4^r))\le24\cdot4^r
$$

using at most $4896rb^3+1$ groups.

**Checking (1).** Put $e=v-t_i$. Whenever $e\ne0$, its sign agrees with $d$. There are at least $(|d|-1)/2$ full gaps between $v$ and $t_i$, including at either exterior cut. Thus $|e|\ge\delta(|d|-1)$. If $|e|\ge\delta$, adding these inequalities gives $2|e|\ge\delta|d|$. Hence $8A_k(i)e\ge\delta$. Otherwise $8A_k(i)e\ge0$. This proves (1) after correction. [Reciprocal.lean](Reciprocal.lean) checks the cut geometry and the coefficient bound.

## 5. Sample rates

[MC.Reciprocal.tradeoff](Sharp.lean) fixes the digit count $r\ge1$. Assuming $2^{29+3r}\varepsilon\le1$, choose $b$ maximal with $16384\cdot2^{(b+2)r}\varepsilon\le1$. This ensures the spacing condition for $B=24\cdot4^r$. It also gives $br\le L$ and $m\ge1/(16384\cdot2^{3r}\varepsilon)$. Applying (2) and absorbing the prefix cost gives a family of at most $4896L^3/r^2+1$ groups with

$$
1\le 10^{14}T\,2^{7r}\varepsilon^3.
$$

For $r=1$ this gives a constant-factor cubic lower bound. If $\log M\ge1/\varepsilon$, the [large-family estimate](Large.lean) also gives $\log M\le4100T\varepsilon^2$. Otherwise the cubic term dominates. Combining these cases gives the bound of §1.

For $L\ge64$ and $M\ge10^6L$, [MC.Reciprocal.intermediate](Transition.lean) verifies that $r=\lceil71\sqrt{L^3/M}\rceil$ fits the budget and satisfies the spacing hypothesis. The loss is therefore bounded by $10^{14}2^{7\lceil71\sqrt{L^3/M}\rceil}$ relative to $\varepsilon^{-3}$. Its logarithm is $o(L)$ when $M/L\to\infty$.

The exact multiplier for $L\ll M\ll L^3$ and the sharp exponent for $M=\Theta(L)$ remain open in this analysis.
