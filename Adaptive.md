# More leaves at the same comparison cost

Let $L=\log_2(1/\varepsilon)$ and $M=\lfloor cL\rfloor$. For $0<c\le 1$, the lower sample exponent exceeds **$2+0.18697c$**. In particular it exceeds **2.18697** at $M=\lfloor L\rfloor$. The [upper exponent](Critical.md) there is at most three. The gap remains open.

The key is to charge each possible pivot for the comparison it actually needs. For example, at the smallest digit there is no smaller digit to beat. We can save the weight for that side. The savings depend on the entire path. We count paths by the reciprocal square of their cost because the statistical reduction pays the square of the comparison budget.

## The checked statement

Put $R=1.1383703571$ and $q=\lfloor n/4\rfloor$. For positive $\varepsilon$ and positive sufficient sample size $T$, assume $n+1\le M$ and
$114688(n+1)^2 12^q\varepsilon\le 1$.
[Tree.adaptiveLower](AdaptiveLower.lean) gives

$$
\frac{R^n}{R^{95}}\ln(8/7)
\le 16(q+1)\left[\ln 9+\ln T+
16T\left(1792(n+1)^2\varepsilon\right)^2\right].
$$

[Tree.slope](AdaptiveLower.lean) proves $\log_2 R>18697/100000$. These are finite Lean theorems. Here is the asymptotic deduction. Take $n=M-1$. The spacing assumption eventually holds whenever $0<c<4/\log_2 12$, since $12^q\varepsilon$ then decays exponentially in $L$. If $T\le\varepsilon^{-3}$, the logarithmic terms after multiplication by $16(q+1)$ are $O(L^2)$ and can be absorbed into half the left side. Hence

$$
T=\Omega_c\left(\varepsilon^{-2}R^n/L^5\right).
$$

Larger $T$ already satisfies this bound since $R^4<12$. Taking logarithms gives $\alpha_-\ge 2+c\log_2 R$. For larger group budgets use any smaller fixed $c$ in the permitted range. This reasoning also applies under the per-instance convention explained in [Transition.md](Transition.md).

### Which learners does this cover?

The lower bound uses a finite context space with uniform mass and Bernoulli labels. Any learner that works for all distributions must handle this subclass. The [Lean model](Lower.lean#L224-L247) allows an independent random seed and a finite forecast distribution after seeing the sample. It sums calibration errors by output index. To represent the usual error by forecast value, merge equal numerical predictions into a single index by summing their probabilities at each context. This preserves the distribution of issued forecasts and makes the indexed error exactly the usual one. The reduction to this subclass and this choice of representation are mathematical steps outside the Lean theorem.

## Comparing paths

A node spends $d$ bits, with $d=4$ or $5$, and offers digits $0,\ldots,d$. The digit $k$ sets bit $u_j$ to $\mathbf1\{k\le j\}$ for $0\le j<d$. The branches may choose different block lengths later. Leaves are ordered by digit sequences.

Work backwards along a pivot path. A suffix score lies in $[1-b,a-1]$ for **every** bit string, starting at zero with $a=b=1$. At pivot digit $j$, add

$$
b u_{j-1} + a u_j-a,\qquad u_{-1}=0,\quad u_d=1.
$$

This adds $b$ for a smaller digit, zero for equality, and $-a$ for a larger one. At the first difference it therefore leaves a margin of at least one, even if the remaining bits are parsed differently. For arbitrary input bits the new bounds are $(a,a+b)$ at zero, $(a+b,b)$ at $d$, and $(a+b,a+b)$ otherwise. [Tree.comparator](Adaptive.lean) checks both the ordering and the arbitrary-input guarantee.

Keep leaves with $\max(a,b)\le H$. Double each comparison and add either $1$ or $-1$ so the pivot can go on either side. Ranking the retained leaves supplies unit-spaced positions. [Tree.encode](AdaptiveLower.lean) realizes these [comparison codes](Comparison.md) with $n$ bit groups, one constant group, and total absolute coefficient weight at most $7(n+1)H$.

## Counting useful paths

For each leaf with backward bounds $(A,B)$ give it weight $4/(aA+bB)^2$ for a starting pair $(a,b)$. Denote the sum by $W_t(a,b)$ for tree $t$. [Tree.partition](Leaves.lean) checks that the same quantity is computed forwards. The two endpoints send $(a,b)$ to $(a+b,b)$ and $(a,a+b)$ respectively. Each of the $d-1$ interior digits resets the pair to $(a+b,a+b)$.

[Renewal.growth](Renewal.lean) proves that for any positive integer pair there is a tree of cost at most $n$ with

$$
W_t(a,b)\ge \frac{4}{(a+b)^2}R^{n-95}.
$$

Two observations explain the proof.

1. It suffices to prove the bound at $(1,1)$. Reflecting a tree exchanges the starting coordinates. The average of the two weights is at least the weight at the midpoint by convexity of the inverse square. Scaling then gives the displayed bound for one orientation.
2. Up to budget 94 the empty path suffices. For larger budgets, look ahead at most 19 digits, each costing at most five bits. Choose $d=4$ when $4\min(a,b)<a+b$, and $5$ otherwise. On an interior branch use the induction hypothesis immediately. On an endpoint continue the lookahead or use the hypothesis on the remaining budget.

In units of $R^{n-95}$, returning to the induction hypothesis gives $4/(a+b)^2$. Continuing gives

$$
R^{-d}\left[\frac{d-1}{(a+b)^2}+V(a+b,b)+V(a,a+b)\right]
$$

where each $V$ has one less step available. After $j$ steps the calculation returns early if $2^j(a+b)^2>10^8$. This only changes where a smaller-budget theorem is invoked. [Bellman.lean](Bellman.lean) rounds down at scale $10^{18}$, proves the rounding direction and checks in the kernel that the value at $(1,1)$ exceeds one. This closes the induction.

Finally each path uses at most $q$ digits, so $H\le 2^q$ suffices for all leaves and there are at most $6^q$ leaves. Grouping by powers of two, [Tree.select](Leaves.lean) finds a threshold $H=2^k$ retaining $m$ leaves with

$$
16(q+1)m/H^2\ge R^{n-95},\qquad mH\le12^q.
$$

The second inequality gives spacing. The first pays for the squared coefficient cost in [Critical.codeLower](CriticalLower.lean), giving the finite theorem above. This establishes an achievable lower bound. It gives no optimality claim over encodings or learners.
