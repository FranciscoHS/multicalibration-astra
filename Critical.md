# How many forecasts really need fine resolution?

Suppose a weather service must check forecasts for $N$ overlapping groups. A day belongs to one of at most $2^N$ membership patterns. Learning a separate rain probability for each pattern costs order $2^N/\varepsilon^2$ samples. Using a uniform forecast grid instead gives order $\varepsilon^{-3}+\varepsilon^{-2}\log N$. When $\varepsilon=2^{-N}$, both estimates are cubic.

**At this crossover we can save a factor of $N$.** [Critical.criticalPopulation](CriticalRate.lean) checks a learner using two independent batches of $n$ samples each, where

$$
N\ge1000,\qquad nN\ge10^9\,2^{3N}.
$$

With probability at least $2/3$, every group has unnormalized mean calibration error at most $2^{-N}$. The learner is selected before the source law. The large constants are sufficient for the proof. They say little about performance at practical sample sizes.

For $L=\log_2(1/\varepsilon)$, rounding $L$ up and padding with empty groups gives

$$
S(\varepsilon,\lfloor L\rfloor)=O(\varepsilon^{-3}/L).
$$

This rules out a constant times $\varepsilon^{-3}$ as a lower bound here. **It leaves the exponent open.** Dividing by $L$ still gives a limiting exponent of three.

## Why fine resolution can be rare

The first batch estimates the frequency and rain probability of each membership pattern. The learner puts a coarse grid across the whole forecast interval. It spends additional forecasts around places where many of the first estimates have accumulated.

There is a risk in coarse parts of the grid. A pattern might need a forecast between two grid points, and the two neighboring forecasts might both perform badly. If many different parts of the grid had this problem at once, they would have to correspond to very different membership patterns. There is too little room for that many well-separated patterns among $N$ bits. This counting argument is the source of the saving.

The following sections make the four steps precise. The [model and baseline bounds](Proof.md) give more background.

### 1. Measure the error of the pilot in aggregate

Let $p_i,t_i$ be the mass and conditional label mean of cell $i$, and $P_i,a_i$ their empirical versions, setting $a_i=0$ on empty cells. Use radius $H$ around each $a_i$, clipped to $[0,1]$. If a payoff is bounded by $b_i\in[0,h]$ throughout that interval and has slope at most one in absolute value, with $h\le H$, its population average is bounded by

$$
\sum_i P_i b_i+\sum_i\left[(|a_ip_i-p_it_i|-p_iH)_++H|P_i-p_i|\right].
$$

[Critical.extension and Critical.mixBound](CriticalGame.lean) prove this transfer, including cells of mass zero. The second sum is the pilot cost. [Critical.pilot](CriticalPilot.lean) proves that the cost exceeds $r$ with probability at most $1/6$ provided

$$
\frac{2D}{nH}+H^3\le r/6,\qquad D=\text{number of available cells}.
$$

The formal proof uses second moments of the empirical mass and label totals. In particular it avoids dividing by the observed cell count in the error bound. This is why a few badly estimated cells need not invalidate the entire pilot.

### 2. Add forecasts near concentrations of pilot mass

Use a coarse grid of spacing at most $h$. Call a pilot center dense if the centers within distance $3H$ of it have empirical mass greater than $L_0$. Select a maximal set of dense centers separated by more than $6H$. Their $3H$ neighborhoods are disjoint, so there are at most $1/L_0$ selected centers.

Place an additional grid of mesh at most $r$ within distance $7H$ of each selected center. Every dense center's entire uncertainty interval is covered. [Critical.makeMesh](CriticalGrid.lean) checks that the finite forecast set $V$ has size at most

$$
1/h+2+(14H/r+2)/L_0.
$$

### 3. Turn an expensive response into separated patterns

At a round of the second batch, experts test one group and choose a sign independently at each forecast value. Maximizing over these signs gives precisely group ECE. The current mixture puts weight $q_g$ on group $g$, summed over its sign choices. For each forecast $v$ it gives a score $F_v$ on membership vectors. The same weights control all scores,

$$
|F_v(x)|\le1,\qquad
F_v(x)-F_v(y)\le \sum_{g:x_g\ne y_g}q_g,\qquad\sum_g q_g=1.
$$

For a fixed cell, a forecast $v$ and a possible mean $z$ give payoff $(v-z)F_v(x)$. If for every $z$ in the cell's interval some forecast costs at most $r$, a single randomized choice works simultaneously for the whole interval. [Critical.interval](Critical.lean) proves this explicitly. Either one forecast works, or combining two forecasts with opposite scores cancels the slope in $z$.

In the other case there is a witness $z$ with **every** payoff greater than $r$. This cell cannot be dense. Choose a maximal set of such cells whose pilot centers are separated by more than $3H$. Each selected center accounts for at most $L_0$ empirical mass, and their neighborhoods cover all the expensive cells.

Two selected witnesses $z_i<z_j$ differ by more than $H$. A grid forecast between $z_i$ and $z_i+h$ has positive score greater than $r/h$ on cell $i$ and negative score on cell $j$. Their weighted Hamming distance therefore exceeds $r/h$.

At least half the coordinates have weight at most $2/N$. Flipping $t$ of those coordinates around each selected point gives disjoint sets whenever $4t/N\le r/h$. Indeed, an intersection could only occur between points differing on at most $2t$ light coordinates. [Critical.packing and Critical.hardBound](Critical.lean) thus bound the number of selected points by

$$
2^N/\binom{\lfloor N/2\rfloor}{t}.
$$

The coarse response costs at most $h$ even on expensive cells. If $h\,2^N L_0\le r\binom{\lfloor N/2\rfloor}{t}$, their total cost is at most $r$. The other cells cost at most $r$ in aggregate. Including the pilot cost gives a population mixture payoff at most $3r$.

### 4. Learn from independent fresh examples

The second stage updates exponential weights on the signed tests. To use the pointwise guarantee from [Multicalibration.lean](Multicalibration.lean), subtract the mixture payoff from each expert payoff and divide by two. The centered mixture is zero on every example. Adding back the bound on the population mixture gives ECE at most $3r+12\eta$ for the averaged prediction rule, with conditional failure probability at most $1/6$. The two stages together fail with probability at most $1/3$.

[Critical.twoStage](CriticalBound.lean) checks this combination. [Critical.populationOfBudget](CriticalRate.lean) transfers it to arbitrary probability spaces with measurable membership cells and bounded measurable labels. The learner receives the membership pattern and a Bernoulli bit with the observed label as its mean. This rounding preserves every population bucket bias.

At the crossover the checked choices are $E=2^N$, $U=N/1000$, $h=H=U/E$, $r=1/(16E)$, $L_0=U^2/E$, $\eta=1/(32E)$ and $t=4$. The grid size is $O(E/U)$ and the four-coordinate packing bound offsets the factor $U^3$ in the expensive-cell estimate.

## Above the crossover

[Critical.windowChoice](CriticalWindow.lean) gives an explicit extension. For accuracy $2^{-\ell}$ and $N=\ell+d$ groups, choose integers $b,k$ satisfying

$$
16\cdot 2^d N\le 2^b,\quad 4b\le\ell,\quad 1\le k\le b,\quad 400\cdot 2^k b\le N.
$$

Two batches suffice if $nNk\ge 4\cdot10^8 b\,2^{3\ell}$. Here the pilot radius can exceed the coarse mesh by a factor $2^d$. For $d=o(\ell)$ take $b=d+\lceil\log_2 N\rceil+4$ and $k=\lfloor\log_2(N/(400b))\rfloor$. Eventually these satisfy the conditions. For $M=L+o(L)$, rounding and padding as above and writing $a=\max(0,M-L)+\log_2 L$ gives

$$
S(\varepsilon,M)=O\!\left(\varepsilon^{-3}\frac{a}{L\log_2(L/a)}\right)=o(\varepsilon^{-3}).
$$

## What would settle the exponent?

[Comparison codes](Comparison.md) explains why one geometric question controls the conjectured exponent, and why adding parity checks to a binary representation in message order cannot settle it.

Lean checks the displayed finite learning guarantees. The limiting statements here are mathematical deductions from those inequalities. The proof uses noncomputable choices and gives no runtime guarantee.
