# A fixed physical resolution in the limit of vanishing lattice spacing

27 December 2026 (New York) · Conditional implication for review · [Blocked loops](WILSON_BLOCKED_LOOP_READINGS.md) · [Sizes](WILSON_NEUTRAL_CUBE_GRID.md) · [Gap from a neutral seed](WILSON_QUOTIENT_GAP.md#3-one-neutral-seed-and-the-full-low-energy-rank)

## 1. Choose the resolution once

Use all assumptions of [the neutral grid criterion](WILSON_NEUTRAL_CUBE_GRID.md), including its common-coefficient rectangle and field hypotheses. Take $P_*$ a sufficiently large multiple of 16, choose $B_*$ there and fix a single $h$ with
$$
        P_* D_h\ge128\cdot10^{46} B_* .
$$
Increase $h$ if necessary as specified below. Assume a fixed initial calendar through $h$, with the [actual sampling hypotheses](WILSON_BLOCKED_LOOP_READINGS.md#1-statement-and-hypotheses) on each requested segment $N$ down to $h$. No smaller output scales are used. In particular the required $P D_h$ are integers, but $P$ need not be a level-zero lattice period. The existence of these common-coefficient histories must be ensured when applying the result. A separately tuned ensemble on each measured cube would require an additional comparison.

Use the candidate sides $P=r/D_h$, $16\mid r$, in the doublings of that criterion. In $J_j$ the largest spacing of their logarithms is at most $16/(2^{j-1}P_*D_h)\le\Delta_j$, since $j(1+\log j)^2\le8\cdot2^{j-1}$ for every $j\ge1$. For instance bound the left side by $j^3$, check $j\le4$ and use the ratio thereafter. Both endpoints occur. Greedily take the furthest candidate within $\Delta_j$ of the previous selected point. Two consecutive steps cover more than $\Delta_j$ unless the endpoint is reached. This produces $O(B_*10^{46}j(1+\log j)^2)$ tested sizes in that doubling.

Set $w$ by [the blocked comparison (1)](WILSON_BLOCKED_LOOP_READINGS.md#1-statement-and-hypotheses) and use the four rounded arrays there. Let $\alpha_{P,h,N}$ denote the absolute event covariance supremum between the first pair of strips and the opposite pair. Use exactly the array law at the indicated cutoff. Our sufficient open estimate is
$$
        \boxed{\qquad
           \liminf_{\rm mesh}\alpha_{P,h,N}
                  \le\frac{10^{-36}}{8j^2(1+\log j)^2}
                           \quad(P\text{ listed in }J_j).\qquad}   \tag{1}
$$
In choosing $h$ also take $P_*D_h$ large enough that the strip size condition holds, and
$$
         C'(2^{j-1}P_*D_h)^{-4}\le d_j^2/2\qquad(j\ge1),
$$
with $C'$ from [that comparison (2)](WILSON_BLOCKED_LOOP_READINGS.md). This is possible since the constants there are uniform in $h$ under the given calendar controls and $j^2(1+\log j)^2/16^{j-1}$ is bounded. Choose $h$ before taking any of the fine mesh limits.

Combining (1) and the strip comparison now gives $\liminf D_{s/4}\le d_j^2$ at every listed point. The neutral grid implication supplies a positive selected gap above the zero space, conditionally on the stated hypotheses. Only a finite initial part of (1) is needed, with the explicit, very late endpoint in [§3 of that implication](WILSON_NEUTRAL_CUBE_GRID.md#3-entropy-and-a-finite-stopping-condition).

## 2. What depends on the cutoff?

The number of possible arrays at each test is **finite and fixed before the fine mesh limit**. The sites, length of every loop, quantization interval and event class there are independent of $N$. The number of sites does depend on $P$ and the chosen $D_h$. The joint probability law of the arrays depends on $N$, including any dependence of the coefficient on the large reference. There is no bound asserted on the number of possible events that is polynomial in the volume.

For instance, on each tested size one can extract a limiting table of these joint probabilities on a subsequence attaining the lower limit in (1). Conversely if some subsequential table on the prescribed extraction has all event covariances below or equal to the right side of (1) in absolute value, it gives (1), since there are finitely many events and the supremum is a maximum of continuous functions of the table. Different sizes need not attain their best table along one common subsequence. The spectral limits used to compare them must already be common. Rounding is performed on the finite laws, so weak convergence at cell boundaries is not needed.

There are two distinct issues with giving only an asymptotic covariance hypothesis. If one has a uniform $o(((\log P)\log\log P)^{-2})$ bound on **all** admissible output resolutions above a fixed floor, starting at an onset independent of $h$, it suffices. Indeed take $P_*$ beyond that onset and large enough that this bound is at most $d_j^2/8$ on $J_j$ for each $j$, then choose $h$ as above. A bound starting at an unspecified $h$-dependent onset for each $h$ individually need not justify that choice. And knowing just the law of the output at one smaller value of $N$ gives no uniform comparison to a limiting table.

The short loops on $U_h$ are measurements of the smeared field generated by the specified forward kernel. This test does not identify a limiting thin Wilson loop along a physical path. The comparison keeps the full set of decisions on two entire arrays, including decisions that encode long-distance or collective behavior. Bounds on expectations of finitely many local polynomials without control of the complete table are insufficient by themselves.
