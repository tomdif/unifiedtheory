# A sparse list of ordinary four-cubes for the continuum test

27 December 2026 (New York) · Conditional proof for review · [Exact-cube criterion](WILSON_EXACT_CUBE_CRITERION.md) · [Fisher estimate](WILSON_DIAGONAL_FISHER.md) · [Moving center](WILSON_BALANCED_ENTROPY.md)

## 1. Fixed resolution in physical units suffices

Use all the common-coefficient, rectangular, bridge and field assumptions of [the exact-cube test](WILSON_EXACT_CUBE_CRITERION.md). In the log coordinate $\theta=\log P$, choose a starting size $P_*$ far enough above the reference for the $1/64$ clocks. Choose $B_*\ge1$ bounding $1+H$ over $[P_*/4,P_*]$ in physical side. For $j=1,2,\ldots$ put
$$
     J_j=[\log(2^{j-1}P_*),\log(2^j P_*)],\quad
     l_j=1+\log j,\quad d_j=\frac{10^{-8}}{j l_j},\quad
                 \Delta_j=\frac{10^{-20}}{B_*\, j l_j^2}.
$$
Take any list including both endpoints with consecutive **log** distances at most $\Delta_j$. At every listed cube ask for
$$
                         \boxed{D(P)\le d_j^2}                       \tag{1}
$$
in the sense of the unrestricted gauge-invariant opposite-pair tests in [§1](WILSON_EXACT_CUBE_CRITERION.md#1-what-would-suffice). There is no hypothesis between the listed sizes. Then the selected theory has positive mass gap under the cited inputs.

The constants emphasize the asymptotics. The list can have $O_{B_*}(j(1+\log j)^2)$ entries per doubling. If an aligned calendar is needed, take $P_*$ divisible by 16 and one fixed resolution $D_*$ with
$$
                     D_*\ge128\cdot10^{20} B_*/P_* .
$$
The grid of $P=r/D_*$, $16\mid r$, fits since $j l_j^2\le j^3\le 8\cdot 2^{j-1}$ (check through 4 and then use the ratio). Its successive log distances are at most $16/(2^{j-1}P_*D_*)$. One may thin such a grid greedily, taking each time the furthest point within the permitted distance. Two successive increments cover more than $\Delta_j$ unless the endpoint has been reached. On all sufficiently late doublings even the grid of multiples of 16 in physical length fits. Thus the number of intermediate blocking levels needed **for the spacing** is bounded over the entire list. This does not prove a match between different bare tunings. No calendar is needed for the ordinary fine-cube formulation.

## 2. Control between observations

Stop at any point in the first $n$ intervals. Write $B_j$ for the running maximum of $1+H$ from $\log(P_*/4)$ through interval $j$ or this stopping point if earlier, $A_j=\sqrt{B_j}$. Use $B=B_n$ on the full stopped string, $L=1024\sqrt{65 B}$, and the center $m$ of [the bounded test](WILSON_BALANCED_ENTROPY.md). Let $S(\theta)=\|T(\theta)\|_{L^2(p(\theta))}$, $T_i=\tanh((m+\log p_i)/L)$. At the left endpoint of each grid cell the measured bound gives $S\le\sqrt{21}\,d_j$.

Let $p,p'$ be probabilities at that endpoint and inside the cell, $b_i=\sqrt{p_i}$ and $e=\|\sqrt{p'}-\sqrt p\|_2$. On keeping the center fixed, the vector with entries $b_i\tanh((m+2\log b_i)/L)$ changes by at most $2e$ in norm. Indeed the one-variable function, extended by zero at zero, has derivative bounded by $1+2/L$. Thus the balancing mean changes by at most $3e$ by taking inner products with the unit square-root vectors. Moving the center by $4Le$ then changes the vector norm by at most $4e$. If $\sqrt{21}\,d_j+6e\le 1/4$, the derivative of the new balancing mean in the center throughout that interval is at least $(1-1/16)/L$. The new zero lies inside it. Consequently
$$
          S(\theta)\le\sqrt{21}\,d_j+6e,\qquad
             e\le \tfrac12\sqrt{\Delta_j\int_{\rm cell}\mathcal I}. \tag{2}
$$
Use the part of the cell up to the stopping point. For the distance estimate apply the fundamental theorem and Cauchy–Schwarz to finitely many square-root coordinates and then increase their number, using $\sum_i |(\sqrt{p_i})'|^2=\mathcal I/4$ almost everywhere.

For the moment assume $B_j\le16 B_*\sqrt{l_j}$ for all the stopped intervals. The [integrated Fisher bound](WILSON_DIAGONAL_FISHER.md#1-statement) gives $\int_{J_j}\mathcal I\le708 B_j$ through the stopping point. Hence the upper bound for $S$ in (2) is below $10^{-6}$ since
$$
      \sqrt{21}\cdot10^{-8}
                +3\sqrt{708\cdot16\cdot10^{-20}}<10^{-6}.
$$
This verifies the condition in (2) using only the distance estimate there. For the integral estimate **retain each cell's own Fisher cost**. Squaring, multiplying by the cell lengths and summing gives
$$
    \int_{J_j} S^2\le 42d_j^2+18\Delta_j^2\int_{J_j}\mathcal I
                              \le42d_j^2+12744\Delta_j^2 B_j .     \tag{3}
$$
This gains a full factor of the grid spacing in the integrated squared error.

## 3. Closing the bound on the whole string

With $S\le10^{-6}$ the direct estimates before (2) of [the moving-center argument](WILSON_BALANCED_ENTROPY.md#2-the-derivative-uses-the-centered-score) give
$$
             |H-m|\le .01 B,\qquad
             |\dot m|\le8300\sqrt B\,S\sqrt{\mathcal I}.
$$
The assumed bound on $B_j$ gives $\Delta_j\sqrt{B_j}\le4\cdot10^{-12}d_j$. Thus (3) gives $\|S\|_{L^2(J_j)}\le7d_j$. Cauchy–Schwarz bounds the center change on any part of this interval by
$$
                8300\cdot7\cdot27\,\sqrt{B B_j}\,d_j.
$$
As in [the exact-cube estimate (3)](WILSON_EXACT_CUBE_CRITERION.md#2-bounding-the-entropy-along-the-diagonal), charge the two endpoint errors only once. Divide by $A_n$ to get
$$
                    A_n\le 2\sqrt{B_*}+2\cdot10^6\sum_{j\le n}d_j A_j .
$$
This bound also applies to every shorter prefix using its own frozen scale. Iterating and using $2\cdot10^6 d_j\le.02$ gives
$$
             B_n\le4 B_*\exp(8\cdot10^6\sum_{j\le n}d_j)
                      \le 4B_* e^{.08} l_n^{.08}<16 B_*\sqrt{l_n}.
$$
Here $\sum_{j\le n}1/(j l_j)\le1+\log l_n$ by integration. At a hypothetical first hit of the bound in §2 the stopped argument would be valid and contradict equality. The bound increases between doublings. Continuity therefore closes the induction at every size.

In particular $B_j=o(\log j)$. At any listed point in each late doubling the second thermal probability is at most $4d_j^2$ by the two-eigenvector test. Equation (5) of [the exact-cube proof](WILSON_EXACT_CUBE_CRITERION.md#3-a-single-level-and-the-earlier-clock) gives $z_P(P/2)\to1$ along these choices. One fixed listed size therefore supplies the purity test and the selected rate $1/(30P)$ under those hypotheses. A successful grid on a finite range suffices as soon as the explicit upper bound $4B_* e^{.08} l_j^{.08}$ in the estimate $(4d_j^2)^{1/4}\exp(65B_j)$ makes the latter strictly less than $.032$, since $(1+.032)^{-2}>.9369$.

The grid relaxes an estimate on a dense set to a finite list per interval. It gives no numerical verification of the bound on the listed covariances.
