# Sparse physical sizes for center-invariant measurements

27 December 2026 (New York) · Conditional proof for review · [One neutral lag](WILSON_ONE_NEUTRAL_LAG.md) · [Ordinary sparse grid](WILSON_SPARSE_CUBE_GRID.md) · [Fixed loop resolution](WILSON_FIXED_LOOP_SCALE.md)

## 1. Statement

Use the common-coefficient rectangular, neutral sublist, field and reconstruction hypotheses of [the one-lag implication](WILSON_ONE_NEUTRAL_LAG.md). The fine cube has $s$ ticks per side, $16\mid s$, at the bare coefficient of the large reference cube. Use all real symmetric tests bounded by one on complete spatial cuts at $0,s/4$, with independent gauge and electric center invariance on each. The opposite covariance is with the same test at $s/2,3s/4$. Denote its supremum in the ordinary law by $D_{s/4}$ and in the genuine neutral transfer law by $D^0_{s/4}$.

Let $P_*$ be sufficiently large for the rectangular clocks including $P_*/64$. Choose $B_*\ge10^8$ bounding $1+H$ from $P_*/4$ to $P_*$, where $H$ is the full thermal entropy. Use $\theta=\log P$ and for $j\ge1$ set
$$
 \begin{gathered}
 J_j=[\log(2^{j-1}P_*),\log(2^j P_*)],\qquad l_j=1+\log j,\\
       d_j=\frac{10^{-18}}{j l_j},\qquad
       \Delta_j=\frac{10^{-46}}{B_* j l_j^2}.
 \end{gathered}
$$
Take a finite list on $J_j$ including its endpoints with consecutive spacings at most $\Delta_j$. At each listed size require one of
$$
       \boxed{\quad
            \liminf_{\rm mesh} D_{s/4}\le d_j^2,\qquad
            \liminf_{\rm mesh} D^0_{s/4}\le8 d_j^2 .\quad}           \tag{1}
$$
Then there is a positive gap in the selected theory under the stated hypotheses. The covariance inputs (1) are open. They are needed only through a sufficiently late **finite** interval as quantified in §3. The constants leave large slack, and the resulting finite test can be extremely large.

The first estimate implies the second by [the projection comparison](WILSON_QUOTIENT_LAG.md#1-the-precise-invariance). Use the latter below. Mesh lower limits may be achieved on different subextractions defining the same thermal lists. The entropy bound $B_*$ is for the whole preceding window and need not be sharp.

## 2. Filling the cells

Stop at any point in $J_n$, using only the observations at or before the endpoint of the current cell on the left. Let $B_j$ be the running maximum of $1+H$ from $\log(P_*/4)$ through $J_j$ or through the stopping point if earlier. Write $A_j=\sqrt{B_j}$. On the entire stopped string use the one frozen scale $B=B_n$ and
$$
  L=1024\sqrt{65 B},\quad
  T_i=\tanh((m+\log p_i^0)/L),\qquad
  \mathbb E_{p^0}T=0,\qquad S^2=\mathbb E_{p^0}T^2 .
$$
Here $p_i^0$ are the probabilities **conditioned** on the neutral sector.

Assume for the moment
$$
                  B_j\le10^4 B_*\sqrt{l_j}\qquad(j\le n).          \tag{2}
$$
At each left endpoint $S^2\le168 d_j^2$ by [the clipped estimate](WILSON_QUOTIENT_ENTROPY.md#2-the-neutral-balancing-test). If $\epsilon$ is the $\ell^2$ distance of the neutral square-root probability vectors at the left endpoint and a point of that cell, the [fixed-center comparison](WILSON_SPARSE_CUBE_GRID.md#2-control-between-observations) gives
$$
        S\le\sqrt{168}\,d_j+6\epsilon,\qquad
        \epsilon\le\tfrac12\sqrt{\Delta_j\int_{\rm cell}\mathcal I_0}.
                                                                    \tag{3}
$$
To apply the first inequality one needs its right side at most $1/4$. Indeed holding $m$ fixed changes the square-root weighted test by at most $2\epsilon$ and the balance by $3\epsilon$. Changing $m$ by at most $4L\epsilon$ keeps the norm below the stated right side, and the balancing derivative is then at least $(15/16)/L$. Thus this range includes the new center.

By [the sublist comparison](WILSON_QUOTIENT_ENTROPY.md#1-extracting-the-neutral-sublist) and [integrated Fisher inequality](WILSON_DIAGONAL_FISHER.md#1-statement),
$$
             \int_{J_j}\mathcal I_0\le8\int_{J_j}\mathcal I
                                        \le 8\cdot708 B_j
$$
where all integrals are stopped if necessary. Thus the right side in (3) is at most
$$
       \sqrt{168}\,10^{-18}
            +3\sqrt{8\cdot708\cdot10^4\cdot10^{-46}}<2\cdot10^{-17}.
$$
Use each cell's own Fisher cost when integrating. Since the cell lengths are at most $\Delta_j$, (3) gives
$$
      \int_{J_j}S^2\le336d_j^2+18\Delta_j^2\,8\cdot708 B_j
                                        \le(20d_j)^2.              \tag{4}
$$
The last inequality follows by (2), $j,l_j\ge1$ and $B_*\ge1$.

## 3. Entropy and a finite stopping condition

The pointwise upper bound on $S$ allows [the tilt proof of (2)](WILSON_ONE_NEUTRAL_LAG.md#2-a-small-exponential-tilt) everywhere: its only covariance consequence used there is $p^0(W>m+L)\le4 S^2\le672\cdot10^{-32}$. Also the initial center differs from $H_0$ by at most $2\cdot10^{-11}B$, by the direct bound before (3) in [the neutral calculation](WILSON_QUOTIENT_ENTROPY.md#2-the-neutral-balancing-test). Hence
$$
        m(\log P_*)\le8(B_*-1)+2\cdot10^{-11}B,\qquad
                          H\le m+8300\sqrt B+.56 B .
$$
By the same center derivative formula and (4), the variation of $m$ through each stopped interval is at most
$$
      8300\sqrt B\int_{J_j}S\sqrt{\mathcal I_0}
                        \le 1.35\cdot10^7 A_n A_j d_j ,
$$
since $\sqrt{8\cdot708}<81$. Apply these bounds at a full entropy maximum, also allowing for a maximum in the preceding window. Then
$$
 \begin{aligned}
        B_n&\le8B_*+.57 B_n+8300 A_n+
                         1.35\cdot10^7 A_n\sum_{j\le n} A_j d_j,\\
        A_n&\le20\sqrt{B_*}+20000+
                                   4\cdot10^7\sum_{j\le n} A_j d_j .
 \end{aligned}
$$
For the second line when $B_n\ge B_*$ divide by $.43 A_n$. Otherwise that line holds directly. It holds on all prefixes, each with its own frozen scale. Move the current term left and iterate, using $(1-x)^{-1}\le\exp(2x)$ at $x=4\cdot10^7d_j<1/2$. Since $\sum_{j\le n}1/(j l_j)\le1+\log l_n$ and $B_*\ge10^8$,
$$
         B_n\le 484 B_* \exp\{1.6\cdot10^{-10}(1+\log l_n)\}
                \le 500 B_*\,l_n^{1.6\cdot10^{-10}}=:M_n .
$$
This is strictly smaller than the proposed bound (2). At a first equality in (2) the stopped proof would apply and give a contradiction. Continuity of the running supremum and the upward steps of the proposed bound justify (2) on the full string.

At a listed point of $J_j$ the second largest neutral probability is at most $32d_j^2$ in the limit by [the two-eigenvector comparison](WILSON_LAG_VARIANCE.md#4-returning-to-the-energies-and-the-vacuum). Hence [the earlier-clock estimate for the neutral trace](WILSON_QUOTIENT_GAP.md#3-one-neutral-seed-and-the-full-low-energy-rank) gives
$$
         z_0(P/2)-1\le (32d_j^2)^{1/4}\exp(65M_j).
$$
Since $M_j=o(\log j)$, the right side tends to zero. It is sufficient to verify the lists through any finite $j$ for which this last right side is below $2^{-226}$. Then $1-z_0(P)/z_0(P/2)^2<2^{-224}$ using $z_0(P)\ge1$. Fix this one tested $P$. The [neutral amplification and full multiplicity argument](WILSON_QUOTIENT_GAP.md#3-one-neutral-seed-and-the-full-low-energy-rank) gives a gap at least $.19/P$ above the zero space under the stated assumptions. The extreme constants make this a sufficient condition of theoretical interest. No empirical sampling of only some test functions establishes the inputs.
