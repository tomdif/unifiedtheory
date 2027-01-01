# Compactness of complete Wilson cuts at a fixed physical period

27 December 2026 (New York) · Research argument for review · [History estimates](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md) · [Limit on a cut](WILSON_THERMAL_CUT_SPACE.md) · [All positive time separations](WILSON_SHORT_TIME_KERNELS.md)

## 1. What is assumed

Take **one** fixed admissible physical period $P$ and the ordinary four-dimensional $SU(2)$ Wilson measures on its cubes of side $P D_N$ ticks, using the actual bare parameter at each depth. Include all physical sectors of the transfer. Assume the [selected histories and calendar](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md) with the volume extension, specifically the following consequences.

* Use [V14 and the proof of V17](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#4-removing-many-levels) for separated unions and actual reverse sampling. Use the joint observation by predictors and [independent normalized noise on output links](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/history.md#2-how-the-four-observations-can-be-sampled). At each fixed level the penalty parameters of the step producing that level stay bounded as the depth varies. This follows from the fixed calendar and the bounds on the step coefficients. The output noise, conditional on all predictors, is a translate of a strictly positive continuous density on the compact group, with uniform bounds and modulus at that level.
* Only for the no-splitting assertion in §5 use the [threshold comparison P53](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/window_exchange.md#6-a-comparison-of-error-probabilities-with-a-threshold) on the windows of [the fixed-volume proof](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/fixed.md#3-passing-down-the-windows). The opposite-slab comparison S1 is a separate alternative.

These are analytic inputs for review. We will **not** need a common-coefficient comparison with a different box, any bound on an earlier thermal trace, or a number of eigenvalues supplied in advance.

Let $X_1,\ldots,X_b$ be the spatial cuts of the fine field at $b$ different times, $b\ge2$ fixed. Suppose all cyclic spacings are at least $\sigma>0$ in physical units. Denote the one-cut marginal by $\pi_N$ and the joint density with respect to $\pi_N^{\otimes b}$ by $W_N$. The first conclusion is the following finite approximation, for arbitrary $\epsilon>0$:
$$
 \boxed{\quad \|W_N-U_N\|_1\le\epsilon,\qquad U_N\ge0
   \text{ constant on a product of partitions with at most }
       M(P,b,\sigma,\epsilon)\text{ cells per cut}. \quad}        \tag{1}
$$
The partitions may depend on the cutoff. The number of cells and a sup bound on $U_N$ work uniformly through the mesh limit. Even for events varying with the mesh, probabilities under the joint law therefore go to zero if the independent probabilities do.

## 2. A separate channel for each cut

At an intermediate grid $l<N$ leave the $b$ disjoint strips about the cut times, of half-width at most $\sigma/4$. The law at this grid is its actual joint law. Apply separate channels, one from each strip to its fine cut. They can preserve the marginal exactly and achieve joint error in total variation tending to zero as $l\to\infty$, uniformly over $N>l$.

Here are the details concerning the scale and the order of replacements. In a step $i>l$ put $u=D_{i-1}/D_l$ and take a radius of order $c\sigma D_l\sqrt{u}$ in units of level $i-1$. Choose $c$ sufficiently small depending on the fixed number of cuts. Rounding and the extra projection halos cost $O(1/D_l)$ in physical units. The sum of the radii in those units is bounded by $c\sigma\sum_{j\ge0}3^{-j/2}$ up to those errors. For large $l$ the neighborhoods are disjoint. By the [fixed-period version P58](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/fixed.md#2-a-starting-estimate-at-a-high-grid), or its proof with $\sigma$ replacing the fraction of $P$, the error per step is bounded by
$$
 C_b(1+P D_l u)^C
       \exp[-c_b\sigma D_l u^{1/4}/(1+\log D_l)^{80}].
$$
Indeed $b_i^{80}\le C_B(1+\log D_l)^{80}u^{1/4}$ in the calendar notation, and all V14 lower size and radius conditions hold eventually. The series over the steps tends to zero. A fixed list follows by comparing the first set with the union of the rest and splitting that union in turn. Use the actual conditional marginal given the nearby coarser data on each piece. In this iteration comparisons of the law on a subgroup with its own marginal can at most double an error, giving a constant depending on $b$. In particular each one-piece output is correct after averaging over the coarser law. Replace the finest step first. The coarser input is still the true field at every replacement. The same construction can keep the root field at $l$ in the comparison, by the reverse Markov property.

Fix such an $l$ so the error in $L^1$ of densities is below $\epsilon/3$. The cut neighborhoods can take only finitely many shapes at this grid. The actual field on their union, conditional on the predictors of step $l+1$, is a product of translated normalized link noises. No independence of the predictors is assumed. Write the conditional law on strip $j$ as $Q_j(v_j,du)$ where $v_j$ includes the predictor list and any required bounded noise parameter. At this fixed $l$ all these densities with respect to product Haar lie between $d$ and $d^{-1}$ for some $d>0$. They have a common finite $L^1$ net of arbitrary precision by compactness, using actual members as representatives. The actual strip marginal is their mixture, hence every $Q_j$ is dominated by $d^{-2}$ times that marginal.

Replace each conditional law on each strip by the nearest representative in a net of radius $\epsilon/(3b)$. Integrating the products and then applying the separate channels gives an additional $L^1$ error at most $\epsilon/3$ by telescoping and contraction. Since the exact inputs give the correct one-cut marginals, the new density has the form
$$
        V_N(x_1,\ldots,x_b)
           =\sum_{\alpha=1}^{m}a_\alpha\prod_j h_{j,\alpha}(x_j),
       \qquad 0\le h_{j,\alpha}\le d^{-2},\quad
       a_\alpha\ge0,\quad\sum a_\alpha=1 .                         \tag{2}
$$
Here $m$ is at most the product of the net sizes. This argument uses the **last noise creating the intermediate field**. A bound on the density of two strips alone would not supply a finite approximation of their dependence.

Round each $h$ down on a grid of width at most $\epsilon d^{2(b-1)}/(3b)$. A partition by the entire rounded list on each coordinate now gives (1) by telescoping again, with $U_N\le d^{-2b}$. The finitely many omitted depths have continuous strictly positive cut laws on compact spaces, and can be included by enlarging the constants. The proof also works on probability spaces lifting the cut variable, by taking the inverse images of these partitions.

## 3. No loss of thermal mass at the actual period

Use $s=P D_N$ even, the positive physical transfer $Q_N$ in Perron units, eigenvalues $q_{i,N}$ and
$$
 Z_N=\operatorname{Tr}Q_N^s,\qquad
 p_{i,N}=q_{i,N}^s/Z_N,\qquad E_{i,N}=-D_N\log q_{i,N}.
$$
Order the probabilities decreasingly, starting at zero. Pad by zeros and infinite energies as necessary. With the gauge projection included, the kernel at positive times is nonnegative. In the reference $\pi_N$ let $K_{N,k}$ be the kernel of $Q_N^k$ after conjugating from spatial Haar to $\pi_N$ by division of a function by the square root of the marginal density. Then the density at two opposite cuts obeys
$$
     \sqrt{W_N}=K_{N,s/2}/\sqrt{Z_N}.
$$
Consequently the squared singular values of this square root kernel are precisely $p_{i,N}$. Apply (1) on the two cuts. The pointwise square root of $U_N$ has operator rank at most $M$, since its rows are constant on the first partition. The Hilbert–Schmidt error squared is bounded by $\int|W_N-U_N|\le\epsilon$. Orthogonal projection onto the approximant's range, or the best-rank inequality, gives
$$
             \boxed{\displaystyle \sum_{i\ge M}p_{i,N}\le\epsilon .} \tag{3}
$$
The square root is taken **after** partitioning. Taking it entry by entry in a general low rank matrix need not preserve its rank.

Use $\epsilon=1/2$ to get $1/Z_N=p_{0,N}\ge1/(2M)$. Thus $Z_N$ is bounded even without a separate information estimate. The estimate with variable $\epsilon$ gives more. On every subsequence on which the ordered energies converge in $[0,\infty]$,
$$
           Z_N\longrightarrow\sum_i e^{-P e_i},\qquad
           p_{\cdot,N}\longrightarrow p_\cdot\quad\text{in }\ell^1 ,
             \qquad e_i=\lim E_{i,N}.                              \tag{4}
$$
In particular the trace converges at **the period on which the observations were made**. Boundedness of this trace alone would only give the corresponding tail argument for strictly later times. For example one level of energy zero and $m$ levels of energy $(\log m)/P$ have trace 2 at $P$ with half the normalized weight escaping. Formula (3) excludes that behavior for the sampled Wilson cubes under §1.

## 4. From separate tests to arbitrary events

Here is a useful stability property of (1). Put all the cut variables on a common probability space by any couplings of the one-cut laws. Take independent copies of that coupling for the $b$ positions. Regard the densities as functions on this product. Write
$$
       \|V\|_{\rm rec}=\sup_{|h_j|\le1}
                  \left|\int V(x)\prod_j h_j(x_j)\right| .
$$
If a sequence of these densities is Cauchy in this norm, it is Cauchy in $L^1$.

Indeed for two indices choose (1) at the same tolerance. Refine the two partitions in each variable, then take expectation $C$ on their product. This uses at most $M^{2b}$ rectangles. Each density differs from its conditional expectation by at most $2\epsilon$ in $L^1$, by contraction. For their difference $V$ each cell integral is bounded by $\|V\|_{\rm rec}$. Therefore
$$
                  \|V\|_1\le4\epsilon+M^{2b}\|V\|_{\rm rec}.       \tag{5}
$$
The possibly enormous $M$ multiplies only the Cauchy error. Take both indices large before decreasing $\epsilon$. This argument avoids multiplying the approximation error by the partition size.

## 5. An event cannot split off at a fixed period

In addition to the inputs for §2 suppose P53 holds as stated in §1. Let $A_N$ be any event of one complete spatial cut. If $\pi_N(A_N)$ stays in $[\eta,1-\eta]$ for some fixed $\eta>0$, then
$$
 \liminf_{N\to\infty}\Pr\big(\mathbf1_{A_N}(X_0)\ne
                    \mathbf1_{A_N}(X_{P/2})\big)>0 .              \tag{6}
$$
Here time labels refer to physical time. One can impose the mass condition only along the subsequence being tested. By [S1](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/splice.md) this also follows immediately by comparing with the independent probability $2\pi_N(A_N)(1-\pi_N(A_N))$. We give the argument requiring only the threshold windows.

Use the notation of [P58–62](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/fixed.md#2-a-starting-estimate-at-a-high-grid). Let $r_i$ be the mean disagreement of two conditionally independent draws of the **first** indicator at fixed $U_i$. For the two actual indicators let $\delta_N$ be the disagreement. After replacing their joint law by the product of the two conditional marginals given $U_l$, the disagreement increases by at most $3\delta_l^*$ with $\delta_l^*=C e^{-c S_l/b_l^{80}}$ by P58. For Bernoulli probabilities $u,v$, $2u(1-u)\le 2[u(1-v)+v(1-u)]$. Thus
$$
                     r_l\le2\delta_N+6\delta_l^* .
$$
For indicators every threshold strictly between zero and one measures exactly the same event. Taking $t=1/(8S_h^4)$ in P53 gives
$$
              r_h\le e^{b_h^{C_K}} r_j^{1/(1+b_h^{100})}.
$$

To see the order of the limits take a large auxiliary number $X\ge P+P_0(B)$ and keep $P$ fixed. Use $k=1000$ and the same choices as in P61, starting at the first $D_{h_0}\ge X$, each next ratio at least $b_{h_i}^k$, ending at the first such $D_l\ge X^{30}$. Take $N>l$ after these choices. The window proof still applies with this larger $X$ since $X\le S_i\le X^{31.1}$ on the window levels and $b_i$ is comparable to $\log X$. The product of the exponents is at least $X^{-4}$ by the overshoot bound in P61. If $\delta_N\le e^{-2X^{29}}$ then $r_l\le e^{-X^{29}}$ for large $X$, so $r_{h_0}\le e^{-X^{24}}$ after summing the logarithms of the prefactors. But the last noise comparison of the fixed-volume proof gives
$$
          r_{h_0}\ge2\eta^2 e^{-2C b_{h_0+1}S_{h_0}^4}
                       \ge e^{-X^{10}}
$$
for $X$ large enough depending on $\eta$, since $S_{h_0}\le X^{2.1}$. This proves (6). There is no iterated threshold multiplier for binary tests. The lower estimate is still far too small to infer relaxation uniform in $P$.

The [next step](WILSON_THERMAL_CUT_SPACE.md) uses (6) to prove irreducibility after passing to the mesh limit. Neither (3) nor a lower bound on the first eigenvalue separation by itself prevents a second sector with a strictly lower transfer norm and a nonzero fraction of the thermal probability.

