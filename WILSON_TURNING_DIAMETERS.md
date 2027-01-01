# Turning the diameter through exactly a quarter period

28 December 2026 · Conditional comparison for review · [Sign lemma](WILSON_DIAMETER_READINGS.md) · [First refresh](WILSON_FIRST_CUT_REFRESH.md) · [Quarter-turn conclusion](WILSON_QUARTER_TURN_TEST.md)

## 1. The record budget

Use $P$ fixed and sufficiently large and $s=P D_N$ sufficiently fine in [the narrow-cut estimate](WILSON_NARROW_CUT_SWAPS.md), with the same $m,h,k,u,A,B,C,D$ and $M$. For the starting comparison (1) of [the sign lemma](WILSON_DIAMETER_READINGS.md#1-a-stationary-chain-of-pairs), one can use
$$
                      \mathcal B=P^7,\qquad \zeta=2P^{-60}          \tag{1}
$$
under **either** of the following inputs.

* A further short-time log trace bound $Y(u)\le P^7-M$. This is a condition on the transfer itself, here at physical time of order $1/P$.
* The local posterior circuit with its calendar, last noise and uniform volume assumptions as in [the initial comparison](WILSON_FIRST_CUT_REFRESH.md). This is a condition on the actual sampled history. No short-time trace bound is required in this version.

For the first input put $H_j=\mathbb E\log K_j(X_0,X_j)$ at each lag on the same ring. The conditional density of $C$ given $B,D$ is $K_{m-u}(B,C)K_u(C,D)/K_m(B,D)$. Hence
$$
   I(C;B,D)= H_{m-u}-H_m+H_u-H_s+Y(s)
                    \le M+Y(u)
$$
by [the two elementary log bounds (5)](WILSON_PAIR_TRANSLATION.md#3-how-much-conditioning-can-the-other-cut-add). This proves (1) with no perturbation.

For the second input take $l$ the first level with $D_l\ge P^{11/10}$. By the calendar ratio control, $D_l\le P^{9/8}$ eventually and $b_{l+1}=O(\log P)$. Take $N>l$ sufficiently large. The physical separation $a=u/D_N$ is between $1/(20P)$ and $1/(8P)$. Run the [posterior circuit](WILSON_LOCAL_POSTERIOR_CIRCUIT.md#4-macroscopic-domains) from $U_l$ on the whole cube with read radius $a/20$. Its joint error is at most $P^{-60}$. Indeed the step distances of §3 there have smallest scale comparable to $aD_l$, and $aD_l/b_l^{80}$ dominates $\log(PD_l)$. The geometric sums with prefactor $C(1+P+a)^4 D_l^4$ absorb the polynomial cost. Thus the estimate applies also to this decreasing radius. The three simulated cuts use disjoint sublists of the links and disjoint independent uniforms.

Only the old $C$ list needs to be charged. It has at most
$$
                   c (P D_l)^3(1+aD_l)
$$
links. Conditional on all inputs and tags of the last noise producing $U_l$, the density on this list relative to product Haar is at most the exponential of $c b_{l+1}$ times its size. Conditional independence of the link noises gives the same bound when additionally observing the disjoint lists. Mixing over the inputs and tags preserves it. By the entropy chain rule the mutual information of this list with those for $B,D$ is at most
$$
            c' b_{l+1} (P D_l)^3 (1+aD_l)
                      \le C(\log P)P^{13/2}\le P^7 .
$$
Here the conditional relative entropy against product Haar equals the mutual information plus the marginal relative entropy. Data processing gives the bound for the simulated $C$ and the simulated pair. Finally correct the latter pair to the exact joint marginal of $(B,D)$ by a maximal coupling kernel acting on that pair alone. This costs another $P^{-60}$ and cannot increase the mutual information. The old simulated $C$ and the corrected pair give (1).

## 2. Removing the remainder in ticks

The estimate (2) of [the sign lemma](WILSON_DIAMETER_READINGS.md) uses $2ku$ ticks, whereas $0\le h-2ku<2k$. At fixed $P$, the TV distance between the laws
$$
   \mathcal L(Z_0,Z_{2ku}),\qquad \mathcal L(Z_0,Z_h),
       \qquad Z_r=(X_r,X_{r+m}),
$$
is $O(e^{2M}k/s)$, uniformly in the space of the cuts.

Indeed the density for lag $v$ is the cyclic product of kernels at lengths $v,m-v,v,m-v$, divided by $z(s)\ge1$. Telescope the four factors. Every length involved is at least $3s/16$ for large $s$. Each kernel has Hilbert–Schmidt norm at most $e^{M/2}$, and a varying factor at lengths $w,w'$ has
$$
 \|K_w-K_{w'}\|_{\rm HS}
    \le C e^{M/2}|w-w'|/s .
$$
To see this use $|e^{-(w/s)x}-e^{-(w'/s)x}|\le C(|w-w'|/s)e^{-x/8}$ for $x\ge0$, then square and sum at $x=-s\log\lambda_i$. The cyclic absolute integral is bounded by the product of the four Hilbert–Schmidt norms by two kernel compositions and Cauchy–Schwarz. Taking a pointwise absolute value does not change such a norm. This proves the TV bound and permits, for instance, a cost below $P^{-60}$ after sufficient refinement at this fixed $P$. The one-diameter marginals agree exactly. No simultaneous rate of increase of $P$ and $s$ is asserted.
