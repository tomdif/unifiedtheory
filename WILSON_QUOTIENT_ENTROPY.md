# Controlling the full cube entropy by one neutral center

27 December 2026 (New York) · Proof for review · [Two-lag sector comparison](WILSON_QUOTIENT_LAG.md) · [Motion of probabilities](WILSON_DIAGONAL_FISHER.md) · [Physical implication](WILSON_QUOTIENT_GAP.md)

## 1. Extracting the neutral sublist

Use the [common rectangular extraction](WILSON_DIAGONAL_STRIP.md) and extract the neutral partition on the same family as in [the transverse twist argument](WILSON_NEUTRAL_TUBES.md#2-projection-extraction-and-continuation). The comparison $Z/8\le Z_0\le Z$ is for the same clock and the same ordinary Perron value. The limiting neutral exponents at each spatial triple form a submultiset of the full list. Indeed first extract the finite lists on any bounded energy interval with endpoints away from the limiting spectrum. The earlier-clock bound makes tails summable and uniqueness of the exponential sum identifies the sublist. The same argument with the spatial triples tending to a given triple proves continuity of each fixed rank, using the transverse continuity of the neutral partition.

On the log side $\theta=\log P$ let $p_i^0(\theta)$ be the ordered positive **neutral conditional** probabilities at time $P$ on the spatial $P$ cube. Use $H,\mathcal I$ for the full thermal entropy and Fisher information, and $H_0,\mathcal I_0$ for their neutral versions. Then
$$
            H_0\le8H,\qquad \mathcal I_0\le8\mathcal I
                      \quad\text{almost everywhere for the latter}.          \tag{1}
$$
The entropy statement follows by conditioning on sector and $r_0\ge1/8$. Here are details for the second comparison, including possible changes of which ordered indices are neutral.

The neutral log exponents before probability normalization have the same local cost bounds as in [the ordered-list proof](WILSON_DIAGONAL_FISHER.md#2-ordering-and-derivatives). One way to see this is to apply the same strip and determinant construction to the neutral partition: in a spatial coordinate its representation as a quarter of a sum of positive traces gives the required modulus bound, and on real rectangles the neutral partition is bounded by the ordinary one. For the determinant take the distinguished time direction, where multiplicities are integers. It follows that every finite positive neutral rank is locally Lipschitz, with the same kind of local derivative summability, and the positive rank count is locally constant.

At a common point of differentiability choose the neutral sublist of full exponents. For each specified positive eigenvalue the cluster in a small isolating interval is finite. In that interval all full ordered exponents coincident at the point have identical first derivatives, since their differences are one-signed. The neutral derivatives therefore agree with those of their assigned full entries, by squeezing between those same ranks. Simultaneous differentiation of the two partition sums is justified by the earlier-clock slack. If $s_i=\dot p_i/p_i$ is the full score, the neutral score is $s_i-\mathbb E_{p^0}s$ on the sublist. Thus $r_0\mathcal I_0\le\mathcal I$, proving (1).

## 2. The neutral balancing test

Fix a string of log sizes and freeze
$$
 B\ge1+\sup H,\qquad L=1024\sqrt{65B},
$$
including the preceding $\log4$ in the supremum. Throughout the string impose a bound $D\le10^{-30}$ at each tested size on the mesh lower limit of the maximum of the independently center-invariant covariances in [the lag argument](WILSON_QUOTIENT_LAG.md#1-the-precise-invariance) at $h=s/4$ and $l=h-u$. Here $u$ is even with $u/s\to 2/L$, approached from below, e.g. the greatest even integer below or equal to $2s/L$. We will use a hypothesis that permits all these choices of $L$. Keep $P/64$ above the reference.

Write $X_i=P E_i$ and $W_i=X_i+\log z_0(P)$ for all levels in Perron units at this fixed spatial geometry. Thus $W_i=-\log p_i^0$ on the neutral list. Define the continuous neutral center $m$ by
$$
          \mathbb E_{p^0}T=0,\qquad T_i=\tanh((m-W_i)/L).
$$
Then
$$
       S^2=\mathbb E_{p^0}T^2\le 168D,\qquad
       |H_0-m|\le 2\cdot10^5 B\sqrt D.                             \tag{2}
$$
Indeed $Y_P(P/4)\le 64B$ by the [earlier trace estimate](WILSON_CUBE_CURVATURE.md#2-the-entropy-bound). At fixed size this gives strict slack for $65B$ on the meshes. Both the original transfer and $Q P_0$ have the earlier bounds in [the bridge argument](WILSON_BRIDGE_GRADIENT.md), including a finite bound at $P/64$. Thus the common mass at the two lags is at least $7/8$ for sufficiently fine meshes in each law. Now apply (1) of [the sector comparison](WILSON_QUOTIENT_LAG.md#1-the-precise-invariance) and [the balanced estimate](WILSON_BALANCED_ENTROPY.md) in the neutral law. Passing to the limit gives the first part of (2) since $8\cdot21=168$.

For the second part use $\mathbb E_{p^0} e^{3W/4}\le e^{64B}$, so $\|W\|_{L^2(p^0)}\le100B$ by exponential integration. With $H_0\le8B$ one gets
$$
       |H_0-m|\le (L+108B+|H_0-m|)\,S.
$$
Absorb the last term. The [center derivative calculation](WILSON_BALANCED_ENTROPY.md#2-the-derivative-uses-the-centered-score) also applies and gives
$$
             |\dot m|\le \frac{L+1}{1-S^2}S\sqrt{\mathcal I_0}
                   \le 4\cdot10^5\sqrt{B D\,\mathcal I}           \tag{3}
$$
almost everywhere when (2) holds throughout. The existence of the almost everywhere derivative and absolute continuity use §1. The upper bound on $D$ can depend on the log size.

## 3. Why a large charged entropy cannot escape

We claim
$$
                  \boxed{\quad H\le m+500000\sqrt B+.001B.\quad}             \tag{4}
$$
Unlike (2), this uses the shorter lag under the ordinary law. Use $c=m+60L$ in [the tail comparison (3)](WILSON_QUOTIENT_LAG.md#3-two-neighboring-lags-compare-the-tails), with $T^\pm$ as defined there. At $c=m$ the neutral mass of $T^+$ is exactly half, and it increases with $c$. All bounded thermal averages pass to the limit on a subsequence attaining the covariance lower limit. Equivalently use the corresponding center and $L=2s/u$ at each mesh, converging by strict monotonicity of the balance and convergence in total mass. For an envelope at its upper endpoint the finite proof works with a vanishing enlargement of that envelope, since its inequalities involving $\delta$ have strict slack there.

On $W>m+30L$ the absolute value of $T$ is at least $1/2$. Off that event $T^-\le e^{-60}$. Hence
$$
                 p^0(T^-)\le 672 D+2^{-60}.
$$
Since $T^-\ge1/2$ on $W\ge c$, the full thermal law satisfies
$$
           p(W\ge c)\le 3200(672D+2^{-60}+8\sqrt D)<10^{-10}.
$$
Under that same full law,
$$
 \mathbb E_p e^{3W/4}
       =z_0(P)^{3/4}\,z_P(P/4)/z_P(P)\le e^{64B}.
$$
The $L^2$ bound $100B$ holds again. Therefore $\mathbb E_p W\le c+.001B$. Add $\log(z_P(P)/z_0(P))\le\log8$ to obtain (4), using $60L+\log8<500000\sqrt B$.

By (2)–(4) the motion can be charged entirely to the **neutral** conditional score, while the bound for that score comes from the full symmetric pressure. Replacing the neutral time reading by a symmetric partition in four lengths would not be justified. The neutral trace distinguishes the time direction. No derivative identity $\dot F_0=4(F_0-H_0)$ has been used.
