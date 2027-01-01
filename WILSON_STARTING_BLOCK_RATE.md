# Sharp weak coefficient for the original starting-site Wilson windows at bare sizes

28 December 2026 (New York) · Proof for review · [Touching theorem](WILSON_SHARP_BLOCK_RATE.md) · [Conditional heat](WILSON_STARTING_HEAT_LIMIT.md) · [Physical target](WILSON_LOCAL_CUBE_CRITERION.md)

## 1. Statement

Take the four-dimensional $SU(2)$ Wilson law and $B=\sqrt b\to\infty$. With $n\ge2$ fixed let $L<w\le2L$, $w/L\to c\in(1,2]$, $B\le w-1$, $m=(n-1)L+w\le B^{1+1/2000}$ and the periods greater than $400m$. For each $i\in\{0,\ldots,n-1\}^4$ use all positive links $U_i$ starting in $iL+\{1,\ldots,w\}^4$. The union $U$ consists of all positive links starting in $\{1,\ldots,m\}^4$. Use the original Wilson conditional updates with the exterior of each set fixed,
$$
     P_V=\mathbb E[\,\cdot\,\mid V^c],\quad D_V=1-P_V,\quad
         K_B=\sum_i D_{U_i},\quad E_B(g)=\langle g,K_Bg\rangle .
$$
For all measurable real $|g|\le1$ in the full law,
$$
   \boxed{\begin{aligned}
        E_B(g)&\ge\lambda(n,c)\|D_Ug\|^2-o(1),\\
        \|K_Bg\|_2^2&\ge \lambda(n,c)E_B(g)-o(1) .
   \end{aligned}}                                                     \tag{1}
$$
The errors are uniform over the readings. The optimal coefficient in both is exactly [the bottom of the sum of the Gaussian curl projections](WILSON_GAUSSIAN_OVERLAP_RATE.md#1-a-deterministic-hilbert-space-number). In particular it is the same as in [the touching-link theorem](WILSON_SHARP_BLOCK_RATE.md). The coefficient is also optimal for dissipation restricted to the original local collar readings. The result applies to the geometry of the physical target when its spacings are replaced by these bare lattice spacings.

## 2. The outer heat and localization with the changed vertex set

Write $I_-=\{2,\ldots,m\}^4$ and use $\mathfrak L_U=(m^2/b)L_U$, the scaled positive configuration generator updating $U$. By [the starting variance estimate (1)](WILSON_STARTING_LINK_COMPACTNESS.md#1-result), for any bounded $I_-$-invariant $g$ and $t\ge0$,
$$
     \|(e^{-t\mathfrak L_U}-P_U)g\|_2^2
            \le e^{-a t}\|D_Ug\|_2^2+\|g\|_\infty^2 O(B^{-\infty})
$$
for some absolute $a>0$. Indeed the heat preserves the symmetry because all links incident to each site in $I_-$ belong to $U$. Its positive-time energy gives minus one half the derivative of the variance and the variance inequality applies there. Use strong continuity at time zero.

We need the counterpart of [the splitting estimate with the low part retained](WILSON_SHARP_BLOCK_RATE.md#2-an-inequality-retaining-the-low-part-of-the-gradient-cost). For these invariant $g$ with fixed sup bound, write $V_U(g)=\|D_Ug\|_2^2$. Then
$$
  V_U(g)^2\le E_B(g)
       \left(V_U(g)+C_{n,c}\int_0^{(\log B)^2}
                       \langle D_Ug,e^{-s\mathfrak L_U}D_Ug\rangle ds\right)
                                +O(B^{-\infty}).                      \tag{2}
$$
Here the change in incidence at the lower faces matters. Use [the finite splitting identity (1)](WILSON_RELATIVE_BLOCK_IDENTITY.md#1-a-finite-identity) on the product of links in $U$ with gauge differential at $I_-$ alone. Its proof uses the parallel product splitting and the identity $D_{I_-}^* d u=0$ for invariant $u$. It applies because the gauges in question preserve both exterior and action. No flat scalar formula on the starting links is needed. The matrix $\operatorname{Hess} S+D_{I_-}D_{I_-}^*$ has uniformly bounded blocks and bounded row counts supported on links meeting a common face or vertex, for every sample. The [completed product partition](WILSON_CONDITIONAL_BLOCK_COMPARISON.md#2-a-partition-for-the-link-sets) applied to the actual initial sites gives weights supported on $U_i$, with completed differences $O(1/d_*)$ on those pairs, $d_*=\min(w-L+1,L)$. Thus the cost term in that identity is bounded by $C b\,\|\nabla_U u\|_2^2/d_*^2$.

Take $u$ to be the time integral of the unscaled conditional heat of $g$ from a positive cutoff to $(m^2/b)(\log B)^2$. Its energy is bounded by $m^2/b$ times the integral in (2) by spectral calculus. The terminal heat differs from $P_Ug$ by $O(B^{-\infty})$ in norm. Apply the splitting, pair with $g$, use Cauchy and send the lower time cutoff to zero as in the touching proof. This gives (2) since $m/d_*$ is bounded at fixed $n,c$.

## 3. Recovering the coefficient

For invariant bounded readings use $u_B=D_Ug_B$. Take the coefficient subsequence with exterior off $U$ as in [the starting heat proof §2](WILSON_STARTING_HEAT_LIMIT.md#2-exterior-gram-matrices-and-general-bounded-inputs), writing $u_B=v_{j,B}+w_{j,B}$ at each finite basis cutoff. The outer trigonometric readings are invariant at $I_-$, and all multipliers depend only on the unchanged exterior. Thus $w_{j,B}$ qualifies for (2) with a bound depending on $j$. Its squared conditional variance tends in the iterated limit to $r=v-\operatorname{Tr}Q$, and the heat pairing for each fixed $s>0$ to zero. The exponential estimate of §2 controls the tail of the integral in (2) after taking $B\to\infty$ at fixed $j$, leaving the bound $v e^{-a s}$ on the limiting integrands. As in [the missing trace proof](WILSON_SHARP_BLOCK_RATE.md#3-the-part-missed-by-every-finite-mode-list) this yields
$$
           \liminf_{j\to\infty}\liminf_{B\to\infty}
                   E_B(w_{j,B})\ge v-\operatorname{Tr}Q .
$$
For the other terms $K_B$ commutes with the exterior multipliers and converges on the basis by [the subcube update calculation](WILSON_BLOCK_HEAT_CHAOS.md#1-one-update-on-a-dense-set), since each $U_i$ lies between two touching-link sets with identical limiting shape. The [trace pairing formulas (2)–(3)](WILSON_EXTERIOR_COEFFICIENT_LIMITS.md#2-a-rule-for-operators-respecting-the-exterior) give zero mixed term in the iterated limit and $\operatorname{Tr}(Q\mathcal K)$ for the finite-mode term. Hence
$$
             \liminf E_B(g_B)\ge\lambda(n,c)\operatorname{Tr}Q+
                            v-\operatorname{Tr}Q\ge\lambda(n,c)v .
$$
This proves uniformity by contradiction and extraction.

To pass to arbitrary $g_B$, let $I_{i,-}=iL+\{2,\ldots,w\}^4$. These sets cover $I_-$ and every link touching $I_{i,-}$ is in $U_i$. Therefore each $D_{U_i}$ dominates one minus Haar averaging at $I_{i,-}$, and all of them commute with the Haar averaging at $I_-$. The [vertex projection argument](WILSON_CONDITIONAL_BLOCK_COMPARISON.md#4-removing-gauge-restrictions) shows that the part perpendicular to $I_-$-invariance pays at least its squared norm. This proves (1) for variance since $\lambda\le1$. Use $P_U K_B=0$ and Cauchy for dissipation, as in [the touching proof](WILSON_SHARP_BLOCK_RATE.md#4-the-finite-mode-contribution).

The [optimality argument](WILSON_SHARP_BLOCK_RATE.md#5-optimality) on trigonometric polynomials of the outer readings applies without change for dissipation, and any larger variance coefficient would also improve dissipation. By [exterior substitution](WILSON_LOCAL_CUBE_CRITERION.md#2-boundary-readings-and-two-updates) any larger local-collar dissipation coefficient would hold on all full readings, so is excluded too.

## 4. What this fixes in the physical comparison

For example $n=32$ and $c=3/2$ give
$$
        \frac{3}{8453}\le\lambda(32,3/2)
                             \le G(32,3/2)<0.006334
$$
by the [deterministic bounds](WILSON_GAUSSIAN_OVERLAP_RATE.md#1-a-deterministic-hilbert-space-number) and [the series enclosure](WILSON_ALL_OVERLAP_BOUNDS.md#2-monotonicity-and-more-accurate-bounds). The specific [physical threshold](WILSON_BOX_MULTIPLIERS.md#3-the-numerical-certificates) exceeds $0.062415$ there. Thus a passage to that criterion along an exponentially refining trajectory must use behavior beyond this range of bare sizes. The deterministic infimum characterizes the rate exactly. Its numerical minimization remains separate. The physical mass remains open.

