# A lower bound on reflection at every later clock

28 December 2026 · Conditional proof for review · [Cylinder](WILSON_STATIONARY_CYLINDER_INFORMATION.md) · [Corners](WILSON_PASSIVE_CORNER_REPAIR.md) · [Later clocks](WILSON_ADAPTIVE_FOLDED_CLOCKS.md)

## 1. Extending the two walls

Use the hypotheses and notation of the [corner comparison](WILSON_PASSIVE_CORNER_REPAIR.md). Let $R$ reflect $y$ through its two site walls. Let $F_j$ be the affinity of the ordinary stationary complete cut pair at lag $j$ ticks with its version reflecting the second cut only. We claim
$$
                        F_{ln_*}\ge\exp(-C A^{1.02}).                \tag{1}
$$
The proof uses independence only at free ends with the entire wall specified.

At fixed mesh extend the interval $[-l,l]$ on both sides by $b$ ticks with constant outer vectors. Call the normalized law $\nu_b$ and denote by $\bar W$ its full two walls. The central field has density relative to the stationary one tending to 1 uniformly as $b\to\infty$. Indeed the two end multipliers $K^b1$ tend to $\langle\psi,1\rangle\psi$ uniformly by spectral convergence in $L^2$ followed by one continuous kernel step. The strictly positive $\psi$ has positive minimum at this fixed regulator. For large enough $b$, (1) of the corner comparison therefore holds with $\nu_b$ replacing $\mu$ in the first law and in the $(X,W)$ marginal of the second, at cost a factor 2. Keep $\mu_{Y_c}$ in the product unchanged.

Under $\nu_b$ the additional wall links conditional on $(X,W,Y_c)$ have a kernel depending only on $X$, by the time Markov property with both complete end cuts included. Extend the common probability using this same kernel. Thus the affinity between
$$
          (\nu_b)_{Y_c,X,\bar W},\qquad
                    \mu_{Y_c}\otimes(\nu_b)_{X,\bar W}
$$
is at least $e^{-M}/2$ by the common subprobability. Extension by the true kernel is important even though $W$ alone has two ends.

At fixed $\bar W$ omit from $X$ the links it already determines. The remaining two arms, identified by reflection, are independent and identically distributed by [Wilson factorization](WILSON_WALL_CONDITIONING.md#1-an-open-temporal-interval). For one arm use $a$ for its two end records together, $c$ for its central bulk record. In product Haar coordinates let $H(a,c)$ be the square root of their joint probability density. It has Hilbert–Schmidt norm 1. For the opposite arm use $(a',c')$. Conditional on $\bar W$ the first density has square root $H(a,c)H(a',c')$. The second has square root $f(a,a')g(c,c')$ for two unit vectors. Neither vector needs to factor between arms. The affinity at this wall is thus at most $\|H\otimes H\|_{\rm op}=s_1(H)^2$.

Under reflection on the central record alone the two $c$ records exchange. The conditional affinity with this law is exactly $\sum_i s_i(H)^4$ by [the four-factor integral](WILSON_KLEIN_AFFINITY.md#2-conditioning-on-the-complete-walls). Since both comparisons have the same wall law, Jensen gives
$$
            \mathbb E_{\nu_b}\sum_i s_i(H)^4
                   \ge(\mathbb E_{\nu_b}s_1(H)^2)^2
                   \ge e^{-2M}/4.                                 \tag{2}
$$
Forget $\bar W$ and $X_+$, increasing affinity, then send $b\to\infty$ at this fixed regulator. The remaining laws converge in total variation, so the square roots converge in $L^2$. This proves the lower bound (2) for the stationary law of $(X_-,Y_c)$ against $(X_-,RY_c)$.

## 2. Closing the central cut

Affinity $F$ gives common mass at least $F^2/2$ by applying Cauchy–Schwarz to the minimum and maximum of the densities. As in [the common-part construction](WILSON_BULK_REFLECTION_COUPLING.md#3-two-independent-arms), normalize that mass and extend to two full stationary fields, undoing the central reflection in the second record before extension. The marginals are bounded by $32e^{4M}\mu$. They agree at $X_-$ and obey $Y_c^0=R Y_c^1$.

Reflect the entire second field, preserving its marginal bound. Use the 64 stages of [the end construction](WILSON_PASSIVE_CORNER_REPAIR.md#3-the-two-end-bands) at time 0 to obtain agreement on the full central slice. This leaves both fields unchanged at $-l$. Undo the reflection on branch 1. We have a common pair law on the complete first and second cuts, bounded by $e^{C A^{1.02}}$ times each desired assignment law. Indeed the original exponent $1.01$ is multiplied by at most $(1+\eta)^{64}$ with $(1+\eta)^{192}<1.01$. This proves (1) using two entire slices, without assuming independence on the stationary cylinder.

## 3. Changing the clock and the tick counts

Let $\Pi$ project to electric neutrality. At the exact transverse width, [the stationary trace identity](WILSON_KLEIN_AFFINITY.md#1-an-ordinary-stationary-kernel) gives
$$
       \operatorname{Tr}R K^{2k}\ \ge\ F_k^2\ \ge\ F_{ln_*}^2,
                      \qquad k\ge ln_*.
$$
Indeed both pair laws evolve by the same additional transition on the second cut. For the trace one takes the integral of the product of their two densities relative to the product of the stationary marginals. Its square root bounds the affinity by Cauchy–Schwarz.

Pass to compatible tick counts $n/n_*\to1$ for both short sides and $ns$ even in the long direction. For every fixed rational $t\ge2l$ with $nt$ eventually even, the Perron-normalized transfer $T$ on this rounded section satisfies
$$
 \boxed{\displaystyle
    \liminf_N\operatorname{Tr} R T^{nt}\ge e^{-C A^{1.03}},\qquad
    \liminf_N\operatorname{Tr} \Pi R T^{nt}\ge e^{-C A^{1.03}} .}    \tag{3}
$$
Start at $k=\lceil n_*t/2\rceil$. Apply the [rounding argument](WILSON_POLYNOMIAL_ZERO_MOMENTUM.md#2-the-exact-cubic-side-need-not-have-special-divisors) to the unprojected reflected integral with the infinite bulk subtracted. The initial Perron factor after this subtraction is at least 1. Change the clock first by equicontinuity of the signed sum, then the spatial lengths by separate convexity of the log, using even $y$ lengths. The bulk-subtracted ordinary leading exponents converge to the same value at the two shapes by ordinary rectangular compactness. Removing them therefore loses $o(1)$ in the log for each fixed clock. The neutral projection can keep the identity bit at cost 8 since all eight terms are nonnegative Wilson integrals. The constant in (3) absorbs this factor. There is no dependence on $t$ in the limiting lower bound. This does not give a common mesh threshold for infinitely many clocks.

