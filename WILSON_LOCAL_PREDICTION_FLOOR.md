# A local reading cannot be predicted perfectly from the full opposite slice

28 December 2026 · Conditional estimate uniform in the ambient volume · [Copying blocks](WILSON_LOCAL_RECTANGLE_COPIES.md) · [Change of period](WILSON_REPAIR_ACROSS_PERIODS.md) · [Midpoint proof](WILSON_TILTED_MIDPOINT_GAP.md)

## 1. Statement

Use the fixed reference side $r_0\ge64$, $H_0=r_0 D_N$, coefficients and uniform single-cube hypotheses of [the transport argument](WILSON_REPAIR_ACROSS_PERIODS.md#1-the-size-on-which-the-input-is-needed). Let $R\ge0$. Set $a$ to the smallest multiple of 16 at least $\max(r_0,8(R+4))$. Assume even spatial periods at least $aD_N$. Take either an even time circle of length at least $H_0$ or the ordinary stationary infinite-time cylinder. Denote the full cut at time zero by $X_0$. Time distances are physical, with the cyclic convention on the ring.

Let $f$ be any real function of spatial links of $X_0$ in a physical cube of radius $R$, using maximum distance. Suppose $|f|\le1$ and $\operatorname{Var} f\ge v>0$. Let $\mathcal E$ contain all links with starting times at distance at least 2 from zero. Take just the sigma field of those links or any subfield. Then for every $\epsilon>0$,
$$
 \boxed{\displaystyle
       \mathbb E\operatorname{Var}(f\mid\mathcal E)
             \ge d(R,v)=\exp\{-C_{r_0,\epsilon}
                         [(1+R)^3+\log(2/v)]^{1+\epsilon}\}.}       \tag{1}
$$
The constant is independent of the actual spatial and time periods, refinement depth and reading. The statement holds also with a common auxiliary location translated to any time. The earlier [comparison of a physical box to its exterior](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/local.md) uses histories on the ambient cubes. This argument transports from one fixed reference size and also permits the stationary cylinder with arbitrary sufficiently large even spatial periods.

## 2. Matching the local data at spatial volume cost

Choose in [the block bound (1)](WILSON_LOCAL_RECTANGLE_COPIES.md#1-the-inequality) the reference periods
$$
                       h=(aD_N,aD_N,aD_N,H_0).
$$
Center the observed block of half these lengths on the target. Round its center by at most one fine site if necessary. For this comparison the excess satisfies $F(h)\le C_{r_0}(1+R)^3$ by [the pressure induction](WILSON_CUBE_PRESSURE_INDUCTION.md#1-inputs-and-conclusion). The power three enters because the fourth length stays fixed. Thus an individual marginal dominated by $e^m$ times the true law loses at most
$$
          e^m(e^{-b}+e^{C_{r_0}(1+R)^3-b/16})
$$
on cutting its block log likelihood at absolute value $b$. The constant has no additional dependence on surrounding lengths. The conditional law of the exterior given the block is a function just of the collar by Wilson locality. This holds on the stationary cylinder too, by putting the two Perron factors outside the block.

For a pair with both log bounds $m$ use this restriction and [the lift with an exterior variable](WILSON_COLLAR_DECORATION.md#2-lifting-and-returning), separately on each branch. Use centers in the time-zero plane at all integer physical offsets in the three spatial coordinates from the rounded center, through radius $R+2$. Split by the eight parity classes. Within a class they are separated by 2 also in the reference torus. There is room for every modification and the collars in all four directions.

On each class with current log bound $m'$ choose $b=C(m'+(1+R)^3)$ sufficiently large. Use [transported matching](WILSON_REPAIR_ACROSS_PERIODS.md) on the one $h$ torus. Its ratio product is $(a/r_0)^3=O((1+R)^3)$. Include the exterior uniform as a passive variable. Take $X=X_0+m'+b+(a/r_0)^3$ in that estimate, where $X_0$ here denotes its constant threshold. Restore the same exterior with the unchanged collar. Combined losses are below $1/2$ per stage. After normalization the new log bound is at most $C'(m'+(1+R)^3)^{1+\eta}$. Old agreements erode by at most $.0005$ per class and new cores have radius $.60$. Since $1/2+8(.0005)<.60$, there is exact matching of all target links. Time distances at least 2 are unchanged. Taking $(1+\eta)^8\le1+\epsilon$ gives the final marginal bound
$$
                   e^M,\qquad M\le C_{r_0,\epsilon}
                                     [m+(1+R)^3]^{1+\epsilon}.     \tag{2}
$$
This construction applies to an initial pair selected by **any** condition on both distant records with sufficiently large probability. Such a condition survives every stage.

## 3. Predictors and energy

Let $g=\mathbb E[f\mid\mathcal E]$. If the mean square error is at least $v/2$ there is nothing to show on choosing the constant large enough. Otherwise $\operatorname{Var}g\ge v/2$. Draw two independent fields. The squared difference of their predictions has mean at least $v$ and is bounded by 4. Hence the event
$$
                         |g^0-g^1|^2\ge v/2
$$
has probability at least $v/8$. Condition on this event and use (2) with $m=\log(8/v)$. The modified readings of $f$ are identical, while the predictions still differ by the stated amount. The sum of the two squared errors is pointwise at least $v/4$. Integrating and using the two output marginal bounds gives
$$
                   2 e^M\mathbb E|f-g|^2\ge v/4 ,
$$
which proves (1) after adjusting the constant. This does not require any bound on the conditional error at every exterior realization.

In the stationary case let $P_t$ be the Perron-transformed reversible Markov operator over physical time $t$ and $\phi=f-\mathbb E f$. In particular with $\mathcal E$ the complete cut two physical units later, (1) gives
$$
            \|\phi\|_2^2-\|P_2\phi\|_2^2
                 =\int(1-e^{-4E})\,d\nu_\phi(E)\ge d(R,v).          \tag{3}
$$
Use $E=+\infty$ for any null modes. Thus $\nu_\phi([d(R,v)/8,\infty])\ge d(R,v)/2$ since $\|\phi\|_2^2\le1$. For an eigenfunction with these same support and boundedness hypotheses, (3) would give $E\ge d(R,v)/4$.

The remaining issue is that $\nu_\phi$ can have weight both above this threshold and arbitrarily near zero. The inequality does not apply again with the original $R,v$ to $P_t\phi$ or a spectral truncation. Those functions can depend on the whole slice, and their variance can decrease. Passing from (3) to an exponential decay rate by iterating a constant contraction would therefore be unjustified. The full continuum mass gap remains open.

