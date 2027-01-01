# Gradient cost of an arbitrary small part of a local coupling

27 December 2026 · Proof for review · [Exchange](WILSON_FIXED_RANGE_EXCHANGE.md) · [Interpolation](WILSON_RAW_BRIDGE_COSTS.md) · [Block application](WILSON_SHARP_POSTERIOR_GAP.md)

## 1. Domination suffices

Write $\mu(dD,dU)$ for the true law of the [data and a posterior sample](WILSON_AVERAGED_STACK.md#1-statement), in the simultaneous tree section. Take any deterministic list $G\subset I$ of unretained group links. Suppose $\Gamma(dD,du,du')$ is a nonnegative measure with the following properties.

* Its two marginals on data and one sample are each bounded above as measures by $\mu$.
* The two samples agree outside $G$.

It may be singular and need not be the law of independent samples. Set $m=\|\Gamma\|$ equal to its mass, so $0\le m\le1$. We disintegrate relative to the true data marginal, **without normalizing** the fibers. Write $\Gamma_D$ for those finite measures.

**Claim.** For some polynomial $P$ in $N$, $b\ge P$, there are nonnegative weights $W_e$ independent of the reading with
$$
 \begin{aligned}
 \int |f(u)-f(u')|^2\,d\Gamma_D
       &\le \sum_{e\in G}\mathbb E_{\nu_D}[W_e(D,U)|\nabla_e f|^2],\\
 \|W_e\|_{L^{1+1/P}(\mu)} &\le (P/b)\,|G|\,m^{1/16}.                 \tag{1}
 \end{aligned}
$$
The first line holds for almost every $D$ simultaneously for smooth real $f$. The polynomial is uniform in the size and position of $G$. There is no loss in the moment exponent from having to move a large region. Instead there is a factor linear in its size. Empty regions or zero mass give the zero bound.

## 2. A fresh exchange conditional on the entire exterior

Let $D'=(D,U_{I\setminus G})$. In the difference insert the true conditional mean given $D'$ and use the squared triangle inequality. Each marginal of $\Gamma$ has density $h(D,U)\in[0,1]$ against $\mu$, of integral $m$. By Jensen, up to the factor two for each marginal the expressions to bound are
$$
       \mathbb E\left[h(D,U)|f(U)-f(\widehat U)|^2\mid D\right],
$$
where $U,\widehat U$ are now independent inside $G$ given $D'$. This uses no conditional lower bound on $\Gamma$.

Use the [fixed-range graph](WILSON_FIXED_RANGE_EXCHANGE.md#2-exchange-on-tiles) **at the augmented data** $D'$. Its component bounds hold by uniformity in the deterministic retained list. The second copy is obtained by exchanging all components. Order them deterministically given the graph and skip components with no transformed variable in $G$. There are at most $3|G|$ potentially nonempty components, since only the three real coordinates per remaining link were transformed. Cauchy on the telescoping difference gives that factor times the sum of squared changes. For each candidate component $C$, undo the preceding swaps in the integral. Its indicator $\mathbf1_{E_C}$ and the full joint law are unchanged. The multiplier $h$ is now evaluated on the preceding swapped configuration. This multiplier, extended using the original sample when $E_C$ fails, is still in $[0,1]$ and has integral $m$ because that partial interchange, applied only when $E_C$ holds, preserves the law. The telescoping term at $C$ thus uses a multiplier $H$ with
$$
               0\le H\le1,\qquad
          \mathbb E H\le\min(m,\Pr(E_C)).
$$
It includes the event indicator.

Insert the auxiliary independent redraw $W$ on the raw support $B_C\subset G$ given its exterior and the data, as in [the component argument](WILSON_FIXED_RANGE_EXCHANGE.md#4-an-inequality-retaining-component-events). After a squared triangle inequality, undo the full component swap in the other term. Though $H$ need not be invariant, its transported version still satisfies the same bounds, since the auxiliary redraw sees the same exterior. Thus both terms concern the difference $f(U)-f(W)$ multiplied by a weight with those bounds. This is the reason for introducing a new conditional pair before the interpolation.

## 3. Paying only for one component at a time

Use the change of pair variables and the projection of [the raw link comparison](WILSON_RAW_BRIDGE_COSTS.md#3-projected-density-of-an-intermediate-link-change) with $p=1+M^{-100}$. That proof used the conditional probability of an event given $D',U,W$. Replace it by the conditional expectation of the multiplier $H$ just obtained. It is bounded by one with integral at most $\min(m,\Pr(E_C))$. Thus for one link in $B_C$, at a given interpolation time, the projected weight from (4) there has norm at most
$$
  \frac{C M}{b}\,e^{k/(3p)}
           \left(\min(m,\Pr(E_C))\right)^{1/(3p)}
   \le \frac{C M}{b}\,e^{k/(3p)}m^{1/(6p)}\Pr(E_C)^{1/(6p)},
                          \qquad k=|C| .                            \tag{2}
$$
The projected first copy with its data has reference law $\mu$, since $D'$ simply records more of this copy.

The one-link path inequality introduces another factor $|B_C|\le M^{24}k$. For each given link only a bounded number of tiles can be the starting tile of such a set, with at most $(2+D_*)^{2k}$ possibilities per starting tile. For $k\ge2$ use $\Pr(E_C)\le e^{-A_0 k}$ from [the component bound](WILSON_FIXED_RANGE_EXCHANGE.md#3-component-probability), with $A_0>100(1+\log(2+D_*))$. The series of these contributions including (2) is at most $P m^{1/16}/b$, since $p\le2$. Include the singleton bound with probability at most one, and the factors in §2, to get (1) by Minkowski. One may decrease the moment exponent after increasing $P$.

All steps can include an arbitrary nonnegative multiplier depending on $D$ in the integral. This proves the fiberwise statement by disintegration, first for a countable $C^1$-dense set of readings and then by continuity on a common conull set. In particular a data-dependent reading is permitted. Using only the original marginal of one sample in §2, the same proof bounds
$$
     \mathbb E[h(D,U)|f(U)-\mathbb E(f\mid D')|^2\mid D]
$$
with the same polynomial form of (1).

In applications one can restrict a coupling to its failure event. Large supports can then come with very small masses. Trying to interpolate all of $G$ as one raw pair would introduce a log-density cost proportional to $|G|$ in the moment calculation. Conditioning afresh on the exterior keeps that cost attached to a single connected component, which is the quantity controlled by the exponential size bound.
