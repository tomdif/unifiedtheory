# Comparing a stationary Wilson cylinder with ordinary tori

28 December 2026 · [Corner construction](WILSON_PASSIVE_CORNER_REPAIR.md) · [Reflection bound](WILSON_STATIONARY_REFLECTION_FLOOR.md) · [Criterion](WILSON_INVARIANT_CLUSTER_CRITERION.md)

## 1. Costs for a finite interval

Use the [ordinary rectangular extraction](WILSON_INVARIANT_TUBES.md#1-statement). Use lengths in units of a width $r\in16\mathbb N$, $r\ge64$, and put $n_*=rD_N$ for the actual number of ticks per width. Use the same fine coefficient on all geometries. Fix $s\ge64$ rational, round $sn_*$ to a nearest even tick count, and denote the resulting scaled length by $s_N$. In time $x$ take the stationary infinite cylinder with spatial lengths $1,1,s_N$ along $u,v,y$. For an integer $l\ge32$ put
$$
 \begin{split}
 P&=1+Y(1/8;1,1,1),\quad h(a)=a[p_3(1,1,a)-p_2(1,1)],\\
 A&=1+r^4+P(l+\log s)+s h(l/2).
 \end{split}                                                        \tag{1}
$$
Here $Y$ is the limiting log of the ordinary thermal trace in Perron units. Constants below are absolute for a fixed bound on the number of blocks. Estimates with limiting quantities apply for sufficiently fine meshes at any fixed finite list of parameters. We use
$$
 Y(t;1,1,s)\le s h(t)+2P+(P/2)\log t\quad(1\le t\le s)
$$
and the bound $2P+(P/2)\log s$ for $t\ge s$, by [ordinary square comparison](WILSON_SQUARE_GAP.md#2-the-logarithmic-cost-on-a-long-rectangle). Thus all time gaps $\ge l/2$ on this section have log cost $O(A)$. A gap $\ge1$ on the section $1,1,8l$ costs $O(Pl)$.

Let $\mu$ be the stationary field law, including the connecting links sampled with the Wilson step kernel. Let $\rho$ be the ordinary torus at period $8l$ in time. Restrict both laws to all internal links on $[-2l,2l]$. Write $K$ for the symmetric time transfer in Perron units, $\psi$ for its positive normalized leading vector, $b=4ln_*$ and $Z=\operatorname{Tr} K^{2b}$. With endpoint fields $a,c$ the common path measure, including endpoint Haar and half tangential weights, integrates over the intervening fields to $K^b(a,c)$. Its stationary multiplier is $\psi(a)\psi(c)$ and its periodic multiplier is $K^b(c,a)/Z$. In particular
$$
     \int (d\mu/d\rho)^2\,d\rho
      =Z\int \psi(a)^2\psi(c)^2\,da\,dc=Z.                         \tag{2}
$$
Here and in (2) the likelihood is on the interval. Strict positivity and symmetry give the cancellation. Thus every observation of that interval has relative entropy from its periodic law at most $\log Z=O(A)$, by Jensen and projection. Its bounded nonnegative marks also satisfy $\mu f\le \sqrt{Z\,\rho(f^2)}$.

## 2. A record with two missing strips

Measure cyclic distance $d$ in the $y$ direction from the nearer of the planes $0,s_N/2$. Use all internal links of the following regions, with both endpoints required to lie in the indicated component.

* $Y_c$ is the central band $|x|\le5,\ d\ge3$.
* $X_b$ is the union of the two bands $|x\pm l|\le5,\ d\ge3$.
* $W_b$ is the union $|x|\le l+5,\ d\le1$.
* Set $L=(X_b,W_b)$.

In nats,
$$
                      I_\mu(Y_c;L)\le C A.                         \tag{3}
$$
In fact for readings $U,V$ on this interval, if their periodic joint law is bounded above by $e^a$ times any product probability, then their stationary mutual information is at most $\log Z+a$. Add the log of the periodic likelihood against the product to the relative entropy against the periodic measure. Subtracting the two marginal relative entropies only reduces this estimate.

Use [the separated-ring inequality](WILSON_SEPARATED_RING_INFORMATION.md#1-a-product-upper-measure) along time for the three bands at $-l,0,l$, with gaps at least $l/2$. This bounds $I_\mu(Y_c;X_b)$. Then use it along $y$ on the same periodic torus. Take four intervals alternating the two wall strips and the two bulk components, with gaps at least 1. Keep the entire periodic time direction before projecting the observations. This bounds $I_\mu((Y_c,X_b);W_b)$. Their sum bounds (3) by the chain rule. All observations fit in (2). No estimate at zero separation has been made.

## 3. Comparison for one color

Use a bounded number of blocks of scaled side $1/2$ along $x,y$ and spanning both short sides. Their common time center is any one of $0,\pm l$ and their $y$ centers have cyclic separation at least 1. Use aligned ticks. For $0\le f\le1$ of all internal block links,
$$
                      \mu f\le e^{C A}(\sigma f)^{1/8},             \tag{4}
$$
where $\sigma$ takes the respective blocks from independent periodic four-cubes of side $r$ in physical units. First apply (2). Shorten the $y$ circle of the periodic law to independent unit circles with the whole $8l$ time axis, using [simultaneous shortening](WILSON_INDEPENDENT_CUBE_COMPARISON.md#1-cutting-more-than-one-interval-at-once). All doubled occupied lengths and doubled gaps are at least 1, with section $1,1,8l$. Finally shorten time to 1 simultaneously on the resulting tori, at section $1,1,1$. Each shortening costs a square root and at most $O(A)$ in log factors, using $f^2\le f$. All estimates are on the original links. The number of ticks in a block never enters the exponent separately.

