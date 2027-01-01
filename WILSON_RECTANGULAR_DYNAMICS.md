# Relaxation on the six families of ordinary tori

27 December 2026 (New York) · Conditional proof for review · [Finite time lists](WILSON_CLOCK_NET.md) · [Average criterion](WILSON_INVERSE_LOG.md) · [Propagation](WILSON_HEAT_PROPAGATION.md)

## 1. Two generators on the original law

Take the [six shapes](WILSON_SIX_SHAPES.md#1-statement) at $P=P_j$ with the preceding common-coupling and field assumptions. Use all the listed times or the finite sublist of [the time-net argument](WILSON_CLOCK_NET.md). Assume $j$ large and put $\ell=\log\log P$. A test ring has $s$ time ticks, $16\mid s$. Consider either generator $L=\sum_i(1-P_i)$ below, with $P_i$ the indicated conditional integration in the true law. The rate of **each update** is one.

| Variables and update | Number $r$ of time steps used for distance | Sufficient gap on gauge-invariant functions |
|---|---|---|
| All original Wilson links, resample one link | $s$ | $9216\,\ell^2/r^2$ |
| Exact marginal on $r$ complete cuts, resample one entire cut | $r\le s$, $4\mid r$ | $1024\,\ell^2/r^2$ |

Use $r\ge16\ell$ and take the cuts at $\lfloor ks/r\rfloor$, $0\le k<r$, in the second line. Every comparison uses the actual marginal at the same mesh, with quarter periods exact. The gap hypothesis is on sufficiently fine meshes at the fixed physical size. These are **open dynamical estimates**. Either row suffices for positive selected mass. One can choose between rows separately at each tested geometry. In particular the second row allows a fixed small gap $g>0$ with
$$
         r=4\left\lceil 8 g^{-1/2}\log\log P\right\rceil
                       \quad(0<g\le1).                             \tag{1}
$$
No regulator-dependent number of sampled times is needed for that test. The number of spatial links on a cut still diverges with refinement.

To prove the table use [propagation (4)](WILSON_HEAT_PROPAGATION.md#1-only-the-norms-of-the-observations-enter) on the two centered pair readings. Their norms are at most one. The sets of update indices touching them have circular time separation $r/4$. The noncommuting pairs in the first row have starting times within one and degree at most 18. The second row has only nearest neighbors by the exact bridge conditionals. Thus $A_\theta\le a\theta^2$ at $\theta\le1$ with $a=72,8$ respectively. Choose
$$
        \theta=16\ell/r,\qquad
        t=4\ell/(a\theta^2),\qquad
        \lambda=2\ell/t=128 a\ell^2/r^2 .
$$
Then $\theta r/4=4\ell$, $A_\theta t/2\le2\ell$ and $\lambda t=2\ell$. The result is
$$
      D_s\le \frac5{\log^2 P}
             + \sup_f\|\mathbf1_{(0,\lambda)}(L) f\|_2^2           \tag{2}
$$
for the opposite-pair supremum of the rectangular argument. The last supremum uses its centered unit-ball readings. The half-period translation commutes with $L$, since in the second row it shifts the list by $r/2$ places. The kernel of the generator consists only of constants on these finite positive laws. Both the propagation and the final spectral reduction are thus valid as in [the original cube proof](WILSON_HEAT_PROPAGATION.md#2-application-to-the-original-wilson-four-cube).

It follows that the spectral-gap hypotheses can be weakened to squared weights $o(1/\log P)$ uniformly over the lists after taking mesh limits. One can also use the average condition (1) of the inverse-logarithm argument. In the symmetric spatial sectors applicable to the clock variance calculation, the full generator is used for propagation and only the last weight need be calculated in that sector. The posterior estimate on the symmetric cube also needs spatially unrestricted readings. These statements impose no restrictions on the number of very slow modes with little overlap with the readings.

## 2. An intermediate-grid version

Under the **additional** matched history, sampling and conditional locality assumptions of [the intermediate proof](WILSON_CUBE_DYNAMICS.md#2-precise-history-inputs-and-the-costs-of-moving-the-stopping-levels), require them on the finite lists at hand. One may take $P_j$ integral and divisible by 16. Let $h$ be the first level with $D_h\ge C_0 P_j$ for a fixed sufficiently large constant $C_0$, with $D_h$ here the calendar resolution. Choose the physical time periods at multiples of $16/D_h$ in their intervals. The spacing in units of $P_j$ is at most $16/(C_0P_j^2)$, and one can keep the physical cube exactly. Taking instead $D_h\ge P_j\log P_j$ permits using the little-oh version of the spacing. In both cases the intermediate time length $r$ in ticks is $P_j^{2+o(1)}$. All other lengths at the same level are within fixed factors of it.

On the true marginal at $h$, use single-link conditional integrations at rate one. A sufficient gap there under those assumptions is
$$
         K\frac{\log^{486}(2P)\,(\log\log P)^2}{r^2}               \tag{3}
$$
for a sufficiently large constant $K$. Indeed the proof of [the intermediate estimate (3)](WILSON_CUBE_DYNAMICS.md#3-from-relaxation-to-the-one-lag-covariance) only uses the total number of links $O(r^4)$, the distance between the two input neighborhoods at least $r/8$, and the uniform propagation and sampling estimates on that geometry. Set $R=C\log^{81}(2P)$ and take $\theta=32\ell/r$. This gives $A_\theta\le C_1R^6\theta^2=:a$ in the near part and the far errors still satisfy $O(r^8 e^{\theta r}P^{-400})\le P^{-200}$. Use $t=4\ell/a$, $\lambda=2\ell/t$ and the same integrated error estimate as before. The resulting upper bound on covariance is $O((\log P)^{-2})$ plus the product of the two slow projection norms below $\lambda$. This proves (3), with the same alternative of small weights. The long range in (3) comes from the specific quantitative assumptions on histories. The first two tests need none of them.

## 3. Interpreting the logarithms

The time $t$ of a resampling process in (2) is not the Euclidean period of the field. Even if the transfer has a gap, no general comparison here proves that a prescribed heat bath has the required relaxation. Rates for whole cuts cannot be substituted for individual-link rates. All conclusions require one of the displayed estimates on the actual dynamics or the indicated weights on the same geometric families.
