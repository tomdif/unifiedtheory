# The energy cost of ordinary cubes in a projected count

26 December 2026 · Conditional derivation · [Projected density](WILSON_PROJECTED_PRESSURE_DENSITY.md) · [Ordinary pressure](WILSON_BULK_TRACE.md) · [Count argument](WILSON_SYMMETRIC_ENTROPY.md#2-a-growing-energy-threshold-for-exact-counts)

## 1. Quantitative improvement

Use the projected density hypotheses and notation with measurement time $T=MP\ge P$. Keep $M$ polynomially bounded in $P$. Assume additionally the rectangular spectral and planar pressure comparisons of the second link, with uniform constants over the extractions in use. Put
$$
 \tau=\liminf_{P\to\infty}\frac{\log T}{\log P}.
$$
Use $a=0$ with these hypotheses alone. If additionally $p_1(t)=O(t^{-2-a})$ one can take that $a$ for $0<a\le1$. Here $p_1$ is pressure per physical four-volume above bulk with one finite period and the other three infinite.

Then the logarithmic-clock condition (1) of the first link implies a local positive-energy threshold of
$$
            \boxed{\displaystyle \frac{\min(\delta,\,1+a+\tau)}{\alpha}.}  \tag{1}
$$
In particular on ordinary **four-cubes** one gets $\min(\delta,2)/\alpha$, and for **$T\ge P^2$** one gets the full $\delta/\alpha$. All statements concern ordered limits, mesh first. No early decay of the invariant trace has been established.

To see this, write $X(L)=\log \mathcal Z(L,L,L,L)$ in bulk units and $c(L)=L^4p_3(L)$. For $a=0$, (1) of the [ordinary pressure bound](WILSON_BULK_TRACE.md#1-normalization-and-main-estimate) gives $Y_P(P/2)\le C P^2$ directly. For the strengthened version use (6) of [the pressure integration](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison), giving $c(L)\le C L^{2-a}$. Since $X'(L)\le4 c(L)/L$, this implies $X(L)\le C L^{2-a}$. By pressure monotonicity on all four lengths,
$$
       Y_P(P/2)\le \log\mathcal Z(P/2,P,P,P)
                  \le 8X(P/2)\le C P^{2-a}.
$$
The first inequality uses the nonnegative vacuum slope. These estimates apply on each extracted rectangle and only in the mesh limit. The decreasing convex $Y_P$ therefore satisfies, for $0<u\le T/2$,
$$
 0\le Y_P(T-u)-Y_P(T)\le
      \frac{u}{T-P/2}\,Y_P(P/2)\le 2C u P^{2-a}/T.                 \tag{2}
$$
Apply (5) of the projected density note with $u\sim\alpha\log P$. The thermal error after division by $P^3$ is at most $P^{-1-a-\tau+o(1)}$. This gives (1), including equality at the endpoint by testing all smaller open bands. The same estimate with $a=0$ and the additional hypothesis $D_{\rm area}=\lim t^2p_1(t)=0$ has $o(P^2)$ in place of $O(P^2)$ by §2 of the ordinary pressure bound. No such vanishing is needed for (1).

## 2. Initial energy proportional to the number of factors

Suppose a local measurement has weight in $0<E<m$. For each $v>m$ the following holds on that extraction, with $C,c>0$. For every even $n$ in the indicated range,
$$
 \boxed{\begin{gathered}
       \max\{\log(2P),C P^{2-a}/T\}\le n\le cP^3,\\
       \liminf_D N_{\mathcal V}(2nv)\ge
         (C nP)^{-6}\left(\frac{P^3}{C n}\right)^n .
 \end{gathered}}                                                    \tag{3}
$$
Here the $D$ in the limit is the number of ticks per unit. In particular powers $n\asymp P^\rho$, $1<\rho<3$, work on the actual four-cubes even with $a=0$. If one assumes just the one-reference estimate of the projected density note, replace $P^{2-a}/T$ in (3) by $P^3/T$ using a fixed reference time.

Use the [growing count proof](WILSON_SYMMETRIC_ENTROPY.md#2-a-growing-energy-threshold-for-exact-counts) with the [volume estimate](WILSON_VOLUME_PRODUCT_COUNTS.md). Keep its constants $m<v_1<v_2<v$ and $0<\epsilon<v_1-m$. The change is to cut the initial energies at **$\epsilon n$** and the final ones at $n v_1$. The thermal probability above the initial cut is bounded in mesh upper limit by
$$
               \exp(C_0P^{2-a}-(T-P/2)n\epsilon)
                    \le \exp(-T n\epsilon/4)
$$
on increasing $C$ in (3). In the return sum the lost amount is at most $N$ times its square root by the column second moment at fixed delay. The omitted final tail on the retained initial columns costs $N\exp(-tn(v_1-\epsilon))$ at delay $t$. Both losses are below half the lower signal $N(\gamma e^{-tm})^n/(2+n k_0P/\pi)^3$ together for sufficiently large fixed $t$ and then large $P$. This uses $n\ge\log(2P)$ and $n\le cP^3$, with $\gamma>0$ taken from a fixed window after the time difference.

The retained Cauchy bound acquires $e^{tn\epsilon}$, absorbed into a constant to the power $n$ in (3). The rest follows from the single-momentum count estimate, the volume estimate for the squared norm, and the [invariant multiplicity bound](WILSON_INVARIANT_MULTIPLICITY.md). No uniformity of the mesh error with $P$ or with $n$ tending to infinity on a fixed mesh is used.

In particular, a large initial thermal energy can be tolerated for extensive products. A fixed number of factors on a short clock raises a different issue, namely which initial states the local measurement actually probes.

