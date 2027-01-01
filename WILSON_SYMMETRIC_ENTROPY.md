# A gap from a sublinear log ratio in the fully invariant sector

26 December 2026 · Proof for review · [Return inequality](WILSON_SPATIAL_RETURN_PRODUCTS.md) · [Repeated centers](WILSON_SIMULTANEOUS_COPIES.md) · [Earlier polynomial test](WILSON_POLYNOMIAL_INVARIANT_TEST.md) · [Ordinary four-cubes](WILSON_SHORT_CLOCK_RANK.md)

## 1. Projected test

Take the original isotropic $SU(2)$ Wilson transfer with the [one-reference pressure estimate (2)](WILSON_LONG_TIME_COLUMNS.md#1-allowing-a-cold-time-direction) and both positive diagonal transfers. Use physical spatial side $P$, time $T=P^5$ and the mesh limit before sending $P$ to infinity. Take $u\sim\alpha\log P$ with $\alpha>0$, $uD$ even. For the simultaneous invariants under spatial translations, electric center flips and signed permutations of the axes put
$$
             B_{\mathcal V}(u)=
                 \log \frac{Z_{\mathcal V}(u)^2}{Z_{\mathcal V}(2u)} .
$$
Each projected partition function in the ratio is the average of real positive Wilson integrals with group elements in the closing. Use the **same** spatial transfer in the ratio and in the long measurements. If for some $0<\delta\le1$
$$
     \limsup_{\rm ordered}
         \frac{\log(1+B_{\mathcal V}(u))}{\log P}\le1-\delta,        \tag{1}
$$
then every bounded local reading in these limits has positive-energy spectral support only at
$$
 \boxed{\displaystyle               E\ge 3\delta/\alpha.}           \tag{2}
$$
Only the projected trace needs a saving below linear in the side, by any positive power. For ordinary unprojected traces the fourth link has a version for four-cubes which also removes the reference hypothesis. The projected argument here needs the long clock and reference. More generally $T$ may be an integer multiple of $P$ with $T/P^3\to\infty$ and at most polynomial growth.

### Proof

Use the grid, $N$ and fourth differences $G$ of the second link. Fix a physical momentum window $W$ with finite $k_0>0$. The thermal single-reading pair of $G$ at delay $u/2$ restricted to that window has value $c_W(u/2)$. Write $\overline B(P)$ for the mesh upper limit of $B_{\mathcal V}(u)$ at this $P$. The [return bound (1)](WILSON_SPATIAL_RETURN_PRODUCTS.md#1-a-finite-inequality), [second moment (1)](WILSON_SIMULTANEOUS_COPIES.md#1-estimate) and $N\ge (cP)^{3n}$ give
$$
 \limsup_D c_W(u/2)
 \le \left(\frac{C n\log(2P)}{P}\right)^{3/2}
    \exp\left(\frac{\overline B(P)+C_{k_0}\log(2P)+C u_* P^3/(T-t_0)}{2n}\right)
                                                                    \tag{3}
$$
for each even $2\le n\le cP/\log(2P)$, where $u_*$ is an upper bound of order $\log P$ for $u$ at this width. Indeed $\log z_{\mathcal V}(u)\le B_{\mathcal V}(u)$ and [the return estimate (3)](WILSON_SPATIAL_RETURN_PRODUCTS.md#3-two-uses) bounds the temperature change. The support-size loss $(2+n k_0 P/\pi)^3$ costs only $O_{k_0}(\log P)$ in the exponent before taking the $n$-th root.

Take $n$ the first even integer above $\overline B(P)+\log(2P)$. By (1) it lies in the stated range eventually, and the exponential in (3) stays bounded. For every $v<3\delta/\alpha$ we deduce
$$
        \limsup_{\rm ordered}\nu_G\{E\le v,\ p\in W\}
               \le \limsup_{\rm ordered} e^{uv/2}c_W(u/2)=0.
$$
Indeed the last log divided by $\log P$ has upper limit at most $(\alpha v-3\delta)/2<0$. Here $\nu_G$ inside the upper limit denotes the original finite zero-delay weight of signed transitions. The local limit follows by restriction to open bands, then exhausting the momentum windows. As in [the original product proof §2](WILSON_PRODUCT_RANK.md#2-a-difference-that-retains-weight), the common invariant projection rules out positive-energy weight on the three sets $p_a\in\pi\mathbb Z$. This removes the multiplier $\prod_a|\sin p_a|^8$. Splitting into real and imaginary parts gives the result for arbitrary bounded readings. The [spectral boundary result](WILSON_SPECTRAL_ROUNDNESS.md) then gives the mass bound $E^2-|\mathbf p|^2\ge (3\delta/\alpha)^2$ on the positive support.

The central estimate (3) tests the trace at the **same** time $u$ as the projection. A direct spectral-count inequality would instead lose a factor of two in energy. We record the corresponding conclusion about counts separately.

## 2. A growing energy threshold for exact counts

Write $N_{\mathcal V}(g)$ for the invariant count below absolute logarithmic energy $g$ above the Perron level, including multiplicities and the vacuum. Suppose some bounded local reading sees positive weight at $0<E<m$. For every $v>m$ there exist constants $c,C>0$ such that for even $n$ with
$$
                  \log(2P)\le n\le c P/\log(2P)
$$
on that extraction for large $P$,
$$
      \liminf_D N_{\mathcal V}(2nv)\ \ge\
        \frac1{(C nP)^6}
                \left(\frac{P}{C n\log(2P)}\right)^{3n} .           \tag{4}
$$
This is a statement about actual levels at the original mesh. In particular for any fixed $0<\rho<1$ and $n$ the next even integer above $P^\rho$, the ordered lower limit of $\log N_{\mathcal V}(2nv)/(n\log P)$ is at least $3(1-\rho)$. In the absence of any positive local gap the last assertion holds at **every** $v>0$.

To see (4), take a real reading and choose a fixed window $W$ where the fourth differences retain some weight $\gamma>0$ in $0<E<m$, with strict slack. Then for each fixed positive integer $t$, $c_W(t)\ge\gamma e^{-tm}$ eventually. Fix
$$
                   m<v_1<v_2<v,\qquad 0<\epsilon<v_1-m.
$$
In [the return sum (2)](WILSON_SPATIAL_RETURN_PRODUCTS.md#2-proof), keep only initial $E_j\le\epsilon$ and final $E_i\le n v_1$. The lost initial terms are at most
$$
                N\exp\big((C P^3-(T-t_0)\epsilon)/2\big)
$$
by the column second moment bound at delay $t$ and the thermal tail. The omitted final terms with retained $j$ cost at most $N e^{-t(n v_1-\epsilon)}$ by the thermal zero-delay bound. Both losses together are less than half of
$$
                      N(\gamma e^{-tm})^n/(2+n k_0 P/\pi)^3
$$
for a sufficiently large **fixed** $t$ and then all large $P$. This uses $n\ge\log(2P)$ for the polynomial denominator, and $T/P^3\to\infty$ for the first loss. In particular the argument does not need an $n$-dependent rate of approach of the local signal.

On the retained list the exponential in the return sum is at most $e^{t\epsilon}$. By Cauchy the retained sum is at most
$$
                 e^{t\epsilon}\sqrt{H_n\max_k N_k(\le n v_1)} .
$$
The maximum counts states of one actual spatial momentum with no further symmetry restriction. The bound (1) of [the repeated-center estimate](WILSON_SIMULTANEOUS_COPIES.md) gives the desired lower bound (4) first for this maximum, with a change of constants. Apply [the symmetry inequality (1)](WILSON_INVARIANT_MULTIPLICITY.md#1-a-finite-symmetry-estimate) at linear thresholds $n v_1,2n v_2$. For sufficiently fine grid at each $P$, $D(1-e^{-2nv/D})>2nv_2$. The maximum is thus at most $384(1-v_1/v_2)^{-1} N_{\mathcal V}(2nv)$. This proves (4).

The stronger trace test and the growing-count statement are conditional implications. Neither (1) nor any upper count contradicting (4) has been shown for the physical Wilson trajectory. Local spectral support does not by itself identify a nontrivial reconstructed continuum gauge theory.
