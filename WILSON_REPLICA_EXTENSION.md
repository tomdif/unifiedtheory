# Larger exponential moments for the Wilson plaquette overlap

31 December 2026 (New York) · Conditional proof for review · [Replica moments](WILSON_REPLICA_MOMENTS.md) · [Pair comparison](WILSON_REPLICA_BALANCE.md) · [Full step](WILSON_BALANCED_WEAK_STEP.md) · [Ordinary observation](WILSON_POSTERIOR_WINDOW.md) · [Exact checks](scripts/check_wilson_replica_extension.py) · [Record](data/wilson_replica_extension.json)

## 1. Result and assumptions

Under the [replica moment hypotheses](WILSON_REPLICA_MOMENTS.md#1-statement-and-inputs), the fourth trace estimate extends to exponents $\beta=.0285$ and $\beta=.032$ with the same error power $\alpha=.00075$. The first range follows by using the common starting time and a threshold test in reflection positivity. The second uses two additional estimates on labeled tuples in §§3–4.

Use the ordinary isotropic periodic $SU(2)$ Wilson law of time $N$, spatial sides $2N$, $128\mid N$, $S=(2N)^3$, with all sectors included. Keep $b\asymp\log N$ identical on the test lattice and the actual even reference cube of side $N\le n_0\le C_{\rm ref}N$. Hold the reference index fixed. Assume the ordinary and diagonal transfer identities, strip comparisons, short central pressure bound and quantitative [opposite-slab comparison S1](WILSON_LAYER_CONCENTRATION.md#1-the-estimate-and-the-extra-input) with power $1.02$ on the reference. For $X_f=W_f-w$ with plaquette half-trace $W_f$ and common deterministic $w\in[-1,1]$, assume
$$
    \log\mathbb E\exp\Big(\sum_f c_fX_f\Big)\le C+C\sum_f c_f^2
         \qquad(\max_f|c_f|\le c_0)
$$
on the whole test lattice and boxes of side $o(N)$ on the reference, for real coefficients of either sign.

For independent spatial slices $x_i$ of law $\mu_N$ let
$$
 Z_{ij}=S^{-1/2}\sum_f X_f(x_i)X_f(x_j),\qquad
 M(t)=\mathbb E e^{tZ_{12}},\qquad K_t(x_1,x_2)=e^{tZ_{12}}/M(t),
$$
using the $3S$ spatial plaquettes on one cut. Write $\Pi$ for the constant projection in $L^2(\mu_N)$. Uniformly for real $|t|\le N^\beta$ in either row,
$$
 \boxed{\begin{aligned}
 \log M(t)&=\tfrac12t^2\mathbb E Z_{12}^2+O(N^{-\alpha+o(1)}),
              &\mathbb E Z_{12}^2&=O(1),\\
 0\le\operatorname{Tr}K_t^4-1&=O(N^{-\alpha+o(1)}),
              &\|K_t-\Pi\|_{\rm op}&=O(N^{-\alpha/4+o(1)}).
 \end{aligned}}                                                     \tag{1}
$$
In particular, for $t=g^4\sqrt S/64$ the two ranges include $0\le g\le N^{-.367875}$ and $0\le g\le N^{-.367}$, respectively. This concerns the degree-four interaction. Applying (1) to a full marked step also requires estimates on the higher-degree terms.

The two rows use the following parameters. The first table describes the expansion on the test lattice. The second describes concentration on the reference. We measure test spatial distances modulo $N$, retaining the actual $2N$ spatial periods in all integrals.

| $\beta$ | $a$ | $d$ | $h=a+d$ | $v$ | $r$ |
|---|---|---|---|---|---|
| $.0285$ | $.05725$ | $.1155$ | $.17275$ | $.175$ | $.2345$ |
| $.032$ | $.0641$ | $.1295$ | $.1936$ | $.19585$ | $.2622$ |

| $\beta$ | $c$ | $d_c$ | $h_c=r+c+d_c$ | $v_c$ | $r_c$ | $\ell$ | $\theta$ |
|---|---|---|---|---|---|---|---|
| $.0285$ | $.0588$ | $.001$ | $.2943$ | $.29655$ | $.3576$ | $.0575$ | $.060$ |
| $.032$ | $.0656$ | $.0005$ | $.3283$ | $.33055$ | $.3984$ | $.0642$ | $.065$ |

## 2. Separation at a common initial time

Let $G$ be a single edge or the simple cycle $12,23,34,41$. Extend the independent slices to independent full fields. At each root $x$ sum $X_f(x_i)X_f(x_j)$ over the three spatial orientations and the edges $ij$ of $G$, calling the result $F_x$. Put $Z_G=S^{-1/2}\sum_xF_x$. The [product and source argument](WILSON_REPLICA_MOMENTS.md#2-independent-copies) applies unchanged. In particular, with simultaneous time translations $\tau_s$,
$$
  \log\mathbb E \exp\Big(\sum_{s,x} e_{s,x}\tau_s F_x\Big)
       \le C+C\sum_{s,x} e_{s,x}^2,\qquad
                     \max|e_{s,x}|\le c_0/4.                      \tag{2}
$$
Here $(s,x)$ runs over distinct space-time roots on the supports allowed in §1. Indeed conditioning on one color class makes the coefficients on the remaining copies at most $4|e_{s,x}|$. The transfer and strip bounds hold for the tensor product of up to eight copies with a fixed change of constants. For S1, if $p(E)\le Lq(E)+e^{-u}$ for every event, the common part of $p$ and $Lq$ has mass at least $1-e^{-u}$. Its $m$-fold product is bounded by $L^m q^{\otimes m}$ and misses at most $me^{-u}$ of $p^{\otimes m}$. Raising $u$ by $\log m$ gives the asserted S1 form on this product.

Let $p$ be the largest even integer at most $N^a$, $D$ the nearest odd integer to $N^d$, and $q=200000p$. Use the [polynomial-reproducing average](WILSON_SEPARATED_INSERTIONS.md#5-a-time-average-that-reproduces-polynomials) $A$ of stride one and $P=1-A$. We use its coefficient bounds $\|A\|_{\ell^1}\le C\log(2q)$, $\|A\|_{\ell^2}^2\le C/D$ and adjacent variation at most $C\log(2q)/D$ in units of the stride. The filter $P$ annihilates polynomials of degree below $q$, with shifts at most $2qD$ strides. Put
$$
     B_x=PF_x,\quad Y=PZ_G,\quad U=AZ_G,\quad
     R=\lceil N^r\rceil,\quad
     \mathcal N[x]=\{y:\|y-x\|_{\infty\bmod N}\le R\}.
$$
Here and below distinct labels at coincident sites are neighbors. All $B_x$ have mean zero and sup norm $O(\log N)$.

We give one separation argument for the two parameter lists
$$
     (\lambda,H_0,V_0,R_0)=(a,h,v,r)\quad\text{or}\quad(c,h_c,v_c,r_c).
$$
In the latter use the full reference period $n_0$ for spatial distances. Let $p_*$ be the largest even integer at most $N^\lambda$. Take up to $p_*$ real gauge-invariant marks with centers at a **common initial time**, support radii including their filters $O(N^{H_0})$, and sup norms bounded by $C N^2\log N$. One distinguished mark is the filter with $200000p_*$ cancellations applied to a reading of sup norm at most $N^2$. Its shifts are $O(N^{H_0})$, and its unfiltered support is within the same radius bound. Suppose it differs from each other center by at least $N^{R_0}$ in at least one spatial coordinate in the indicated metric. The expectation of the product has modulus at most $N^{-19p_*}$.

To see this, use the three heights $t+x_j$ of [the diagonal clock](WILSON_SEPARATED_INSERTIONS.md#2-a-clock-with-two-free-gaps), of periods $N$ or $n_0$ respectively. At each height take the group inside a radius between $N^{R_0}/4$ and $N^{R_0}/2$ about the target, with clearance at least $c_*N^{R_0}/p_*$ from all listed distances. Such a radius exists by the largest gap between at most $p_*$ numbers. Fix all groups using the initial centers. Move group $j$ along $e_t+e_j$ by integer $s_j\in[N^{V_0},2N^{V_0}]$. Both gaps persist across the earlier moves and the full supports because
$$
 R_0-\lambda-V_0=V_0-H_0=.00225 .
$$
The total occupied length is $O(p_* N^{H_0})=o(N)$. When a group contains everyone use translation invariance.

Every target displacement is positive. For each other center the final time difference on the lift is exactly the sum of $s_j$ over the groups missing that center. This sum lies in $[N^{V_0},6N^{V_0}]$ because at least one group misses it. There is no wrap for large $N$. This leaves ordinary time gaps of order $N^{V_0}$ around the target. All other filters remain whole marks, so their centers do start at the common time.

At each diagonal move interpolate to zero from $200000p_*$ integer nodes in the stated interval separated by at least $N^{V_0}/(10\cdot200000p_*)$, possible since $V_0>\lambda$. The [Taylor and interpolation bound](WILSON_SEPARATED_INSERTIONS.md#4-restoring-the-translations) uses the ratios $O(N^{V_0+\lambda-R_0})$ for the three moves and $O(N^{H_0-V_0})$ for the final time filter. Each is $O(N^{-.00225})$. The coefficient norms of the interpolations are exponential in $200000p_*$ with a fixed base. Including the terminal filter and sup norms, the error is at most
$$
 C N^{2p_*+1}(C\log N)^{p_*} C_1^{4\cdot200000p_*}
               (N^{-.00225})^{200000p_*}\le N^{-19p_*}.
$$
For a lone mark its expectation vanishes by translation invariance. This proves separation in both applications.

## 3. Concentrating the quadratic coefficient

We need, with a fixed positive $c_*$,
$$
  C_G=S^{-1}\sum_x B_x\sum_{y\in\mathcal N[x]}B_y,\qquad
  \Pr(|C_G-\mathbb E C_G|>C N^{-\theta})\le C e^{-c_* N^\ell}.       \tag{3}
$$
For either $B'=B$ or $B'$ on an independent set of copies use the local reading
$$
   F=R^{-3}\sum_{x\in\{0,\ldots,R-1\}^3}
                         B_x\sum_{\|z\|_\infty\le R} B'_{x+z}.
$$
Its support has radius $O(N^r)$ since $h<r$. Its sup norm is $O(R^3\log^2 N)=o(N^2)$ since $3r<2$. For $p_c$ the largest even integer at most $N^c$, [the local Fourier estimate](WILSON_REPLICA_MOMENTS.md#4-local-moments-for-the-quadratic-coefficient) gives $\|F\|_{p_c}\le N^{c+o(1)}$ on the reference. Indeed the cube indicator has Fourier coefficient sum $O(\log^3(2R))$ on the grid of side $8R$. Each normalized linear sum in that estimate has squared source norm $O(1)$ and maximum coefficient $O(R^{-3/2}\log N)$. Applying (2) at both signs of $\sqrt{2p_c}$ is valid since $c<3r$. The resulting $2p_c$-norm is $O(\sqrt{p_c})$, so Hölder suffices for each product.

### Filtered spatial averages

Take $H$ an integer comparable to $N^r$ exceeding ten times the support radius of $F$ plus ten. Let $W$ be any real gauge-invariant reading centered at time zero supported within radius $2H$, with sup norm at most $N^2$ and $p_c$-norm at most $N^{c+o(1)}$. Write $Y_0$ for its average over the $M_0=(N/16)^3$ spatial roots of a cube in the reference. Use $P_c=1-A_c$ of stride $8H$, order $q_c=200000p_c$ and nearest odd width $D_c$ to $N^{d_c}$. The support exponent after filtering is $h_c$.

In the $p_c$-th moment of $P_cY_0$ join labels within distance $2\lceil N^{r_c}\rceil$. Tuples with an isolated label contribute in absolute value at most $N^{-19p_c}$ after normalization by §2. Put $d_*=C N^{3r_c}$ for an upper bound on neighborhood size. For a tuple with no isolated label choose a rooted spanning tree per component. If there are $j$ roots then $j\le p_c/2$. A fixed rooted forest permits at most $M_0^j d_*^{p_c-j}$ placements.

* In the first row, parent lists with each root pointing to itself give at most $p_c^{p_c}$ forests. The fraction of tuples is at most $p_c^{p_c}(d_*/M_0)^{p_c/2}$.
* In the second row choose the $j$ roots first. At most $p_c^{p_c-j}$ parent choices remain. Even counting invalid lists in this upper bound, the fraction is at most
$$
   \sum_{j\le p_c/2}\binom{p_c}{j}(p_c d_*/M_0)^{p_c-j}
              \le 2^{p_c}(p_c d_*/M_0)^{p_c/2},
$$
since $c+3r_c<3$.

Hölder bounds each product by $\|P_cW\|_{p_c}^{p_c}$, with $\|P_cW\|_{p_c}\le C\log(2q_c)\|W\|_{p_c}$. Taking roots gives
$$
     \|P_cY_0\|_{p_c}\le N^{\kappa c-\frac32(1-r_c)+o(1)},\qquad
      \kappa=2\ \text{in the first row},\quad
      \kappa=3/2\ \text{in the second}.                            \tag{4}
$$

### Reflection with a threshold

Suppose $W$ is odd under reflection about its central time. Set $Y'_0=\tau_{8H}Y_0$ and $g_t(x)=\operatorname{sgn}(x)\mathbf1_{\{|x|>t\}}$ for $t\ge0$. Reflection about time $4H$ sends $g_t(Y_0)$ to $-g_t(Y'_0)$. Both supports fit on their respective sides, so the [reflection positivity argument](WILSON_LAYER_CONCENTRATION.md#3-recovering-a-first-difference-by-reflection) gives $\mathbb E g_t(Y_0)g_t(Y'_0)\le0$. The bounded threshold tests are measurable strip readings. Equivalently they are pointwise limits of bounded continuous odd functions of the two readings.

The pointwise inequality
$$
    \mathbf1_{\{|x|>3t\}}\le
           2\mathbf1_{\{|x-y|>2t\}}+g_t(x)g_t(y)
$$
holds because a negative product forces $|x-y|>2t$, whereas $|x|>3t$ and $|x-y|\le2t$ force a positive product. Taking expectations and integrating against $p_c t^{p_c-1}dt$ gives
$$
    \|Y_0\|_{p_c}\le \tfrac32\,2^{1/p_c}\|Y_0-Y'_0\|_{p_c}.
$$
Apply the difference on the right to $P_cY_0+A_cY_0$. Translation invariance bounds its norm by
$$
    2\|P_cY_0\|_{p_c}
             +C\log(2q_c)D_c^{-1}\|Y_0\|_{p_c}.
$$
The second term comes from adjacent variation at the stride $8H$. Its coefficient tends to zero since $d_c>0$. Thus $\|Y_0\|_{p_c}\le C\|P_cY_0\|_{p_c}$ for odd readings, with $C$ independent of $p_c$.

Write $F=F_{\rm even}+F_{\rm odd}$ under time reflection. Both $F_{\rm odd}$ and $\tau_H F_{\rm even}-\tau_{-H} F_{\rm even}$ are odd and satisfy the requirements on $W$. Apply (4) to each of these and use translations. A shift of the spatial average of $F$ by $2H$ costs at most $C N^{\kappa c-\frac32(1-r_c)+o(1)}$ in $p_c$-norm. Summing to the multiple of $2H$ nearest half the reference period costs $N^{-m+o(1)}$, where
$$
     m=\tfrac12+r-\tfrac32r_c-\kappa c
       =.0805\quad\text{or}\quad .0662 .
$$
Both exceed the respective $\theta$. Markov therefore bounds the probability of a difference greater than $N^{-\theta}$ by $\exp(-c_*N^c\log N)$. S1 at $N^\ell$ transfers this to independent copies with probability $O(e^{-c_*N^\ell})$ since $1.02\ell=.05865,.065484$ respectively, strictly below $c$. Both slabs fit since $H=o(n_0)$. When one copy exceeds a median by more than $N^{-\theta}$, the independent copy is at or below that median with probability at least $1/2$. Applying the same argument to the lower tail gives the claimed order for deviations of one box average from its median.

### Transfer of the spatial boxes

The folded neighborhood is the disjoint union of eight ordinary cubes centered at $x+\epsilon$, $\epsilon\in\{0,N\}^3$, because $2R<N$. Smoothing the root as in $F$ leaves each full spatial average unchanged. Tile those averages into boxes of side $N/16$. For $\epsilon=0$ each observed patch projects to width $N/16+O(N^r)<N/4$ or less on every axis. The [strip comparison](WILSON_LOOP_CONCENTRATION.md#3-from-increments-to-concentration) thus transfers its median bound from the reference by a bounded number of changes of length at fixed reference index.

For each nonzero $\epsilon$ choose an axis with $\epsilon_j=N$. The two patches fit in opposite strips of width $L=N/2$ on that axis. The [two-strip bound (6)](WILSON_REPLICA_MOMENTS.md#5-a-second-geometry-for-the-larger-range) bounds the joint probability of an exceptional event by
$$
    z(2L)^2 z(4L)^{-1}\Pr_{\rm separate}(E)^{1/2}.
$$
Here $z$ is the trace of the product transfer in Perron units along this axis. The prefactor is bounded by short pressure. The separate law has two independent rings of length $2L=N$ in this axis. Align the patches by translation on these independent rings. The single-box strip comparison then applies from the independent product reference to this geometry using the same width bound. The reference mean of this independent product reading is zero since each $B$ has mean zero. Integrating the tail with the sup bound puts its median within $O(N^{-\theta})$ of zero. These transfers, a union over a fixed number of boxes and translations, and recentering at the test expectation with the same sup bound prove (3).

## 4. Bounding the terms of degree three and higher

Take $|t|\le2N^\beta$. Set $u_x=t B_x/\sqrt S$, $u=\max |u_x|$, and $d_0=8(2R+1)^3$. In $\exp(z\sum_x u_x)$ retain the empty tuple and all ordered tuples with no isolated label in the folded graph. Call the result $J(z)$. The [finite component argument](WILSON_SEAM_FLUCTUATIONS.md#4-summing-the-configurations-with-no-isolated-label) supplies a logarithm zero at zero with $|\log J|\le CS/d_0$ for $|z|d_0u\le1/64$. This disk contains $|z|\le2$ eventually since $3r+\beta<3/2$. The case $u=0$ is immediate. There is no linear term. The quadratic term is $z^2t^2 C_G/2$.

For the first row, Cauchy's coefficient bound and a geometric sum from degree three give, uniformly for $|z|\le2$,
$$
    |\log J(z)-z^2t^2 C_G/2|
       \le CSd_0^2u^3\le N^{-3/2+6r+3\beta+o(1)}
                         =N^{-.0075+o(1)}.                         \tag{5}
$$

For the second row the crude cubic estimate grows. We estimate the cubic coefficient on a high probability event, keeping a deterministic bound from degree four on. For ordered sites $i,j$ put
$$
 L_{ij}=
 \begin{cases}
   \mathcal N[i]\cup\mathcal N[j]& j\in\mathcal N[i],\\
   \mathcal N[i]\cap\mathcal N[j]& j\notin\mathcal N[i].
 \end{cases}
$$
Three labels have no isolated label exactly when the third site belongs to $L_{ij}$. This includes repeated sites. Since $J$ has no linear term, the cubic coefficient of $\log J$ is
$$
     \frac{t^3}{6S^{3/2}}\sum_{i,j} B_iB_j \sum_{k\in L_{ij}} B_k.  \tag{6}
$$
For fixed $i$, only $O(R^3)$ choices of $j$ contribute because a nonempty $L_{ij}$ forces folded distance at most $2R$. Also $|L_{ij}|\le2d_0$.

For $V_{ij}=R^{-3/2}\sum_{k\in L_{ij}} B_k$ the coefficient square sum in (2) is $O(1)$ by the filter bound and distinct time shifts. At $s=N^{\ell/2}$ the maximum coefficient for $sV_{ij}$ is $O(N^{\ell/2}R^{-3/2}\log N)=o(1)$ since $\ell<3r$. Use (2) for both signs and the exponential Markov inequality at this $s$. For large fixed $C$,
$$
   \Pr\left(\max_{i,j}|V_{ij}|>C N^{\ell/2}\right)
                      \le C e^{-c_* N^\ell}
$$
by a union over at most $S^2$ pairs. Off this event the absolute value of (6) is at most
$$
     N^{-3/2+(9/2)r+3\beta+\ell/2+o(1)}=N^{-.192+o(1)}
$$
using the sup bound on $B_iB_j$. Cauchy's estimate on the same disk as in (5) bounds the tail from degree four on $|z|\le2$ by
$$
     CSd_0^3u^4\le N^{-3+9r+4\beta+o(1)}=N^{-.5122+o(1)} .
$$
Thus the second row has the bound in (5) with decay power $.192$ outside one extra exceptional event of the same order as in (3).

## 5. Restoring the exponential and the fourth trace

By (2), for $|s|\le N^{.1}$,
$$
    \log\mathbb E e^{sY}\le C+C s^2,\qquad
    \log\mathbb E e^{sU}\le C+C s^2/D .
$$
All individual coefficients are small by the factor $S^{-1/2}$ and the squared sums follow from the filters. The two signs at $1$ for $Y,Z_G$ and at $\sqrt D$ for $U$ give $\mathbb E Y^2+\mathbb E Z_G^2=O(1)$ and $\mathbb E U^2=O(D^{-1})$. Dropping nonneighbors by §2 and using Cauchy–Schwarz yields
$$
    \mathbb E C_G=\mathbb E Y^2+O(SN^{-19p})
                 =\mathbb E Z_G^2+O(N^{-d/2}).
$$

At $|t|\le2N^\beta$ truncate the ordinary exponential $e^{ztY}$ at degree $p$ and evaluate at $z=1$. Its absolute tail in expectation is at most $2^{-p}\mathbb E e^{2|tY|}\le e^{-c_*p}$ as $2\beta<a$. Replacing the expected truncation by that of $J$ costs at most $N^{-15p}$ by §2, counting $S^j$ tuples with weight $(|t|/\sqrt S)^j/j!$ in degree $j\le p$. The truncated $J$ is bounded everywhere by $\exp(Cp\log N)$ in absolute value. Since $a<\ell$, the exceptional sets of §§3–4 contribute at most $C e^{-c_*N^\ell}$ to this truncation. On the remaining event $C_G=O(1)$, so §4 gives $|J(z)|\le \exp(C(1+N^{2\beta}))$ on $|z|=2$. Cauchy's bound restores $J(1)$ there at cost $O(2^{-p}\exp(C(1+N^{2\beta})))$. Thus we only restore the full series on the good event.

On that event $J(1)>0$ by reality and absence of zeros from zero to one. Its logarithm differs from $t^2\mathbb E Z_G^2/2$ by
$$
    O(N^{2\beta-\theta}+N^{2\beta-d/2}+N^{-\xi+o(1)}),
            \qquad \xi=.0075\ \text{or}\ .192 .
$$
The leading exponential is at least one, so the same logarithmic error holds for $\mathbb E e^{tY}$. For $|t|\le N^\beta$ restore $Z_G=Y+U$ by [two-sided Hölder (11)](WILSON_SEAM_FLUCTUATIONS.md#6-restoring-the-original-readings-and-the-physical-test) with $\eta=N^{-d/2}$. The $U$ arguments have magnitude at most $2N^{\beta+d/2}$ where $\beta+d/2=.08625,.09675<.1$. The additional cost is $O(\eta(1+t^2)+t^2/(D\eta))$. The gains $\theta-2\beta$ are $.003,.001$, and $d/2-2\beta=.00075$ in both rows. This proves
$$
     \log\mathbb E e^{tZ_G}
              =t^2\mathbb E Z_G^2/2+O(N^{-.00075+o(1)}).
$$

Finally [the cancellation and block calculation](WILSON_REPLICA_MOMENTS.md#6-cancellation-and-the-operator-estimate) applies. The single-slice source bound gives $\|\mathbb E XX^\top\|_{\rm op}+\|\mathbb E X\|_2^2=O(1)$ by a fixed small source in each unit direction. Cross terms between distinct edges therefore cost $O(1/S)$ each in the cycle second moment. Subtracting four single-edge logarithms leaves $\log\operatorname{Tr}K_t^4=O(N^{-.00075+o(1)}+t^2/S)$. The constant entry of $K_t$ is one. Squaring in blocks about the constants gives $\delta=\operatorname{Tr}K_t^4-1\ge0$ and $\|K_t-\Pi\|_{\rm op}\le\sqrt{\delta/2}+\delta^{1/4}$. This proves (1).

For the [pair comparison](WILSON_REPLICA_BALANCE.md#1-a-stability-statement-for-prescribed-marginals), (2) at $2t$ on the single edge gives $\log M(2t)\le C+C t^2$. Jensen gives $\log M(t)\ge t\mathbb E Z_{12}\ge-C|t|$. Thus $\log\int K_t^2\,d\mu_N^{\otimes2}\le C(1+t^2)$ throughout the stated ranges, including the upper endpoints.

## 6. Verification

~~~sh
python3 -B -W error scripts/check_wilson_replica_extension.py | diff -u data/wilson_replica_extension.json -
~~~

The script checks the exponents in rational arithmetic, the positive time displacements, the reflection inequality, two forest counts on small circles and the cubic identity on every undirected graph through five vertices. The transfer bounds, concentration and limit arguments are written proofs subject to the inputs in §1.
