# How much of the Wilson doubling cost can be bounded after blocking?

22 December 2026 · [Starting inequality](WILSON_MK_INTERVAL.md#4-a-missing-comparison-involving-ordinary-integrals) · [Arb and integer replay](scripts/wilson_mk_comparison.py) · [Record](data/wilson_mk_comparison.json) · [Reverse inequalities](WILSON_MK_DIRECTION.md)

## 1. Bounds on the actual sequence of actions

Use the normalized $SU(2)$ weights $f_j$ of the [fourth-power and fourth-convolution recursion](WILSON_MK_INTERVAL.md), $n_j=40\cdot2^{11-j}$, and write
$$
 D_j=2\log Z_{f_j}(n_j/2;n_j,n_j,n_j)-\log Z_{f_j}(n_j;n_j,n_j,n_j).
$$
For each row below, simultaneously for every starting Wilson coefficient $0\le b\le B$, the analytic comparison and outward arithmetic give
$$
 \boxed{0\le D_j<10^{-p_j},\qquad
    \sum_{i=j}^{10}|D_i-D_{i+1}|<6.86\cdot10^{-23}.}                 \tag{1}
$$
An empty sum is zero. No conjectured comparison between the microscopic action and the result of blocking enters this estimate.

| $j$ | $B$ | $n_j$ | $p_j$ |
|---:|---:|---:|---:|
| 1 | 0.625 | 40960 | 2206 |
| 2 | 0.875 | 20480 | 1095 |
| 3 | 1.125 | 10240 | 540 |
| 4 | 1.375 | 5120 | 263 |
| 5 | 1.625 | 2560 | 125 |
| 6 | 1.875 | 1280 | 57 |
| 7 | 2.25 | 640 | 23 |
| 8 | 2.5 | 320 | 22 |
| 9 | 2.5 | 160 | 44 |
| 10 | 2.5 | 80 | 67 |
| 11 | 2.5 | 40 | 52 |

The unrounded bounds in the table sum to at most $34287/10^{27}$. Nonnegativity follows from the positive transfer. The triangle inequality gives (1). On the full interval through $2.5$ this proves an absolute error bound on the last **three** differences. Through $2.25$ it controls the last four. [The final two differences are strictly positive](WILSON_MK_DIRECTION.md) for $b>0$, so dropping them on grounds of monotonicity would have the wrong sign.

For the original problem, through $2.5$ one could spend $0.06501299$ on the first eight differences combined. Their sum is $D_0-D_8$. Proving this bound at the upper end of the interval is open. The last three differences are already too small to compensate a large positive error earlier.

## 2. A nonlinear plaquette estimate

On a unit quaternion write $x=\tau(U)\in[-1,1]$. Each weight under consideration is a positive central function. Write its expansion to degree two as
$$
    f(x)=1+a x+c(4x^2-1)+r(x),\qquad a,c\ge0 .
$$
Take $a\le u$, $c\le v$, $|a^2-8c|\le P$, $|r|\le R$ and $|r'|\le R_1$. Put $l=1-u-v-R>0$ and $e=R_1+uR$. For $Q(x)=\log f(x)-ax$,
$$
 fQ'=-(a^2-8c)x+ac(1-4x^2)+r'-ar .
$$
Consequently
$$
 \|Q'\|_\infty\le M=\frac{P+3uv+e}{l},\qquad
 \operatorname{osc}Q\le W=\frac{P/2+2uv+2e}{l}.                   \tag{2}
$$
For the second estimate integrate on any subinterval. The positive and negative parts of $x/f$ each have integral at most $1/(2l)$, and $\int_{-1}^1|1-4x^2|\,dx=2$.

**One changed staple.** In a one-link conditional each of at most six factors is of the form $f(x_i\cdot X)$, $|x_i|\le1$, $X\in S^3$. Vary one $x_i$ along a chord, parametrized by length with direction $v_0$. The derivative of the expectation of a chord-one-Lipschitz test $F$ is its covariance with
$$
     a(v_0\cdot X)+Q'(x_i\cdot X)(v_0\cdot X).
$$
Relative to the linear tilt with field $a\sum x_i$, the conditional density is at most $e^{6W}$. Hence its variances are bounded by $e^{6W}$ times the corresponding tilted variances, by using the tilted means as candidate centers.

For a tilt of length $H$ put $p=m(H)/H\le1/4$, with the continuous value at zero. The [chordal variance estimate](WILSON_STAR_GAP.md#2-a-variance-bound-for-the-linear-tilt) gives $\operatorname{Var}F\le p$ and $\operatorname{Var}(v_0\cdot X)\le p$ under the tilt. The three transverse second moments equal $p$, by radial differentiation of the partition function. The axial one is $1-3p\ge p$. By Cauchy–Schwarz and the triangle inequality in centered $L^2$, the derivative in absolute value is at most
$$
 e^{6W}\big(up+M\sqrt{p(1-3p)}\big)
 \le g:=\frac{e^{6W}}4\big(\max(u,M)+M\big).                       \tag{3}
$$
Indeed $\sqrt{p(1-3p)}\le1/2-p$ by squaring. Maximizing the remaining affine expression over $[0,1/4]$ gives (3), as [checked in Lean](UnifiedTheory/Audit/WilsonMkStrong.lean). Integration along the chord gives a link influence bound. This derivation allows the six staples to point in completely different directions.

**Control of the character tail in a derivative.** For $d_k=k+1$, $\chi_k(\cos\theta)$ is the sum of exponentials with frequencies $-k,-k+2,\ldots,k$. By pairing opposite frequencies and using $|\sin(m\theta)|\le |m|\sin\theta$ on $[0,\pi]$, one obtains $|\chi_k'|\le d_k k(k+2)/3$, including the endpoints by continuity. The tail after convolution in the [interval replay](WILSON_MK_INTERVAL.md#2-enclosing-all-modes-on-each-interval) is bounded by $E=H_*^4/(N+2)^6$ where $H_*$ bounds the input tail in character norm. The same sum weighted by $k(k+2)/3$ is at most $(N+2)^2 E/3$, since $k(k+2)<d_k^2$ and $d_k\ge N+2$ for $k>N$. This uses the specific fourth-convolution estimate. A small uniform remainder by itself would give no such derivative estimate. The replay keeps the polynomial correlation in $a^2-8c$ before taking absolute values.

## 3. A finite bound at a pinned cut

In this section let $n=n_j=4s$ with time period $2s$ and spatial side $n$. Write $X,Y$ for the two opposite spatial cuts. Use the following choices of tube length $k$, influence ceiling, time exponent $\alpha$ and upper bound $\rho$ on the two weighted sums.

| Steps | $k$ | $g$ ceiling | $\alpha$ | $\rho$ |
|---|---:|---:|---:|---:|
| 1–7 | 32 | 0.1001 | 0.50 | 0.989 |
| 8 | 16 | 0.093 | 0.95 | 0.970 |
| 9 | single link | 0.0032 | 3 | 0.2 |
| 10 | single link | $10^{-7}$ | 8 | 0.001 |
| 11 | single link | $10^{-9}$ | 12 | 0.001 |

The [tube reduction and deletion bounds](WILSON_LINK_DIAMETER.md#2-one-tube-and-its-exterior) use only Haar invariance, the plaquette incidence graph and the one-staple comparison. The replay applies them with (3) to the nonlinear weights. The two signs and both types of target link give weighted sums at most $0.987989477$ and $0.968775201$ in the two tube rows, respectively. The single-link bound is $g(12+2\cosh\alpha+4\cosh(\alpha/2))$ by counting incident links. For a temporal target the smaller expression has multiplier $6+12\cosh(\alpha/2)$.

For completeness the fixed-cut comparison needs a refinement at the larger exponent. Put
$$
 w(t)=\sum_{l\in\mathbb Z}e^{-\alpha|t-s+2sl|},\qquad
 \mathcal N(F)=\sum_i w(t_i)c_i(F)
$$
using midpoint times and coordinate chord constants. Resample each tube once with its ordinary conditional law and once with all spatial links at time $s$ pinned as in [the fixed-cut argument](WILSON_CUT_INFORMATION.md#4-bounding-the-forcing-from-a-fixed-cut). A tube meets at most one pinned slice here. For a temporal tube use the same gauge change rooted at the pinned level and prescribe the six transverse legs there. Compare the other legs for two choices of these values. Use $2w(t_i)$ as the upper bound on the mean displacement of leg $i$. At a pinned leg this covers the diameter. At a free interior level the two neighboring time weights sum to $2\cosh(\alpha)$ times the current weight, since the level is an integer away from the pin. At the end there is only one neighboring level and an outward leg at distance $1/2$. The outward leg has six neighbors at distance $1/2$. Thus the exact requirement used here is
$$
  g\max\{4+2\cosh\alpha,\ 4+e^\alpha+e^{\alpha/2},\ 6e^{\alpha/2}\}<1.
$$
The single-leg coupling iteration then applies with these periodic weights. This avoids using $6g e^\alpha<1$ at step eight. A spatial tube touching the pin has all its links within half a tick of it. The diameter bound suffices there and for a pinned single-link update.

Let $T$ be the average resampling operator, $d$ the fraction of blocks containing any fixed link, $\mu$ the ordinary law and $\mu_y$ its law given $Y=y$. As in [the periodic weighted calculation](WILSON_CUT_INFORMATION.md#5-a-finite-wilson-estimate-using-the-star-contraction),
$$
 \mathcal N(TF)\le[1-d(1-\rho)]\mathcal N(F),\qquad
 |\mu_y(F-TF)|\le 2e^{\alpha/2}d\mathcal N(F).
$$
Taking the supremum over $\mathcal N(F)\le1$ gives $|(\mu_y-\mu)F|\le2e^{\alpha/2}\mathcal N(F)/(1-\rho)$. For the log conditional density of $X$ given $Y=y$ subtract the common spatial action at $X$. Its remaining coordinate constants are at most $2(u+M)$ because each spatial link meets two temporal plaquettes. On averaging, the left hand difference before taking absolute values is the sum of the mutual information and its reverse relative entropy. The [opposite-cut inequality](WILSON_CUT_INFORMATION.md#2-a-quadratic-penalty-on-the-actual-cut-distribution) in the unrestricted case gives
$$
 0\le D_j\le 2\log z_{f_j}(2s)\le 2I(X;Y)
      \le\frac{48(u+M)n^3 e^{-\alpha(s-1/2)}}{(1-\rho)(1-e^{-2\alpha s})}.
                                                                    \tag{4}
$$
Here $z$ is the trace in Perron units. This proves the estimate used for (1).

## 4. Where the entire comparison follows

For $0\le b\le0.422$ the original Wilson action already has a [direct information bound](WILSON_CUT_INFORMATION.md#5-a-finite-wilson-estimate-using-the-star-contraction) below $0.021$ at $n_0=81920$, sufficient by $D_0\le2I$. The [open-column method](WILSON_MK_COLUMN.md) establishes the comparison without path hypotheses through $0.4358$. For $0\le b\le0.814$ the [earlier clock calculation](WILSON_SWARM_BRIDGE.md#1-result-and-inputs) under its analytic inputs gives
$$
   D_0-D_{11}\le D_0\le2U(40960;n_0,n_0,n_0)\le2e^{-0.087\cdot40960}.
$$
Through $0.820$ the [additional path, feature and numerical hypotheses](WILSON_820_REPLAY.md) give the same conclusion with $0.06266975$ in the exponent. The [direct continuation](WILSON_MK_STRONG.md) with the same starting assumptions extends that rate through $0.8202$, and gives a rate of at least $0.01303046$ through $0.820263$. The [thermal refinement](WILSON_WINDOW_THERMAL.md) extends the latter rate through $0.82027$. These applications use independent estimates on the original lattice. For example at $b=0.85$ the table controls all costs beginning at $j=2$ but does not by itself control $D_0$ or $D_1$.

Run `python3 -B scripts/wilson_mk_comparison.py` from the repository root. The projected bounds use 160-bit Arb, integer subsolutions and supersolutions. The full record is unchanged with `--bits 256`. The nonlinear comparison and the pinned estimates are analytic arguments for review.
