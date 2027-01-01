# A fixed range of physical sizes and only the excess plaquette response

[Purity response](WILSON_PURITY_RESPONSE.md) · [Size average](WILSON_SIZE_AVERAGE.md) · [Finite amplification](WILSON_FINITE_ENTROPY.md) · [Interval checks](scripts/wilson_response_window.py) · [Record](data/wilson_response_window.json) · [Lean](UnifiedTheory/Audit/WilsonResponseWindow.lean) · [Single-link estimate](WILSON_LINK_INFLUENCE.md) · [Heat-bath bound](WILSON_HEAT_RESPONSE.md) · [Measured dilation](WILSON_DILATION_RESPONSE.md) · [Chordal comparison](WILSON_LINK_DIAMETER.md) · [Star comparison](WILSON_STAR_GAP.md)

One finite-width interval of offsets suffices. The test uses ordinary plaquette covariances on one shape, discards every value below a fixed threshold, and needs no measured purity or first crossing. It keeps the physical size dependence that can be lost in a leading logarithmic average. The required Wilson estimate at weak coupling remains open.

## 1. The upper bound to prove

Use the periodic, isotropic four-dimensional $SU(2)$ Wilson law with probability Haar, all sectors and common coefficient $\beta$ multiplying each real quaternion plaquette. On time $m$ and spatial cube $(2m)^3$ let
$$
 M_i=\sum_{p\ {\rm temporal\ at}\ i}\operatorname{Re}U_p
         +\tfrac12\sum_{p\ {\rm spatial\ at}\ i,i+1}\operatorname{Re}U_p,\qquad
 W_m(\beta)=m\sqrt{\operatorname{Cov}_{m,\beta}(M_0,M_{m/2})}.
$$
Here the temporal step is $i$ and each plaquette reading in the sums is its real part. Use $n_0\ge10000$ even, $n\ge n_0$ even, $m=n+2$, $d_n=\log(m/n)$, and a strictly increasing unbounded reference function $a$ such that
$$
              0<a(m)-a(n)\le c\,d_n,\qquad c=0.373 .
$$
Fix any $u_1>u_0\ge a(n_0)$. For each step let
$$
 \mathcal I_n=[a(n)-u_1,a(m)-u_0]\cap[0,\infty).
$$
For a row of the table use the threshold $k$ and constant $B_*$ in
$$
 \boxed{\displaystyle
    \sum_{n\ge n_0,\ n\ {\rm even}} d_n
       \int_{\mathcal I_n}\big(W_m(\beta)-k\big)_+\,d\beta
          \ \le\ B_*(u_1-u_0).}                                 \tag{1}
$$

| $k$ | $B_*$ | Angle interval $[q_0,q_1]$ | Parameter $x$ | Purity exceeds | Lattice rate $g$ |
|---:|---:|---|---|---:|---:|
| $0.35$ | $0.35$ | $[0.078,0.209]$ | $[9,13]$ | $0.97$ | $0.395$ |
| $0.40$ | $0.134$ | $[0.113,0.163]$ | $[10,11.5]$ | $0.98$ | $0.395$ |
| $0.41$ | $0.013$ | $[0.135,0.140]$ | $[10.6,10.8]$ | $0.99$ | $0.785$ |

The first two rows both use the $0.97$ amplification rate, which exceeds the available $0.98$ rate. One may use the [strictly smaller shifted covariance](WILSON_SCORE_TRANSPORT.md#1-a-strict-wilson-subtraction), the optimal time projection, or just the [equal-energy part](WILSON_PURITY_RESPONSE.md#6-a-cumulative-alternative-and-a-necessary-spectral-signal) in $W_m$. A further option is the positive derivative of the purity angle defined below.

**Finite conclusion.** Let $N>n_0$ be even, $b\ge0$ and $a(N)\ge b+u_1$. It is enough to verify (1) with $n<N$ and $\beta\le b$. On every spatial cube with integer side $l\ge2N$ at coefficient $b$, the gap and the signed low-energy weight of a real slab reading $|F|\le1$ of width $w$ obey
$$
 \boxed{\displaystyle
 \gamma(l)\ge g/N,\qquad
 \nu_{F-\mathbb E_l F}((-\infty,g/N))\le 4e^{-g(l-2w)/N},
                    \qquad 0\le2w<l .}                          \tag{2}
$$

**Physical conclusion.** Suppose the actual reference coefficient obeys $b_{\rm ref}(D)\le B+a(D)$ at $D$ ticks per physical unit. Assume $a(y)-a(x)\ge c_0\log(y/x)$ for large $y\ge x$ with $c_0>0$. Fix $K>1$ with $c_0\log K>B+u_1$. The first even $N\ge KD$ meets the finite requirement for all sufficiently fine cutoffs. Under the [common-parameter, ordered-limit and reconstruction hypotheses](WILSON_ENTROPY_SEED.md#8-applying-the-criterion) the resulting floor in physical units is at least $g/K$. We can take $a(z)=\xi\log z$ for the bounded-error schedule, in which case $\mathcal I_n$ samples $n e^{-\beta/\xi}$ between $e^{u_0/\xi}n/m$ and $e^{u_1/\xi}$. Here $\xi=11/(3\pi^2)<c$. Under just $\limsup b_{\rm ref}(D)/\log D\le\xi$ use the [sublinear correction](WILSON_PURITY_RESPONSE.md#6-a-cumulative-alternative-and-a-necessary-spectral-signal) and take $n_0$ large enough. The window then refers to this upper schedule. No bounded difference between the actual and nominal coefficients is presumed.

## 2. A uniform drop in the angle

For the same spatial side $2m$ write $Z_t$ for the partition integral with time $t$, and define
$$
 R_m=2\log Z_m-\log Z_{2m},\qquad
 \theta_m=2\arccos e^{-R_m/4}.
$$
By [the single-clock comparison](WILSON_PURITY_RESPONSE.md#1-the-single-clock-inequality), $\theta_m(0)=0$, $\theta_m$ is absolutely continuous on every compact coupling interval and $|\theta_m'|\le W_m$ almost everywhere. We need only $\theta_m'\le W_m$ with $W_m\ge0$.

For every $q\in[q_0,q_1]$ in a row and every common coefficient,
$$
 \boxed{\quad\theta_n\le q\quad\Longrightarrow\quad
                \theta_m\le q-w_n,\qquad w_n=kc\,d_n .\quad}      \tag{3}
$$
To prove this take $G(x)=2Y(x/2)-Y(x)$, $Y(x)=\log(1+e^{-x})$, $f(x)=(1+e^x)^{-1}$ and $H(x)=Y(x)+xf(x)$. There is a unique $x$ in the specified range with $2\arccos e^{-G(x)/4}=q$. Set $v_0=1+1/5000$ and $d_0=8/5000$. The [enlargement proof](WILSON_PURITY_RESPONSE.md#3-enlarging-the-box-restores-a-margin) applies uniformly provided
$$
 \begin{aligned}
  3v_0^2[G(x)+H(x-d_0)]&<8[f(x/2)-f(x-d_0)],\\
  x f(v_0x/2)+4Y(x)-6v_0^2Y(x/2)-4v_0^3H(x-d_0)
                &>2kc\sqrt{e^{G(x)/2}-1}.
 \end{aligned}
$$
The [interval calculation](scripts/wilson_response_window.py) verifies these on 8,000 closed subintervals in total, bounding each factor at its worst endpoint. It also checks the angle coverage, the purity columns and $q_1-q_0>cB_*$. The cost drop is at least the second left side times $2/n$. The angle as a function of cost is increasing and concave with derivative $1/(2\sqrt{e^{G(x)/2}-1})$ at the threshold. Since $2/n>d_n$, (3) follows.

## 3. Tracking an offset and integrating in the angle

Fix $q\in[q_0,q_1]$. Define $[z]_0^w=\min(w,\max(0,z))$ and put
$$
 Y_{N,q}(\beta)=a(n_0)+\sum_{n_0\le n<N}
    \frac{a(m)-a(n)}{w_n}\,[\theta_m(\beta)-q+w_n]_0^{w_n},
 \qquad X_{N,q}(\beta)=Y_{N,q}(\beta)-\beta .
$$
Every summand is absolutely continuous. At zero coupling $X_{N,q}=a(n_0)\le u_0$ since $w_n<q_0$. If $\theta_N(b)>q_1$, then by (3) all earlier angles at $b$ exceed $q$ and $X_{N,q}(b)=a(N)-b\ge u_1$.

At fixed coupling, at most one index is active, meaning $q-w_n<\theta_m<q$. Indeed (3) puts all later terms at zero, and its contrapositive puts all preceding terms at their upper endpoints. Therefore on an active step
$$
       a(n)\le Y_{N,q}\le a(m),\qquad
 X_{N,q}'=\frac{a(m)-a(n)}{w_n}\theta_m'-1
                         \le (W_m-k)/k
$$
almost everywhere. Where no index is active the derivative is $-1$ almost everywhere. The derivative of an absolutely continuous function is zero almost everywhere on any of its level sets, which handles band endpoints.

For an increase inside $u_0<X_{N,q}<u_1$ the active coefficient must belong to $\mathcal I_n$. Integrating the derivative of $[X_{N,q}-u_0]_0^{u_1-u_0}$, a failure $\theta_N(b)>q_1$ would therefore imply for every such $q$
$$
 u_1-u_0\le \sum_{n_0\le n<N}
     \int_{\mathcal I_n\cap[0,b]}{\bf1}_{\theta_m<q<\theta_m+w_n}
                 \frac{(W_m-k)_+}{k}\,d\beta .
$$
Integrate in $q$. Each indicator integrates to at most $w_n=kc d_n$. The result is
$$
 \boxed{\displaystyle
 \sum_{n_0\le n<N} d_n\int_{\mathcal I_n\cap[0,b]}(W_m-k)_+\,d\beta
       \ \ge\ \frac{q_1-q_0}{c}(u_1-u_0)>B_*(u_1-u_0).}          \tag{4}
$$
This contradicts (1), so $\theta_N(b)\le q_1$. The [threshold table for the finite gap](WILSON_FINITE_ENTROPY.md#1-statement) gives (2). No assumption about monotonicity of the response in the coupling enters the proof.

## 4. Consequences and outstanding estimate

Under the physical hypotheses, accumulation of positive energies at zero forces the lower bound in (4) for the infinite sum on **every** such window, including $[u_0,u_0+1]$ arbitrarily far out. The assertion holds even when $W_m$ retains only the equal-energy part. In particular the $0.40$ row requires a weighted integral exceeding $0.134$ on each unit window. The test distinguishes these windows from smaller physical sizes where a massive theory could also give large responses.

For example a sufficient estimate for any one row is, for some fixed $U$ and $\delta>0$,
$$
 \sup_{0\le\beta\le a(m)-U} (W_m(\beta)-k)_+
                        =O((\log m)^{-1-\delta}) .
$$
Indeed the coefficient intervals for $u_1=u_0+1$, $u_0\ge U$, have bounded length. Their first nonempty size tends to infinity with $u_0$. The weighted series is then bounded by a tail of $\sum 1/(n(\log n)^{1+\delta})$. This is one option, with no requirement that $W_m$ itself vanish.

For every tested size the [single-link comparison](WILSON_LINK_INFLUENCE.md) gives $W_m<0.000375$ through $\beta=0.130895$. Under the additional Gemini Route C assumptions it gives $W_m<10^{-93}$ through $0.819$ by the separate trace estimate. Both bounds give exactly zero contribution to (1) over their respective intervals. The same holds after the subtraction in §5 by the triangle inequality.

The original score contains every plaquette on a spatial slice. Neither the [low-coupling suppression](WILSON_LOCAL_SUPPRESSION.md#5-suppression-on-the-initial-coupling-interval) nor the strict subtraction at each positive coupling supplies (1) on a full window. The [16 Lean theorems](scripts/CheckWilsonResponseWindow.lean) cover the finite offset, active interval and integrated mass implications conditional on their inputs. The interval checks cover the numerical constants and include a nonmonotone control path. They do not estimate the Wilson response.

## 5. Removing a conditional interaction without changing the test

There is a Wilson-specific simplification of (1). Split the temporal plaquettes using the [Gaussian observation of the two cuts](WILSON_POSTERIOR_SCORE.md#1-the-conditional-interaction). The interaction left after projecting onto sums of functions of one end and the observation is represented by $B$ in that calculation. Use its averaging interval $T=1$. At $\beta>0$ let
$$
 r=\left\lceil\sqrt{2500m/\beta}\right\rceil,\qquad
 P=K/\rho,\qquad A=P\,U_{r-1}(P)/r,\qquad D=K'-\rho A B A .
$$
Here $\rho$ is the Perron eigenvalue, $U_{r-1}$ is the Chebyshev polynomial of the second kind, and $D$ denotes an insertion. Use $D=K'$ at zero. The [quadratic form and reflected norm estimates](WILSON_POSTERIOR_SCORE.md#3-reflected-norm-and-signed-response) give, independently of spatial volume,
$$
 m\sqrt{C_m^{=}(\rho A B A)}\ \le\
 m\sqrt{C_m(\rho A B A)} \le \frac{m}{2\beta r^2}\le 0.0002.
$$
Consequently $W_m^{D}=m\sqrt{C_m^{=}(D)}$ satisfies $\theta_m'\le W_m^D+0.0002$ almost everywhere. The same holds for the full reflected norm of $D$.

**All three rows hold unchanged with $W_m^D$ in (1).** Indeed the [uniform check](scripts/wilson_response_window.py) verifies the second bound of §2 even with $k'=k+0.0002$ on its right. Use $w_n=k' c d_n$ in (3) and the proof of §3. On an active interval,
$$
 X_{N,q}'\le\frac{W_m^D+0.0002}{k'}-1
                 =\frac{W_m^D-k}{k'} .
$$
Integrating the indicator over $q$ again cancels the denominator, giving (4) with the original $k$ and $W_m^D$.

As $m,\beta\to\infty$, $r^2/m\to0$. The filter transmits the interaction with factor $A(\lambda)^2\to1$ uniformly for bounded $-m\log\lambda$, by [the polynomial estimate](WILSON_POSTERIOR_SCORE.md#2-a-short-polynomial-filter). Thus the filtered interaction by itself cannot supply the required excess. This leaves the conditional means, the spatial score and the part of the interaction outside the filter. Controlling them on one window is still open.
