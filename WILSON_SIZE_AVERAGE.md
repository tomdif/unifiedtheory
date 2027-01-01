# A size average of ordinary opposite-step plaquette covariances

[Response and disjoint bands](WILSON_PURITY_RESPONSE.md) · [Finite amplification](WILSON_FINITE_ENTROPY.md) · [Checks](scripts/wilson_size_average.py) · [Record](data/wilson_size_average.json) · [Lean](UnifiedTheory/Audit/WilsonSizeAverage.lean) · [Fixed window](WILSON_RESPONSE_WINDOW.md)

The test here uses one ordinary periodic geometry per even size. There is no partition ratio to measure, no coupling at which a specified purity must first be reached and no maximum over shapes. A weighted harmonic mean allows large responses at some sizes. The required estimate on the Wilson sequence is open.

## 1. Statement

Use the four-dimensional isotropic $SU(2)$ Wilson measure, probability Haar, all sectors and a common coefficient $\beta$ multiplying the real quaternion part per plaquette. For even size $m\ge 8$ use time $m$ and spatial cube $(2m)^3$. Let $M_i$ be the sum of temporal real plaquettes at step $i$ plus half the spatial sums on its two ends. Define
$$
 C_m(\beta)=\operatorname{Cov}_{m,\beta}(M_0,M_{m/2}),\quad
 A_m(b)=m^2\int_0^b C_m(\beta)\,d\beta,\qquad
 d_m=\log((m+2)/m).
$$
The covariance is nonnegative. One may replace it by the [strictly smaller three-shift bound](WILSON_SCORE_TRANSPORT.md#1-a-strict-wilson-subtraction), or by the exact [equal-energy component](WILSON_PURITY_RESPONSE.md#6-a-cumulative-alternative-and-a-necessary-spectral-signal). All logarithms are natural. Indices in sums are even.

Take the actual coefficient $b=b_{\rm ref}(D)$ at $D$ ticks per physical unit. Assume $\limsup b/\log D\le\xi=11/(3\pi^2)$, as under [J2–J3](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/calendar.md#1-histories-and-the-extra-inputs). For any one fixed $K>0$ let $N$ be the first even integer at or above $KD$. A sufficient estimate is
$$
 \boxed{\displaystyle
  \limsup_{D\to\infty}\frac1{\log N}
           \sum_{8\le m<N} d_m A_m(b_{\rm ref}(D))\le 0.0981 .}   \tag{1}
$$
In fact for any fixed $L>0$ the following weaker type of estimate suffices,
$$
 \boxed{\displaystyle
  \liminf_{D\to\infty}\frac1{\log N}
    \sum_{8\le m<N}d_m\min\{L,1/A_m(b_{\rm ref}(D))\}
              \ \ge\ 1/0.0981 .}                                \tag{2}
$$
Set the minimum to $L$ if $A_m=0$. One may take $L=21$ in deducing (2) from (1). Indeed $\min(L,1/a)\ge 2/T-a/T^2$ for $a\ge0$ when $L\ge2/T$, with $T=0.0981$. Any fixed lower cutoff on the sizes in (2) gives the same limit inferior. Both estimates allow replacing $b_{\rm ref}(D)$ in the integrals by any larger endpoint, even infinity.

Under either estimate, for all sufficiently fine cutoffs and all spatial cubes of integer side $l\ge2N$, the lattice gap and the signed spectral mass of a real slab reading $|F|\le1$ of width $w$ satisfy
$$
 \boxed{\gamma(l)\ge \frac{3}{80N},\qquad
 \nu_{F-\mathbb E_l F}((-\infty,3/(80N)))\le
       4e^{-3(l-2w)/(80N)},\qquad 0\le 2w<l .}                   \tag{3}
$$
Under the [common-parameter, ordered-limit, field approximation and reconstruction hypotheses](WILSON_ENTROPY_SEED.md#8-applying-the-criterion) this gives the physical floor $3/(80K)$. These are implications. No smallness assumption in (1) or (2) is established by the finite checks.

## 2. A uniform range of threshold values

On the same box with time $m$ or $2m$ put $R_m=2\log Z_m-\log Z_{2m}$. Recall [the response estimate](WILSON_PURITY_RESPONSE.md#1-the-single-clock-inequality)
$$
 |R'_m|\le \chi(R_m)m\sqrt{C_m},\qquad
 \chi(r)^2=4(e^{r/2}-1),\qquad R_m(0)=0.                          \tag{4}
$$
Write $Y(x)=\log(1+e^{-x})$, $f(x)=1/(1+e^x)$, $H(x)=Y(x)+xf(x)$. Vary the threshold
$$
 r=G(x)=2Y(x/2)-Y(x),\qquad 7\le x\le36,
 \qquad a=G(36),\quad h=G(7).
$$
Use $s(r)=x f(x/2)-6Y(x/2)-4x f(x)$, a smooth function of $r$ on $[a,h]$ since $G'<0$. Section 4 checks $s>0$ there and $e^{-h}>0.94$.

Uniformly in $r\in[a,h]$, at each fixed coefficient the [spatial comparison](WILSON_PURITY_RESPONSE.md#3-enlarging-the-box-restores-a-margin) gives, for large even $m$,
$$
 R_m\le r\ \Longrightarrow\
 R_{m+2}\le r-d_m s(r)(1-O(1/m)).                                \tag{5}
$$
To verify uniformity let $\epsilon=2/m$, $v=1+\epsilon$, and choose a constant $D_0$ larger than $\max_{7\le x\le36}3(G(x)+H(x))/(-G'(x))$. This maximum is finite. Taylor's formula with $d=D_0\epsilon$ gives
$$
 v^3G(x)+(v^3-1)H(x-d)\le G(x-d)
$$
for all sufficiently large $m$, uniformly. The same four pressure comparisons as in the fixed-threshold proof then bound $R_{m+2}$ by
$$
 2v^3Y(vx/2)-v^4Y(x)+(v^4-1)H(x-d)
         =G(x)-\epsilon s(G(x))+O(\epsilon^2).
$$
All functions have bounded second derivatives on the compact neighborhood used. The positive minimum of $s$ and $d_m=\epsilon+O(\epsilon^2)$ prove (5). We do not use a Taylor expansion of any lattice correlation.

## 3. A finite inequality with bounded total error

Define
$$
 k(r)=s(r)/\chi(r)^2,\qquad
 J=\int_a^h k(r)\,dr,\qquad \phi(r)=s(r)k(r)\quad (a\le r\le h).
$$
Section 4 gives $J/\xi>0.0981$. For any fixed $L>0$, sufficiently large even $N$ and $b>0$ we claim the finite implication
$$
 \boxed{\displaystyle
 R_N(b)>h\ \Longrightarrow\
 J\sum_{8\le m<N}d_m\min\{L,1/A_m(b)\}\le b+C_L .}             \tag{6}
$$
Here $C_L$ is finite, independent of $N,b$. The proof does not give an optimized explicit starting index or error.

Fix a large even $m_0$, to be increased a finite number of times. Use a constant $c_1>2\max s$ and trim the lower endpoint by setting $a_m=a+c_1/m$. At each $\beta$ with $a_m<R_m<h$ take $r=R_m$ in (5). The interval
$$
   [R_m-d_m s(R_m)(1-c_2/m), R_m]
$$
lies in $[a,h]$ for a suitable common $c_2$ and lies above or touches $R_{m+2}$. All later sizes are at or below its lower endpoint by (5) applied at that endpoint. These intervals for different active sizes have disjoint interiors. Since $k$ is positive and smooth on $[a,h]$, the integral of $k$ over such an interval is at least $d_m(1-c/m)\phi(R_m)$ for some constant $c$. Indeed its minimum there differs from $k(R_m)$ by at most $\max|k'|\cdot 2\max s/m$, and $\min k>0$. Thus for each coefficient
$$
 \sum_{m_0\le m<N} d_m(1-c/m)\,
       {\bf1}_{a_m<R_m<h}\phi(R_m)\le J .                         \tag{7}
$$
Use zero for the summand outside the indicated range. Increase $c$ to also give $J_m:=\int_{a_m}^h k(r)dr\ge (1-c/m)J$ and choose $m_0$ with $c/m_0<1$.

If $R_N(b)>h$, (5) forces $R_m(b)>h$ for every even $m\in[m_0,N]$. Integrate the derivative of the primitive of $k$ clipped to $[a_m,h]$, from zero to $b$. With $B_m=\int_0^b{\bf1}_{a_m<R_m<h}\phi(R_m)d\beta$, (4) and Cauchy–Schwarz give
$$
 J_m=\int_{\{0<\beta<b:\ a_m<R_m<h\}} k(R_m) R_m'\,d\beta,
       \qquad J_m^2\le A_m(b) B_m .
$$
This uses $k^2\chi^2=\phi$. It gives $A_m>0$ on all these sizes. By (7),
$$
 J^2 \sum_{m_0\le m<N}d_m(1-c/m)^3\min\{L,1/A_m\}
 \le\sum_{m_0\le m<N}d_m(1-c/m)B_m\le bJ .
$$
The discarded cost in the first sum is at most $3Lc\sum_{m\ge m_0}d_m/m<\infty$. The cap bounds the contribution of the fixed prefix as well. This proves (6). Without the cap the preceding inequality with its unaltered weights still holds.

Since $\log N=\log D+O(1)$, (2) contradicts (6) along any sequence of failures. For all sufficiently fine cutoffs the purity is therefore at least $e^{-h}>0.94$. Use the row with $n_*=3500$ in [the finite amplification theorem](WILSON_FINITE_ENTROPY.md#1-statement) to obtain (3).

## 4. An elementary lower bound for the constant

Put $u=e^{-x/2}$, $t=-\log u$ and use $e^{-18}\le u\le e^{-7/2}<0.0302$. Then
$$
 \begin{aligned}
 s/(2u)&=t\left(\frac1{1+u}-\frac{4u}{1+u^2}\right)
                     -3\frac{\log(1+u)}u,\\
 J&=\int_{e^{-18}}^{e^{-7/2}}\frac{s}{2u}
       \frac{1-u}{2}\left(\frac1{\sqrt{1+u^2}}+\frac1{1+u}\right)du .
 \end{aligned}
$$
Indeed $r=2\log(1+u)-\log(1+u^2)$, so the change of variables follows by rationalizing $\chi^2$. The first factor $s/(2u)$ is bounded below by $tP(u)-Q(u)$ where
$$
 P(u)=1-5u+u^2-u^3,\qquad Q(u)=3-3u/2+u^2.
$$
Use the finite geometric series for $1/(1+u)$, $4u/(1+u^2)\le4u$ and the alternating series for $\log(1+u)$. The lower bound is at least $1/2-16u-u^2>0$. For the second factor use $1/\sqrt{1+u^2}\ge1-u^2/2$ and the same geometric series, obtaining the positive lower bound
$$
 B(u)=(1-u)(1-u/2+u^2/4-u^3/2).
$$
Thus $J\ge\int(tPB-QB)\,du$ over this interval. For a monomial $u^{i-1}$ the two primitives with and without $t$ are $u^i(t+1/i)/i$ and $u^i/i$. The [outward interval check](scripts/wilson_size_average.py) gives
$$
       0.09810652 < \xi^{-1}\int_{e^{-18}}^{e^{-7/2}}
                   (tP-Q)B\,du <0.09810653 .
$$
The proof uses the lower endpoint only. The same check gives $(1+e^{-7})/(1+e^{-7/2})^2>0.94$.

## 5. How strong an upper bound should one seek?

A strict improvement in the leading logarithmic coefficient has a strong consequence. Changing fixed $K$ in (2) affects its sum by $O(1)$ because of the cap. Thus (1) or (2) would actually give (3) for **every** fixed $K>0$. Applied to the same continuum fields at every $K$, this would exclude all finite positive energies. In particular, a nontrivial reconstructed theory with any finite positive energies must have a large response in this test, even if it has a mass gap. Using (1) as a necessary condition for a gap would be incorrect.

An estimate which can distinguish a fixed physical scale retains the bounded terms. For $N_K$ the next even size at or above $KD$ it suffices that
$$
 \lim_{K\to\infty}\liminf_{D\to\infty}
 \left[J\sum_{8\le m<N_K} d_m\min\{L,1/A_m(b_{\rm ref}(D))\}
                     -b_{\rm ref}(D)\right]=+\infty .             \tag{8}
$$
Choose one finite $K$ making the inner lower limit greater than $C_L$ and apply (6). This allows the leading terms to cancel, including any subleading drift of the actual coefficients. It still requires a sharp estimate. The same distinction applies to [the disjoint-band test](WILSON_PURITY_RESPONSE.md#7-disjoint-bands-and-an-integrated-upper-bound), whose integrand depends on the terminal size through the last included band.
