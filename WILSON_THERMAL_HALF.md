# A common pressure correction for the Wilson vacuum and thermal trace

Research proof for review, 24 December 2026 · [Cubic Gaussian integral](WILSON_THERMAL_CUBIC.md) · [Gauge volume and localization](WILSON_THERMAL_CHART.md) · [Elementary shorter argument](WILSON_SHORT_BOX_GAUSSIAN.md) · [Previous thermal estimate](WILSON_LARGE_VOLUME_THERMAL.md)

## 1. Result and scope

Consider the homogeneous four-dimensional SU(2) Wilson action $b\sum_p(1-\operatorname{Re}U_p)$ in unit quaternions, with normalized Haar and each kinetic factor divided by $z_b=\int e^{-b(1-\operatorname{Re}U)}dU$. On a periodic spatial cube of side $N$ put $V=N^3$. Write $\lambda_N$ for the top eigenvalue of the symmetric gauge-projected transfer $T$, $P=T/\lambda_N$ and $H_j=\operatorname{Tr}P^j$. The trace includes all sectors. Put $\ell=\log(2+b)$, and let a tilde allow fixed powers of $\ell$. For a sufficiently large fixed $K$ put $R=\lfloor\sqrt b/\ell^K\rfloor$. Use
$$
 \Lambda(p)=4\sum_i\sin^2(p_i/2),\qquad
 I=\int_{\mathbb T^4}\log\Lambda(p)\,dp,\qquad
 \omega(q)=2\operatorname{arsinh}(\sqrt{\Lambda(q)}/2)
$$
with normalized Haar on each frequency torus of period $2\pi$. The argument in this series of three notes gives, uniformly over all $N\ge R$,
$$
 \boxed{\begin{split}
  V^{-1}\log\lambda_N&=-3I+\mathcal C/b+\widetilde O(b^{-2}),\\
  \frac{m^3}{V}\log H_m&\longrightarrow\frac{\pi^2}{15}
       \qquad(m=b^{\gamma+o(1)},\ 0<\gamma<1/2),\\
  \log H_j&\le\widetilde O(V b^{-3/2})\qquad(j\ge R).
 \end{split}}                                                     \tag{1}
$$
Here $\mathcal C$ is defined by convergent integrals in §3. We use the same coefficient in the vacuum and the short periodic pressure. The preceding argument reached $\gamma<1/4$ with an order $1/b$ uncertainty in the pressure. The present estimate is still extensive. It does not separate the first excited eigenvalue from the vacuum.

We first remove the constant-field dependence from the upper bound. This cancellation matters even when each link log is small. The quadratic term in the **constant** mode, estimated absolutely, could be of order $W/b$ where $W$ is the spacetime volume.

## 2. Constant links and the flat determinant

Use the notation of [the chart](WILSON_THERMAL_CHART.md). Let $k=W-|\mathcal H|$ and write $a=(a_i)_{i=1}^4$. We claim the finite-grid identity
$$
 \begin{split}
 C_{\mathcal H}(a)&=C_{\mathcal H}(0)
             +\sum_i q_i |a_i|^2-2\sum_{i<j}|a_i\times a_j|^2,\\
 W q_i&=-k/3-4\sum_{p\in\mathcal H}\partial_i^2\log\Lambda(p).
 \end{split}                                                       \tag{2}
$$
Indeed $S_3(a+Y)$ has no terms with two or three $a$'s. The expectation of its square has only constant and quadratic terms. The only quartic in $a$ comes from $-S_4(a)$, using the imaginary commutator $2a_i\times a_j$ at order two. Reflections of individual axes kill mixed quadratic terms and odd terms, and common color rotations leave each diagonal quadratic invariant. It suffices to use $a$ supported on axis $i$.

For such an $a$, the reference connection $F_j=e^{t a_j}$ is flat. Work on the **high** real link and site spaces, with $t$ close to zero at this finite grid. Right trivialize link variations, so the variation from $a_j+sY_e$ at $s=0$, divided by $t$, is
$$
 \Theta_{t,j}Y_e=\int_0^1 \operatorname{Ad}(e^{u t a_j})Y_e\,du .
$$
Its determinant per link is $\operatorname{sinc}^2(t|a_j|)$. The site derivative in these coordinates is $d_t h(e)=\operatorname{Ad}(F_j)h_{x+j}-h_x$. The scaled quadratic action on the slice, as a quadratic form in $Y$, is exactly $\|D_t\Theta_t Y\|^2/2$. Here $D_t$ is the curl built from these commuting twisted differences. To verify this, expand the imaginary part of the face product to first order at the flat connection. Each variation is transported by the preceding path, giving the two covariant differences with opposite signs. The real action begins with half its squared norm.

Form the product of the absolute determinant of
$$
              (h,Y)\longmapsto d_t h+\Theta_t Y
$$
on high sites and the ordinary high transverse slice, and the Gaussian integral over that slice with the displayed quadratic action. Divide by the value at $t=0$ and call the ratio $D(t)$. At zero the determinant is nonzero, so this is regular in a neighborhood of zero. There are two ways to compute $[t^2]\log D(t)$.

* In log coordinates the determinant contains the projected gauge derivative from the chart. Its link density is only on high frequencies. Restoring the missing $k$ copies of the per-site differential would add $-k|a_i|^2/3$ to the quadratic coefficient. Thus the coefficient from the determinant as defined is $J_2(a)+k|a_i|^2/3$. The quadratic action in $Y$ has coefficients at orders one and two given by the parts of $S_3(a+Y)$ and $S_4(a+Y)$ of degree two in $Y$. The former has Gaussian mean zero. Gaussian differentiation at zero gives the negative expectation of the latter plus half the second moment of the former. This is legitimate for a finite nondegenerate quadratic form. The total is therefore $(W q_i+k/3)|a_i|^2$.
* Project $\Theta_t Y$ orthogonally off the image of $d_t$. Its resulting determinant cancels in the Gaussian change of variables because $D_t d_t=0$. For a momentum and a color eigenline of the commuting adjoints let $\lambda$ be the sum of squares of the twisted differences. On its transverse space the curl square equals $\lambda I$ by exterior algebra. The gauge volume contributes $\lambda^{1/2}$ and the three Gaussian directions $\lambda^{-3/2}$. These exponents use the full complexification of a real determinant, counting each momentum once. The three eigenvalues are $\Lambda(p)$ and $\Lambda(p\pm 2t|a_i|e_i)$. Consequently the coefficient is $-4|a_i|^2\sum_{\mathcal H}\partial_i^2\log\Lambda(p)$.

This proves (2). In particular the color-neutral constant contribution from the missing link differential has to be included even when only the zero momentum is omitted.

## 3. Matching the Gaussian coefficients

Let $C_*$ be the infinite-grid integral obtained by replacing the normalized momentum sums in $C_{\mathcal H}(0)$ by normalized torus integrals with the cutoff removed. More explicitly, use contractions of the following three terms per unit volume,
$$
 J_2(Y),\qquad -S_4(Y),\qquad S_3(Y)^2/2,                         \tag{3}
$$
with the local face formula of [the cubic estimate](WILSON_THERMAL_CUBIC.md#1-conventions-and-statement), the matrices in [the gauge chart (3)](WILSON_THERMAL_CHART.md#1-gauge-columns-and-the-volume-expansion) and the link propagator $(I-dd^*/\Lambda)/\Lambda$. For the trace terms cyclically combine the site inverse square roots with the gradients to give the symbol $d^*/\Lambda$ from links to sites. We set
$$
                    \mathcal C=9/8+C_* .
$$
Under the grid hypotheses of the chart,
$$
       |C_{\mathcal H}(0)-C_*|+\max_i |q_i|
                       \lesssim_{\sim} r^{-2}.                    \tag{4}
$$
Here are quadrature details including the singularities at coinciding momenta.

All entries are finite sums of smooth trigonometric factors times the indicated symbols. One link contraction has order at most $|p|^{-2}$, and the link-to-site symbol at most $|p|^{-1}$. Each derivative away from zero increases the inverse power by at most one. In a local quartic there are two contractions with independent momenta. The $\operatorname{tr}N$ term has one site symbol and one link contraction, with independent momenta. In $\operatorname{tr}M^2$ there are two site symbols at $p,q$ and one link contraction at $p-q$. In $S_3^2$ every contraction joins the two vertices by distinct colors, so translation summation leaves three link contractions at $p,q,-p-q$. Each description uses normalized sums after division by $W$. Thus the worst absolute majorant for a two-momentum expression is a constant times
$$
                |p|^{-2}|q|^{-2}|p+q|^{-2}
$$
up to reflections. These integrals exist. For instance, at fixed $p$ the convolution of the last two factors is $O(1+|\log|p||)$ by splitting at radius $2|p|$ around the two poles. At nonzero separation the rescaled near integral is finite and the outer annuli cost a bounded amount each.

Use centered rectangular momentum cells and a distance threshold $\delta=C\ell^4/r$ larger than ten times the maximum cell diameter in each argument. Cells with any singular argument within $\delta$ contribute $\widetilde O(r^{-2})$ to the integral by the preceding convolution estimate. Their discrete contribution has the same bound. Use $w=\mathbf1_{\mathcal H}/|p|$ as in the cubic estimate. At fixed argument the other two factors sum to at most the average of $w^4$ by Cauchy–Schwarz. The truncated average of $w^2$ up to $2\delta$ is $\widetilde O(r^{-2})$ by the dyadic count there. This argument also covers an absent factor by replacing it by one, with no cutoff on the absent line. On all other cells the cutoff is inactive and distances are comparable to distances at the center. The linear quadrature errors vanish by symmetry of each cell. Second derivatives cost at most the majorant times the sum of squared inverse distances. Their summed bound is polylogarithmic by again pairing the other two lines and using the fourth-power sum. Multiplication by the squared diameter proves the required error. Products with fewer lines have the same or better bound.

For (2), $\partial_i^2\log\Lambda$ satisfies the same order-two and derivative estimates. Its integral is zero by periodicity and excision of a ball of radius $s$ whose boundary contribution is $O(s^2)$. The one-momentum version of the preceding argument applies. Finally $k/W\le C\prod_j(1/r+1/n_j)\lesssim_{\sim}r^{-4}$. This proves (4). The negative constant-field quartic in (2) may be dropped for the upper estimate. The allowed log powers of $a$ in the chart are absorbed in (4).

## 4. Periodic pressure comparisons

For a four-torus define $p_{\boldsymbol n}=W^{-1}\log Z$. Combining (2)–(4) with (5) and (8) of the chart gives
$$
 \begin{split}
 p_{\boldsymbol n}&\le -3W^{-1}\log\det'\Delta+\mathcal C/b
       +\widetilde O(b^{-2}+1/(br^2))+O(\ell/W),\\
 p_{\boldsymbol n}&\ge -3W^{-1}\log\det'\Delta+\mathcal C/b
       -\widetilde O(b^{-2}+1/(br^2))-O(k\ell/W).
 \end{split}                                                       \tag{5}
$$
The upper line is for $\max n_i\le r$ and the lower line for at least three $n_i\ge r$. Both need $\min n_i\ge r/\ell^4$, $b^\eta\le r\le R$, and $W\le b^{20}$. The last errors have only a **single** log power.

Two comparisons handle the infinite spatial range of (1).

First the pressure decreases weakly in any one period at fixed other periods. It is the log of the corresponding Schatten norm of the fixed positive transfer divided by the transverse volume. The electric normalization is the same per site for every time direction. This gives upper bounds by reducing periods, with no divisibility or parity condition.

Second, for the lower bound divide each period exceeding $2b^4$ into integer intervals of lengths between $\lfloor b^4\rfloor$ and $2\lfloor b^4\rfloor$, allowing a rounding unit at the endpoint. For instance use $\lfloor n/\lfloor b^4\rfloor\rfloor$ nearly equal pieces. Regard the outgoing link variables at each site as those of its subbox with periodic identifications. Only $O(W/b^4)$ incident faces can change. Their prices differ by at most $2b$ each, and the Haar measures and numbers of kinetic normalizers are unchanged. Thus the full pressure is bounded below by the volume-weighted average of the subtorus pressures minus $O(b^{-3})$. Each subtorus has volume at most $b^{20}$, and the lower side conditions persist. This replacement is used only to control very long periods.

For the scalar determinant on any such subtorus we use either of
$$
 \log\det'\Delta\le W I+O(\log(2W)),\qquad
 \log\det'\Delta\le W I_m+O(\log(2W)),                              \tag{6}
$$
where the second retains a time period $m$ and
$$
 I_m=\int_{\mathbb T^3}\frac1m\sum_{j=0}^{m-1}
                        \log\Lambda(q,2\pi j/m)\,dq
     = I+\frac2m\int_{\mathbb T^3}\log(1-e^{-m\omega(q)})\,dq .
$$
Use the heat integral for $\log x$ with integrand $(e^{-t}-e^{-tx})/t$. The periodic heat trace is at least $W$ times the infinite return probability (or the spatially infinite return probability with periodic time), by periodizing the nonnegative kernel. Omitting the zero mode in the finite log determinant therefore gives an excess at most $(1-e^{-t})/t$ in the difference of integrands. Integrate up to $W^2$. Beyond this, the nonzero finite heat terms are favorable, while the reference return probability is $\le C t^{-3/2}$ by the three unrestricted directions. This proves (6). The formula for $I_m$ follows from the product over time frequencies.

For the upper tori we need the matching estimate on spatial cubes of side $r$ with $m\le r$,
$$
 \big|\log\det'\Delta-r^3m I_m\big|\le C(1+\log r).                \tag{7}
$$
One proof is to perform the time product, as in [the periodic sums](WILSON_LARGE_VOLUME_THERMAL.md#5-periodic-sums),
$$
 \log\det'\Delta=m\sum_q\omega(q)+
       2\sum_{q\ne0}\log(1-e^{-m\omega(q)})+2\log m.
$$
The normalized sum error of $\omega$ is $O(r^{-4})$ by a dyadic annulus decomposition at zero with derivatives $O_j(s^{1-j})$ at scale $s$. Five integrations by parts give Fourier decay $O((1+|l|)^{-4})$ and the grid retains only multiples of $r$. The thermal log has derivatives of order $j\ge1$ bounded by $C_j s^{-j}$ on the same annuli, uniformly in $m$, by the logarithmic behavior at zero and exponential decay beyond $ms=1$. Its magnitude is bounded by $C(1+|\log s|)$. Omit a smooth ball of radius comparable to $1/r$ at cost $O(1+\log r)$ in the unnormalized sum and integral. On each remaining smooth annulus four integrations by parts bound the normalized quadrature error by $C(1+\log r)s^3(rs)^{-4}$ after summing the nonzero grid multiples. Summing the annuli proves (7).

## 5. The clock range

For the vacuum, take time $t\ge R$, shrink all periods to $R$ for the upper bound, and use (5) and (7) with $r=m=R$. Since $|I_R-I|\le C R^{-4}$, the error is $\widetilde O(b^{-2})$. For the lower bound apply the subdivision above, (5) at $r=R$ and the first bound of (6). Each resulting $k/W\le C/R^4$. Thus for every $N,t\ge R$ the pressure is
$$
                 -3I+\mathcal C/b+\widetilde O(b^{-2}).            \tag{8}
$$
Let $t\to\infty$ to get the first line of (1). At $t=R$ subtract the vacuum and multiply by $RV$, then use monotonicity of $H_j$ by positivity and contraction, to obtain the third line.

For $m=b^{\gamma+o(1)}$, $0<\gamma<1/2$, set $r=\lceil m\ell^3\rceil\le R$. Keep time unchanged and shrink the spatial periods to $r$ in the upper bound. For the lower bound keep all spatial periods, subdividing only if necessary. Every resulting $k/W\le C/(m r^3)$ by the product count with the three spatial periods at least $r$. Use (5), (7) above and the second inequality of (6) below. After subtracting (8) at infinite time we obtain
$$
 \frac1V\log H_m=-6\int_{\mathbb T^3}\log(1-e^{-m\omega(q)})\,dq
           +\widetilde O(m/b^2+m/(br^2))+O(\ell/r^3).              \tag{9}
$$
Multiplying the error by $m^3$ gives $o(1)$, since $m^4/b^2$ and $m^2/b$ decay by fixed powers and $\ell m^3/r^3\le\ell^{-8}$. With $x=m q$, $m\omega(x/m)\to|x|$ and $\omega(q)\ge c|q|$. The limiting integral is
$$
 -6\int_{\mathbb R^3}\log(1-e^{-|x|})\frac{d^3x}{(2\pi)^3}
          =6\zeta(4)/\pi^2=\pi^2/15 .
$$
This proves (1). More generally (9) applies at any integer $m\le r\le R$, $m\ge r/\ell^4$, $r\ge b^\eta$ and $N\ge R$.

**Interpretation.** Under the separate hypotheses of [wall sampling](WILSON_WALL_SAMPLING.md) its log alphabet estimate can use $2t\ge R$ and gives $\widetilde O(V/b^{3/2})+O(\log\delta^{-1})$ bits. No statement here proves that the retained information decays at a fixed physical rate. Even one low excitation can be invisible at this accuracy.


## 6. Independent finite checks

The [binary64 replay](scripts/wilson_thermal_half.py) computes the flat coefficient from the compressed quadratic Hessian, the gauge columns and the link volume separately, before comparing it with (2). On $4^4$ and $5\times6\times7\times9$, including a test omitting 27 scalar modes, the largest absolute discrepancy per high momentum was below $4\cdot10^{-15}$. To see the scalar identity behind the test, set $s=\sin p_i$, $c=\cos p_i$, $a_0=2-2c$, $u=1/\Lambda(p)$. The two charged colors together, with the Haar term included, give
$$
 -\tfrac13+2(-a_0 u/3-(2su)^2/2)
 -\{12cu-(1/3+(4-a_0)u)(1-a_0 u)\}+24s^2u^2
      =-4(2cu-4s^2u^2).
$$
The braces arise from the second-order coefficient of the transverse Hessian trace for one charge. With phase $e^{ip_i}$, the first variation of $\Theta_t^*d_t$ along that axis for unit background is $\pm i(e^{ip_i}+1)$ of squared modulus $4-a_0$, and the axis projection has squared transverse length $1-a_0u$. The first Hessian variation restricted to the three transverse components is $\pm 4su I$.

For the coefficient at zero the replay uses periodic inverse Fourier transforms and Wick pairings in position space. In particular for signed entries $v_0,\ldots,v_3$ the cubic face term is the scalar triple product of
$v_0+v_3,v_1-v_3,v_2+v_3$. Its expectation paired with a second such triple is six times the determinant of their cross-covariances for one color. The quadratic gauge trace uses the link-to-endpoint-sum symbol $(1+e^{ip_i})\bar d_j/\Lambda$ at each insertion. Running with sizes 12, 16, 20, 24, 28, 32, 36 gives the following samples. Here $C_n$ omits zero momentum on the $n^4$ grid.

| $n$ | $C_n$ | $C_n/6$ | $9/8+C_n$ |
|---:|---:|---:|---:|
| 12 | 0.90808764608 | 0.15134794101 | 2.03308764608 |
| 20 | 0.90826650323 | 0.15137775054 | 2.03326650323 |
| 28 | 0.90828773668 | 0.15138128945 | 2.03328773668 |
| 36 | 0.90829270852 | 0.15138211809 | 2.03329270852 |

For a perturbative comparison only, the unnormalized pressure term $C_*/b$ corresponds formally to a mean plaquette action coefficient $C_*/6$ at order $b^{-2}$. Equation B.1 of [Fingberg, Heller and Karsch](https://noah.nrw/ubbihs/download/pdf/5114761#page=21) gives $12(0.0204277-1/128)=0.1513824$ in SU(2) at the precision printed. The sample agrees to the indicated accuracy at large size. A finite-difference check or a formal derivative of this asymptotic does not justify differentiating its remainder.

The [Lean checks](UnifiedTheory/Audit/WilsonThermalHalf.lean) cover finite algebra in the transport bound, normalization, flat coefficient and scale comparison. They do not certify the analytic estimates.

