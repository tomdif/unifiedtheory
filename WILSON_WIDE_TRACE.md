# The hot Wilson trace at arbitrary spatial aspect after a long run

25 December 2026 AST · Conditional proof for review · [Short-distance trace](WILSON_SYM27_REFINED_TRACE.md) · [Last steps](WILSON_SYM27_LAST_STEPS.md) · [Earlier bare result](WILSON_THERMAL_HALF.md) · [Count](WILSON_WIDE_COUNT.md)

## 1. A uniform estimate

Use the ordinary four-dimensional isotropic $SU(2)$ Wilson measure at coefficient $B$ multiplying the real quaternion part per face. In one fixed prescription use $b=b_k\to\infty$ at an arbitrary allowed depth $k$, with fixed finite penalty and fixed sufficiently high order. We assume the analytical estimates entering the [refined trace](WILSON_SYM27_REFINED_TRACE.md), in particular the marked integration, last-step reduction and the uniform estimates of the small-field charts. These are substantial hypotheses. The argument below extends the range in shape. It does not verify the whole upstream construction.

Let $s$ be a time period and $L$ a spatial side in original ticks. Put
$$
 a=\pi^2/15,\qquad H_b=\tfrac32\log b+\log\log b,\qquad
 r=L/s,\qquad T(r)=-6\sum_{j\in\mathbb Z^3\setminus\{0\}}
                                \log(1-e^{-2\pi |j|/r}) .
$$
Use natural logs. Write $f_B$ for the infinite-volume pressure per site, $p_{1,B}(s)$ for the corresponding pressure with time period $s$, and $z_L(s)=\operatorname{Tr}(K_L/\rho_L)^s$ for the positive transfer divided by its Perron eigenvalue on the cube of side $L$. Include all electric sectors. Take
$$
          s/2^k\asymp b^\omega,\qquad r\ge1                          \tag{1}
$$
with sufficiently small fixed $\omega>0$, allowing arbitrary fixed comparison constants. No divisibility condition is imposed on the integer periods. For some fixed $\delta>0$ as small as necessary we obtain the following two estimates.
$$
 \boxed{\begin{split}
   s^4[p_{1,B}(s)-f_B]&=a+O(b^{-3\delta}\log b),\\
   \log z_L(s)&=a r^3+O(r^3 b^{-3\delta}\log b)
                                     &&(r\ge b^\delta).
 \end{split}}                                                       \tag{2}
$$
Here and below a change by a fixed factor at the cutoff $b^\delta$ is allowed. At smaller aspects the nearly flat degrees of freedom can contribute more than the thermal term. We get
$$
 \boxed{\displaystyle
  \log z_L(s)=H_b+\tfrac92\log r-\log(2^{9/2}\sqrt\pi)+T(r)
                 +O\left(\frac{1+\log r}{\log b}\right)
                      \qquad(1\le r\le b^\delta).}                  \tag{3}
$$
Together, for **any** $r\to\infty$, these imply
$$
                 \log z_L(s)=H_b+(a+o(1))r^3 .                      \tag{4}
$$
For instance (4) still singles out the thermal coefficient when $r^3=o(\log b)$. For $r\ge b^\delta$ the extra $H_b$ fits in the absolute error in (2). We use the same $b$ for clocks $\tau s$ at any fixed positive $\tau$.

The [earlier bare thermal estimate](WILSON_THERMAL_HALF.md) has a larger range in powers of the **bare** coefficient when $k=0$. Formula (2) here allows $k$ to grow arbitrarily subject to the run conditions. In particular clocks can be exponentially large in $B$. All eigenvalues and pressures refer to the original lattice. Formula (2) gives the ultraviolet Stefan–Boltzmann coefficient, without sending the physical spatial box to infinity first. It gives no bound on how small the first nonzero energy may be.

## 2. The determinant for a short fourth side

For now put $N=L/2^k$, $d=s/2^k$ integral. We use $d\asymp b^\omega$, $d\le N\le C d b^\delta$. Use $\omega$ small enough for (5) of [the chart proof](WILSON_SYM27_REFINED_TRACE.md#2-the-action-entering-the-chart), with strict margins, and then $0<\delta<\omega/16$, reduced further below. Powers of $N+d$ and the inverse smallest nonzero frequency in that proof remain harmless. Indeed the period lengths at the terminal step are at most $C b^{2\omega}$, the shortest is at least $c b^\omega$, and any fixed power of $b^\delta$ needed below is absorbed by first reducing $\delta$. The regular reduction, gauge-coordinate bounds and Gaussian integration through (7) there apply with the same comparisons. In particular each nonzero component satisfies $|\phi_i|\le c_0 |p_i|$ for a fixed $c_0<1$ in the principal momentum interval, for the shifted frequencies $\phi_i=2\alpha_i/N_i$ of a charged sign. Here $N_i=N$ for the first three directions and $N_4=d$. Take $|\alpha_i|\le\pi/2+\eta$ on each of the central charts, with small fixed $\eta$.

Write $W=N^3d$. The smooth logarithmic multiplier $g$ of that proof contributes $W\bar g+O(Wd^{-6}+d^{-2})=W\bar g+O(r^3/d^2)$, also with a shift, by its summable Fourier estimate. We need an upper bound independent of $r$ on the remaining shifted determinant ratio **with the original zero momentum omitted**.

### A heat-kernel bound with the zero mode removed

Put $\lambda_j(p)=4\sum_{i=1}^j\sin^2(p_i/2)$. The log scalar ratio for one charged sign equals
$$
  \sum_{p\ne0}\log\frac{\lambda_4(p)}{\lambda_4(p+\phi)}
    =\int_0^\infty
       \left(\sum_{p\ne0}e^{-u\lambda_4(p+\phi)}
                     -\sum_{p\ne0}e^{-u\lambda_4(p)}\right)\frac{du}{u}.
                                                                    \tag{5}
$$
For a full grid in any subset of axes the heat sum is maximal at zero shift. This follows by expanding $\exp(u(e^{ip_i}+e^{-ip_i}))$ in its nonnegative Fourier coefficients, then summing on the grid. From zero to $d^2$ the integrand in parentheses is bounded above by $1-e^{-u\lambda_4(\phi)}\le C u/d^2$. Above $N^2$, the shifted sum with zero excluded is at most $C e^{-c u/N^2}$ by the principal frequency comparison, also for components which wrap across $\pi$.

In between, group the spatially nonzero momenta with the **whole** time grid. Replace the time heat sum by its unshifted value, bounded by a constant since $u\ge d^2$. The increase of the spatial sum with zero omitted is at most $C u/N^2$ as before. For spatial zero, the remaining time sum with temporal zero omitted is at most $C e^{-c u/d^2}$ by the shifted frequency bound. Thus the middle cost is at most
$$
              C\int_{d^2}^{N^2}(u/N^2+e^{-c u/d^2})\,du/u\le C .
$$
This proves an absolute upper bound in (5). Including both signs, the smooth factors and the bounded sinc factors, the density multiplier $D$ in (7) of the chart proof is at most $C$, independently of $r$.

### Near zero

We also need
$$
 D=1+O(r^3|\alpha|+r^3/d^2)\qquad(r^3|\alpha|\le c).                 \tag{6}
$$
Use the scalar time product of [§3.3 there](WILSON_SYM27_REFINED_TRACE.md#33-the-scalar-part-at-growing-aspect) with the same $h,\psi,\beta$ as there. The change in the vacuum log is $O(|\alpha|/r)$ by its (9). In the thermal factors with spatial index $j\ne0$, along the shift segment $d h(p+\psi)\ge c |j|/r$. The log derivatives in the shift angles sum in absolute value to at most
$$
                 C\sum_{j\ne0}(e^{c |j|/r}-1)^{-1}\le C' r^3 .
$$
This uses the bounded gradient of $h$, $d/N\le1$, and division at $|j|=r$ in the sum. For spatial zero the quotient with the original zero removed is $1+O(|\alpha|)$ after removing the vacuum factor, by expanding the two quadratic zeros as in (10) there. These bounds and the smooth error prove (6).

## 3. The radial interval and the common bulk term

Use the same 16 central charts. For their homogeneous columns $a_i$ set $A_i=W^{1/4}a_i/N_i$ and $R=|A|$. This has Jacobian one. The three spatial columns are $r^{-1/4}a_i$, the remaining one $r^{3/4}a_4$. Thus $R\le C r^{3/4}$ on the upper domain and $|\alpha|\le C r^{1/4} R$ for the commuting approximation obtained by projection. For $R\le c r^{-4}$ one can use a disjoint inner chart with the usual cross-product cutoff. On this ball (6) gives distortion $O(r^4 R+r^3/d^2)$.

Here are the details needed for uniform errors. For $Q=2\sum_{i<j}|A_i\times A_j|^2$ the homogeneous action is bounded above and below by constant multiples of $Q$ and is $Q(1+O(R))$ near zero by the same direct-link and path estimate as in [§4 of the chart proof](WILSON_SYM27_REFINED_TRACE.md#4-the-size-of-the-logarithmic-interval). Use the normal coordinates around rank one there, $A=t e v^t+Y$, with $Yv=Y^t e=0$. In the narrow cone the radial factor is $\tfrac12 t^5(1+O(|Y|/t))$, with angular surface measures on $S^2,S^3$. The normal Gaussian of dimension six integrates to $(\pi/(2bt^2))^3$. Thus the leading radial integral after taking out the angular factor and $b^{-3}$ is $dt/t$. The lower portion $t<b^{-1/4}$ and the complement of the cone are $O(b^{-3})$ by volume and $Q\gtrsim R^4$ on that complement. On $b^{-1/4}\le t\le c' r^{-4}$ the integrated error after removing $b^{-3}$ is at most a constant times
$$
   \int_{b^{-1/4}}^{c' r^{-4}}
        \left(r^4 t+r^3/d^2+b^{-c}+\frac1{\sqrt b\,t^2}
                  +\frac1{b t^4}\right)\frac{dt}{t}=O(1).
$$
We decrease $\delta$ so $4\delta<1/4$. The cross-product cutoff costs less than any inverse power by the strict chart margins. On the remaining interval up to $C r^{3/4}$ use the upper bound on $D$ and the Gaussian with a reduced constant. The log length of this part is $O(1+\log r)$. Consequently the factor in square brackets in (12) of the chart proof becomes
$$
                    \frac{\pi^6}{8}\log b+O(1+\log r).
$$
The lower estimate already follows by integrating through $c' r^{-4}$, with relative loss at most $16\log r/\log b+O(1/\log b)$. Use $\delta<1/64$ to take logs with a uniform margin.

Use the very same $p_*=p_*(B,k)$ as in [§5 there](WILSON_SYM27_REFINED_TRACE.md#5-a-common-bulk-term-rounding-and-the-perron-eigenvalue), and put $\Lambda=(3/\pi^2)\sum_{j\ne0}|j|^{-4}$ on the three-dimensional integer lattice. The unshifted scalar time product gives
$$
 \begin{split}
  \log Z_B(s,L,L,L)-p_*sL^3
   ={}&\Lambda/r+H_b+\tfrac92\log r-\log(2^{9/2}\sqrt\pi)+T(r)\\
     &\quad+O((1+\log r)/\log b).                                   \tag{7}
 \end{split}
$$
Indeed the spatial vacuum sum uses the symbol $h$ there with error $O(d/N^3)$. The thermal sum has error $O(r^3/d^2)$ since $|h(p)-|p||\le C|p|^3$, and
$$
    \frac{d}{N^3}\sum_{j\ne0}\frac{|j|^3}{e^{c|j|/r}-1}
                      \le C\frac{r^3}{d^2}
$$
with exponentially small cost for the omitted continuum tail. These powers give smaller errors. Rounding the original integer periods to both neighboring multiples of $2^k$ brackets their pressures by separate monotonicity. Subtract $p_*$ from all three pressures first. Since $T(r)+r|T'(r)|=O(1+r^3)$ for $r\ge1$, rounding costs $O((\log b+r^3)/d)$ in (7), within the error. Near $r=1$ one may enlarge the ranges by any fixed factor, using the bounded-aspect formula on the other side of one.

For the Perron normalization in (3), use the same spatial $N$ and a long terminal clock $d_*$ with $d_*/N\sim(\log b)^3$, and twice that clock. On these shapes the original long-clock proof gives
$$
       \log Z_B(s_*,L,L,L)-p_*s_* L^3
                      =\Lambda s_*/L+O(\log b)
$$
and the same at $2s_*$. To detail the applicability when $N$ can exceed $b^\omega$ by a factor $b^\delta$, the argument through (7) of that proof uses the same polynomial margins as in §2 above. Its smooth error is $O((\log b)^3/N^2)$, its shifted spatial estimate depends on $d_*/N$ and has constants independent of $N$, and the chart radial log length is $\tfrac14\log[b/(d_*/N)^3]+O(1)$. Rounding costs $O((\log b)^3/N)$ in the log. The upper and lower transfer secants at those clocks give
$$
        \log\rho_L=p_* L^3+\Lambda/L+O(1/(L\log^2 b)).
$$
Subtracting $s\log\rho_L$ from (7) proves (3).

## 4. Sending the other lengths to infinity without a chart there

Write $p(x_1,\ldots,x_4)$ for pressure per site with infinite arguments allowed. At integer periods it is nonincreasing separately by the positive transfer. The map $u\mapsto u p(u,Y)$ is convex on integer clocks at fixed other lengths $Y$ by the same transfer, and this persists on sending some of $Y$ to infinity by monotone limits. Hence
$$
           p(\infty,Y)\ge 2 p(2u,Y)-p(u,Y) .                        \tag{8}
$$
In fact the limit of secants from $u$ as the other endpoint increases is $p(\infty,Y)$. With $h_j(x)$ the pressure with $j$ equal lengths $x$ still to be sent to infinity, holding all indicated spectators fixed and the other lengths infinite, we get $h_{j-1}(x)\ge 2 h_j(2x)-h_j(x)$. Consequently
$$
       2^j h_j(2^j x)-(2^j-1)h_j(x)\le h_0\le h_j(x).               \tag{9}
$$
For example, iterate the first inequality using $h_{i-1}(x)\le h_i(x)$ to bound the subtracted terms.

The sum in §1 satisfies
$$
                 T(r)=a r^3-6\log r+C_T-\Lambda/r+O(r^{-2})          \tag{10}
$$
as $r\to\infty$. For a direct proof let $F(v)=2\pi |v|/(e^{2\pi |v|}-1)$, $F(0)=1$. Then $r T'(r)=6(\sum_{j\in\mathbb Z^3} F(j/r)-1)$. The normalized Fourier transform with phase $-2\pi i v\cdot y$ satisfies
$$
     \widehat F(0)=\pi^2/30,\qquad
     \widehat F(y)=\frac{1}{2\pi^2 |y|^4}+O(|y|^{-6})
                      \quad(|y|\ge1).
$$
For the first integral use $\int_0^\infty u^3/(e^u-1)\,du=\pi^4/15$. For the second use $2|y|^{-1}\int_0^\infty tF(t)\sin(2\pi |y| t)\,dt$. Its numerator function $tF(t)=t-\pi t^2+O(t^3)$ has second derivative $-2\pi$ at zero. Repeated integration by parts gives the stated expansion. Periodizing $F$ gives an absolutely convergent Fourier series, so $r T'(r)=3a r^3-6+\Lambda/r+O(r^{-3})$. Integrating proves (10), even with $O(r^{-3})$ remainder.

Take $x=\lceil b^\delta s\rceil$. For $y=x,2x,4x,8x$, (7) and (10) give
$$
          s^4[p(s,y,y,y)-p_*]=a+O(b^{-3\delta}\log b).
$$
By (9) with $j=3$ the same holds with the three spatial periods infinite, and by monotonicity at every spatial side $L\ge x$. For $y=x,2x,4x,8x,16x$ the same chart with all four periods $y$ gives $\log Z_B(y,y,y,y)-p_*y^4=O(\log b)$. This use has terminal spatial and temporal sides comparable to $b^{\omega+\delta}$ and is within the same margins. Thus
$$
            s^4 |f_B-p_*|=O(b^{-4\delta}\log b)
$$
by (9) with $j=4$, and the bound holds for $p(\infty,L,L,L)$ as well, $L\ge x$. Finally
$$
     \log z_L(s)=s L^3[p(s,L,L,L)-p(\infty,L,L,L)] .
$$
This proves (2). The extension to arbitrary spatial volume uses only separate positive transfers at the same fine coefficient. There is no application of a weak-field chart on an infinite spatial box.
## 5. An exponentially convergent check of the shape term

There is an exact version of (10). With $h=|j|$ in the sum one has
$$
 \begin{split}
 T(r)&=a r^3-6\log r+C_T-\Lambda/r\\
     &\quad+\sum_{j\ne0}\left[
       \frac{3r}{2h^2}\operatorname{csch}^2(\pi r h)
         +\frac{3}{2\pi h^3}(\coth(\pi r h)-1)\right].               \tag{11}
 \end{split}
$$
Indeed $\int_0^\infty \sin(yu)/(e^u-1)\,du=(\pi\coth(\pi y)-1/y)/2$ by expanding the denominator and using the partial fractions of the hyperbolic cotangent. Equivalently sum the Fourier coefficients of the periodized exponential $e^{-2\pi y|x|}$ at zero. Differentiating twice under the integral gives
$$
 \widehat F(y)=\frac{1}{2\pi^2|y|^4}
          -\frac{\pi}{2|y|}\operatorname{csch}^2(\pi|y|)\coth(\pi|y|).
$$
Consequently $r T'(r)=3a r^3-6+\Lambda/r-3\pi r^2\sum_{j\ne0} h^{-1}\operatorname{csch}^2(\pi r h)\coth(\pi r h)$. Integrate the last terms directly to get (11).

The [Arb replay](scripts/wilson_wide_trace.py) computes $\Lambda$ by the derivative and $C_T$ by (11) independently at $r=1,4/3,2,3,4$. The [enclosures](data/wilson_wide_trace.json) overlap with
$$
         \Lambda=5.02522146417649127032\ldots,\qquad
             C_T=4.36154006390455016566\ldots .
$$
In the direct sums use max-norm shells through $\lceil17r\rceil$, in the dual sums through 17. For a remaining shell of index $m$ the number of points is at most $26m^2$, $m\le h<2m$, and $q=e^{-2\pi h/r}$ or $e^{-2\pi r h}$ is below $1/2$. Use $-\log(1-q)\le2q$, $q/(1-q)\le2q$, $\operatorname{csch}^2 x=4e^{-2x}/(1-e^{-2x})^2$ and $\coth x-1=2e^{-2x}/(1-e^{-2x})$. These give the generous shell bounds $10^6m^3e^{-2\pi m/r}$ and $16\cdot10^6m^3 e^{-2\pi m}$ respectively for the sums and logarithmic derivatives in the program. The ratios of consecutive bounds are below $1/2$ over the remaining tails.

The [finite part of the zero-mode integral](WILSON_HOT_CONSTANT.md) sharpens (3) for growing $r$ and extends the [thermal fluctuation statement](WILSON_WIDE_COUNT.md#2-fluctuation-size) to the full power interval of that formula.

