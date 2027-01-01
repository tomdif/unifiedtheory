# Four simultaneous winding constraints and the short-time Wilson trace

Research draft · [Volume bounds](WILSON_LARGE_VOLUME_GAP.md) · [Numerical checks](scripts/wilson_large_volume.py) · [Earlier thermal calculation, §110](../yang_mills_mass_gap/circle/PROGRAM.md#110-what-the-wilson-thermal-trace-costs-the-return-comparison)

## 1. Claims for review

Use the ordinary homogeneous four-dimensional SU(2) Wilson action and probability Haar throughout. Each kinetic factor is divided by $z_b$ as in [the large-volume comparison](WILSON_LARGE_VOLUME_GAP.md). For an even spatial cube of side $N$ put $V=N^3$, $\ell=\log(2+b)$, $R=\lfloor\sqrt b/\ell^{40}\rfloor$. Let $\lambda_N$ be the vacuum eigenvalue, $P=T/\lambda_N$ and $H_m=\operatorname{Tr}P^m$. All sectors are included.

The following argument is conditional on the [companion rectangle estimate (R1)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/rectangles.md), the Wilson transfer identities there and the analytic calculations below. For $N\ge 2R$ it gives, uniformly with no upper restriction on $N$,
$$
 \begin{split}
 \log\lambda_N &=-3V I+\widetilde O(V/b),\\
 \frac{m^3}V\log H_m &\longrightarrow \frac{\pi^2}{15}
          \quad (m=b^{\gamma+o(1)},\quad 0<\gamma<1/4),\\
 \log H_j &\le \widetilde O(V b^{-3/4})
           \quad (j\ge 2\lceil b^{1/4}/2\rceil).
 \end{split}                                                       \tag{1}
$$
A tilde allows fixed powers of $\ell$. The constant $I$ is the average of $\log(4\sum_{i=1}^4\sin^2(p_i/2))$ on the frequency four-torus. The middle result concerns the full trace. The [companion counting note](WILSON_THERMAL_COUNT.md) treats restrictions to regular cuts and to the neutral scalar subspace. At $m\asymp b^{1/4}$ the last bound retains logarithmic losses. At the physical time even this estimate still grows proportionally to $V$.

[The earlier §110.1](../yang_mills_mass_gap/circle/PROGRAM.md#1101-a-lower-trace-on-the-cuts-used-in-the-gap-bound) obtained the coefficient on the shorter range $0<\gamma<1/11$, including a restricted trace there. The [periodic comparison, §8](../yang_mills_mass_gap/circle/plaquette_gap_20261211/periodic.md#8-thermal-trace) gave a $\widetilde O(V b^{-3/8})$ upper bound at large times. The key to improving the upper bounds is that one may impose **all four** small root holonomies at a polynomial cost on a smaller torus. This lets us keep periodic boundary conditions and use the identity as the reference in a Gaussian integral.

## 2. Four root loops

For a four-torus of periods $n_1,\ldots,n_4$ and $W=\prod_i n_i$, write $Z$ for the Wilson integral multiplied by $z_b^{-3W}$. It equals $\operatorname{Tr} T^m$ when the fourth period is $m$. In each direction choose the straight closed loop through one common vertex $o$. Write $E_i$ for the event that its holonomy has group distance at most $b^{-1/2}$ from the identity.

**Conditional pinning.** Suppose $M\ge0$ is any bounded gauge-invariant function of the links of the hyperplane through $o$ normal to direction $i$. Then in the homogeneous periodic measure
$$
                      \mathbb E[M\mathbf1_{E_i}]
                             \ge c b^{-3/2}\mathbb E M .           \tag{2}
$$
Use direction $i$ as time and fix temporal gauge except the closing links. Let $K$ be the symmetric unprojected transfer. It is positive semidefinite by the Gaussian factorization of the kinetic kernel and commutes with every spatial site rotation. Let $\Pi'$ project at all sites except $o$. Up to a constant, the unnormalized Haar density of the closing rotation $g$ at $o$ with insertion $M$ is
$$
                    F(g)=\operatorname{Tr}(M K^{n_i}\Pi' R_g).
$$
This is the [single-loop trace of §110.2](../yang_mills_mass_gap/circle/PROGRAM.md#1102-keeping-the-temporal-holonomy-in-the-upper-trace-estimate) with the extra multiplication operator on the reference cut. All other closing rotations have been integrated. The expression is nonnegative by the pointwise integral. Cyclicity and commutation with rotations let us replace $M K^{n_i}\Pi'$ inside the trace by the positive trace-class operator $\Pi' K^{n_i/2}M K^{n_i/2}\Pi'$. No commutation between $K$ and $M$ is required. The new operator commutes with the representation at $o$. Thus $F$ is a sum of characters with nonnegative coefficients, with absolute convergence bounded by its trace at identity.

For the ball $B$ of half the target radius, the convolution $\mathbf1_B*\mathbf1_{B^{-1}}/|B|$ is at most the target indicator and has nonnegative character coefficients. Its constant coefficient is $|B|\ge cb^{-3/2}$. Integrate against $F$ and retain just the trivial term. This proves (2). In particular the earlier root loop events in any ordering all lie on the next reference cut. Their product is a permitted $M$. Iterating yields
$$
                            \Pr(\cap_i E_i)\ge c^4 b^{-6}.         \tag{3}
$$
The loops share the root, and no independence of them is used.

## 3. Upper bound on a small periodic torus

Take all four periods even, between $s$ and $s\ell^4$, with $s$ growing at least as a fixed positive power of $b$ and $s\le 2 b^{1/4}$. We prove
$$
                    \log Z\le -3\log\det{}'\Delta_4+
                               O(W\ell^C/b+\ell),               \tag{4}
$$
where $\Delta_4$ is the scalar periodic Laplacian and the prime omits its constant.

All rectangles of side lengths up to the corresponding periods have chord at most $C\ell\sqrt{wd/b}$ except on a set of probability at most $b^{-9}$ by (R1) and a union bound. Split full periods into strictly shorter pieces and use chord subadditivity. Intersect with (3). It suffices to integrate the gauge saturation of this intersection at an extra $O(\ell)$ log cost.

**Small representative.** The [periodic interpolation](WILSON_PERIODIC_PRESSURE.md#2-a-gauge-near-a-constant-background) now uses the identity background. Set the same seed at every lift of the root in the fundamental box. On a top edge the transported slope is at most $b^{-1/2}/s$ by the corresponding $E_i$. Simultaneously bisect the four intervals at integer midpoints, interpolating transported corners and normalizing only at the fine level. Opposite faces agree. During this interpolation the ratio of largest to smallest nonempty side is $O(\ell^4)$, also once an axis reaches unit length. Each refinement therefore adds at most a fixed power of $\ell$ times $b^{-1/2}$ to the maximum transported slope, by the rectangle commutations and the parent weight cancellation in the companion appendix. In the comparison of all contributing paths with one common path, prepending the at most four full root loops costs $O(b^{-1/2})$. Sorting the rest costs $\widetilde O(s/\sqrt b)=o(1)$ by summing the square roots of the dyadic lengths. Normalization is safe. Thus the scaled logs are bounded by a fixed power of $\ell$.

**Co-closed chart.** Write $d$ for the periodic gradient, $D$ for the curl and $L=\max_i n_i$. Put $R_0=\Delta_4^+ d^*$ with the mean-zero inverse. Then $\|R_0\|_{\infty\to\infty}\le CL$ and $\|d R_0\|_{\infty\to\infty}\le C\log(2L)$ by integrating one and two heat differences, as in [the earlier shell pressure estimate](WILSON_SHELL_PRESSURE.md#1-periodic-gauge-and-high-gradients). For an unscaled log field $x$ of sup norm $r=\ell^C/\sqrt b$ solve
$h=-R_0(x+E(h))$
on mean-zero gauge logs, where the new field is $x+dh+E(h)$. In the norm $\max(\|h\|_\infty/L,\|dh\|_\infty/\log(2L))$, on a ball of radius $C' r$ the link error has Lipschitz constant $O(L r\log(2L))=o(1)$. This follows from vanishing of the shared-site derivative at zero link and zero difference. Consequently the tube is covered by gauges of $\exp(z/\sqrt b)$ with $d^*z=0$, $\|z\|_\infty\le\ell^{C'}$ for a fixed larger exponent. A constant rotation of $z$ allows the gauge at one root to be fixed.

Use the area formula for an upper bound from this covering chart. At zero, with $w=W$ sites, the factor before the kinetic normalization is
$$
               H^{-4w+w-1}(\det\Delta_{4,o})^{3/2},               \tag{5}
$$
where the subscript indicates the scalar rooted minor. The errors in its log are $\widetilde O(W/b)$, as follows. In link log coordinates the slice columns are the inclusion. Project the gauge columns onto its orthogonal complement. The infinitesimal constant rotations conjugate $z$ and lie in the co-closed slice, so the projected derivative annihilates the constants **exactly**. One can therefore use mean-zero columns in computing the determinant ratio to zero. The change from the rooted columns is the same fixed coordinate map at every $z$. Normalize the mean-zero columns by $\Delta_4^{-1/2}$. Each derivative row has a local perturbation of order $\ell^{C'}/\sqrt b$ before normalization with a skew-color first-order part and quadratic remainder. Its relative operator norm is $\widetilde O(L/\sqrt b)=o(1)$. Its squared Hilbert–Schmidt norm is $\widetilde O(W/b)$ by the bounded or polylogarithmic inverse diagonal, from the Fourier sum. The first trace vanishes by color skew, and the remainder trace is $\widetilde O(W/b)$ by Cauchy–Schwarz applied to the normalized quadratic remainder. The determinant series and the link Haar correction give the claimed error. This use of skew symmetry avoids an absolute $W/\sqrt b$ error.

**Remaining integral.** In the co-closed slice, write $z=l+Y$ with $l$ constant in spacetime and $Y$ mean zero. The ordinary quadratic form on $Y$ is the scalar Laplacian on three transverse directions per momentum and color. Taylor expansion on the tube gives
$$
 S_{\rm Wilson}=\tfrac12\|DY\|^2+
    b^{-1/2}\langle DY,C(l+Y,l+Y)\rangle+\widetilde O(W/b),
$$
where $C$ is the sum of signed ordered cross products at each face. The constant mode has 12 real coordinates, each at most $\sqrt W$ times a polylogarithm. Its integration costs $O(\ell)$ in log.

At fixed $l$ apply the [shell cancellation](WILSON_SHELL_ESTIMATE.md) to the centered transverse Gaussian. To make the variant explicit, use dyadic periodic Fourier boxes excluding just the zero mode. The transverse constraint is an orthogonal Fourier projection identical on each color. On a shell of radius $r'$ the Gaussian square root has norm $O(1/r')$ and the curl times that square root has norm $O(1)$. Each shell field and its curl on the tube are bounded respectively by $\ell^{C''}$ and $r'\ell^{C''}$ by the rectangular partial sum estimates applied to $Y$ itself. Clip these two quantities separately outside those bounds. Every increment with the lower shells fixed has zero mean by the independent color sign changes of this shell. The sum of clipped curls up to radius $r'$ is bounded by $C r'\ell^{C''}$. Thus the conditional Lipschitz cost with respect to unit Gaussians is $\widetilde O(\sqrt{W/b})$. Integrating largest radius first costs $\widetilde O(W/b)$ in log. The clip need not preserve transversality outside the tube, since only the polynomial in the exponent is extended. This argument has no linear background term.

The free Gaussian supplies $(2\pi)^{9(W-1)/2}(\det{}'\Delta_4)^{-9/2}$. Combine with (5), $\det\Delta_{4,o}=(\det{}'\Delta_4)/W$ and $z_b^{-3W}$. The remaining powers of $H,2\pi,W$ cost $O(\ell)$ in log. This proves (4).

## 4. Lower bound on the actual torus

Let the three spatial periods be $N\ge 2R$, the time period $t\ge2$ and $W=tV$. We need
$$
            \log Z\ge -3\log\det{}'\Delta_4
                       -\widetilde O(W/b+1)-C\log W               \tag{6}
$$
for short times and on taking $t\to\infty$ at fixed $N,b$. Here the $\log W$ term is shown separately since $N$ need not be polynomial in $b$.

Use a periodic version of [the pinned lower chart](WILSON_ADAPTIVE_CHART.md), with mean zero in the probabilistic sense and no prescribed endpoints. On the entire linear slice $\mathcal L=\ker d^*$ use precision $D^*D+\mu I$ with $\mu=b^{-1}$. Include the 12 constant field directions. At nonzero momentum this gives three transverse components per color. All coordinate variances are bounded. For nonzero spatial momentum bound them using $V^{-1}\sum_{p\ne0}\Lambda(p)^{-1}\le C$ by the three-dimensional sum. For spatial zero the crude upper bound $b/V$ suffices. Restrict all coordinates to absolute value at most $\ell$ at log cost $O(W e^{-c\ell^2})$ by the Gaussian rectangle inequality. The restricted field is symmetric in sign, and the added mass has favorable sign in a lower bound.

For clarity we specify the cells for this chart. Let $h=\lfloor b^{1/4}/\ell^4\rfloor$. When $t\ge h$, partition each period into lengths from $h$ to $2h$. When $t<h$, use the entire time path and spatial lengths from $a$ to $2a$, where $a=\lfloor(b/(t\ell^{16}))^{1/3}\rfloor$ up to choosing $a\ge t$ at rounding. Drop the closing edges only in the resistance estimate of a cell. There is room for these intervals since $N\ge2R$. Each cell has $O(b/\ell^{16})$ sites and there are $p=\widetilde O(W/b)$ cells. The resistance bound (5) of the adaptive chart holds in the thinner case too. At nonzero spatial frequency use the three-dimensional inverse sum and completeness in time. The zero-spatial contribution from nonconstant time modes is $O(t/a^3)$ by the time cosine sum. Thus the weight of each cell for uniform radii $C\ell/\sqrt b$ tends to zero.

Pin one gauge per cell. Take one such pin as the fixed root of the full site coordinates, with value zero. Integrate the other $p-1$ pin variables in unit cubes using harmonic extension to all unpinned sites. The previously proved injectivity, skew trace bound and determinant calculation apply with these toroidal gradients. Indeed pinning removes the constant site direction, (5)–(6) of the adaptive chart hold, and the unscaled reference gradient volume is $(\det\Delta_{4,o})^{3/2}$. The net Haar power after the kinetic normalizers is $H^{-p}$. All resulting log errors are $\widetilde O(W/b)$. In the action the cubic average vanishes by global sign reversal of both the centered Gaussian and the pin variables, the fourth-power remainder is $\widetilde O(W/b)$ and the added gradients have zero ordinary curl. Jensen gives the lower bound by the free integral up to these costs.

The nonzero Gaussian determinant is now
$\prod_{\nu>0}(\nu+\mu)^{-9/2}$ over scalar Laplacian eigenvalues, with a constant-mode factor $\mu^{-6}$. The log mass correction is at most
$$
 C\sum_{\nu>0}\log(1+\mu/\nu)
           \le C(W/b+t/\sqrt b).
$$
The spatially nonzero part uses $\log(1+x)\le x$ and the same three-dimensional sum. For spatial zero compare $\sum_{j\ge1}\log(1+C\mu t^2/j^2)$ with its decreasing integral. Here $t/\sqrt b\le W/b$ for large $b$. The Gaussian $2\pi$ powers cancel to a fixed power, and the rooted cofactor contributes $W^{-3/2}$ in addition to the determinant. This proves (6).

## 5. Periodic sums

Write $\omega(p)=2\operatorname{arsinh}(\sqrt{\Lambda(p)}/2)$, $\Lambda(p)=4\sum_{i=1}^3\sin^2(p_i/2)$. On a spatial cube of side $n$ and a time circle of length $t$, the free expression is
$$
 -3\log\det{}'\Delta_4
     =-3t\sum_p\omega(p)-6\sum_{p\ne0}\log(1-e^{-t\omega(p)})
                  -6\log t .                                     \tag{7}
$$
The time product at spatial zero is $t^2$ after omitting the constant mode. At every other momentum factor the symbol into the two conjugate linear factors in $e^{ip_4}$ and take the product over roots of unity. Integrating the same logarithm over the time frequency gives $I=\int\omega(p)\,d^3p/(2\pi)^3$.

We use the periodic sum error
$$
 \left|n^{-3}\sum_p\omega(p)-I\right|\le Cn^{-4}.                 \tag{8}
$$
Here is a proof that accounts for the conical singularity. Cut off smoothly near the origin, then decompose the singular neighborhood by smooth dyadic annuli of radius $r$. The order $j$ derivatives on such an annulus are $O_j(r^{1-j})$ by rescaling $\sqrt{\Lambda}$. Its Fourier coefficient at $l$ is bounded by $C r^4\min(1,(r|l|)^{-5})$ using five integrations by parts along a largest component. Summing gives $O((1+|l|)^{-4})$, also valid for the smooth remainder. These coefficients are absolutely summable in three dimensions. The grid average retains only the multiples of $n$, giving (8).

When $t\to\infty$ and $n/t\to\infty$ the second sum of (7), divided by $n^3/t^3$ with its factor $-6$, tends to
$$
 -6\int_{\mathbb R^3}\log(1-e^{-|x|})\frac{d^3x}{(2\pi)^3}
               =\frac{\pi^2}{15}.                                \tag{9}
$$
Use the mesh $2\pi t/n$ in $x=tp$. Away from zero the limit on compact sets is uniform. For the tails use $\omega(p)\ge c|p|$, giving an exponential majorant. The origin is omitted, and summing shells up to radius $\epsilon$ costs at most $C\epsilon^3(1+|\log\epsilon|)$ by the logarithmic bound near zero. Expanding $-\log(1-e^{-r})$ and using $\int_0^\infty r^2e^{-jr}\,dr=2/j^3$ gives $6\zeta(4)/\pi^2$. These estimates also bound the magnitude of the thermal sum by $C n^3/t^3$ when $n\ge t$.

## 6. Squeezing the vacuum and thermal trace

At fixed other periods the normalized pressure $W^{-1}\log Z$ decreases weakly when any period increases. In that direction $Z$ is the trace of a power of a fixed positive trace-class transfer. Use monotonicity of the $\ell^p$ norm of its eigenvalues. The electric normalization is the same per four-site in every direction. This comparison needs neither divisibility of the periods nor boundary deletion.

Set $s_0=2\lceil b^{1/4}/2\rceil$. For an upper bound on the vacuum pressure, shrink all periods to $s_0$ from the $N^3\times t$ torus for $t\ge s_0$. Apply (4), (7) and (8). The thermal sum is $O(1)$ there and the remaining zero-mode log is $O(\ell)$. On the lower side apply (6) directly to the larger torus. Let $t\to\infty$ at fixed $N,b$ and use (8) and $N^{-4}=\widetilde O(b^{-2})$. Positivity gives $\lim_{t\to\infty}t^{-1}\log Z=\log\lambda_N$. This proves the first line of (1).

For $m=b^{\gamma+o(1)}$ with $0<\gamma<1/4$, first take $m$ even. Shrink **only** the spatial periods to the even integer $n=2\lceil m\ell^3/2\rceil$. Here $N\ge n$ for large $b$. Apply (4) at time $m$ and (6) on the original torus. Subtract $m\log\lambda_N$ using the first line of (1). After dividing by $V/m^3$, the two bulk error bounds are $\widetilde O(m^4/b)=o(1)$. The explicit $O(\ell)$ log cost in (4) for restrictions, constant coordinates and cofactors becomes $O((m/n)^3\ell)=o(1)$. More precisely the proof of (4) gives $O(W\ell^C/b+\ell)$, since the tube changes cost $\widetilde O(W/b)$ and only the polynomial probability, determinant constants and 12 constant coordinates remain. The term $O(\log(mV))$ in (6) becomes $O(m^3\log(mV)/V)=o(1)$ uniformly over $N\ge 2R$. Equation (8) costs $O((m/n)^4)$ or less. The two thermal sums have the same limit by (9). Odd $m$ follow by monotonicity between adjacent even times since their ratio tends to one.

Finally take $m=s_0$ with the same spatial shrinkage. The estimates give $\log H_{s_0}\le\widetilde O(V b^{-3/4})$. Since $P$ is a positive contraction, the bound persists for $j\ge s_0$. This proves (1).

**Limit of this conclusion.** The result controls the **number** of contributing modes at short physical times. Even one very low neutral excitation can be invisible at this precision. The [neutral reduction](WILSON_NEUTRAL_EXTENSION.md) uses a heat-trace upper bound to control a finite approximation. A volume-independent separation of the first two eigenvalues would require a further argument.
