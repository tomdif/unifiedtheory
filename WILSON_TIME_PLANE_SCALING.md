# What the exact time-plane map does to the dispersion relation

26 December 2026 · Proof for review · [Ball arithmetic](scripts/wilson_time_plane_scaling.py) · [Enclosures](data/wilson_time_plane_scaling.json) · [Lean scalar checks](UnifiedTheory/Audit/WilsonTimePlaneScaling.lean)

## 1. An observable outside the fitted contraction estimate

[Route A, Hunt 1Q, §2.3](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1Q_REGPOLAR_UNIFICATION_AND_WALLB_244_BRIDGE.md) discusses a super-quadratic rotation estimate from [Route D's finite fits](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4L_BALABAN_1STEP_AF_AND_POLYMER_CONTRACTION.md). Here is a test on the **unprojected Gaussian map** with the same 79 paths. It resolves two different rates. It leaves the finite projected matrix calculations as questions about those matrices.

Let $J$ be the depth, $n=2^J$ and take the final spacing as one. Start from the ordinary Wilson quadratic form on the fine lattice. Work at infinite time and on periodic spatial slices or at fixed continuous momenta. Use any of the normalized radial rules in [the stationary computation](WILSON_RADIAL_DETERMINANT.md), all of which have the same linear observation and the same flat additive noise. Write $D_n(p)$ for the smallest temporal energy in final units coupled to spatial polarization 3 at $p=(p_1,p_2,0)\ne0$, $|p_i|<\pi$.

**Theorem.** For $0<P\le1$ set $p_A=(P,0,0)$ and $p_B=(3P/5,4P/5,0)$. These are simultaneous torus modes, for instance at $P=10\pi/L$ on any final spatial cube of side $L\ge32$. Then
$$
 \begin{split}
 D_n(p)&=2n\operatorname{arsinh}\sqrt{\sin^2(p_1/2n)+\sin^2(p_2/2n)},\\
 \frac1{65}
 &<\frac{n^2}{P^3}\big(D_n(p_B)-D_n(p_A)\big)<\frac1{44},\\
 \lim_{n\to\infty}\frac{n^2}{P^3}\big(D_n(p_B)-D_n(p_A)\big)
       &=\frac{12}{625}.                                             \tag{1}
 \end{split}
$$
The connected correlation of the gauge-invariant quadratic magnetic test in §3 has twice these individual energies, so its splitting has limit $24/625$ in the same normalization. This test uses **strictly positive time separations**. There is also a correction of order $1/n$ in the covariance at coincident times, which can be separated exactly.

Thus an upper bound with exponent strictly larger than 2 for all directional errors cannot follow from this blocking map even at tree level. The error in (1) still tends to zero. It poses no obstruction to rotation invariance of a limit. Neither the existence of a fully interacting limit nor the fate of this coefficient in that limit follows from (1).

## 2. The spatial aliases and the temporal spectrum

Use the convention of [the endpoint trace, §4](WILSON_RADIAL_DETERMINANT.md#4-computing-the-endpoint-trace). At coarse momentum $(q_0,p)$ the third spatial basis vector is transverse. Under every adjoint step, the endpoint connectors drop out, $k_3=\pi$ has zero weight, and the polarization remains the third. If $s(x)=\sin^2(x/2)$, the exact diagonal transverse covariance, per color in rescaled variables, has recursion
$$
 f_0(q_0,p)=\frac1{4(s(q_0)+s(p_1)+s(p_2))},\qquad
 f_{j+1}=\frac1{12}+\sum_k \frac14
                 (1-s(k_1))^2(1-s(k_2))^2 f_j(k),                   \tag{2}
$$
where $k_i=q_i/2+\pi\ell_i$, $\ell_i\in\{0,1\}$ for $i=0,1,2$, and $q_i=p_i$ in space. The fields are observations, with all finer levels marginalized. This is distinct from the [conditional fine field at a fixed observation](WILSON_SPATIAL_POLE.md).

Let $C_n(T,p)$ be the Fourier coefficient at integer time displacement $T$. For each spatial alias write $u_i=p_i+2\pi a_i$ with $u_i/n\in[-\pi,\pi)$ and $a_i$ integer. Define
$$
 W_n(u)=\prod_{i=1}^2\left(\frac{\sin(p_i/2)}{n\sin(u_i/(2n))}\right)^4,\quad
 R_n(u)^2=\sum_{i=1}^2 s(u_i/n),\quad E_n(u)=2\operatorname{arsinh}R_n(u).
$$
Use 1 for a removable quotient at zero. The $n^{-2}$ dyadic prefactor in the iterated weight is separate from $W_n$. The latter follows from $\prod_{j=1}^J\cos(v/2^j)=\sin v/(n\sin(v/n))$. The time aliases have no additional smoothing. Summing them and changing continuous time-frequency variables gives a factor $n$ and selects fine delay $nT$. The fine coefficient is $e^{-E_n |nT|}/(2\sinh E_n)$ by the one-dimensional difference equation. Hence
$$
 \boxed{\displaystyle
 C_n(T,p)=\mathbf1_{T=0} N_J(p)
       +\sum_u W_n(u)\frac{e^{-nE_n(u)|T|}}{2n\sinh E_n(u)} .}       \tag{3}
$$
Every pin innovation has a constant temporal Fourier multiplier in this channel, which explains the first term. For the others the principal alias has strictly positive weight and is the unique energy minimum, since each $|u_i|/n\le\pi$ and $|p_i|<\pi$. This proves the first line of (1). The conclusion uses the entire spatial alias sum. Approximating the action by a selected set of Wilson loops after each step can change the pole.

More generally, for an incoming isolated lowest branch with positive overlap, no lower branch at a competing alias and no temporal smearing of that spatial reading, a dyadic step takes its dispersion to $2D(p/2)$. The coefficient of each homogeneous degree-three term along a ray is therefore multiplied by $1/4$. This gives a direct functional of the exact dispersion against which to test any proposed irrelevant contraction rate.

## 3. A gauge-invariant test

Use a finite spatial period as in §1. At each site choose the positively oriented magnetic plaquette $(1,3)$. In the linear theory its Lie-algebra curl $F_{13}(p)$ is $(e^{ip_1}-1)A_3(p)$ at $p_3=0$. Define the centered reading
$$
             \mathcal O_p=\sum_{a=1}^3 |F^a_{13}(p)|^2
                      -\mathbb E\sum_{a=1}^3 |F^a_{13}(p)|^2 .
$$
Use unitary spatial Fourier transforms. The reading is invariant under infinitesimal gradient shifts and under global color rotations. It occurs as the quadratic term of an exactly gauge-invariant lattice reading. In the double spatial sum pair the imaginary plaquette at $x$ with that at $y$ transported along a fixed spatial path by the adjoint action and use the Fourier weights. At the flat point the transported product first appears in degree two, with the transport equal to identity. Pair the reverse paths for the conjugate weights.

For the two non-self-conjugate momenta in (1), translation invariance kills the same-sign pairing. Independence of the three Gaussian colors and Wick's identity give
$$
        \mathbb E[\mathcal O_p(T)\mathcal O_p(0)]
                   =3|e^{ip_1}-1|^4 C_n(T,p)^2 .
$$
Thus its decay rate is exactly $2D_n(p)$ for each tested momentum. This is a comparison of two observables at equal spatial momentum **length in their Fourier kernels**. Each quadratic reading as a whole carries zero total momentum.

## 4. The size of the effect

For $H=|p|>0$ and fixed $p$ the principal energy expansion is
$$
       D_n(p)=H-\frac{H^4+\sum_i p_i^4}{24H\,n^2}+O_p(n^{-4}).
                                                                    \tag{4}
$$
This follows by expanding $R_n^2$ and then $\operatorname{arsinh}$. Since $1-(3/5)^4-(4/5)^4=288/625$, the limit in (1) follows.

For a bound without asymptotic notation put $x=P/n\le1$. For $0\le y\le1$,
$$
       0\le s(y)-y^2/4+y^4/48\le y^6/1440
$$
by the alternating cosine series. Thus $(R_n(p_B)^2-R_n(p_A)^2)/x^4$ is in $288/(625\cdot48)\pm1/1440$. Each squared radius is in $[(x^2/4)(1-x^2/12),x^2/4]$. The derivative of $2\operatorname{arsinh}\sqrt v$ is $1/\sqrt{v(1+v)}$. On that interval its product with $x$ is between $7/4$ and $24/11$. Multiplying the bounds gives the strict margins in (1).

For an independent numerical check the [verifier](scripts/wilson_time_plane_scaling.py) evaluates the split on side 32 at twelve depths up to 40, and tests (3) against direct evaluation of (2). For this test it Fourier sums the exponential in (3) back to $\sinh(nE)/(\cosh(nE)-\cos q_0)$. The resulting intervals overlap with residuals enclosing zero. The [stored enclosures](data/wilson_time_plane_scaling.json) agree at 160 and 256 bits. The direct tests are checks on normalization and aliases. The bounds for all depths use the preceding argument.

## 5. Equal times and positive times

The innovation part has the closed form
$$
 N_J(p)=\frac1{12}\sum_{h=0}^{J-1}2^{-h}
             \prod_{i=1}^2\left(1-\tfrac23(1-4^{-h})s(p_i)\right).    \tag{5}
$$
Indeed one spatial alias sum sends $1-a s$ to $1-(1/2+a/4)s$, as is seen by writing the two child sines squared as $z,1-z$. At each step the sum over temporal aliases combined with $1/4$ supplies $1/2$. Put $b_i=2s(p_i)/3,\ a_i=1-b_i$. The missing tail of (5) is exactly
$$
    N_\infty-N_J
     =\tfrac1{12}\left(\frac{2a_1a_2}{n}
              +\frac{8(a_1b_2+b_1a_2)}{7n^3}
              +\frac{32b_1b_2}{31n^5}\right).
$$
For instance at $p=0$ and $q_0\ne0$ the full frequency covariance is
$1/(4s(q_0))+(1-1/n)/6$. The initial pole is fixed by the two temporal aliases in (2). The $1/n$ term here is a contact term.

There is a separate expansion of the **whole** positive-time expression. For fixed nonzero $p$ and $T\ge1$, sum now over all $u=p+2\pi a,\ a\in\mathbb Z^2$. Put
$$
 H=|u|,\quad W(u)=\prod_i\left(\frac{\sin(p_i/2)}{u_i/2}\right)^4,\quad
 B(u)=\frac{H^4+\sum_i u_i^4}{24H^2}.
$$
Then
$$
 C_n(T,p)=\sum_u\frac{W(u)e^{-HT}}{2H}
       \left[1+\frac{B(u)(1+TH)}{n^2}\right]+O_p(n^{-4}),            \tag{6}
$$
uniformly for $T\ge1$. In particular the leading correction is strictly positive for fixed $T$. To check (6), on $H/n$ small the relative corrections from the spatial weight and the hyperbolic denominator are, respectively,
$$
 \frac{H^2}{6n^2},\qquad
 \frac1{n^2}\left(\frac{\sum_i u_i^4}{24H^2}-\frac{H^2}8\right).
$$
They add to $B(u)/n^2$. Both relative remainders are bounded by $C H^4/n^4$ uniformly in direction, using the continuous quotient for a zero component, or retaining a vanishing numerator exactly. By (4) the exponential contributes the additional $TH B(u)/n^2$. Its absolute remainder is bounded by $C e^{-cTH}(TH^5+T^2H^6)/n^4$ by Taylor's theorem, since both endpoint energies are bounded below by $cH$. These bounds are summable. Outside the small region $H/n\le\epsilon$, the inequalities $|\sin(v/2)|\ge |v|/\pi$ for $|v|\le\pi$ and $\operatorname{arsinh}r\ge c r$ on $[0,\sqrt2]$ give $nE_n(u)\ge c'H$ for all retained aliases. The weights are bounded, and the omitted aliases in the limiting sums have exponentially small tails as well. This justifies the uniform remainder.

For comparing data one can therefore cancel the leading term using $(4C_{2n}-C_n)/3$ at positive times in this Gaussian channel. It is a signed extrapolation and carries no automatic reflection positivity. In particular it should not be substituted for a positive transfer kernel in a gap argument.

The [scalar Lean file](UnifiedTheory/Audit/WilsonTimePlaneScaling.lean) covers finite identities and rational inequalities. The spectral and limiting arguments here are analytic. No conclusion about a mass gap is drawn from a free dispersion relation.
