# A bounded complex strip for changing every side of a Wilson cube

27 December 2026 (New York) · Proof for review · [Rectangular starting hypotheses](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md#1-input-and-conclusions) · [Operator realization](WILSON_SPECTRAL_LIFT.md) · [Fisher estimate on cubes](WILSON_DIAGONAL_FISHER.md)

## 1. A normalization that works on an entire cross

Use a common-coefficient extraction with the positive rectangular transfer readings of [A69](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#1-rectangles-in-the-mesh-limit) in every direction above the reference side $R$. Let $p(l_1,\ldots,l_4)$ be the limiting log partition per physical four-volume above bulk and $q(a)=p(a,a,a,a)$. Fix $a>R$. For any real $\sigma\ge1$, form on $\mathbb R^4$
$$
 \mathcal Z_\sigma(x)=
  \exp\!\left\{ \left(\prod_j l_j\right)
                              [p(l_1,l_2,l_3,l_4)-q(a)]\right\},
 \qquad
 l_1=\sigma(a+e^{x_1}),\qquad l_j=a+e^{x_j}\quad (2\le j\le 4).
$$
This function lies in $(0,1]$ on all real arguments by monotonicity of the pressure. **The same bound in modulus holds with any one argument complex** in $|\Im x_j|<\pi/2$, all other arguments real. Indeed use that direction as time. The length has real part greater than $a$, and the real exponential sum after the subtraction at the real part of the length bounds the absolute sum there. Multiplying the first length by $\sigma$ does not affect this argument, including when a different direction is used as time. The one-variable continuations are holomorphic by convergence with slack at each such length.

We claim this gives a bounded holomorphic extension of norm at most one to the tube
$$
                       \sum_{j=1}^4|\Im x_j|<\pi/2 .                \tag{1}
$$
Here is a proof so that the domain and the constant are both explicit. Convolve the bounded real function with the normalized four-dimensional Gaussian of variance $\epsilon$ in each coordinate. Using the entire Gaussian in the first argument gives an entire function $f_\epsilon(z)$ with $|f_\epsilon(z)|\le\exp(|\Im z|^2/(2\epsilon))$. With just one imaginary displacement of size below $\pi/2$, shift the corresponding real integration contour by that same displacement. The displaced one-variable function is bounded by one and the Gaussian becomes real, so the convolution has modulus at most one there. The shift is justified by the Gaussian decay on the two vertical ends. Real continuity of the input follows also from the uniform one-variable Cauchy bounds near the real axes.

For any two imaginary displacement vectors $y_0,y_1$ with the uniform bound one, use the strip principle in the variable $w$ on
$$
                f_\epsilon(x+i y_0+i w(y_1-y_0)),
                         \qquad 0\le\Re w\le1 .
$$
The Gaussian estimate bounds the function on this strip and the two vertical boundaries have modulus at most one for every real $x$. Thus all convex combinations of the two displacements have the same bound. The convex hull of the four coordinate segments is (1). Normal convergence along a subsequence as $\epsilon\downarrow0$ now gives the asserted extension, by the Gaussian approximation on real points and uniqueness there. One can use iterated Cauchy estimates and a compact exhaustion for the normal-family step.

Consequently for $P=a+e^u$ the diagonal reading
$$
 Z_\sigma(u)=\exp\{\sigma P^4[p(\sigma P,P,P,P)-q(a)]\}
$$
is holomorphic with modulus at most one on **the same strip for every $\sigma\ge1$**,
$$
                           |\Im u|<\pi/8 .                         \tag{2}
$$
This comparison does not assume a Wilson transfer with a complex spatial side.

## 2. The missing short traces do not shrink the strip

On the real axis write
$$
       Z_\sigma(u)=\sum_i e^{\sigma \omega_i(u)},\qquad
       \omega_i\le0 .
$$
The exponents are the ordinary time exponents multiplied by $P$ with the common subtraction $q(a)P^4$. At $\sigma=1$ their normalized exponentials are exactly the thermal probabilities. Fix $\tau>0$ as small as desired and choose $N\ge2$ with $N\tau\ge1$. Use the determinant with the early terms omitted, following [GBR1188–91](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md#1-the-short-clock-regularized-determinant):
$$
             \Delta(w,u)=
       \exp\!\left[-\sum_{n=N}^\infty w^n Z_{n\tau}(u)/n\right].
$$
It is holomorphic and zero-free on $|w|<1$ throughout (2). At real $u$ it extends to an entire canonical product in $w$ with zeros precisely $e^{-\tau\omega_i(u)}$. Indeed the factor for $y=w e^{\tau\omega_i}$ is $(1-y)\exp(\sum_{l=1}^{N-1}y^l/l)$, whose log modulus is at most $C_N |y|^N$ by expansion at zero and a direct upper bound elsewhere. Since $Z_{N\tau}\le1$ this gives $\log|\Delta(w,u)|\le C_N|w|^N$ for real $u$.

Write $c_m(u)$ for the Taylor coefficients in $w$. Cauchy on $|w|=1/2$ gives $|c_m|\le 2^{m+1}$ on (2). On the real axis take the radius $m^{1/N}$ to get $|c_m|\le C^m m^{-m/N}$ for $m\ge1$. On any smaller closed strip $|\Im u|\le b<\pi/8$, apply the three-lines inequality above and below the real axis, using outer lines at $\pm i b'$ with $b<b'<\pi/8$. This gives
$$
            |c_m(u)|\le C_1^m m^{-(1-b/b')m/N}.
$$
Thus $\Delta$ is jointly holomorphic, entire and of locally uniformly finite order in $w$. Jensen's formula as in [the lift §5](WILSON_SPECTRAL_LIFT.md#5-why-the-rectangular-determinants-meet-the-assumptions) bounds the sums of a sufficiently large power of the reciprocal zero moduli on compact parameter sets. The power may depend on $\tau$ and the smaller strip.

## 3. One space for comparisons at nearby cube sizes

Fix a real $u_0$. The map $\zeta=\tanh(2(u-u_0))$ identifies (2) with the open unit disk and is real on the real line. Equivalently, $e^{4(u-u_0)}$ maps the strip to the right half-plane and the Cayley map gives $\zeta$. Use any disk $|\zeta|<\rho<1$ in the [lifting result (1)](WILSON_SPECTRAL_LIFT.md#1-statement), with $c=1$ and the determinant in §2 pulled back by this map. The hypotheses apply on a neighborhood of its closure. We obtain a holomorphic contraction $M$ whose positive real-diameter spectra are
$$
             \lambda_i(u)=\exp(\tau\omega_i(u)).
$$
It is compact and positive at every real point. Extra kernel vectors are harmless. In particular this deals with all four periods changing at once, including through crossings in the ordered thermal probabilities.

One can obtain the useful comparison directly on the real line. As in [the supporting-sum proof](WILSON_SPATIAL_FISHER.md#2-proof-using-fixed-vectors-in-each-auxiliary-space), take fixed unit eigenvectors at $u_0$ and apply the Poisson secant to $1-\langle v,Mv\rangle$. At $u=u_0+h$ the endpoint ratios are
$$
          \frac{1+\tanh(2h)/\rho}{1-\tanh(2h)/\rho}
                         \quad\text{and its reciprocal}
$$
whenever the observation is inside this disk. As $\rho\uparrow1$ these tend to $e^{4h}$ and $e^{-4h}$. At each real $u$ and all $\sigma\ge1$ the trace of the power $\sigma/\tau$ gives $Z_\sigma(u)$. Jensen and the limit $\tau\downarrow0$ therefore give nonnegative $b_i,c_i$ with $b_i+c_i=-\omega_i(u_0)$ and
$$
       \boxed{\displaystyle
        Z_\sigma(u_0+h)\ge
            \sum_i \exp[-\sigma(b_i e^{4h}+c_i e^{-4h})] .}        \tag{3}
$$
The fractions defining $b_i,c_i$ are fixed by a diagonal subsequence of auxiliary parameters independently of $h$ and $\sigma$. Each fixed $h$ is eventually inside the disk. Only finitely many terms at a time are needed for Jensen and passage to the limit. Equality holds at $h=0$ for every $\sigma\ge1$.

The [next argument](WILSON_DIAGONAL_FISHER.md) identifies the slopes at almost every real point and uses (3) to bound motion of the full list of thermal probabilities. This is a comparison between torus sizes. Neither a parameter derivative in the bare coupling nor a gap estimate enters (1)–(3).
