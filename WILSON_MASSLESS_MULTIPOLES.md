# Separating invisible massless couplings from a positive mass continuum

30 December 2026 (New York) · Analytic argument for review · [Exterior mass decomposition](WILSON_EXTERIOR_MASS_SOURCE.md) · [Replay](scripts/wilson_loop_density.py) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. How to detect the whole massless part

Use the assumptions and notation of the [exterior equation](WILSON_EXTERIOR_MASS_SOURCE.md#2-separating-the-invariant-masses-before-solving-the-exterior-equation) with its stationary constant removed. Use normalized area measure on each sphere, denoted by angle brackets. For $\eta\in S^2$ put
$$
 Z_\eta(X)=X_0-i\,\eta\cdot X_{\rm sp},\qquad
 B_k(r,\eta)=\langle Z_\eta(\theta)^k G(r\theta)\rangle_{\theta\in S^3},
                   \qquad k=0,1,2,\ldots .
$$
These tests are bounded in angular weight by one. Let $B_k(r)$ denote the additional average in $\eta$. Then
$$
 \boxed{\displaystyle
     a_k(\eta)=(k+1)4\pi^2\lim_{r\to\infty} r^{k+2} B_k(r,\eta)
        = \tau(\{0\})\int Z_\eta(Y)^k S_0(Y)\,d^4Y.}                \tag{1}
$$
The right side is zero if $\tau$ has no atom at zero. No strictly positive invariant mass contributes to the limit, regardless of accumulation at zero. In fact on the original null shell
$$
  \left.d\nu\right|_{m=0,E>0}
      =\frac{d^3p}{2|p|(2\pi)^3}
          \sum_{k\ge0} \frac{|p|^k}{k!}\,a_k(p/|p|) .              \tag{2}
$$
The series converges locally uniformly since the source has compact support.

In particular, with $a_k=\langle a_k(\eta)\rangle_\eta$,
$$
      \boxed{\displaystyle
       \nu\{m=0,\ E>0\}=0
                  \quad\Longleftrightarrow\quad
                    a_{2j}=0\text{ for every }j\ge0 .}              \tag{3}
$$
The angular average of the entire amplitude in (2) is real nonnegative on the whole real energy line by [the two time directions](WILSON_EXTERIOR_MASS_SOURCE.md#5-low-energies-and-what-vanishing-at-zero-can-miss). If nonzero it has a positive first nonzero coefficient of even degree. If zero as a function, nonnegativity on the physical shell implies that the shell has no weight. The case $j=0$ alone tests exactly the earlier quadratic coefficient $\mathcal A_F$.

## 2. Proof of (1)

For $r>4R$ use the convolution representation [in the annulus proof](WILSON_EXTERIOR_MASS_SOURCE.md#4-a-source-on-a-fixed-annulus-and-the-exact-measure). Taylor expand $K_m(r\theta-Y)$ in $Y$ about zero. All terms below order $k$ integrate to zero against $Z_\eta(\theta)^k$. Indeed a derivative of order $j$ of a radial function restricted to a sphere is a polynomial in the sphere coordinates of degree at most $j$. The vector defining $Z_\eta$ has zero bilinear square, so in the spherical moment pairing formula each of its $k$ copies must pair with a distinct other factor. The moment formula follows by polarizing the moment of one real linear form and then extending by multilinearity to complex coefficients.

Uniformly in $m\ge0$,
$$
         |\partial^\beta K_m(X)|\le C_\beta |X|^{-2-|\beta|}.
$$
Differentiate the heat integral, absorb the polynomial in $X/\sqrt s$ by half the Gaussian and integrate $s^{-2-|\beta|/2}e^{-|X|^2/(8s)}$. Thus Taylor's remainder after degree $k-1$ is bounded by $C_k |Y|^k r^{-2-k}$ on the support of $S_m$, with the undifferentiated estimate for $k=0$. The uniform $L^1$ bound on $S_m$ gives domination after scaling. Each fixed $m>0$ gives zero limit by exponential decay in the largest coordinate. Dominated convergence leaves the original mass-zero term.

For $m=0$ expand $4\pi^2 K_0(r\theta-Y)$ as
$$
       r^{-2}\left(1-2\,\theta\cdot Y/r+|Y|^2/r^2\right)^{-1}.
$$
At order $1/r^k$ inside the bracket, only $(2\theta\cdot Y)^k$ survives the same pairing test. In four dimensions
$$
  \big\langle Z_\eta(\theta)^k(2\theta\cdot Y)^k\big\rangle
       =\frac{2^k k!}{4\cdot6\cdots(2k+2)} Z_\eta(Y)^k
       =\frac{Z_\eta(Y)^k}{k+1}.
$$
One verification of the pairing denominator is to write a standard four-dimensional Gaussian as its independent radius and uniform direction. Its $2k$th radial moment is $2^k(k+1)!$. This proves (1). Equation (2) follows by expanding the source transform at $(|p|,p)$.

An equivalent real weight for $B_k(r)$ is $U_k(\theta_0)/(k+1)$, where $U_k$ is the Chebyshev polynomial of the second kind. To check this put $\theta_0=\cos\phi$ and average $(\cos\phi-i u\sin\phi)^k$ over uniform $u\in[-1,1]$. This gives $\sin((k+1)\phi)/((k+1)\sin\phi)$ including endpoint limits. Compare [DLMF 18.12.10](https://dlmf.nist.gov/18.12.E10) for the generating function.

## 3. A test for a strictly positive threshold using the same real averages

Fix $M>0$. For a single reading under the exterior assumptions, with the stationary part removed,
$$
 \boxed{\displaystyle
 \nu\{0<E<M\}=0
  \quad\Longleftrightarrow\quad
 \limsup_{r\to\infty}\frac1r\log |B_{2j}(r)|\le-M
                                      \quad\text{for every }j\ge0 .} \tag{4}
$$
Use $\log 0=-\infty$. Each fixed angular order can have its own prefactors and onset. These are angular averages of the **same** displaced pair, so a cancellation between opposite directions is a potential issue. The shell signs resolve it.

First, the forward measure vanishes for invariant masses $m<M$ if its energy interval $(0,M)$ is empty. By (5) of the exterior proof, on each such shell the analytic nonnegative amplitude vanishes on an open momentum ball, hence everywhere on the connected positive-energy shell, for almost every such $m$. For these masses $G_m$ vanishes on the forward half-space. It then vanishes on the entire connected exterior, by analyticity of (2) of that proof on each half-space and uniqueness on their overlaps. For remaining masses the heat integral gives for $0<\epsilon<1$
$$
    K_m(X)\le
      \frac{1}{4\pi^2\epsilon |X|^2}
                \exp(-(1-\epsilon)m|X|).
$$
Reserve $\epsilon$ of the Gaussian and apply the arithmetic-geometric mean inequality to the remaining exponent. The support radius of $S_m$ is at most $2R$, so convolution and then $\epsilon\downarrow0$ prove the right side of (4).

Conversely those exponential bounds imply (3). To treat strictly positive masses put $G_c=\chi G$, with the radial cutoff used in the exterior proof. Use the Fourier convention $\widehat S(k)=\int e^{-ik\cdot Y}S(Y)d^4Y$. For each even $k$ put $P_k(u)=U_k(u)/(k+1)$. The angular coefficient of the Euclidean Fourier transform at radial frequency $z$ has, for real $z\ne0$, the expression
$$
      D_k(z)=\int \frac{A_k(m,z)}{z^2+m^2}\,d\tau(m),\qquad
      A_k(m,z)=\langle P_k(\omega_0)\widehat S_m(z\omega)\rangle_{\omega\in S^3}.
                                                                      \tag{5}
$$
Indeed $G_c=\int K_m*S_m\,d\tau$ as tempered distributions. The kernel multiplier is $1/(|p|^2+m^2)$, locally integrable uniformly in $m$ in four dimensions. The source transforms are uniformly bounded for real arguments and entire with uniform bounds on every complex compact set. Testing off zero and using Fubini proves (5).

By (4)'s right side $D_k$ extends holomorphically to $|\Im z|<M$. To see this directly, truncate $G_c$ on a large ball and perform the angular integration in Fourier space first. The angular average of $P_k(\omega_0)e^{-izr\omega\cdot\theta}$ is a scalar function of $zr$ times $P_k(\theta_0)$. For $Z_\eta^k$ this follows by expanding the exponential and using the same pairing formula, since each null factor must pair with a factor of $\theta$. Average over $\eta$. Evaluate at $\theta=e_0$ to bound the scalar function by $e^{r|\Im z|}$. The remaining radial integral has factor $2\pi^2 r^3\chi(r)B_k(r)$ and converges normally on compact substrips. On the real axis the truncations also converge distributionally, identifying the continuation with (5) away from zero.

For clarity, the jump argument in (5) can be done without pointwise boundary values of a singular measure. Work around a compact subinterval of $0<m<M$. Restrict the integral to a slightly larger compact interval inside $(0,M)$, the rest being holomorphic near this segment of the positive imaginary axis. Replace $A_k(m,z)/(z+im)$ by $A_k(m,im)/(2im)$ there. After division by $z-im$ the difference is holomorphic by the uniform derivative bounds. The remaining Cauchy integral of the measure $A_k(m,im)d\tau(m)/(2im)$ has equal continuations from the two sides, since the strip function agrees with (5) in the right and left half-strips by uniqueness from positive and negative real $z$. Hence the measure vanishes on the interior segment. For example apply $\partial_{\bar z}$ in distributions, using that $1/(z-im)$ is locally integrable in the plane and has derivative $\pi\delta_{im}$. Take a countable cover of $(0,M)$.

Thus at almost every $0<m<M$, all the even coefficients $A_{2j}(m,im)$ vanish. At this fixed mass the spatial directional average
$$
  a_m(t)=\left\langle\int
    e^{tY_0+\sqrt{m^2-t^2}\,\eta\cdot Y_{\rm sp}}S_m(Y)d^4Y
                                          \right\rangle_{\eta\in S^2}
$$
is entire in $t$ because only even powers of the square root remain. Those vanished coefficients say that its even part at $t=m\omega_0$ is orthogonal to every even polynomial in $\omega_0$ on the sphere. Polynomial density and continuity make the even part zero on $[-m,m]$, hence identically zero. For real $t>m$, $a_m(t)$ and $a_m(-t)$ are the nonnegative spatial averages of the two time-shell amplitudes at radius $\sqrt{t^2-m^2}$. Their sum being zero forces the forward amplitude to vanish on the shell. This excludes every mass in the interval in measure, completing (4).

## 4. Control example and scope

Take the difference of the same free scalar at two positive times $s$ and $s+a$. Its forward weight on a massless shell is $e^{-2sE}(1-e^{-aE})^2$. Its zero-order angular coefficient vanishes after the scaling (1), while $a_2=2a^2$. The [numerical check](scripts/wilson_loop_density.py) uses this example with an additional positive mass. At every angular order the strictly massive term disappears from (1). In particular tests with a derivative or a difference can miss a genuine massless shell if only the leading $1/r^2$ term is used.

For the gap problem, applying (4) with a common $M$ to all the listed walks of [the fixed-walk test](WILSON_FINITE_WALK_WINDOW.md) suffices under its reconstruction and selection inputs, because it excludes the interval in each whole measure. We have no Wilson exponential estimate on these real angular averages. Even vanishing of every coefficient in (3) would still allow a continuum of positive masses reaching zero.
