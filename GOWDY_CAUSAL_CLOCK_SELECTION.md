# Spatial causality selects the wave, the clock profile, and the control law

In the positive harmonic-extension model, the requirement of a common second-order wave equation can be replaced with a test on the actual field commutator. Measure the spatial gradient of the field in each of two separated smooth windows on the circle. If the measurements commute for sufficiently short time separations about every clock reading, the model has exactly the polarized Gowdy radiative spectrum and the clock and control laws derived below. Conversely, the selected model passes the commutator test.

Use the microscopic architecture of [the half-space Hamiltonian](GOWDY_HARMONIC_EXTENSION_VACUUM.md) with an unknown positive \(C^2\) squared-mass profile \(x(T)\) on an open interval and two independent, identically distributed, symmetric unit-variance controls. Their densities have a finite positive limit at zero. In particular the product label and its variance are fixed independently of momentum. The assumed causality is an operational condition on the limiting physical readouts. Locality of entries in any single finite penalty matrix alone does not establish it.

## The equal-time third derivative

Put \(j=\partial_z\xi\). This observable annihilates the spatially constant mode, so the result is independent of the preparation of that mode. On the canonically normalized band let \(D_n(u,t)\) be the \(n\)th Fourier coefficient of \(i[\xi(u,z),\xi(t,0)]\) for \(n\ne0\), in \(\hbar=1\) units. The variance, real readout and boundary energy determine the normalized wave \(v_n\) and the real number \(\Omega_n^2=-v_n''/v_n\). The Wronskian gives
\[
 D_n(t,t)=0,\quad \partial_uD_n(t,t)=1,\quad
 \partial_u^2D_n=-\Omega_n(u)^2D_n,\qquad
 \left.\partial_u^3 D_n\right|_{u=t}=-\Omega_n(t)^2 .
\]
Here the notation \(\Omega_n^2\) denotes the real frequency symbol even if it happens to be negative. The commutator of two gradients multiplies these expressions by \(n^2\). Its zero Fourier coefficient is identically zero.

The time derivatives at coincidence exist as spatial distributions with only \(C^2\) regularity of \(x\). On each compact clock interval, \(\sigma_n=O(1/|n|)\), \(|v_n'|=O(\sqrt{|n|})\), and \(\Omega_n^2=n^2+x+o(1)\) as \(|n|\to\infty\). These bounds follow by dominated convergence with \(\mathbb E(XY)^2=1\) in the variance derivatives. They give \(|D_n(t+e,t)|\le C|e|\) uniformly in \(n\). Integrating the oscillator equation twice then bounds \(|D_n(t+e,t)-e|/|e|^3\) by \(C(1+n^2)\). Testing against smooth spatial functions justifies the third derivative limit and interchange with the Fourier series.

Suppose the commutator vanishes at short time separations for each pair of smooth tests with disjoint spatial supports. Its equal-time third derivative as a translation-invariant kernel must be supported at the origin of the circle. Indeed it vanishes when tested against two windows in disjoint neighborhoods. Testing one window against an approximate identity gives vanishing on every open arc away from zero. A distribution supported at a single point is a finite sum of delta derivatives. Therefore its negated Fourier coefficients form one polynomial \(p_t(n)\) on **all** integers, with
\[
 p_t(0)=0,\qquad p_t(n)=n^2\Omega_n(t)^2
              =n^4+x(t)n^2+o(n^2) .
\]
Reflection symmetry makes this polynomial even. Its leading coefficient, its quadratic coefficient, and its zero value now fix it completely. Hence \(\Omega_n(t)^2=n^2+x(t)\) for every \(n\ne0\). The use of a derivative observable and its known zero Fourier coefficient eliminates a potential inverse-Laplacian ambiguity. The same argument needs only vanishing of the order-three short-time response on disjoint windows.

Applying the [inverse clock-profile theorem](GOWDY_CLOCK_PROFILE_FROM_LOCALITY.md) fixes \(x(T)=1/[4(T-T_0)^2]\) and the Gaussian laws of the two controls. Conversely, for those data the exact canonical wave equation has principal part \(\partial_T^2-\partial_z^2\), which gives finite propagation speed by the local energy estimate. Its causal commutator, differentiated in both spatial arguments, agrees on all harmonics with the band current commutator. One can include any canonical homogeneous oscillator solving the same wave equation for this comparison, because the gradients delete it. Thus the criterion is necessary and sufficient in the specified family. It does not require a test exactly at the singular clock origin.

## The number of independent factors can also be unknown

Allow the squared bulk mass to be \(x(T)W^2\) for \(W=\prod_{i=1}^d X_i\), with an arbitrary finite positive number \(d\) of independent real controls. Each has unit second moment and a magnitude density with a finite strictly positive limit at zero. The third-response and inverse-profile arguments apply unchanged. They use only \(\mathbb E W^2=1\) and the nondegenerate law of \(W^2\) up to the step that identifies the clock origin. The variance then scales in \(\tau=|T-T_0|\) with an inverse-square potential, analytically continuing as an integral function to all positive \(\tau\).

For fixed \(n\), the variance divided by \(\tau\) now grows as \(\Theta([\log(1/\tau)]^d)\) when \(\tau\downarrow0\). To prove both bounds choose \(\delta>0\) so that every magnitude density on \((0,\delta)\) is between two positive constants. On the event that all controls are small, the contribution is bounded below by a constant times the integral of \(\min(1/e,1/\prod u_i)\) over the unit cube, where \(u_i=|X_i|/\delta\) and \(e\) is proportional to \(n\tau\). This uses \(1/\sqrt{a^2+b^2}\ge\min(1/a,1/b)/\sqrt2\). For the upper bound split by which controls exceed \(\delta\) and replace each large magnitude in the denominator by \(\delta\). A term with \(p\) small controls is at most a constant times the same integral on the \(p\)-cube. That integral grows as \(\Theta(\log^p(1/e))\): putting \(u_i=e^{-s_i}\) gives the volume of \(\sum_i s_i\le\log(1/e)\) plus an exponentially weighted tail of order \(O(1+\log^{p-1}(1/e))\). No regularity of the densities away from zero is needed.

For positive inverse-square coefficient \(c\), the normalized Bessel mode has power growth of \(\sigma/\tau\) for \(c<1/4\), bounded \(\sigma/\tau\) for \(c>1/4\), and growth proportional to \(\log^2(1/\tau)\) at \(c=1/4\). The Wronskian prevents removal of the singular solution in both real quadratures. Hence the number of product factors must be **exactly two**. Their product distribution is then fixed, and under interchange symmetry and symmetric signed laws the two individual marginals are standard normal. This counts factors in the specified microscopic product interaction. The same one-particle calculation applies to a scalar on a flat torus in any dimension after replacing \(|n|\) by the spatial momentum magnitude, so this count alone determines neither graviton spin nor spacetime dimension.

## A separated-window signal in a finite spin example

Use two symmetric spin-one controls (two spin halves per register) and choose the constant profile \(x=1\). In their highest-weight boundary product ground, \(Z=X^2Y^2\) is zero with probability \(3/4\) and four with probability \(1/4\). The measured positive frequency is the inverse of \(\mathbb E(n^2+Z)^{-1/2}\), since the dark direction is static. Relative to the local comparison frequency \(\sqrt{n^2+1}\), the exact third-derivative symbol involves
\[
 a_n=n^2(\Omega_n^2-n^2-1)
 =-\frac{12(3r^2+8r+1)}{(r+1)^2(3r+1)^2},
 \qquad r=\sqrt{1+4/n^2},\quad n\ne0,qquad a_0=0 .
\]
The leading contact term has symbol \(a_\infty=-9/4\). Subtracting it leaves an absolutely summable sequence with a nonzero zero-mode value; its continuous transform has nonzero mean. The difference consequently gives a signal away from coincidence. This particular finite-spin example also has a regular full nonlinear-in-time commutator from its exact positive-frequency evolution.

The executable uses two unit-average smooth bumps of radius 0.7, centered at 0 and \(\pi\). For time separations 0.24, 0.12 and 0.06, the response times \(6/(\Delta T)^3\) is respectively \(-0.2184851,-0.2167479,-0.2163147\). The independent third-derivative formula gives \(-0.2161703\). For the local comparison wave and for the selected Hankel wave the exact response vanishes through the first arrival time \(\pi-1.4\). This is a mathematical discriminator inside the model. [Reproduce the disjoint-window experiment](scripts/tensor_gowdy_causal_clock.py).

## Finite-resolution bounds for individual frequencies

At one fixed reading put \(a_0=0\), \(a_k=k^2(\Omega_k^2-k^2-x)\), and \(\Delta_k=a_k/k^2\) for \(k\ne0\). One smooth source and \(N\) smooth receivers suffice to bound \(\Delta_1,\ldots,\Delta_N\) under a specified bound on the large-\(|k|\) tail. Use normalized circle measure. Take an even nonnegative source \(g_\delta\) of unit integral supported in \(|z|<\delta\). Choose a smooth even cutoff \(0\le\chi\le1\), equal to one on \([-2,2]\) and zero outside \([-3,3]\). For \(3\delta<\pi\) and \(n\delta\le1\) use the receiving window

\[
 f_{n,\delta}(z)=(1-\cos nz)[1-\chi(z/\delta)] .
\]

The supports have a gap of at least \(\delta\). Each receiver spans the complementary arc. It can be split by a finite partition of unity if the apparatus uses smaller windows. Write \(B_n\) for the third \(u\)-derivative of their measured current commutator \(i[j(u),j(t)]\) at \(u=t\). The local polynomial \(k^4+xk^2\) contributes zero across the gap. With \(h_{n,\delta}=(1-\cos nz)\chi(z/\delta)\), evenness gives the exact formula

\[
 B_n=a_n\widehat g_\delta(n)+\sum_k a_k\widehat g_\delta(k)\widehat h_{n,\delta}(k).
\]

Here \(\widehat g_\delta(n)\ge1-(n\delta)^2/2\), \(|\widehat g_\delta(k)|\le1\), and for each positive integer \(p\),

\[
 |\widehat h_{n,\delta}(k)|\le C_p n^2\delta^3(1+\delta|k|)^{-p}.
\]

For the last estimate rescale \(z=\delta v\). The smooth compactly supported function \((1-\cos(n\delta v))\chi(v)\) and each fixed derivative are bounded by \(C_p(n\delta)^2\); integration by parts gives the stated decay.

Let \(A=\sup_{k\ne0}|\Delta_k|\) and \(u(K)=\sup_{|k|>K}|\Delta_k|\). Splitting the sum at any integer \(K\ge1\) now gives

\[
 \left|\Delta_n-\frac{B_n}{n^2\widehat g_\delta(n)}\right|
 \le \frac{C[A(K\delta)^3+u(K)]}{1-(n\delta)^2/2}.
\]

The high-frequency asymptotic in the exact theorem gives \(u(K)\to0\) for each fixed model. A numerical certificate needs an actual tail bound. If \(|\Delta_k|\le D |k|^{-s}\) with \(0<s<3\), direct summation improves the numerator to \(C_sD\delta^s\). Finiteness of \(\mathbb E(XY)^4\) gives \(s=2\) by the variance expansion. The constants in the Fourier bound depend only on the chosen cutoff and can also be replaced by the explicitly computed sum of absolute Fourier weights.

An absolute measurement error \(\epsilon_3\) in \(B_n\) contributes at most \(\epsilon_3/[n^2\widehat g_\delta(n)]\). For a measurement at a finite time separation \(h\), replacing \(B_n\) by \(6\,i\langle[j(t+h,g_\delta),j(t,f_{n,\delta})]\rangle/h^3\) amplifies raw additive noise by \(6/|h|^3\). There is also a deterministic time-discretization error. On a compact clock interval let \(\omega_V(h)=\sup_{k,|s|\le |h|}|(\Omega_k^2-k^2)(t+s)-(\Omega_k^2-k^2)(t)|\). This modulus tends to zero by the locally uniform high-frequency asymptotic and continuity for finitely many modes. Two integrations of the mode equation, using \(|D_k(t+s,t)|\le C|s|\), give

\[
 \left|6[D_k(t+h,t)-h]/h^3+\Omega_k(t)^2\right|
 \le\omega_V(h)+C(1+k^2)^2 h^2 .
\]

For the above separated windows the linear term vanishes. Summing with their Fourier weights bounds the resulting error in \(\Delta_n\) by \(C[\omega_V(h)+h^2(1+\delta^{-4})]/\widehat g_\delta(n)\) for \(\delta\le1\). Thus both a time-resolution estimate and a noise estimate enter a finite-time experiment. These bounds recover finite-frequency dispersion at the measured reading; identifying a probability law or a singular clock origin from noisy data would require additional information. [Finite-resolution check](scripts/tensor_gowdy_window_resolution.py).
