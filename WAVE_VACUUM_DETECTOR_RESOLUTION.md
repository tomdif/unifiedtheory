# How the detector range affects a quantum wave vacuum

A detector can reproduce the wave stiffness at every fixed momentum and give a vanishing vacuum overlap when many modes are tested together. This effect can be computed exactly in the quadratic, translation-invariant response of the scalar resolvent detector. It also gives a way to improve the approximation with several detector masses. The calculation uses the flat infinite-volume symbol sampled on the circle, a canonical conjugate kinetic energy and a fixed time. Bounds for the true nonlinear dressed Hamiltonian are a separate question. [Derivation and momentum integration of the symbol](scripts/tensor_york_vacuum_stiffness.py) · [Live reduced wave dynamics](GOWDY_OCCUPIED_BAND_PROPAGATOR.md)

For a wave of momentum \(n\), the ratio of detected to target stiffness is
\[
 r(z)=\frac{12}{z}\!\left[1-\frac{2}{\sqrt z}\arctan\frac{\sqrt z}{2}\right]
     =3\int_0^1\frac{x^2}{1+zx^2/4}\,dx,\qquad z=n^2/m^2.
\]
In units \(\hbar=1\) the oscillator has frequency \(\omega_n=n\sqrt{r(z)}\), with squeezing \(\eta_n=\tfrac14\log r(z)\) relative to the target vacuum. At cutoff \(L\) count both real oscillators for each positive \(n\). Gaussian integration gives the squared vacuum overlap \(F_L\), the expected particle number and the expectation of the detected Hamiltonian in the target vacuum above its own ground energy:
\[
 -\log F_L=2\sum\log\cosh\eta_n,\qquad N_L=2\sum\sinh^2\eta_n,\qquad
 \Delta E_L=\sum\frac{(\omega_n-n)^2}{2n}.
\]
For \(L/m\to0\), expansion of the integral gives \(r(z)=1-3z/20+O(z^2)\) uniformly. Consequently
\[
 -\log F_L\sim\frac9{32000}\frac{L^5}{m^4},\quad
 N_L\sim\frac9{16000}\frac{L^5}{m^4},\quad
 \Delta E_L\sim\frac3{6400}\frac{L^6}{m^4}.
\]
Vacuum convergence therefore requires and suffices that \(m/L^{5/4}\to\infty\). Energy convergence requires and suffices that \(m/L^{3/2}\to\infty\). These criteria also exclude subsequences with \(L/m\) bounded below, since a positive fraction of the modes then has uniformly nonzero squeezing. The analogous quadratic model in \(d\) independent spatial momentum dimensions, with a fixed number of polarizations, has squared-squeeze sum of order \(L^{d+4}/m^4\) and energy defect of order \(L^{d+5}/m^4\), by counting momenta in spherical shells. For two linear polarizations in three spatial dimensions the corresponding powers of \(L\) in the mass thresholds are \(7/4\) and \(2\).

An explicit signed combination of detector readings at masses \(m,\sqrt2 m,\ldots,2^{(p-1)/2}m\) improves these rates. Choose interpolation weights at zero for nodes \(1,1/2,\ldots,2^{1-p}\). Partial fractions give the combined ratio
\[
 r_p(z)=1-3\int_0^1 x^2\prod_{j=0}^{p-1}
               \frac{zx^2/4}{2^j+zx^2/4}\,dx .
\]
It is strictly positive at every finite momentum. Its stiffness error begins at order \(z^p\) with nonzero coefficient. In one dimension the mass thresholds for vanishing overlap loss and energy defect become \(m\gg L^{1+1/(4p)}\) and \(m\gg L^{1+1/(2p)}\). If the smallest mass is \(m=L\), then \(1-r_p\le4^{-p}2^{-p(p-1)/2}\). Taking \(p=\lceil\sqrt{2\log_2 L}\rceil\) makes both errors tend to zero. This uses additional detector species and a largest mass exceeding \(L\); it establishes positivity only of the quadratic stiffness. For example at \(L=m=65536\), one species gives \(-\log F_L=16.0688\). Six masses through \(\sqrt{32}\,m\) give \(-\log F_L=1.72\times10^{-16}\) and \(\Delta E_L=2.16\times10^{-11}\). The computation uses the exact positive integral for the residual to avoid cancellation at machine precision. [Gaussian overlaps, cutoff scaling and mass combinations](scripts/tensor_york_gowdy_vacuum_cutoff.py)
