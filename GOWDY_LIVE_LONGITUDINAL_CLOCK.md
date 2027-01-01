# The longitudinal kinetic energy cancels the residual of a physical Gowdy rod

The wave-dependent curvature term left by the [tilted-area calculation](GOWDY_VACUUM_GRAPH_CONNECTION.md) cancels locally once the independent longitudinal rod is allowed to move. This calculation uses the continuum kinetic form inferred from the calibrated oscillator moments and the curvature energy inferred from the occupied band. The local lapse and shift are retained during variation. It establishes a classical mechanism with arbitrary smooth wave amplitude. Quantizing the resulting endpoint and identifying the physical clock require additional inputs. [Common mechanical and spectral metric](VOLUME_SCREEN_INDUCED_CURVATURE.md) · [Classical internal-time formalism](https://arxiv.org/abs/gr-qc/9509055)

## The cancellation before using field equations

Use the spatial metric \(e^{2a}dz^2+f(e^Pdx^2+e^{-P}dy^2)\). Let \(H=e^a\), \(b=f'\), \(D=1-b^2>0\), \(v=\partial_s f\), \(\alpha=v/D\). A prime is a derivative along the marked slice. First allow independent ADM lapse \(N\) and shift \(\beta\) along \(z\). The strain moment is proportional to \(\operatorname{tr} K^2-(\operatorname{tr}K)^2\), with mixed principal curvatures
\[
 k_z=Y/N,\quad k_{x,y}=(X/f\pm J)/(2N),\quad
 X=f_s-\beta b,\quad Y=a_s-\beta a'-\beta',\quad J=P_s-\beta P'.
\]
Including the volume factor gives the mechanical Lagrangian density
\[
 \frac{H}{N}\left[-2YX-\frac{X^2}{2f}+\frac{fJ^2}{2}\right].
\]
The curvature term has positive sign in this Lagrangian and negative sign in the normal Hamiltonian. Its coefficient uses the signed orbital readout at the same proper lapse. On a graph \(T=f(s,z),Z=z\), specialize to \(N=H\alpha,\ \beta=-\alpha b\). Then \(X=\alpha\). Independently evaluating spatial Ricci yields the longitudinal part of the curvature density \(\alpha[-2b'+2ba'+b^2/(2f)]\). The longitudinal kinetic density is \(-2[a_s+\alpha b a'+(\alpha b)']-\alpha/(2f)\). The \(a'\) contributions cancel pointwise for arbitrary \(a(s,z)\). In particular the part proportional to the reconstructed wave gradient \(\lambda'\) cancels. A mixed-inertia gain \(k\) in front of \(-2YX\) would leave \(2(1-k)\alpha b a'\). Even with all clocks held fixed this can be tested using spatially varying rods. The Hessian of the correct longitudinal kinetic form on independent velocities \((Y,X)\) has determinant \(-4(H/N)^2\).

On the periodic slice the result is exactly
\[
 L=\int\!\left[\frac{f}{2\alpha}(P_s+\alpha bP')^2-\frac{\alpha f}{2}P'^2\right]dz
 +\frac{d}{ds}\int[-2a-\tfrac12\log f+2b\operatorname{arctanh}b+\log D]dz .
\]
Integrating by parts in \(z\) verifies the endpoint, using \(\partial_b[2b\operatorname{arctanh}b+\log D]=2\operatorname{arctanh}b\). On a physical rod \(H=f^{-1/4}\sqrt D\,e^{\lambda/4}\) the endpoint integrand reduces to \(2b\operatorname{arctanh}b-\lambda/2\). The second term depends on the wave and its conjugate data. A common scalar phase cannot account for it on a superposition of different waves.

## Recovering the physical rod

Fixing the graph before varying the lapse and shift would lose two equations. With canonical momenta \(\pi_a,\pi_f,\pi_P\) and \(E=\pi_P^2/(2f)+f(P')^2/2\), the two constraints before fixing the gauge are
\[
 H C_\perp=-\pi_a\pi_f/2+\pi_a^2/(8f)+E+2b'-2ba'-b^2/(2f),\quad
 C_z=\pi_a a'-\pi_a'+b\pi_f+\pi_P P' .
\]
They follow by Legendre transformation of the independently specified curvature and mechanical terms with lapse and shift as multipliers. In the graph gauge \(\pi_a=-2\). Solving both constraints gives
\[
 \pi_f=-\frac{1}{2f}-\frac{E-b\pi_P P'+2b'}{D},\qquad
 \lambda'=\frac{2(\pi_P P'-bE)}{D}.
\]
At a horizontal slice this becomes \(\lambda_z=2\pi_P P_z\) and \(\lambda_T=T(P_T^2+P_z^2)\) in the areal coordinate normalization \(\pi_P=T P_T\). The integrated periodicity condition and one initial homogeneous length are still needed. This exercise imposes the stationarity of the action under lapse and shift variation; a microscopic derivation of that stationarity as a constraint on a physical state remains open.

A direct test used Hermite quadrature for the oscillator strain and a separate coordinate Christoffel evaluation for the scalar curvature. The action on a freely specified rod reproduced the nonzero endpoint change \(-2.74803922\) within \(6.5\times10^{-13}\). A tilted vacuum wave gave \(-0.55824178\) within \(2.8\times10^{-13}\). The physical data passed independent lapse and shift variations within \(6.6\times10^{-11}\); changing the oscillator trace gain from 3 to 2.75 gave residuals of 0.116 and −0.204. In a separate three-dimensional spectral check the finest finite-mass estimate at \(m=12\) was \(-1.23162\), compared with the geometric curvature integral \(-1.26636\). A heat-window extrapolation yielded \(-1.26620\). The exact longitudinal cancellation uses the limiting curvature term. [Mechanical, spectral and constraint tests](scripts/tensor_york_gowdy_live_longitudinal.py)

The [quantum longitudinal increment](GOWDY_LONGITUDINAL_INCREMENT.md) gives a non-scalar endpoint observable at uniform area and tests its spectral domains on successive intervals. The [independent propagation-rate test](GOWDY_PROPER_CLOCK_PORTS.md) distinguishes physically inequivalent choices of longitudinal rod that the reduced wave equation alone leaves free.
