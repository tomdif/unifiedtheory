# The filled spatial band on a propagating helical metric

The spatial probe that induced the Einstein curvature term can be solved at finite probe mass on a whole family of nonlinear tensor waves. Its ground disfavors shear, and its restoring force at small amplitude depends on wavelength. Its energy at fixed resolution is bounded even as the shear grows without bound. This changes both the classical clock and its reduced quantum dynamics.

Use the spatial metric
\[
 q=B^2 dz^2+A M_{ij}(z)dx^idx^j,\quad
 M=R(kz)\operatorname{diag}(e^r,e^{-r})R(kz)^t,
\]
where \(x^i=(x,y)\), \(A,B>0\) are constant over a time slice and \(R\) is a plane rotation. The two TT components of this single tensor mode rotate through angle \(2kz\). It is locally of Bianchi VII₀ type. Compute the filled-band energy **per coordinate volume on the infinite periodic cover**, equivalently the thermodynamic-limit density, or the Bloch-twist average. A single finite torus without twist averaging has winding corrections. Use the common occupied band in the weak-mixing ordered limit, with squared resolvent \((m^2+D)^{-2}\), \(D=-\Delta_q\), gain \(\gamma^2=96\pi a m^3\). Here \(m\) is the probe mass and \(a\) the coefficient in the ADM clock. Subtract the volume energy measured at \(r=0\). [Microscopic origin and order of limits](VOLUME_SCREEN_INDUCED_CURVATURE.md) · [Exact Einstein-limit relational clocks](INTRINSIC_TORUS_WAVE_CLOCK.md)

## A nonlinear vacuum energy from the actual probe

Fourier transform the two transverse directions. Each transverse momentum of magnitude \(p\) and angle \(\theta\) gives the one-dimensional probe
\[
 -B^{-2}\partial_z^2+(p^2/A)[\cosh r-\sinh r\cos(2kz-2\theta)] .
\]
In the diagonal heat kernel at diffusion time \(t\) the longitudinal coordinate executes a Brownian bridge \(X_v\) with diffusion coefficient \(B^{-2}\). The remaining momentum integral is Gaussian. It gives the inverse square root of the determinant of the time average of \(M^{-1}\) along the bridge. With
\[
 S=\sinh^2 r,\qquad d_t=1-\left|t^{-1}\int_0^t e^{2ikX_v}dv\right|^2 ,
\]
this determinant equals \(1+Sd_t\). Multiplying by the resolvent heat weight and using physical volume \(AB\) gives the energy difference
\[
 \frac{\delta E}{\gamma^2 AB}
 =\frac1{(4\pi)^{3/2}}\int_0^\infty t^{-1/2} e^{-m^2t}
       \mathbb E\,[1-(1+Sd_t)^{-1/2}]\,dt .
\]
There is no curvature expansion in this identity. For finite \(k/B\ne0\), \(0<d_t\le1\) almost surely. The energy is strictly increasing in \(|r|\) and tends to \(\gamma^2 AB/(8\pi m)\). Since the integrand is bounded above by \(Sd_t/2\), the quadratic-strength bound below applies at all amplitudes if expressed in terms of \(S\). [Brownian-bridge heat-kernel formula](https://www.sciencedirect.com/science/article/pii/S0022123604000758)

For the weak wave, \(\mathbb E d_t=\int_0^1[1-\exp(-4(k/B)^2 t v(1-v))]dv\), using the variance of a bridge increment. Integration over \(t\) and \(v\) gives
\[
 \delta E=2aAB(k/B)^2 S\,g(k/(Bm))+O(S^2),\quad
 g(y)=\frac{3}{y^2}\left(1-\frac{\arctan y}{y}\right)
     =3\int_0^1\frac{v^2}{1+y^2v^2}\,dv .
\]
The unscreened Einstein energy is \(2aAB(k/B)^2 S\). With the original local clock inertia the proper-frequency restoring coefficient is \((2k/B)^2 g(k/(Bm))\) on a frozen background. Its ratio to the matter value is 0.64380551 when \(k/B=m\). This is a prediction for this model and regulator. A different time response with the same static energy can restore a luminal branch. [Temporal completion and spectral tests](COVARIANT_BAND_CLOCK_SPECTRUM.md)

The independent spectral calculation truncates Bloch Fourier modes of the one-dimensional periodic operator. At fixed longitudinal quasi-momentum its resolvent is \((K+p^2 C)^{-1}\). After diagonalizing \(C^{-1/2}KC^{-1/2}\), the radial momentum integral for two eigenvalues \(d_i,d_j\) uses \(\ln(d_i/d_j)/(d_i-d_j)\), with diagonal value \(1/d_i\). At \(k/(Bm)=0.84/1.35\) the corresponding fractional ground energies at \(r=0.1,0.55,1.15\) are 0.000529, 0.016453 and 0.077094. An independent discretized bridge calculation gave 0.000525, 0.016330 and 0.076582. Neither finite truncation is the proof of the identity. [Reproduce both calculations](scripts/tensor_helical_band_clock.py)

## Two intrinsic clocks at finite probe range

Write \(\rho=\ln B\), \(u=\ln A\), \(\chi=\rho+u/4\), and \(\mu=2a\) for a unit coordinate cell. In the symmetry-reduced proper-time calculation the kinetic part stays unchanged. The conformal-lapse potential is \(B\delta E=A W(\rho,r)\). The formula above implies
\[
 0\le W\le \min\{12 a m^2e^{2\rho},\,2ak^2\sinh^2 r\}.
\]
Along with the nonnegative radial shape kinetic term it implies a branch statement. In \((A,\chi)\) the classical conformal constraint reads \(-p_Ap_\chi/\mu+K/(\mu A)+A W=0\), where \(K=p_r^2\) after removal of the angular momentum by the spatial constraint. For a wave, \(p_\chi\) cannot cross zero on a regular solution: it would require \(r=p_r=0\), which is an invariant zero-wave solution by smooth ODE uniqueness. At finite range \(p_\chi\) need not be constant. The conclusion concerns the symmetry-reduced normal constraint. Off this sector the original finite-range constraints have a verified first-class obstruction. [Off-sector lapse test](SHARED_DARK_LAPSE_CONSTRAINTS.md)

For a total-volume clock \(T=\ln(AB)\), set \(x=u-2T/3\). A positive reduced quantization uses the radial part \(K=-\hbar^2(\sinh r)^{-1}\partial_r(\sinh r\,\partial_r)\) of the smooth hyperbolic-plane Laplacian, imposing angular invariance after quantizing. On \(L^2(dx\,\sinh r\,dr)\), the physical generator in this ordering is
\[
 H_T=\frac2{\sqrt3}
  \left[p_x^2/3+K+\mu e^{2u}W(T/3-x,r)\right]^{1/2}.
\]
This is a quantization after solving the reduced scalar constraint. The potential under the square root is a positive bounded multiplication operator, uniformly bounded by \(12\mu a m^2 e^{2T}\) for every \(x,r\). The regular radial operator satisfies \(K\ge\hbar^2/4\), by completing the square with \(\partial_r+1/2\) and integrating with the radial measure. The square root therefore exists on the common free form domain. Its difference from the free generator is bounded by a constant times \(m^2 e^{2T}/\hbar\) using the square-root resolvent identity. Pointwise continuity of the bridge integral and this bound imply strong continuity on finite time intervals. The bounded perturbation in the interaction picture defines a unitary propagator. Because \(e^{2T}\) is integrable at \(T=-\infty\), the free interaction-picture evolution has a unitary asymptotic limit there; both it and its inverse converge in norm. This is a statement about log-volume time, with volume tending to zero. It supplies no extension through a degenerate metric. The physical volume on a fixed clock slice is \(e^T I\). The positive wave Hilbert space thus evades the bare signed-volume passivity test in this reduced model.

There is a subtler limitation if one uses area as clock and tries to measure the longitudinal length sharply. On the expanding branch \(P=-p_\rho>0\) the conjugate log-length can be sampled by Fourier transforming a wavefunction extended by zero to negative \(P\). Bounded length windows then define a positive operator-valued measure. No nonzero such wavefunction can have finite mean of \(B=e^\rho\) for this particular measurement. Indeed a finite mean would give an exponentially weighted \(L^2\) transform on the positive \(\rho\) half-line. Its inverse Fourier transform extends holomorphically into a strip with uniformly bounded \(L^2\) norms on a narrower strip. A Hardy function with boundary values zero on the open negative-momentum interval must vanish (equivalently extend it by zero across that interval in the distributional Cauchy–Riemann equation). For example the normalized half-line momentum packet proportional to \(e^{-\ell P}\) in \(\hbar=1\) units gives the log-length density \(\ell/[\pi(\rho^2+\ell^2)]\). This packet illustrates the measurement on the branch Hilbert space. Bounded-volume readouts and using volume itself as clock remain well-defined. The physical observables of a full quantum constraint theory would have to be derived in that theory.
