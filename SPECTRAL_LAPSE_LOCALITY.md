# Disjoint clock readings in a filled microscopic vacuum

An instantaneous occupation reading of a massive band has a finite spatial range. Exact classical refoliation tests can distinguish that range even with weak clocks on a flat, time-symmetric slice. The effect concerns the vacuum reduction of the detector. Restoring the fast fermionic paths changes the equal-time comparison.

## Local metric response of the occupation

In thermodynamic flat three-space consider the volume-subtracted response
\[
 {\cal B}_m[N]=48\pi m^3\left\{\mathrm{Tr}\,[N(m^2+D_g)^{-2}]
               -\frac{1}{8\pi m}\int N\,dV_g\right\}
\]
against smooth compact or Fourier test profiles. For infinite-volume Fourier tests use coefficients per coordinate volume. Conjugate \(D_g=-\Delta_g\) to fixed half-densities. Under a metric strain \(h e^{ikx}\), its plane-wave insertion between \(p\) and \(p+k\) is
\[
 -(p+k)_i h_{ij}p_j-|k|^2\operatorname{tr}h/4 .
\]
In particular set \(k\) along the third axis and \(h_{11}=1\) as the only component. If \(M_u^2=m^2+u(1-u)|k|^2\), differentiating both resolvents and subtracting the volume variation gives the unamplified response
\[
 \frac{1}{16\pi}\left[\int_0^1
       \left(\frac1{M_u}+\frac{|k|^2}{4M_u^3}\right)du-\frac1m\right].
\]
Rotational invariance and covariance extend this calculation to every \(h\). The local first-order observable is \(F(|k|^2/m^2)R^{(1)}(k)/2\), with
\[
 F(z)=\frac6z\left[\frac{2}{\sqrt z}\arctan\frac{\sqrt z}{2}
                         -\frac4{4+z}\right]
     =3\int_0^1\frac{s^2\,ds}{(1+zs^2/4)^2}.
\]
It is positive and strictly decreasing from one. The two formulas yield \(F(z)=1-3z/10+O(z^2)\). The real-space kernel is especially simple,
\[
 {\cal F}_m(r)=\frac{3m^3}{\pi}E_1(2mr),\qquad
 E_1(t)=\int_t^\infty e^{-u}\,du/u .
\]
Indeed \(F=6m^2[(|k|^2+4m^2)^{-1}-\int_0^1(|k|^2+4m^2/s^2)^{-1}ds]\). This is a normalized, strictly decreasing kernel with a tail at every finite separation. The response differs from the previously measured, uniform-lapse second variation in a TT strain. [Independent three-dimensional spectral integration and clock tests](scripts/tensor_york_spectral_clock_tail.py) · [Uniform-lapse TT stiffness](scripts/tensor_york_vacuum_stiffness.py)

## A curvature change that no spatial displacement can supply

Use the independently calibrated, local, nondegenerate DeWitt kinetic response in the unreduced normal clock. Choose the sign and units in which the Einstein commutator on a flat metric gives \(2(N\partial_i\partial_jM-M\partial_i\partial_jN)\). For this detector it instead gives
\[
        \delta g_{ij}=2[N\partial_i\partial_j({\cal F}_m*M)
                        -M\partial_i\partial_j({\cal F}_m*N)] .
\]
This uses only one derivative of the potential at flat space and one momentum Hessian at rest. It does not assume a regular volume-time coordinate at zero extrinsic curvature. For clock waves \(N=e^{ikx},M=e^{ilx}\), project on the plane perpendicular to \(k+l\). The projection contains \(2(F_k-F_l)(P k)\otimes(P k)\). Nonparallel wavevectors of unequal lengths give nonzero TT and scalar-curvature signals, although an infinitesimal spatial relabeling of flat space gives zero for both. At \(k=(1,0,0), l=(0,2,0),m=1\) the normalized plus component is \(0.379771850\) and the scalar-curvature coefficient is \(2.685392503\). Real clock experiments isolate the complex Fourier coefficient by bilinearity. An arbitrary positive average of finite-mass detectors also gives a strictly decreasing gain. A signed two-mass combination \(2{\cal B}_{\sqrt{2}m}-{\cal B}_m\) cancels the leading \(m^{-2}\) error without closing the algebra at finite mass.

There is also a comparison with strictly disjoint nonnegative profiles. Take \(M\) a smooth radial, nonnegative, nonzero bump in a ball about the origin and put \(v={\cal F}_m*M\). Choose \(N\) with support outside that ball and with \(N_{ij}=-\lambda e_i e_j\) at the center of its own bump, where \(e\) points radially from the origin and \(\lambda>0\). Such a bump can be flat to second order in its two transverse directions. At that point the linearized scalar curvature of the commutator metric is \(4\lambda v'(r)/r\). It is strictly negative since \({\cal F}_m'<0\) and the point lies outside the support of \(M\). The script evaluates \(-0.023265445\) for radius \(r=1.5,\lambda=m=1\) and the specified source bump. Disjoint classical normal deformations in GR have zero bracket. Changing the lapse interpretation or adding a spatial coordinate shift to this flat background cannot generate the measured intrinsic curvature.

More generally, any onsite invertible normal momentum Hessian and off-shell commutation for disjoint clocks require that the metric derivative of \(V[M]\) vanish outside the support of \(M\). This follows by choosing \(N\) freely on that complement and testing the metric there. If the kinetic Hessian has the Einstein value and the *whole* off-shell displacement agrees with Einstein, the difference from the Einstein potential obeys \(\delta(V[M]-V_{\rm E}[M])/\delta q(x)=M(x)A(q;x)\). This follows by comparing with a uniform lapse in their two-clock brackets. Integrating this one-form along any smooth metric path excludes any functional cross-dependence of the potential density on remote metric changes. This condition on the support of a functional derivative places a direct constraint on possible microscopic detectors.

## What the full fermionic clock does

An actual finite switch distinguishes an instantaneous vacuum readout from bare equal-time transport. Use a six-site periodic chain, two orbitals per site, and a shape flip changing a single bond in \(D\). Read the first-orbital number at a distant site. On the tensor product of geometry and fermions the bare flip and the number commute. The occupied vacua of the two shapes are different. In the encoded space the flip is multiplied by their Slater overlap and the number has different diagonal values. Their commutator matrix element was \(-0.0003218301\) at the tested parameters. Inserting the omitted one-particle/one-hole intermediate states gave the opposite value and canceled it to \(6.4\times10^{-17}\). Only this excitation sector is needed on the number-operator side of the matrix element. This is an exact finite Hilbert-space identity.

During an actual small linear ramp of a bond, each static susceptibility contribution at bright energy \(E_b\) is multiplied, for the real apparatus, by \(1-\sin(E_b T)/(E_b T)\) in units \(\hbar=1\). This follows by integrating the first-order transition amplitude in time. Fast and slow ramps therefore give different remote signals. Direct fermion evolution reproduced the linear response to within \(1.5\times10^{-11}\) at the tested perturbation size. At duration \(T=0.65\) the response was \(-0.54329\) times its equilibrium value. Bare commutation alone cannot establish that the moving occupied band carries the correct local clock algebra. [Finite vacuum, virtual paths, and real ramp](scripts/tensor_york_vacuum_clock_echo.py)

Increasing the mass and scaling the gap and readout together gives a [curvature Hamiltonian on live quantum geometry](LIVE_QUANTUM_CURVATURE_CLOCK.md). A separate [two-hop scalar clock](LOCAL_QUANTUM_METRIC_SWITCHES.md) uses compactly supported measurements of the diffusion generator rather than a finite-mass equilibrium density.

## A sum rule for every nonnegative radial occupation

Write \(h(p^2)\ge0\) for a radial scalar spectral filling with finite flat density \(n_h=\int h(p^2)d^3p/(2\pi)^3\). Under a transverse metric variation of wave number \(k>0\), the excess over the local volume response has coefficient \(C_h(k)\) times the linearized scalar curvature. For sufficiently smooth decaying fillings, varying the half-density scalar Laplacian gives the divided difference \(-[p_x^2+k^2/4][h((p+k\hat z)^2)-h(p^2)]/[(p+k\hat z)^2-p^2]\) for the transverse strain \(h_{xx}\). Translate and reflect the first term and take the principal value of the separated terms. The azimuthal average replaces \(p_x^2\) by \(p^2(1-\cos^2\theta)/2\). Integrating over the remaining angle and subtracting \(n_h/2\) gives
\[
 C_h(k)=\frac1{2k^2}\int h(p^2)d(2|p|/k)\frac{d^3p}{(2\pi)^3},
 \qquad d(t)=\tfrac12\left[\tfrac{t+t^{-1}}2\log\left|\frac{1+t}{1-t}\right|-1\right].
\]
This positive integral also defines the distributional response for general finite-density fillings by approximation. The logarithmic singularity at \(t=1\) is integrable. In fact \(d(t)=d(1/t)\), and for \(0<t<1\),
\[
 d(t)=\sum_{j\ge1}\frac{2j\,t^{2j}}{(2j-1)(2j+1)} .
\]
Termwise integration and telescoping give \(\int_0^\infty d(t)\,dt/t=1\). Positivity and a change of variable thus give the exact sum rule \(\int_0^\infty 2k C_h(k)\,dk=n_h\). No finite-density scalar spectral filling of this type can give a nonzero constant response to curvature at all wave numbers. This extends the one-mass form-factor obstruction to a continuum of candidate occupations. Independent quadrature reproduces the resolvent response at four momenta. [Sum-rule and divided-difference checks](scripts/tensor_york_spectral_clock_tail.py)
