# Causality selects linearized Einstein exchange in a six-component spin model

The two propagating tensor polarizations of the free spin construction already have a measured wave pole. Its four constrained directions can supply the density, current and pressure terms in linearized gravity. In the family below, requiring a causal response to independently variable conserved sources fixes the relative couplings, up to one sign invisible in that response. The calculation uses the native divergence and scalar-curvature rows and a proposed way of coupling sources to those rows. It assumes a common clock, a symmetric conserved probe stress, and a finite-speed limit for its retarded response. It uses no gravitational action or prescribed covariant exchange numerator.

## Local source couplings on the existing six oscillators

Use the Gaussian limit of the [spin parent](TENSOR_WAVE_VOLUME_LIMIT.md). For each nonzero staggered wavevector \(k_i=2\sin(\theta_i/2)\), write \(K=|k|\), \(n=k/K\), \(P_\perp=I-nn^t\). The two native rows in a common sign convention are
\[
 DQ=iQk,\qquad BQ=K^2\operatorname{tr}(P_\perp Q).
\]
Both are local differences, as \(K^2P_\perp=K^2I-kk^t\). The free Gaussian penalty on each quadrature is proportional to \(4\|D\cdot\|^2+\|B\cdot\|^2\). The slow Hamiltonian in canonical clock units, temporarily omitting the small pin, is \((\|P\|^2+K^2\|Q\|^2)/2\). The scalar \(B\) and the three rows of \(D\) span the four orthogonal-to-wave directions. We use \(S=T^{ij},\, j=T^{0i},\,\rho=T^{00},\,p=\operatorname{tr}S\) for the source. Overall coupling \(g\ne0\) is calibrated on the propagating shear. Consider local shifts of the penalty minima,
\[
 DQ=0,\quad DP=d g j,\qquad BQ=c g\rho,\quad BP=e g\dot\rho=-e g\,\operatorname{div}j,
 \qquad H_{\rm slow,int}=g Q:(S+h\rho I).
\]
The symbols on the right denote classical source histories. At finite stiffness replace each equality by the original positive square with the indicated center. In the canonical quantum theory centering a pair of stiff conjugate quadratures means displacing an oscillator. Its zero-point fluctuations remain present. All terms above are local before elimination. The clock conversion between the two quadratures is the unit free kinetic coefficient.

Use time convention \(e^{-izt}\) and conservation \(z\rho=k\cdot j,\, z j=Sk\). Write \(j_L=(n\cdot j)n,\,j_T=j-j_L,\,v=z/K\). In the hard-constraint limit the normal displacements are
\[
 Q_0=\frac{c g\rho}{2K^2}P_\perp,\qquad
 P_0=-\frac{i d g}{K}\big(jn^t+nj^t-(n\cdot j)nn^t\big)
       -\frac{i z e g\rho}{2K^2}P_\perp .
\]
They belong to displaced normal oscillator vacua. For classical sources the retarded exchange follows from their quadratic response, including the canonical one-form \(P:\dot Q\). Its contribution survives when these normal coordinates follow a time-dependent source.

Define the kernel as twice the stationary quadratic in \(H-P:\dot Q\), divided by \(g^2\), with retarded frequency continuation; bilinear responses follow by polarization. In the following formulas squares denote analytic pairings of opposite Fourier arguments. For real off-shell frequency one may conjugate the first source. With \(S_{\rm TT}=P_\perp SP_\perp-\tfrac12P_\perp\operatorname{tr}(P_\perp S)\), the elimination yields
\[
 \mathcal K=-\frac{|S_{\rm TT}|^2}{K^2-z^2}
 +\frac{2d^2 |j_T|^2+J |j_L|^2+C\rho^2+c\rho p}{K^2},
 \quad J=d^2-c+\tfrac12e^2-ec,\quad C=\tfrac12c^2+2ch .
\]
For example, the scalar displacement couples to \(\operatorname{tr}(P_\perp S)=p-v^2\rho\), explaining the \(-c\) in \(J\). Inserting \(P_0, Q_0\) in \(-2P_0:\dot Q_0\) gives \(-ec\,|j_L|^2/K^2\) in these units. The unshifted TT modes contribute their two ordinary retarded oscillator poles.

## Determination from a finite signal speed

A tempered retarded distribution supported in a finite-speed cone has a spatially analytic Fourier transform near \(k=0\) for fixed \(z=i\nu,\ \nu>0\). The exponential time weight dominates the spatial exponential throughout a neighborhood of that point. This is a necessary condition on the *limiting complete response* to compactly supported conserved probes. Each arbitrary compact symmetric source potential \(U_{ij}\) produces such probes by \(S_{ij}=\partial_t^2 U_{ij},\ j_i=-\partial_t\partial_j U_{ij},\ \rho=\partial_i\partial_j U_{ij}\). This lets all six spatial components vary independently at fixed nonzero complex frequency. The factors of \(z\) from differentiating the probes do not affect spatial analyticity. The test uses signed response variations of independent sources.

Let \(A=Sn\), \(b=n^tSn\), \(t=K^2/z^2\). Conservation gives \(j=(K/z)A,\,\rho=t b\). In \(z^2\mathcal K\) the direction-dependent terms of degree zero in \(K\) are
\[
  (2d^2-2)|A|^2+(\tfrac12+J-2d^2)b^2+(1+c)pb .
\]
The other constant is \(S:S-p^2/2\). For this expression to have a direction-independent limit for all \(S\), the three displayed coefficients must vanish. To see independence, take traceless \(S=\operatorname{diag}(1,-1,0)\). Directions \(e_3,(e_1+e_2)/\sqrt2,e_1\) isolate the first two coefficients. A matrix with nonzero trace and unequal eigenvalues then tests the third. Thus \(d^2=1,\ c=-1,\ J=3/2\), and the last equation reads \((e+1)^2=0\).

At second order in \(K\) the only possibly nonanalytic term is \(t(1/2+C)b^2\). For \(S=\operatorname{diag}(1,0,0)\), its spatial dependence is proportional to \(k_1^4/|k|^2\), which has no quadratic Taylor polynomial at zero. The other terms at this order are genuine polynomials in \(k\). Hence \(C=-1/2\) and \(h=1/2\). An analytic local contact kernel cannot cancel either angular defect. Higher derivative or extra nonanalytic source ports enlarge the model class.
\[
 |d|=1,\qquad c=e=-1,\qquad h=\tfrac12 .
\]

Substitution and conservation now give identically
\[
 \boxed{\displaystyle
 g^2\mathcal K=
 -g^2\frac{T_{\mu\nu}T^{\mu\nu}-\tfrac12(T^\mu{}_\mu)^2}{K^2-z^2}.}
\]
This is the linearized Einstein kernel between conserved stresses with signature \((-+++)\). Static dust, stationary transverse momentum and moving pressure have the required relative weights. The full expression contracted with the compact differential probes above is causal in the continuum. Retarded causality for genuinely local microscopic observables and the survival of this interaction at finite graviton coupling are separate tests. The attractive normalization is determined by the externally calibrated \(g^2\). Both signs of \(d\) give the same hard exchange. The need for direct current interactions with only two radiative helicities has a long history. The result here is the determination of these source shifts within this particular lattice Hamiltonian. [Weinberg on direct couplings of conserved currents](https://doi.org/10.1103/PhysRev.138.B988) · [Earlier construction using extra scalar channels](TRACEFUL_TENSOR_STIFFNESS.md)

## Finite stiffness and an accessible control experiment

For a normal direction with eigenvalue \(\mu\in\{2K^2,2K^2,4K^2,2K^4\}\) the original canonical oscillator adds \(\sigma=R^2\mu\) to both the kinetic and coordinate stiffness around its displaced center. At fixed nonzero \(k,z\), staying off a pole, translate \((Q,P)\) by the displayed section. The remaining driving force in the normal directions is the normal projection of
\[
 ((K^2Q_0+\dot P_0)+g(S+h\rho I),\ P_0-\dot Q_0).
\]
In the doubled energy convention the correction is minus the quadratic form of this force with the inverse frequency block
\(\left(\begin{smallmatrix}K^2+\sigma&-iz\\iz&1+\sigma\end{smallmatrix}\right)\).
This gives an explicit finite-regulator check and convergence at fixed nonzero momenta. A positive pin \(r\) replaces coordinate stiffness \(K^2\) by \(K^2+r\); the propagating pole and the normal section energy acquire the corresponding corrections. Homogeneous modes require a separate analysis or sources of zero spatial average.

For \(k=K e_3\), choose a static density-free, current-free pressure source \(S=\operatorname{diag}(p/2,p/2,0)\). Its Einstein exchange vanishes. At finite \(R\) the actual static energy of its transverse trace in the unpinned Gaussian Hamiltonian is
\[
 -\frac{g^2|p|^2}{4K^2(1+2R^2K^2)}.
\]
The relative residue vanishes down to the smallest nonzero box momentum only when \(R^2K_{\min}^2\to\infty\). A box-scale hard limit must respect that ordering. This source can be isolated by differences of ordinary free massive-scalar elastic probes. For incoming and outgoing momenta \((p_\perp,\mp K/2)\), average over transverse directions \(\pm x,\pm y\) at speed parameter \(|p_\perp|=b_0\). Apart from common state normalization, \(\rho=2(m^2+b_0^2)\), \(j=0\), and \(S_{xx}=S_{yy}=b_0^2+K^2/2\). Two such measurements with different \(b_0\) cancel their density component while retaining pressure when \(K^2\ne2m^2\). The test uses a Fourier component of a transition stress.

The construction identifies a possible constraint-mediated interaction and a falsifiable finite-stiffness signature. The choice of source ports and the assumed finite-speed limit still require microscopic justification. Exchange between prescribed conserved sources supplies neither the self-source of the tensor wave nor an operator algebra of nonlinear spacetime deformations. [Direct six-oscillator and analytic checks](scripts/tensor_shifted_spin_exchange.py) · [Separated matter test for an unshifted tensor source](TT_MATTER_CAUSALITY.md)

At a fixed box, positive pin and fixed observation time, the actual finite-spin evolution for smooth prescribed sources converges in norm as capacity grows. The normal coherent state's phase supplies the canonical one-form used in the moving-source calculation. Spatial and temporal continuum limits here are ordered. Replacing the prescribed sources by local quantum matter changes their commutators and creates a distinct constraint problem. [Finite-spin convergence and geometric phase](FINITE_SPIN_STATIC_GAUSS.md) · [Moving matter and the flat-vacuum lapse test](FLAT_VACUUM_LAPSE_TEST.md)

For two independent moving quantum registers the finite-spin model reproduces mixed Born exchange at fixed nonresonant transfer. For one lattice scalar at fixed coupling, four neighboring momentum constraints have a joint error bounded away from zero in every normalized state. [Quantum-register exchange](QUANTUM_MATTER_SPIN_GAUSS.md) · [Four-site error bound](SPATIAL_CURRENT_ROW_FLOOR.md)
