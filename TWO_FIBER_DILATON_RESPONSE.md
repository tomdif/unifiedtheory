# Affine focusing from the density of transverse vacuum modes

A tower of massive Gaussian modes on a two-dimensional base yields a sharp condition for Einstein focusing. With one common covariant proper-time cutoff, the longitudinal kinetic density of the field must be proportional to the physical area of the transverse fiber. Both polarizations, the curvature coupling, and the area-gradient coefficient then come from the same vacuum trace. A Hamiltonian cutoff with an ordinary fixed laboratory clock applied to the same wave equation gives a different answer. The difference persists at arbitrarily low external frequency.

## The mode calculation

Work on a smooth closed Euclidean base with metric \(h\), or with compactly supported variations and boundary terms removed. The two Killing coordinates are continuous with momentum density \(d^2p/(2\pi)^2\) per coordinate area. Their metric is \(Q=A S\), with \(S>0\) symmetric and unimodular. For each momentum take the positive real scalar form
\[
 \frac12\int\sqrt h\, Z(A)\big(|d\phi|^2+
 [m^2+p^TQ^{-1}p]|\phi|^2\big),\qquad m>0.
\]
Pair momenta according to real-field Fourier normalization. Both the Hilbert norm and the quadratic form use the density \(Z(A)\). For an ordinary scalar integrated against the physical transverse volume, \(Z=A\). The uniform mass and dispersion do not determine this norm. An inhomogeneous zero-transverse-momentum wave measures it through the drift \(d\log Z\cdot d\phi\) in its equation of motion. Write \(u=\log A\), \(b=d\log Z/du\) and \(P_i=S^{-1}\partial_iS\).

The unitary map \(\chi=\sqrt Z\,\phi\) puts the operator in base measure \(\sqrt h\). Its scalar potential is \(U+E_Z\), where
\[
 U=m^2+p^TQ^{-1}p,\qquad
 E_Z=\tfrac12\Delta_h\log Z+\tfrac14|d\log Z|^2 .
\]
Define the determinant through one common heat time \(\tau\) for all momenta. At order two in base derivatives the integrated heat kernel per mode is
\[
 (4\pi\tau)^{-1}\int\sqrt h\,e^{-\tau U}
 \left[1+\tau(R_h/6-E_Z)-\frac{\tau^3}{12}|dU|^2\right].
\]
For example, a Gaussian bridge for the Laplacian has covariance \(2\tau(\min(v,w)-vw)\). The quadratic Taylor term in the potential yields \(-\tau^2\Delta U/6\), and two linear insertions give \(+\tau^3|dU|^2/12\). Integration by parts produces the displayed negative coefficient. The curvature term is the scalar Laplacian's first heat coefficient. This is a derivative expansion for gapped modes. On closed finite bases winding terms depend on global geometry; the local calculation applies in a large-volume expansion or in the small-time local asymptotic.

At any base point change fiber momentum to \(p=\sqrt A\,S^{1/2}\sqrt y\,n\), where \(n\) runs over the unit circle. The fiber heat trace contributes \(A/(4\pi\tau)\) and its normalized radial second moment is \(\langle y^2\rangle=2/\tau^2\). Angular averaging kills \(\langle n^T(S^{-1/2}dS S^{-1/2})n\rangle\) and gives \(\operatorname{tr}(P_iP_j)/4\) for the product of two such factors. Thus
\[
 \langle |dU|^2\rangle={2\over\tau^2}
       \big(|du|^2+\tfrac14\operatorname{tr}(P_iP^i)\big).
\]
Finally, integration by parts in \(-\int\sqrt h A E_Z\) gives \(\int\sqrt h A (b/2-b^2/4)|du|^2\), including for nonconstant \(b\). The coefficient of \(\tau/6\) in the combined local heat trace, after factoring out \((4\pi\tau)^{-2}e^{-m^2\tau}\), is
\[
 \mathcal B[Z]=\int\sqrt h\,A\left[
 R_h+\left(\tfrac12-\tfrac32(b-1)^2\right)|du|^2
          -\tfrac14\operatorname{tr}(P_iP^i)\right].
\]
Consequently \(Z\propto A\) is the unique choice in this minimally coupled class yielding the complete two-Killing Einstein term on every profile. Its coefficient in Euclidean \(\tfrac12\operatorname{Tr}\log\) with lower heat time \(\epsilon>0\) is \(-C_\epsilon\), where
\[
 C_\epsilon=\frac{1}{12(4\pi)^2}
 \int_\epsilon^\infty \frac{e^{-m^2\tau}}{\tau^2}\,d\tau >0 .
\]
This determines the ratios and leaves a cutoff-dependent Newton scale for a single field. The same ratios survive any common scalar spectral weight for which the two-derivative coefficient exists and is nonzero. Higher-derivative terms and uniform vacuum energy are separate. Adding the allowed curvature coupling \(\xi R_h\phi^2\) changes the base curvature coefficient at fixed flat-base responses. Minimal curvature coupling is a physical assumption.

After continuation to a Lorentzian base, allow independent variations of its metric. On an affinely parameterized null geodesic with \(r=\sqrt A\), the null component of the base metric variation gives
\[
 r''=-\frac r8\operatorname{tr}(P_\lambda^2)
                -3(b-1)^2\frac{(r')^2}{r}.
\]
A pulse about a background with zero incoming expansion tests its first term at quadratic order in shear. A ray with nonzero initial expansion also tests the density gain even at constant shape. For constant \(b\), the latter ray conserves \(r^{3(b-1)^2}r'\). Microscopic dynamics making the base lapse and shift enforce stationarity remains an additional requirement.

## Direct finite-momentum response

An independent check uses scalar heat semigroups in flat base measure. Vary \((u,\log S)=(d f, H f)\) times a small amplitude, where \(H\) is traceless symmetric, and \(f\) is a real plane-wave profile of unit mean square. Define \(x=\tau k^2\), \(G=d^2+\operatorname{tr}(H^2)/4\) and \(F(x)=\int_0^1 e^{-xv(1-v)}dv\). Duhamel's formula gives the difference of Hessians at \(k\) and zero, divided by the unperturbed trace per unit volume,
\[
 2G(F-1)+ d^2\left[b x F+\frac{b^2 x^2}4 F-\frac{b^2 x}2\right]
\]
for \(Z=A^b\). Its slope at zero is \(d^2[1/6-(b-1)^2/2]-\operatorname{tr}(H^2)/12\). This samples both shears and the trace. To measure the curvature coupling, take separate unit waves in \(u\) and in the conformal factor of \(h=e^{2\omega}\delta\). In flat half-density variables the Weyl vertex is \(-[l^2+(l+k)^2]f\) and the area vertex is \(-(y+b k^2/2) f\), with the transverse momentum in physical units. Their mixed heat Hessian difference is
\[
 (1+bx/2)\int_0^1 [2+x(1-2v(1-v))]e^{-xv(1-v)}dv-2-bx .
\]
Its slope is \(1/3\), independently of \(b\), in agreement with \(\int\sqrt h A R_h=2\int \partial A\cdot\partial\omega\) on this base. The test integrates the two operator vertices over internal momenta and checks both finite-momentum formulas and their slopes. [Direct numerical test](scripts/tensor_fiber_volume_heat.py)

## A physical cutoff which distinguishes the mechanisms

For a static flat laboratory clock and a fixed set of spatial momenta, each independent real oscillator has frequency \(\Omega^2=l_z^2+m^2+p_\perp^2/A\) at \(S=I\), with ground-state Gaussian precision \(Z\Omega\). Its vacuum-to-two-quanta derivative matrix element has squared magnitude \(|\partial_u\log(Z\Omega)|^2/8\). The excitation gap is \(2\Omega\), so its contribution to the coefficient of \(\dot u^2\) in the adiabatic Lagrangian is \(|\partial_u\log(Z\Omega)|^2/(16\Omega)\). At \(A=1\) and a fixed spherical three-momentum cutoff one obtains
\[
 \int_{|\mathbf k|\le\Lambda}\frac{d^3k}{(2\pi)^3}
 \frac{[b-p_\perp^2/(2\Omega^2)]^2}{16\Omega}
 =\frac{\Lambda^2}{64\pi^2}\left[(b-1/3)^2+1/45\right]+o(\Lambda^2).
\]
At physical volume density \(b=1\) this gives \(+7\Lambda^2/(960\pi^2)\), whereas the fixed-base Euclidean area coefficient from the common covariant trace is \(-C_\epsilon/2\). The former is a sum of transition probabilities in a positive matter Hilbert space. A common proper-time weighting of an external geometric spacetime history specifies different short-distance contact terms. Measuring \(Z\), the flat dispersion, and the polarizations does not establish that weighting for a dynamical clock.

This distinction also matters when comparing a renormalized two-dimensional determinant at each transverse momentum with a jointly regulated four-dimensional theory. Separate subtraction at every momentum can change local geometric coefficients. [Frolov, Sutton and Zelnikov, *The Dimensional-Reduction Anomaly*](https://arxiv.org/abs/hep-th/9909086)

## Finite curvature and shear in a different dispersion model

For comparison, consider canonically normalized two-dimensional carriers with \(Z=1\), fiber dispersion \(U(s)>0\), \(s=p^TQ^{-1}p\), and finite asymptote \(U_\infty>0\). Assume \(s\log(U/U_\infty)\to0\) at both endpoints and convergence of the following integrals. The two-derivative coefficients relative to the uniform asymptotic reference, per real scalar on its carrier metric \(h_c\), are
\[
 \int\sqrt{h_c} A\Big[C_R R(h_c)+D(|du|^2+\tfrac14\operatorname{tr}P_iP^i)\Big],
 \quad C_R={1\over192\pi^2}\int_0^\infty\log(U/U_\infty)ds,
 \quad D={1\over384\pi^2}\int_0^\infty (s\partial_s\log U)^2ds.
\]
These follow from the scalar two-dimensional heat coefficient and bubble. Before the transverse integral the respective coefficients are \(R\log U/(48\pi)\) and \(|d\log U|^2/(96\pi)\). In the zero-temperature, infinite-base-volume limit one real scalar plus one physical two-dimensional Majorana fermion of the same mass cancels the uniform vacuum energy mode by mode. In that pair both derivative coefficients are multiplied by \(3/2\). Squaring the Dirac operator adds \(R/4-\gamma\cdot\partial\sqrt U\). Its Majorana weight is \(-\frac14\operatorname{Tr}\log\) over two spinor components. Two derivative-mass insertions give the pair's total kinetic coefficient \(|d\log U|^2/(64\pi)\). The mass-independent topological reference and higher-order or finite-size contributions require their own prescription.

Matching the curvature scale and both shear scales requires \(C_R=-D\), equivalently \(\int v^2 ds=2\int v ds\) for \(v=s\partial_s\log U\). No smooth nonconstant, monotone saturating profile with \(0\le v\le2\) meets this condition. For the explicitly chosen profile \(\log(U/U_\infty)=-15/(1+s/s_0)^2\) both integrals match and \(D=5s_0/(64\pi^2)\) per scalar. A separate operational clock relation \(h_c=A^{3/2}h\) then changes the net area coefficient to \(-D/(2A)\), since \(\int\sqrt{h_c} A R(h_c)=\int\sqrt h[A R(h)+(3/2)A|du|^2]\). The carrier vacuum alone measures \(h_c\). The prescribed dispersion, the reference-clock calibration and the base variation are independent inputs in this example. The simpler common-heat-time mechanism above has no such clock recalibration.
