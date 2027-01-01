# A conformal-base measurement tests the coefficient of null focusing

The [two-fiber scalar vacuum](TWO_FIBER_VACUUM_SHEAR.md) assigns the same inertia to both gravitational shears. Measuring the coefficient of transverse area times base curvature gives a different coupling. The discrepancy follows directly from the Gaussian determinant. It persists throughout a class of local mass and clock calibrations.

## The geometry and the measured gradient

Use a periodic square Euclidean base and \(h_{ab}=e^{2\rho}\delta_{ab}\). Write \(Q=A S\), with \(\det S=1\). For each transverse momentum let the elementary scalar have the usual two-dimensional conformal metric coupling. The base gradient form has \(\sqrt h h^{ab}=\delta^{ab}\), so it retains its unit hopping. The base area density multiplies its local rest energy. The positive onsite precision is therefore
\[
d_i(p)=4+a^2 e^{2\rho_i}\big(m^2+p^TS_i^{-1}p/A_i\big),\qquad m>0 .
\]
The locally normalized weight remains \(\Gamma=\tfrac12\int_p[\operatorname{Tr}\log(D-T)-\sum_i\log d_i]\). The choice specifies how proper base-scale changes act on an individually normalized two-dimensional scalar for each \(p\). Other physical couplings could place geometry on the links. This experiment keeps the measured base grid and its hopping.

At a uniform reference write \(A_i=Ae^{\alpha_i}\), \(S_i=\exp(2\sigma_i\,{\rm diag}(1,-1))\), and \(\rho_i=0\). All densities below are per coordinate base area and transverse coordinate area. For each fixed \(p\) let \(G(l)\) denote the homogeneous propagator and \(d_b=\partial_b d\) its onsite precision vertex for the field \(b\). For any normalized standing wave at momentum \(k\), its Hessian minus the Hessian at zero momentum is
\[
\mathcal H_{bc}(k)-\mathcal H_{bc}(0)
=\frac1{4a^2}\int_{p,l}d_b d_c\, [G(l+ak)-G(l)]^2 .
\]
Indeed the second variation of the trace log has a local term and a bubble. The local terms and the normalization Hessian cancel in the difference. Shifting the loop momentum symmetrizes the two remaining bubbles and yields the square. The identity applies on the finite periodic grid with the corresponding normalized sum over \(l\). It controls momentum dependence independently of a local potential.

Put \(x=a^2m^2\), \(t=a^2|p|^2/A\), \(b(l)=x+4-2\cos l_t-2\cos l_z\), and \(J_n=\int_{\rm BZ}d^2l\,(2\pi)^{-2}\sin^2(l_z)/b(l)^n\). Then \(G=(t+b)^{-1}\). The three vertices in the order area, conformal scale, plus shear are
\[
d_\alpha=-t,\qquad d_\rho=2(x+t),\qquad d_\sigma=-2t\cos 2\varphi ,
\]
where \(\varphi\) is the transverse momentum angle. Define \(H_{bc}=\lim_{k\to0}[\mathcal H_{bc}(k)-\mathcal H_{bc}(0)]/k^2\) in an infinite base, or from the local long-wavelength expansion. Angular integration makes each scalar–shear entry zero. The transverse radial integrals \(\int_0^\infty t^n(t+b)^{-4}dt\) for \(n=0,1,2\) give \(1/(3b^3),1/(6b^2),1/(3b)\), respectively. With \(I=A J_1/(6\pi a^2)\) the known shear inertia, the scalar block is
\[
 H_{\alpha\alpha}=\frac I2,\quad
 H_{\alpha\rho}=-I\left(1+\frac{xJ_2}{2J_1}\right),\quad
 H_{\rho\rho}=2I\left(1+\frac{xJ_2}{J_1}+\frac{x^2J_3}{J_1}\right).
\]
For \(a=.83,\ m=1.2\) this gives \(H_{\alpha\rho}/(-I/2)=2.287054229\) and \(H_{\rho\rho}/I=2.783141365\).

## The curvature coefficient required by gravity

For the twist-free block metric \(g=h\oplus A S\), the reduced Euclidean Einstein action contains \(-C\int\sqrt h A R_h\), with \(C=(16\pi G)^{-1}\). The pure plus-shear coefficient in the convention \(I|\partial\sigma|^2/2\) is \(I=4CA\). The curvature block obeys the exact conformal identity
\[
-C\int\sqrt h A R_h=2C\int A\,\partial^2\rho
                 =-2C\int \partial A\cdot\partial\rho .
\]
Thus the \(G\) inferred from the shear requires \(H_{\alpha\rho}^{\rm GR}=-I/2\) and \(H_{\rho\rho}^{\rm GR}=0\). This same curvature term supplies \((h_{ab}\Box-\nabla_a\nabla_b)A\) in the base metric equation; its null projection contains the area second derivative in the focusing law. The conformal experiment is a necessary check of this local covariant term. It does not directly actuate a null metric component or posit an independent lapse constraint.

Since \(0<xJ_2/J_1<1\), the source inferred from the mixed measurement is between two and three times the shear prediction, and the base scale has a positive gradient self-response. The scalar-block determinant equals \(I^2 x^2[J_3/J_1-(J_2/J_1)^2/4]>0\) by Cauchy–Schwarz. By contrast an area–curvature coupling with nonzero mixed term and vanishing conformal self term has negative determinant, irrespective of its area self term.

The constraint extends beyond the particular conformal calibration. For any smooth positive precision depending only on fields at the same site, the momentum-subtracted Hessian above is a Gram matrix. Positive independent species add such matrices. If the conformal self coefficient vanishes, its area cross coefficient must vanish as well. This rules out the required pair of coefficients for the stipulated onsite-only class, including invertible field redefinitions and functions of the geometry added at individual sites. Metric dependence of the hopping, derivative-dependent precision or normalization, and new constrained degrees of freedom are separate mechanisms.

One directional check is especially sensitive to the ultraviolet. The four-dimensional Weyl direction is \(\delta\alpha=2\,\delta\rho\) at fixed \(S\). Its inertia is \(2I x^2J_3/J_1\). As \(a\to0\) at fixed \(m>0\), \(xJ_3\to1/(16\pi)\), obtained by scaling \(l=\sqrt x\,u\) near the unique zero of the base Laplacian. The remainder away from this neighborhood tends to zero and the scaled integrand is bounded by an integrable multiple of \(|u|^2/(1+|u|^2)^3\). The Weyl inertia tends to \(A m^2/(48\pi^2)\) while \(I\) grows as \(A/a^2\). At zero rest mass the precision depends on \(\alpha-2\rho\) exactly at fixed \(S\); this last identity concerns the precision and needs no massless infrared determinant.

The [finite determinant check](scripts/tensor_two_fiber_conformal_base.py) evaluates a \(4\times5\) real-space Gaussian determinant, compares several independent directional second derivatives with the exact Fourier Gram expression, and independently integrates the massive radial response before reducing it to the three \(J_n\).
