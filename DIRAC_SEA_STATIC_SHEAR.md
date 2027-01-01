# Static shear stiffness of the massive sine Dirac sea

For the four-component naive Dirac fermion with eight cones, the normalized three-mass difference of the static filled-band energy has shear stiffness \(+1/(3\pi^2)\). This is the coefficient of \(\int (\partial_z h)^2\) in the long-wavelength response to a prescribed unit-volume shear. On this family it equals \(-1/(6\pi^2)\) times the integrated spatial scalar curvature. A native interband calculation gives the coefficient without putting a curvature term in the energy. [Executable lattice and interband tests](scripts/tensor_dirac_static_shear.py)

## Curved Dirac operator and subtractions

Take a static unit lapse with spatial coframe \((e^h dx,e^{-h}dy,dz)\), where \(h=h(z)\). Cartan's torsion-free connection has \(\omega^1{}_3=h'e^1\) and \(\omega^2{}_3=-h'e^2\). In the contracted spatial Dirac operator these give \(h'\gamma^3/2\) and \(-h'\gamma^3/2\). The volume density is one. Thus the symmetric nearest-neighbor discretization of the **contracted** curved Dirac Hamiltonian in this frame is
\[
 H_a=\beta m+\alpha_x e^{-h}D_x+\alpha_y e^hD_y+\alpha_zD_z,
 \qquad D_i=(T_i-T_i^\dagger)/(2ia).
\]
The tangential differences commute with \(h(z)\). The factors are therefore exactly Hermitian at finite spacing. This construction fixes the discretization on the specified axial family. Other choices of finite-spacing spin-link transport on general coframes require their own analysis. The cancellation uses the trace of the two directional logarithmic derivatives, as in the analogous Dirac-operator calculation on diagonal time-dependent frames. [Saha, spin connections in diagonal Bianchi I](https://arxiv.org/abs/1409.4993)

Fill all negative levels, with both negative-energy spin states occupied. Around \(h=0\) and at \(a=1\) the linear vertex for momentum transfer in \(z\) is \(V=-X\alpha_x+Y\alpha_y\), with \(X=\sin p_x, Y=\sin p_y\). The quadratic exponential contact is local in \(h^2\). Subtract the homogeneous energy and subtract the zero-transfer quadratic response with the same \(\langle h^2\rangle\). This removes the contact exactly. Define \(F(\mu)\) at \(\mu=ma\) as the coefficient of \(k^2 |h_k|^2\) in the remaining energy per lattice cell in lattice units, summing over all signed Fourier momenta. Take the thermodynamic and \(k\to0\) limits for each \(\mu>0\). The physical stiffness multiplying \(\int(\partial_z h)^2 d^3x\) is \(a^{-2}F(ma)\).

## The full lattice kernel

Let \(b=X^2+Y^2,c=Y^2-X^2,Z_\pm=\sin(p_z\pm k/2)\) and \(E_\pm^2=b+Z_\pm^2+\mu^2\). The second-order filled-band perturbation per momentum and per \(|h_k|^2\) is
\[
 W(k)=-\frac{b+[b(b+\mu^2+Z_- Z_+)-2c^2]/(E_-E_+)}{E_-+E_+}.
\]
This follows by taking the four-spinor trace of the two spectral projectors with the intervening vertices. Equivalently, the Euclidean-frequency integrand for \(W(k)\) is
\[
 \frac{2[2c^2-b(\omega^2+b+\mu^2+Z_-Z_+)]}
 {(\omega^2+E_-^2)(\omega^2+E_+^2)} .
\]
Expanding using \(Z_- Z_+=Z^2-\sin^2(k/2)\) and integrating \(d\omega/(2\pi)\) gives \(F(\mu)=\int_{\rm BZ}J\,d^3p/(2\pi)^3\), where \(Z=\sin p_z,E^2=b+Z^2+\mu^2\) and
\[
 J=\frac{b(3/2-2Z^2)}{4E^3}
 -\frac{3[bZ^2(1-Z^2)+c^2(1-2Z^2)]}{8E^5}
 +\frac{5c^2Z^2(1-Z^2)}{8E^7}.
\]

## Why the signed difference isolates the cone coefficient

Near a cone change variables to \((X,Y,Z)\) and keep the continuous frequency. Write \(r^2=\omega^2+X^2+Y^2+Z^2\), \(t=\mu^2\), \(D=r^2+t\). The leading four-dimensional integrand, before angular averaging, is
\[
 J_0=\frac{3b}{2D^2}-\frac{2bZ^2+2c^2}{D^3}+\frac{4c^2 Z^2}{D^4}.
\]
The sine-coordinate Jacobian is \(1+O(r^2)\). The exact integrand differs from this expression by terms with two extra powers of nodal momentum. On a small fixed four-ball the derivative in \(t\) of the Jacobian-corrected difference is bounded by \(C/(r^2+t)\), which is integrable. The contribution outside the nodal balls has an integrable continuous first derivative in \(t\) at zero. The nonanalytic term to this order comes only from \(J_0\).

On the three-sphere of fixed \(r\), the angular average of \(J_0\) is
\[
 \frac{3r^2}{4D^2}-\frac{r^4}{2D^3}+\frac{r^6}{12D^4}.
\]
Its large-\(r/\mu\) expansion has term \(-t/(3r^4)\). The radial measure is \(r^3dr/(8\pi^2)\), so the coefficient of \(\mu^2\log\mu\) is \(+1/(24\pi^2)\) per cone. More explicitly, scaling \(r=\mu y\) on a fixed nodal ball gives a constant, this logarithm, a term proportional to \(t\), and \(o(t)\). Including all eight cones therefore gives
\[
 \lim_{\mu\downarrow0}
 \frac{F(4\mu)-5F(2\mu)+4F(\mu)}{12\mu^2\log2}
 =\frac{1}{3\pi^2}.
\]
The coefficients cancel both the constant and the analytic term proportional to \(t\). The denominator converts the result into the same normalized difference of physical stiffnesses at masses \(m,2m,4m\). Expanding around any fixed homogeneous shear \(h_0\) replaces \((X,Y)\) with \((e^{-h_0}X,e^{h_0}Y)\). The linear change of nodal variables has determinant one. The logarithm and its normalized limit are unchanged.

For this metric the exact scalar curvature is \(R=-2(\partial_z h)^2\). For example, the scalar curvature of \(dz^2+A(z)^2dx^2+B(z)^2dy^2\) is \(-2[A''/A+B''/B+A'B'/(AB)]\), and here \(A=e^h,B=e^{-h}\). This identifies the eight-cone result with the proposed curvature coefficient in the static shear channel. The calculation measures a quadratic response, with the derivative limit taken before sending \(ma\) to zero. It leaves other metric polarizations, time dependence, a common nonlinear action and graviton dynamics open. The three masses are compared by a signed subtraction. A positive microscopic Hamiltonian producing that subtraction as its own vacuum energy would be additional physics.

Direct diagonalization of the spatially varying hopping at finite wave number gives the subtracted energy coefficient \(0.010119009760\), compared with \(0.010119009994\) from the interband formula at the same transverse channel. For \(ma=0.04,0.01,0.0025\) the full-zone normalized gradient coefficients are \(0.0354590861,0.0339177755,0.0337851074\), respectively, approaching \(1/(3\pi^2)=0.0337737279\). At constant background shear \(h_0=0.45\) the corresponding \(ma=0.0025\) result is \(0.0337850515\).
