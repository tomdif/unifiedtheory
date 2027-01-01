# Leading soft shear on a moving light particle

The connected four-flavor medium matches the light particle and hole rest masses, low-momentum speed and leading shear. Its uniform density \(T=tX_2\) nevertheless fails an external-leg test at arbitrarily small nonzero hard momentum. The discrepancy changes the coefficient of the soft pole. The calculation uses a prescribed plus-polarized transverse traceless source propagating in the \(z\) direction. A dynamical graviton and a hard scattering interaction would be additional elements of a scattering theory. [Four-flavor Hamiltonian and low-energy calibration](ISOLATED_MATTER_SHEAR.md)

Write \(E(p)\) for the measured positive light energy, \(U(p)\) for an orthonormal basis of its isolated spin doublet and \(v=\nabla_p E\). With \(q=k\hat z\) and \(\omega=c_l k\), the outgoing leg has the finite matrix limit
\[
 \lim_{k\to0^+}(\omega-v_z k)
 [E(p)+\omega-H(p+q)]^{-1}T\,U(p)=U(p)\,[U(p)^\dagger T U(p)] .
\]
This follows by spectral resolution at \(p+q\) when \(v_z\ne c_l\). The other bands have finite denominators, the light spectral projection is continuous, and its energy denominator is \(\omega-v_z k+O(k^2)\). In this model the doublet has scalar source \(U^\dagger T U=f(p)I_2\) for the momenta tested. On the \(x\) axis this also follows from decomposition into \(\sigma_x=\pm1\) sectors, whose Hamiltonians and density are related by Dirac \(\beta\). Hellmann–Feynman gives \(f(p)=\partial_h E(p,h)|_{h=0}\). The limit multiplies any smooth hard amplitude attached to that leg.

A constant coframe shear sends \(p_x\mapsto e^{s h}p_x,\ p_y\mapsto e^{-s h}p_y\). Applied to the full measured flat dispersion, it requires
\[
 f_{\rm geom}(p)=s(p_x\partial_{p_x}-p_y\partial_{p_y})E(p),\qquad
 s=g'_x/(2c_l^2).
\]
Here \(g'_x\) is the measured \(hp_x^2\) coefficient in \(E^2\). This test already allows higher powers of momentum in the flat dispersion. A local curvature coupling to the soft metric inserts at least two soft derivatives. A spin connection or bounded moving-clock coupling inserts at least one. Both drop out of the leading residue. An independent medium tensor that responds to a constant metric strain can contribute at leading order. The comparison tests a strain carried solely by the coframe of the measured matter dispersion. [Weinberg's external-leg soft theorem](https://doi.org/10.1103/PhysRev.135.B1049)

For \(m=t=1,\ M=8,\ y=12/5,\ c=4/5,\ d=3/10\) and \(p=p_x>0\), write \(E=1+e_2p^2+e_4p^4+O(p^6)\) and \(f=f_2p^2+f_4p^4+O(p^6)\). The exact rest-band expansion gives
\[
 e_2=\frac{6913}{20900},\quad
 e_4=-\frac{39268071095191}{690816325430000},\quad
 f_2=\frac{24496}{1129645},\quad
 f_4=-\frac{8297336874848}{1333522228196125}.
\]
Consequently \(s=f_2/(2e_2)=244960/7472953\), and
\[
 f-s pE'(p)=\frac{15203618385288}{12350329979835155}\,p^4+O(p^6).
\]
One way to reproduce the coefficient is to use a single axial helicity block \(H=B+pA\), its unit rest vector \(u_0\), and the reduced rest resolvent \(R=(1-B)^{-1}\) on \(u_0^\perp\), extended by zero on \(u_0\). With intermediate normalization the coefficients satisfy \(e_j=u_0^\dagger Au_{j-1}\) and \(u_j=R(Au_{j-1}-\sum_{i=1}^{j-1}e_i u_{j-i})\). Taking the series ratio \(u^\dagger T u/(u^\dagger u)\) gives the stated \(f_j\). The rest gap ensures analyticity at small \(p\), and parity makes the axial series even.

Direct diagonalization gives \(f/f_{\rm geom}=1.005112,\ 1.057107,\ 1.232192\) for \(p_x=0.3,1,2\), respectively, at \(p_y=p_z=0\). At \(p=(1,0,0.6)\), \(v_z=0.288165\), the actual density gives \(f=0.016708187\) and the coframe gives \(0.015543940\). The full 16-component resolvent including all heavy levels approaches the asserted limit with operator-norm error \(9.35\times 10^{-7}\) at \(k=10^{-5}\) on this oblique leg. [Exact series and on-shell resolvent check](scripts/tensor_soft_external_matter_leg.py)

At arbitrarily high axial momentum the same test follows from a bound when the continuum affine Hamiltonian extends to those momenta. Its smallest positive light energy obeys \(E(p)\ge (c-d)p-\|B\|\) by the eigenvalue perturbation bound for \(pA+B\). Where the energy is differentiable, \(p E'=E-\langle B\rangle\) grows at least as \((c-d)p-2\|B\|\), whereas the local density satisfies \(|f|\le |t|\). The fourth-order discrepancy above establishes failure within the isolated low-energy branch independently of this high-momentum argument. Its relative size tends to zero as the hard momentum tends to zero. Establishing or excluding a universal coupling in a scaling limit therefore also requires control of the hard-momentum and microscopic scales in that limit.

There is a scaling that recovers this one soft shear on every fixed compact set of hard momenta. Take \(y/M=\gamma\in(0,1)\), \(t/M\to\tau\) and keep \(m,c,d\) fixed. In the rest light/heavy decomposition, \(H_{HL}=|a\rangle\langle l|\,d(\alpha_xp_x-\alpha_yp_y)\) and \(T_{HL}=t|b'\rangle\langle l|\). The heavy rest block \(B_H\) has \(\langle b'|B_H^{-1}|a\rangle=-y/(M^2-y^2)\) in both signs of \(\beta\). For bounded \(p\) and bounded light energy the heavy part of an eigenstate is \(-B_H^{-1}H_{HL}u_L+O(M^{-2})\). Substitution into the density matrix element gives its light operator to first order in the strain,
\[
 T_{\rm eff}=\frac{2td y}{M^2-y^2}(\alpha_xp_x-\alpha_yp_y)+O_K(|t|/M^2).
\]
The subscript \(K\) fixes the compact momentum set. The effective flat light Hamiltonian converges to \(m\beta+c\alpha\cdot p\), and the measured coframe coefficient \(sc\) tends to \(2\tau d\gamma/(1-\gamma^2)\). This determines the limiting external-leg residue in this polarization. For \(p_x=1,\ \tau=1/8\) the numerical errors in the soft insertion are \(1.89\times10^{-5},\,1.55\times10^{-6},\,7.79\times10^{-7}\) at \(M=64,256,1024\). Keeping this nonzero limit costs absolute vacuum inertia of order at least \(M^2\) in the continuum model. Other polarizations, the nonlinear response at finite strain, and the propagation of the imposed tensor source require independent tests. [Positive-inertia lower bound](VACUUM_MATTER_SHEAR_INERTIA.md)
