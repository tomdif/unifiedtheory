# A microscopic lapse measurement that detects linearized spatial curvature

The local energy of the Wilson chiral vacuum depends on where its scalar gradient and mass ports are clocked. Clocking each quadratic port at its output site produces a nonzero response to a longitudinal metric perturbation in the original model. The linearized scalar curvature of that perturbation is zero. A different finite-range coframe coupling, generated on coordinate strains by a microscopic displacement operator, removes this response exactly and gives a nonzero curvature coefficient on transverse strains. Both statements use the true filled and oscillator ground. [Physical chiral selector](HODGE_CHIRAL_CONE_SELECTION.md) · [Clock bracket](CHIRAL_VACUUM_LAPSE_COMMUTATOR.md) · [Executable matrix and Fourier checks](scripts/tensor_chiral_projected_curvature.py)

## The projected physical energy

Use a periodic spatial lattice, unit common clock rate, common coframe, two real oscillators per side, and one filled four-component fermion. Write \(P_i\) for the three imaginary Hermitian spatial derivative ports and \(P_4=W\) for the real symmetric Wilson mass port. At the homogeneous flat configuration their joint symbol is
\[
 s(k)=(\sin(ak_i)/a,\ m+(r/a)\textstyle\sum_i(1-\cos ak_i)),\qquad
 \omega(k)=|s(k)|,qquad m,r>0 .
\]
Let \(D=\sum_i\sigma_i P_i\), \(h=\tau_z D+\tau_x W\) and \(\Omega=(\sum_\alpha P_\alpha^2)^{1/2}\). For an independently chosen real clock reading \(f\), give each fermionic bond its endpoint average \(h_f=\{f,h\}/2\). The scalar energy of each real copy is \(\tfrac12[\pi^T f\pi+\phi^T(\sum_\alpha P_\alpha f P_\alpha)\phi]\). This prescription clocks the output of every derivative, including the mass/Wilson port. Positive \(f\) leaves the oscillator energy nonnegative. The projected observable is the expectation of these operators in the ground of the **uniform** clock, at the supplied geometry.

The fermion contribution is \(-\operatorname{Tr} f|h|/2\), because the filled projection commutes with \(h\) and \(\operatorname{Tr}fh=0\). The four oscillator copies give \(\operatorname{Tr}f(\Omega+\sum P_\alpha\Omega^{-1}P_\alpha)\). Split off \(2\operatorname{Tr} f\Omega-\operatorname{Tr}f|h|/2\). This part has zero first variation about the flat common configuration at every \(f\). Indeed \(h^2\) is originally spin- and chirality-scalar. The derivative of its square root acts with the same scalar divided difference on every internal component, and the additional spin and chirality terms in \(\delta(h^2)\) are traceless. The remaining operator inside the spatial trace is
\[
 -\tfrac12\sum_\alpha[P_\alpha,[P_\alpha,\Omega^{-1}]] .
\]
Consequently the mixed first-order coframe and lapse response at \(k'=k+q\), before summing the internal momentum, is exactly
\[
 \mathcal K(k',k)=
 \frac{[|d|^2\bar s-(\bar s\cdot d)d]\cdot\Gamma(k',k)}
      {\omega(k')\omega(k)[\omega(k')+\omega(k)]},\qquad
 d=s(k')-s(k),\quad \bar s=(s(k')+s(k))/2 ,
\]
where \(\Gamma_\alpha=\delta P_\alpha(k',k)\). To see the denominator, differentiate \(\Omega^{-1}\) using its divided difference \(-1/[\omega'\omega(\omega'+\omega)]\) applied to \(\delta(\Omega^2)=2\bar s\cdot\Gamma\). The other commutator term uses \(1/\omega-1/\omega'=2\bar s\cdot d/[\omega'\omega(\omega'+\omega)]\). This finite identity includes both the change of the ground and the explicit geometry dependence of the microscopic energy. A common Fourier frequency in two real cosines supplies the usual mean-square factor \(1/2\).

## The native fixed Wilson port charges a longitudinal strain

For the usual arithmetic coframe insertion \(\delta P_i=\sum_j\{h_{ij},P_j^0\}/2\) and \(\delta W=0\), the vertex is \(\Gamma=(h\bar p,0)\). Take \(q\) along \(x\) and set \(r=1\). In thermodynamic volume write the response to \(h_{xx}\) as \(C_L q^2+O(q^4)\), and to \(h_{yy}\) as \(C_T q^2+O(q^4)\). Use \(\theta=ak\), \(p_i=\sin\theta_i\), \(c_i=\cos\theta_i\), \(A=ma+3-c_y-c_z\), \(S=p_y^2+p_z^2\), and \(R=S+1+A^2-2A c_x\). Then
\[
 a^2 C_L=\tfrac12\int\frac{p_x^2(1-Ac_x)}{R^{3/2}}\,\frac{d^3\theta}{(2\pi)^3},
 \qquad
 a^2 C_T=\tfrac12\int\frac{p_y^2}{R^{3/2}}\,\frac{d^3\theta}{(2\pi)^3}.
\]
Both are strictly positive. For \(C_L\), the polar-angle weight of a sphere in \(\mathbb R^4\) is proportional to \(\sin^2\theta_x\). The \(x\) integral is minus the radial derivative at unit radius of the spherical average of \((|z-Ae_1|^2+S)^{-1/2}\). Its Laplacian is \(-(|z-Ae_1|^2+4S)/(|z-Ae_1|^2+S)^{5/2}\), so the divergence theorem makes that radial derivative negative for \(S>0\). This holds on a transverse set of full measure. The dimensionless coefficients at \(ma\downarrow0\) are approximately \(0.007341\) and \(0.017686\). A sinusoidal \(h_{xx}(x)\) is a pure coordinate change of a flat metric to this order. Its nonzero projected energy precludes a leading smeared scalar-curvature law for this particular clock and coframe assignment.

## A finite-range displacement coupling

The same unstrained Hamiltonian admits a different coframe response. Let \(k_c=(k+k')/2\), \(\widehat q_i=2\sin(aq_i/2)/a\) and
\[
 T_i(k)=(\cos(ak_i)\,e_i,\ r\sin(ak_i)),\qquad
 b_j(k)=\frac{s(k)\cdot T_j(k)}{1+mar}.
\]
Here \(T_i=\partial_{k_i}s\) and \(b_j\) is the group-velocity numerator \(\tfrac12\partial_{k_j}\omega^2\), normalized to give \(k_j\) at small momentum. Use
\[
 \Gamma(k',k)=\sum_{ij}h_{ij}(q)\,T_i(k_c)\,
                            [b_j(k')+b_j(k)]/2 .
\]
There is a local implementation. Store \(h_{ij}\) at midpoints of \(i\)-links. Let \(C_i[h]\) and \(S_i[h]\) be its Hermitian cosine and sine hoppings with symbols \(h(q)\cos(ak_{c,i})\), \(h(q)\sin(ak_{c,i})\). With \(B_j\) the finite-range operator of symbol \(b_j\), set
\[
 \delta P_i=\tfrac12\sum_j\{C_i[h_{ij}],B_j\},\qquad
 \delta W=\tfrac r2\sum_{ij}\{S_i[h_{ij}],B_j\}.
\]
The first variations have range at most three links and preserve the required Hermiticity and reality. The scalar frequency squared is still a sum of squares. If the two coframes are independent, take separate spatial ports and use the average of the two Wilson-port variations as the one shared mass operator in both oscillator sectors and the fermionic mass link. Pinching the chirality blocks and averaging the spin components of \(h^2\) continues to give the two scalar frequency blocks, so the static vacuum remains nonnegative. These are new microscopic strain couplings. The output-site lapse operation is unchanged.

For a displacement \(\xi_j\) let \(h_{ij}=i\widehat q_i\xi_j\). The exact identity \(d=\sum_i\widehat q_iT_i(k_c)\) makes \(\Gamma\) parallel to \(d\), and hence \(\mathcal K=0\) at each internal momentum and at every transfer. There is an operational explanation. The finite-range generator \(G_\xi=\sum_j\{\xi_j,B_j\}/2\) gives \(\delta P_\alpha=-i[G_\xi,P_\alpha]\) on this direction. The finite unitary \(U=\exp(-iG_\xi)\) is real orthogonal in site variables. Along the orbit \(P_\alpha\mapsto U P_\alpha U^\dagger\) the four ports remain mutually commuting and the local projected energy is identically zero for every \(f\). This finite orbit implements the coordinate directions separately; the linear prescription for an arbitrary finite strain need not coincide with such an orbit.

For the full strain tensor, evenness in \(q\) and cubic symmetry allow the leading rank-two response to be a linear combination of \(|q|^2\delta_{ij}\), \(q_iq_j\), and \(\delta_{ij}q_i^2\) with no sum in the last term. Exact transversality on the first index eliminates the cubic anisotropy and fixes the other two coefficients to be opposite. Thus the response per volume to a Fourier coframe mode is
\[
 C(a,m,r)[|q|^2\operatorname{tr}h-q^T hq]+O_{a,m}(q^4),
\]
\[
 C=\frac{1}{4(1+mar)}\int_{\rm BZ}
 \frac{\|(s\cdot T_y)T_x-(s\cdot T_x)T_y\|^2}{|s|^3}
 \,\frac{d^3k}{(2\pi)^3}>0 .
\]
The square follows by exchanging \(x,y\) in the transverse coefficient. This coefficient is independent of any fit to gravitational data. A near-zero cone with nonzero transverse momentum gives strict positivity. For \(g^{ij}=\delta^{ij}+h_{ij}+h_{ji}\), the linearized scalar curvature is \(-2[|q|^2\operatorname{tr}h-q^Thq]\), giving a locally smeared response \(-C\,\delta R/2\).

The continuum test can also be made at fixed physical \(q,m>0\) as \(a\downarrow0\). In dimensionless variables \(\theta=ak\), \(\mu=am\), \(Q=aq\), the response density is \(a^{-4}\) times its dimensionless Brillouin average. Divide the dimensionless integrand by \(a^2\). Since \(d=O(a|q|)\) in these variables and \(\Gamma,\bar s\) are bounded by a constant times \(\omega(\theta)+\omega(\theta+Q)\), its absolute value is at most \(C_h|q|^2(1/\omega(\theta)+1/\omega(\theta+Q))\). These bounds are uniformly square-integrable in three dimensions. For fixed spatial period, the discrete average has the same property by counting radial momentum shells; a possible zero contributes only \(O(a)\) to the squared bound. Away from zeros the integrand converges smoothly. Uniform integrability or truncating the small balls then gives the same curvature tensor directly in \(a^2\delta V_f/V\), with coefficient \(C_* =\lim a^2 C>0\). This is a regulator-normalized linear response and supplies no finite Newton constant without additional dynamics.

The numerical verifier computes the initial filled projector and oscillator covariances on a modulated \(3^3\) torus and evaluates the full clock energy at positive and negative strains. The measured mixed responses were \(0.011049597\) for the fixed Wilson port and \(0.017559334\) for the displacement coupling, each agreeing with its Fourier expression. On a non-axial long-wavelength example the latter gave \(3.907105\times10^{-6}\) versus \(3.907230\times10^{-6}\) from the isotropic curvature tensor.

There is a sharp nonlinear boundary. The uniform-clock energy remains nonnegative by spin and chirality pinching and is zero at the flat metric. On a three-torus with \(g=e^{2u}\delta\), even at fixed total volume, \(\int\sqrt g R=2\int e^u|\nabla u|^2>0\) for nonconstant smooth \(u\). Thus the actual uniform-clock energy with positive sign convention cannot converge to the corresponding negative integrated Einstein curvature for all these configurations without changing the Hamiltonian or its reference energy. The local first variation leaves the signed trace kinetic term and the nonlinear normal-constraint bracket open.
