# The two-polarization vacuum distinguishes two local area clocks

Two neighboring cells with unequal transverse areas can have identical ground states and total Hamiltonians for two choices of local evolution. A measurement of the individual site energy distinguishes them. In the direct endpoint coupling its fluctuations have a nonzero limit as both areas grow at fixed ratio. In the crossed coupling the variance vanishes identically, even at finite area. Both use the same measured hyperbolic shape kinetic operator and the same intersite bond. [Two-cell transfer Hamiltonian and modular ground](QUANTUM_TWO_POLARIZATION_CLOCKS.md)

Write \(T_1=Te^u,\ T_2=Te^{-u}\) and \(V=\cosh d(q_1,q_2)-1\), where \(q_i\) is a unit-curvature hyperbolic shape with both polarizations. At equal areas the established split is \(h_i=-D\Delta_i/(2T)+(JT/2)V\) with fixed \(D,J>0\); \(D\) includes the quantum kinetic coefficient. For unequal areas take the onsite reciprocal-area kinetic coefficients and fix the **total** potential to \(J(T_1+T_2)V/2\). This arithmetic mean extrapolates the uniform-area transfer and is a model choice. The Hilbert space for a normalizable invariant ground uses the simultaneous modular quotient of the two shapes. On the marked plane the center has infinite volume. The depth construction for a single free polarization and the semiclassical metric reconstruction do not by themselves settle this unequal-area coupling.

## An exact local fluctuation and its unique scalar repair

Let \(f_T(d)>0\) be the radial ground of
\[
 H(T)=-\frac DT(\partial_d^2+\coth d\,\partial_d)+JT V,
 \qquad H(T)f_T=E(T)f_T .
\]
Both \(\Delta_1\) and \(\Delta_2\) act as the same radial Laplacian on \(f_T\). Thus for the two unequal areas the **actual full sum** has \(f_T\) as an exact eigenstate with energy \(E(T)\cosh u\). The positive elliptic ground-state transform bounds the sum below by this energy on the full simultaneous quotient, and equality fixes \(f_T\) up to normalization.

If site \(i\) uses its own area for the bond share, \(h_i^{\rm dir}=-D\Delta_i/(2T_i)+(JT_i/2)V\). In the same ground,
\[
 h_1^{\rm dir}f_T=(e^{-u}E(T)/2+JT\sinh u\,V)f_T,\qquad
 h_2^{\rm dir}f_T=(e^{u}E(T)/2-JT\sinh u\,V)f_T.
\]
Consequently \(\operatorname{Var}(h_1^{\rm dir})=\operatorname{Var}(h_2^{\rm dir})
=(JT\sinh u)^2\operatorname{Var}_{f_T}V\), strictly positive for \(u\ne0\). The fluctuations are exactly anticorrelated. For weights \(N_1,N_2\) the variance of the lapse generator is precisely \((N_1-N_2)^2\) times this single-site value. A time-independent scalar vacuum subtraction at either site has no effect on that experiment.

Allow general scalar shares \(\beta_i V\) with unchanged sum. The coefficient of \(V f_T\) in \(h_1 f_T\) is \(\beta_1-JTe^{-u}/2\). Since \(f_T>0\) and \(V\) is nonconstant, vanishing variance forces \(\beta_1=JT_2/2\), and similarly \(\beta_2=JT_1/2\). These crossed endpoint gains are positive and make \(f_T\) a simultaneous eigenstate for every lapse. The ground-state transform for each \(h_i\) shows it minimizes each separately. The choice is unique within this class of bond shares. Commutation on a common ground does not give the full deformation algebra on radiation or determine a proper lapse reading in gravity.

## The vacuum area force at every finite radius

Put \(z=T(\cosh d-1)\), with the factor \(T^{-1/2}\) in the map from radial wavefunctions to \(L^2(dz)\). Then \(H(T)\) is unitarily equivalent to
\[
 H_0+\eta K,\qquad
 H_0=-2D\partial_z(z\partial_z)+Jz,\qquad
 K=-\partial_z(z^2\partial_z),\qquad \eta=D/T.
\]
Use the regular radial Friedrichs realization. As quadratic forms \(K\ge1/4\): expanding \(\int|z f'+f/2|^2dz\) gives \(\int z^2|f'|^2dz-\|f\|^2/4\). In the logarithmic coordinate \(z=e^y\) the operator \(K\) is unitarily equivalent to \(-\partial_y^2+1/4\), so \(1/4\) is the infimum and has no normalizable eigenstate. The ground of \(H_0\) is \(\phi_0=\sqrt{2b}\exp(-bz)\) with \(b=\sqrt{J/(2D)}\), \(E_\infty=\sqrt{2DJ}\), and \(\langle K\rangle_{\phi_0}=1/2\). Variational comparison therefore gives
\[
 E_\infty+\frac{D}{4T}\ \le E(T)\le\
 E_\infty+\frac{D}{2T},\qquad
 \frac{D}{4T^2}\le -E'(T)\le\frac{D}{2T^2}.
\]
For the derivative bound, the infimum of the affine forms is concave in \(\eta\), with slope bounded below by \(1/4\) and initial right slope at most \(1/2\) by the trial state. For positive \(\eta\) the common form domain, compact radial resolvent and simple eigenvalue give the Hellmann–Feynman derivative. Although the \(z\) representation changes with \(T\), the derivative of the **eigenvalue** is also the quasistatic force at fixed physical \(d\). This distinction matters for a time-dependent state. As \(\eta\to\infty\), \(E/\eta\to1/4\), by using fixed compact log-coordinate trial functions approaching the bottom of \(K\) and then taking \(\eta\) large. Concavity gives the same limiting slope. The small-\(\eta\) expansion below gives slope \(1/2\) at the other end.

The ground-energy excess above its tangent-plane oscillator limit thus integrates between \(D\log(T_b/T_a)/4\) and \(D\log(T_b/T_a)/2\), for \(0<T_a<T_b\). This is an area-time energy integral. A longitudinal proper metric inherits it only if its clock reads that energy with the required gain. The unequal-lapse variance and the transition-frequency shift below can be tested even in the presence of an arbitrary area-dependent common energy offset.

## Large-area noises and a transition measurement

The eigenfunctions \(\phi_n=\phi_0 L_n(2bz)\) of \(H_0\) have energies \((2n+1)E_\infty\). From the Laguerre identities, \( (z\partial_z+1/2)\phi_n=[(n+1)\phi_{n+1}-n\phi_{n-1}]/2\). Squaring gives \(K_{nn}=(n^2+n+1)/2\) and \(K_{n,n+2}=-(n+1)(n+2)/4\), together with the transpose. In particular the only outgoing component of \(K\phi_0\) is \(-\phi_2/2\). For \(\eta/E_\infty\to0\),
\[
 E_0=E_\infty+\eta/2-\eta^2/(16E_\infty)+O(\eta^3/E_\infty^2),
 \qquad E_1-E_0=2E_\infty+\eta+O(\eta^2/E_\infty).
\]
For the ground, the normalized trial vector proportional to \(\phi_0+\eta\phi_2/(8E_\infty)\) has the given Rayleigh quotient and residual \(O(\eta^2/E_\infty)\). The next eigenvalue is at least \(3E_\infty+\eta/4\) by min–max, so the variance bound on the Rayleigh error is \(O(\eta^4/E_\infty^3)\). For \(E_1\), the identical trial argument applies in the odd-index reducing sector, whose next level is at least \(7E_\infty+\eta/4\). The higher even levels stay separated at small \(\eta\); the odd-sector ground is then the actual first radial excitation.

Finally the positive radial ground converges in norm to \(\phi_0\) as \(\eta\downarrow0\) by the gap of \(H_0\) and the energy squeeze. The first two \(z\) moments converge too. For \(p(z)=2Dz+\eta z^2\), testing the radial equation against \(z^k f_T\) gives
\[
 J\langle z^{k+1}\rangle\le
 [E+\eta k(k+1)/2]\langle z^k\rangle+
 D k^2\langle z^{k-1}\rangle .
\]
This follows by integrating by parts with cutoffs; for example use bounded increasing concave truncations of \(z^k\) as a function of \(z^k\), then take the limit. For \(k=0\) the form bound gives \(J\langle z\rangle\le E\). For \(k=1,2\) the displayed inequality bounds \(\langle z^3\rangle\) uniformly for small \(\eta\). Thus the first two moments are uniformly integrable. The limiting density \(2b e^{-2bz}\) has variance \(1/(4b^2)\). In the direct area split this proves the finite, positive limiting variance
\[
 \lim_{T\to\infty}\operatorname{Var}(h_i^{\rm dir})
 =\frac{DJ}{2}\sinh^2 u .
\]
The limit holds at fixed contrast \(u\). A smooth continuum spatial profile sampled by neighboring cells may instead have \(u=O(a)\) with spacing \(a\); the physical coefficients \(D,J\) can themselves scale with \(a\). A two-cell result does not control that continuum limit.

With \(D=0.8,\ J=1.25,\ u=0.7\), a Laguerre matrix and an independent radial flux discretization gave scaled forces \(0.423069\) at \(T=0.4\) and \(0.498260\) at \(T=40\). The direct single-site variance at \(T=500\) was \(1.00056\) times its limiting value while the crossed variance was below \(10^{-13}\). The change in the first radial transition frequency divided by \(D/T\) was \(0.99944\). [Reproduce the area and lapse measurements](scripts/tensor_gowdy_finite_area_vacuum.py)
