# Local phase calibration for independent advances of a quantum wave slice

On prescribed marked Gowdy area graphs, two schedules of local advances can propagate the same quantum wave and accumulate different phases. The phase of the fixed normally ordered generator can be computed from a local expression on the graph. A scalar correction obtained from that expression makes the *unitaries*, including their phases, agree on every path with common endpoints. The occupied fermion band supplies the spatial gradient coupling. The construction also uses a supplied kinetic and shift operator, a marked area clock, a fixed Wick-ordering reference, and the phase calibration derived below. Embedding-dependent anomaly potentials for parametrized quantum fields on a cylinder are known. Here the formula includes the \(1/(4T^2)\) Gowdy mass and a test against the oscillator pair kernel in the specified convention. [Torre on the anomaly potential](https://arxiv.org/abs/0708.3115) · [Classical graph maps and earlier endpoint transport](GOWDY_LOCAL_CLOCK_WAVE.md) · [Uniform-area microscopic construction](GOWDY_OCCUPIED_BAND_PROPAGATOR.md)

## Spatial energy on a tilted graph

Use the graph \(T=f(z)>0, Z=z\) with \(b=f'\), \(D=1-b^2>0\). Write \(v=\partial_s f\), \(A_v=v/D\), \(B_v=-b v/D\), and \(W_v=v/(4 f^2)\). Local advances are vertical in these marked coordinates. Proper normal displacements on the physical spacetime also change \(Z\).

Take the auxiliary spatial metric \(H^2dz^2+f(e^Pdx^2+e^{-P}dy^2)\), independent of the conjugate wave momentum, and \(d\ell=Hdz\). The warped-product curvature is
\[
 R=-2f_{\ell\ell}/f+f_\ell^2/(2f^2)-P_\ell^2/2.
\]
Use detector \(-2H A_v\). Its leading occupied energy is \(\int A_v f P'^2/2\) plus the background reading
\[
 E_{\rm bg}[v]=\int A_v[2(b'-bH'/H)-b^2/(2f)]\,dz .
\]
The empty Gowdy rod \(H=f^{-1/4}\sqrt D\) makes this entire background an endpoint derivative. In fact \(E_{\rm bg}[v]=\int 2v b'/D^2\,dz=\partial_s[-\int b\operatorname{arctanh}b\,dz]\). This can be removed once by an endpoint phase common to the paths. More generally among positive smooth local rods \(H(f,b)\), exactness for all variations requires and suffices that \(H=f^{-1/4}L(b)\). To see necessity write the baseline density as \(v[U(f,b)b'+V(f,b)]\). The linearization of this functional gradient is formally self-adjoint only if \(V_b=bU_f\), by comparing the first-derivative coefficients with those of its adjoint. With \(h=\log H\), substitution gives \(b(h_f+1/(4f))=0\). Continuity gives the result also at zero slope. Conversely these rods give \(V=0\) and an endpoint density \(F(b)\) with \(F''=-U\).

Add the canonical kinetic and shift terms \(A_v\pi_P^2/(2f)+B_v\pi_P P'\). Their gains and the graph kinematics are specified in the regulator. The generating functional \(\int(\sqrt f P\Pi-P^2/4)dz\) gives \(\xi=\sqrt f P\), \(\pi_P/\sqrt f=\Pi-\xi/(2f)\). With \(u=\xi/(2f)\), also \(\sqrt f P'=\xi'-bu\). Direct substitution plus the explicit time derivative of the generating functional yields
\[
 H_f(v)=\tfrac12\int [A_v(\Pi^2+\xi'^2)+2 B_v\operatorname{sym}(\Pi\xi')+W_v\xi^2]dz .
\]
At finite Fourier cutoff use the coordinates of \(\xi\) from the beginning, substituting \(P=\xi/\sqrt f\) in the fast metric and using the displayed local shift and multiplication coefficients in the slow operator. Project the entire quadratic forms, including their variable coefficients. This avoids interchanging multiplication with mode projection in a purported canonical transformation.

## Quantization along one prescribed path

Use \(e^{inz}/\sqrt{2\pi}\) and fixed reference frequencies \(\omega_n=|n|\) for nonzero modes, \(\omega_0=\nu>0\). Wick-order with respect to that fixed reference. First consider smooth positive advances on a compact set of spacelike positive graphs. At fixed Fourier and amplitude cutoffs, \(A_v>0\) gives an elliptic slow kinetic. The first-order shift has bounded smooth coefficients on the ball. The time-dependent occupied-band embedding has the [same derivative and recoil bounds](LIVE_QUANTUM_CURVATURE_CLOCK.md) as for uniform graphs. Subtract the prescribed flat-density volume counter and the background endpoint derivative. On removing the fast regulator and then exhausting the amplitude ball one obtains the projected quadratic propagator. For the ball exhaustion the commutator of the linear shift with a radial cutoff is supported in its outer annulus and bounded on Schwartz packets there. For coordinate-dependent fields the actual physical rod contains the additional factor \(e^{\lambda/4}\); its background reading would include the wave-dependent term \(-\int A_v b\lambda'/2\). This extra term has been excluded by using the explicit wave-independent empty rod.

Let \(K_v\) be the symmetric pair matrix in \(H_f(v)/\hbar\), written with pair creation term \(\frac12 a^\dagger K_v a^\dagger\). The exact Fourier matrix is
\[
 (K_v)_{jk}=\frac{-(\omega_j\omega_k+jk)\widehat A_v(j+k)
 +(j\omega_k+k\omega_j)\widehat B_v(j+k)+\widehat W_v(j+k)}
 {2\sqrt{\omega_j\omega_k}} .
\]
For two nonzero momenta of opposite signs the two derivative terms vanish. For the same sign, the coefficient at total momentum \(l\) is bounded by \(O(|l|)\) times a rapidly decaying Fourier coefficient of \(A_v,B_v\). The remaining mass matrix is Hilbert–Schmidt by \(\sum_{j+k=l}(\omega_j\omega_k)^{-1}\le\sum_j\omega_j^{-2}\). The rows with a zero momentum cause no ultraviolet divergence. These estimates are uniform on smooth compact paths.

The number-preserving generator on one-particle space has two first-order chiral blocks, bounded lower-order terms and smooth coefficients. Fourier Galerkin evolution converges strongly, uniformly on compact path intervals, in both time directions. For detail, on smooth data commute a Fourier Sobolev weight \(\langle D\rangle^r\) through each first-order block. The weighted commutator times \(\langle D\rangle^{-r}\) is bounded by the rapid Fourier decay of the coefficients, uniformly under Galerkin projection. Grönwall bounds higher Sobolev norms. The omitted Fourier tail acting on the smooth solution then tends to zero in the one-particle evolution equation. Unitarity extends convergence to all data. In this interaction picture the projected pair kernels converge in Hilbert–Schmidt norm by finite-rank approximation. Their quadratic generators obey \(\|Q(K)\psi\|\le C\|K\|_{\rm HS}\|(\mathcal N+1)\psi\|\); the corresponding number estimate follows by commuting \((\mathcal N+1)^2\) through pairs which change the number by two. Duhamel gives convergence of the normally ordered Fock propagators, including their phases, using forward and reverse evolution. In particular all modes and the zero oscillator are retained on nonuniform slices. Subtracting the reference expectation at each finite cutoff fixes the scalar convention. The endpoint maps implement classical Cauchy transport of the linear wave. Classical uniqueness and irreducibility imply a scalar unitary around each closed graph loop. [Implementable field evolution on cylinder slices](https://arxiv.org/abs/hep-th/9707221)

## The phase of a closed loop is measurable relative to a clock reference

Set \(\langle X\rangle_z=\int X dz/(2\pi)\). For two independent graph velocities \(v,w\), the phase per oriented infinitesimal parameter area in the fixed convention is
\[
 \begin{aligned}
 C_f(v,w)= {}&-\tfrac16\langle A_v B_w'''+B_v A_w'''\rangle_z\\
   &+(\nu/2-1/6)\langle A_v B_w'+B_v A_w'\rangle_z
          -\tfrac12\langle W_v B_w'+B_v W_w'\rangle_z .
 \end{aligned}
\]
To derive this, the weak vacuum commutator divided by \(i\hbar^2\) equals \(\operatorname{Im}\operatorname{Tr} K_v^\dagger K_w\). Derivatives of the reference Wick-ordered generators have zero vacuum expectation. Pairing opposite momentum labels kills the imaginary part of the pure mass contribution. For fixed positive \(l=j+k\), the same-sign pairs supply \(\sum_{j=1}^{l-1}j(l-j)=(l^3-l)/6\). The two terms with a zero label supply the frequency \(\nu\). Fourier inversion gives the expression above. It is antisymmetric after integration by parts.

The phase interpretation need not assume that the reference vacuum lies in the domain of products of two Hamiltonians. For a small rectangle of side \(\epsilon\) take the number-preserving interaction picture around its four legs. Those propagators tend strongly to the identity on a shrinking path. The conjugated pair kernels therefore tend in Hilbert–Schmidt norm to the four oriented pair kernels at the initial vertex. The first Dyson term has zero vacuum expectation. The second term yields the oriented coefficient \(i\epsilon^2 C_f(v,w)\) in the loop vacuum amplitude. Terms of order three and higher are \(O(\epsilon^3)\) on this vector by the linear particle-number bound at each creation and the ordered-simplex factorial. The factor from second quantization of the number-preserving transport fixes the vacuum. This calculation uses Wick ordering with a fixed reference for every graph.

Tiling a smooth two-parameter family by such rectangles gives the loop phase \(\int C\) modulo \(2\pi\). The remainder is uniformly \(o(\epsilon^2)\) on the family, since the kernels are compact in Hilbert–Schmidt norm and the one-particle changes are uniformly strongly continuous on fixed finite-rank ranges. Internal edges cancel, and the individual plaquette transports are scalar. Tiling the six faces of a small parameter box now gives \(dC=0\) without differentiating products of unbounded Hamiltonians.

For \(f=1+a+b_0\sin(2z)\), at \(a=0\), with \(v=1,w=\sin(2z),\nu=1\), one gets \(C=-7b_0/4+O(b_0^3)\). The nonzero same-sign modes contribute half and the zero-mode pair terms contribute the other half. Direct pair sums at \(b_0=0.01,0.003,0.001\) gave \(C/b_0=-1.751908,-1.750172,-1.750019\). On a horizontal slice \(B_v=B_w=0\), so the area-order term vanishes there. A finite path based on that slice can still have nonzero phase. This is a computation for vertical advances of a marked graph. The corresponding two pure-normal densities have zero raw vacuum commutator expectation in the real reference, including on a tilted slice. Testing the actual proper-normal algebra would also require the tangential closing operation.

## A spatially local correction with exact composition

Choose a constant graph \(f_* >0\). Positive spacelike graphs form a convex set. Its radial homotopy gives the explicit real one-form
\[
 \mathcal A_f(v)=\int_0^1 t\,C_{f_*+t(f-f_*)}(f-f_*,v)\,dt .
\]
Since \(dC=0\), differentiation of this formula gives \(d\mathcal A=C\). All the spatial quantities in its integrand are evaluated at the same position, through at most four spatial derivatives of the graph. The integral in \(t\) is a coefficient prescription on that local data. Adding \(\hbar\mathcal A_f(v)I\) to the generator changes a loop phase by \(-\oint\mathcal A\) and yields exact path independence. It is realizable as a prescribed scalar term in each finite apparatus, after its Wick and background calibrations. Choosing a different primitive changes open-path phases by an endpoint convention.

For two rectangles with strictly positive forward velocities, the raw loop angles obtained by integrating the pair curvature were \(-1.07834\times10^{-5}\) and \(-1.41927\times10^{-5}\) radians. Independent integration of the local correction along their edges canceled each to within \(4\times10^{-20}\) in floating point. The microscopic fast removal, wave-mode limit and common phase convention are all required for the continuum statement. The inverse legs can be taken as adjoints of the forward advances. The explicit proof is for paths made of positive advances and their reversals, or smooth graph evolution in the continuum reduced field. [Pair-matrix trace, endpoint, and two loop integrations](scripts/tensor_york_gowdy_graph_phase.py)

There is also a closed expression needing no reference graph. Define \(r_\pm=(1\mp b)^{-1}\) and \(V(f)=1/(4f^2)\). A local primitive is \(\widetilde{\mathcal A}_f(v)=\langle v a_f\rangle_z\), with
\[
 a_f=(\nu/8-1/24)(r_++r_--2)
          +\tfrac14 V(f)\log(1-b^2)
          -\tfrac1{24}[r_+(r_+b')'-r_-(r_-b')'] .
\]
For the terms involving the first derivative of velocities, use \(d\langle F(f,b)v\rangle(v,w)=-\langle F_b(vw'-v'w)\rangle\). For each sign \(\sigma\), the last term has the form \(g(b)b''+g_b(b)(b')^2/2\), with \(g=-\sigma r_\sigma^2/24\). Subtract its linearization from the formal adjoint. Using \(r_\sigma (r_\sigma)_{bb}=2(r_\sigma)_b^2\) gives the skew operator \(\sigma r_\sigma\partial_z^3r_\sigma/12\) acting on a velocity. Together these terms reproduce precisely \(C\). A finite-difference curl tests this expression independently of the homotopy primitive.

## Producing the compensating phase with gapped local spins

An apparatus can implement this one-form by transporting auxiliary two-state ground states. On a fixed compact family of graphs choose \(S,U>0\) so that \(p_j=(S+a_f(z_j))/U\) is strictly between zero and one. At \(J\) equally spaced marked sites prepare the ground spinor
\[
 d_j=\big(\sqrt{1-p_j},\ e^{i U f(z_j)/J}\sqrt{p_j}\big),\qquad
 H_j=\Delta(I-|d_j\rangle\langle d_j|).
\]
The ground energy is zero. Its geometric phase follows directly from \(i\langle d_j,\partial_s d_j\rangle=-p_j U v_j/J\). The product of the site ground states acquires the desired \(-\int\widetilde{\mathcal A}\) plus an endpoint phase from \(S\). Smooth finite differences through the third spatial derivative suffice for \(a_f\). At each fixed spatial size the gapped finite-dimensional adiabatic theorem gives this phase with vanishing excitation as \(\Delta\to\infty\). Spatial refinement then gives the integral for smooth prescribed graphs. This programs the spin couplings using the phase measured in the independent wave calculation. It allows comparison of a wave-normally-ordered apparatus with its compensator turned off or on. It does not provide a selection law for these couplings.

For a smooth elliptical loop the independently calculated compensating angle was \(1.0574586\times10^{-5}\) radians. Direct unitary evolution of 64 spatial spins with fourth-order local differences, using opposite traversals to isolate the orientation-odd phase, gave \(1.0581004\times10^{-5}\) at gap 800.7. The measured probability outside the product ground state was below \(8.0\times10^{-9}\). This end-to-end spin check has a finite-spacing phase error of about \(6.4\times10^{-9}\) radians. The tighter rectangular-loop figures above concern numerical integrals of the continuum formulas. [Direct two-level time evolutions and independent phase integration](scripts/tensor_york_gowdy_graph_phase.py)

At a uniform endpoint the zero-total-momentum wave subspace is physical under the residual translation constraint. Transporting it to a marked graph gives a corresponding physical fiber; simultaneously translating the graph and wave conjugates the transport. A single fixed nonuniform apparatus does not preserve the bare Fourier momentum label. The correction gives a coherent representation of prescribed coordinate-slice changes. Selecting those clocks, the vacuum phase reference, or the reconstructed proper lapse from the unrestricted microscopic dynamics remains a separate problem.
