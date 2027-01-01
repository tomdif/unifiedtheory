# Moving a clock with the oscillator vacuum

The positive oscillators realizing the signed **static** Dirac shear energy also acquire an ordinary positive temporal inertia. A quantum clock coupled to the dilation of their canonical coordinates can remove that inertia at a finite cutoff. Its required generator has a variance per physical volume growing as the inverse cell volume. This gives a quantitative obstruction to a regular generator on the original continuum vacuum. [Static compensating oscillators](DIRAC_SQUARED_OSCILLATOR_VACUUM.md) · [Reproducible checks](scripts/tensor_oscillator_shear_connection.py)

## Exact finite-mesh transport

Use units with oscillator mass and \(\hbar\) equal to one. On a finite gapped mesh put \(\Omega=|D_{\mathbb R}|>0\). The normalized real oscillator vacuum at shear \(h\) has wavefunction proportional to \((\det\Omega)^{1/4}\exp(-Q^T\Omega Q/2)\). Normalize its phase to be real. With primes denoting shear derivatives, set
\[
 K=-\tfrac12\Omega^{-1}\Omega',\qquad
 A=\tfrac12(P^T K Q+ Q^T K^T P).
\]
Indeed, \(K^T\Omega+\Omega K=-\Omega'\), and applying \(A\) to the wavefunction gives \(i\partial_h|0_h\rangle\). This calculation allows noncommuting \(\Omega,\Omega'\). For a single oscillator it reduces to the familiar transitionless dilation. [Muga et al., *Transitionless quantum drivings for the harmonic oscillator*](https://arxiv.org/abs/0912.4178)

At fixed lattice spacing an autonomous clock with kinetic energy \((p_h+A)^2/(2I)\) and scalar potential preserves wavefunctions \(f(h)|0_h\rangle\). The covariant derivative acts on them as \(-if'(h)|0_h\rangle\), so the restricted Hamiltonian contains the ordinary positive clock kinetic energy and the oscillator zero-point potential \(\tfrac12\operatorname{Tr}\Omega(h)\). One may take compactly supported smooth clock states on a gapped chart and choose the same self-adjoint scalar boundary condition after unitary transport. For an externally specified motion the first-order correction is \(\dot h A\). The square is positive even at large clock momenta. A prescribed rapidly driven Hamiltonian linear in \(\dot h\) has a separate instantaneous stability condition.

For the uniform axial shear at the flat reference geometry put
\[
 x=\mu^2+\sum_i\sin^2p_i,\quad e=\sqrt{x},\quad
 c=\sin^2p_y-\sin^2p_x,\quad \mu=am,
 \qquad b_*=c/x .
\]
The frequency in physical units is \(e/a\) and \(\partial_h\log e=b_*\). The exact connection on each real mode is \(-b_*\{Q,P\}/4\). Changing this multiplier to a real even \(b(p)\) leaves a vacuum-to-two-quanta squared error \((b-b_*)^2/8\). The coefficient of \(\dot h^2\) in the Euclidean action, per physical volume and real oscillator species, is
\[
 F_{\rm res}=\frac1{a^2}\int_{\rm BZ}
 \frac{(b-b_*)^2}{16e}\frac{d^3p}{(2\pi)^3}.
\]
The inertia in a convention with \(\tfrac12 I\dot h^2\) is \(2F_{\rm res}\). Fermion particle–hole excitations and boson-pair excitations occupy orthogonal subspaces of the static product vacuum. A connection acting only on the oscillator can eliminate its own contribution. For a general ground-state connection each transition contributes the square of its residual vacuum tangent divided by the excitation gap. Changing its value can reduce that positive inertia. Complete transport of both species leaves the externally supplied bare clock inertia \(I\).

## Range, finite-time filters and the continuum

For a real symmetric translation-invariant dilation the exact Gaussian tangent fixes the multiplier \(b_*\). No finite-range lattice multiplier can equal it on the full thermodynamic momentum torus. At \(p_y=p_z=0,\ p_x=i\operatorname{arsinh}\mu\) its denominator vanishes and numerator is nonzero. A finite Fourier polynomial extends through that complex point. The single-cone continuum kernel away from the origin is
\[
 (\partial_x^2-\partial_y^2)\frac{e^{-mr}}{4\pi r}
  =\frac{(x^2-y^2)e^{-mr}}{4\pi r^5}
 (m^2r^2+3mr+3).
\]
The sine lattice contains eight cones and exact even-sublattice selection. For a drive at velocity \(\dot h\), the instantaneous derivative of \([Q_x(t),P_y(0)]\) includes \(-i\dot h(b_*)_{xy}/2\) at separated sites. Exact instantaneous transport therefore has spatial tails. In the continuum on the full plane a uniform volume-preserving shear also admits a local generator of affine spatial relabeling, involving the position-dependent vector field \((-x,y,0)\). It changes the spatial identification, grows without bound at large radius, and does not define this periodic, translation-invariant clock.

There is a fixed-stencil obstruction for arbitrary local Hermitian quantum clock couplings, including nonlinear operators. Let a term act on a fixed finite set \(D\) of sites. For real canonical test vectors \(u,v\) on \(D\), the exponential \(W=\exp[i(uQ+vP)]\) is a displacement. The two-particle projection of \(W|0\rangle\) is a real multiple of \(f_+\otimes f_+\), with \(f_+(p)=\widehat u(p)/\sqrt{2e}+i\sqrt{e/2}\,\widehat v(p)\). Its sign is unchanged for \(W^\dagger\). Hermitian linear combinations of the Weyl operators are strongly dense in the bounded Hermitian local algebra. Their two-particle projections lie in a finite-dimensional real span, which is closed. Spectral truncation gives the same conclusion for a local unbounded self-adjoint operator defined on the vacuum. Projecting the other independent matter species back onto their vacuum first preserves locality and Hermiticity for bounded operators. For affiliated unbounded operators the same truncation argument applies.

For a pair with momenta \(p,-p\), the resulting imaginary coefficient is proportional to
\[
 \operatorname{Im}[f_+(p)f_+(-p)]
     =\operatorname{Re}[\widehat u(p)\overline{\widehat v(p)}].
\]
It is a real even trigonometric polynomial supported on \(D-D\). Summing cells of the same bounded diameter preserves the frequency bound even when their coefficients depend on location. This projection retains zero total momentum. The target \(c/x\) at \(\mu=0\) has direction-dependent limits at a sine node, whereas every such polynomial has a unique limit. On any full-dimensional closed annulus around the node the allowed space is finite dimensional and closed in the weighted squared norm. Were the target in that space there, analytic continuation on the punctured neighborhood would contradict the directional limits. Thus its best-approximation squared error on that annulus is positive. The target and weight there converge uniformly as \(\mu\to0\), proving \(\liminf a^2F_{\rm res}>0\) for every fixed cell diameter, even allowing arbitrarily cutoff-dependent local coefficients. On successively refined fixed-volume tori the finite-dimensional Gram matrices converge to the same integrals. For cubic support \(D=[-R,R]^3\) at zero mass the optimized numerical values of \(a^2F_{\rm res}\) for \(R=1,2,3\) are \(0.00152129,\ 0.00050009,\ 0.00024431\). The increasing-range construction below escapes the fixed-cell hypothesis.

A strictly finite lattice stencil can regularize the absolute temporal response. Write \(L=3+\mu^2\), \(\sin(\theta/2)=\sqrt{x/L}\), and
\[
 q_N(x)=\left[\frac{\sin(N\theta/2)}{N\sin(\theta/2)}\right]^2,\qquad
 b_N(p)=c\frac{1-q_N(x)}x .
\]
The Fejér polynomial \(q_N\) has degree \(N-1\) in \(x\), equals one at zero, and is bounded above by \(\min(1,L/(N^2x))\). Hence \(b_N\) has range at most \(2(N-1)\) lattice hops. Cover the zone by eight patches centered on the sine zeros. Within each patch \(x\) is bounded below by a constant times \(\mu^2+r^2\) and \( |c|/x\le1\). Radial integration then bounds \(F_{\rm res}\) by \(C/(aN)^2\) and the residual squared vacuum tangent per physical volume by \(C'/(aN)^3\), uniformly for bounded \(\mu\). For \(aN=\ell\) and \(m\) fixed the nodal filter tends to \(\mathrm{sinc}^2(\ell\sqrt{k^2+m^2}/\sqrt3)\). It retains a proper range and a freely chosen length \(\ell\).

The necessary range has the same inverse-square scaling for every self-adjoint oscillator coupling covered by the local-algebra argument. Suppose \(R\to\infty\) with \(\mu R\to0\). Choose a real even Schwartz function \(\phi\) whose Fourier transform is smooth and supported on \(5<|\xi|<6\), such that
\[
 J=\int_{\mathbb R^3}\phi(u)
        \frac{u_y^2-u_x^2}{|u|^2}\,d^3u\ne0 .
\]
It exists because the Fourier transform of the angular multiplier on that annulus is proportional to \((\xi_x^2-\xi_y^2)/|\xi|^5\), as follows from the massless kernel above. On the Brillouin torus periodize \(\phi_R(p)=R^3\sum_{z\in\mathbb Z^3}\phi(R(p+2\pi z))\). Its Fourier series is supported above \(5R\); every allowed stencil polynomial has frequencies of magnitude at most \(2\sqrt3\,R\). The two are exactly orthogonal. Changing variables \(u=Rp\) and applying dominated convergence gives \(\int\phi_R b_*\,d^3p\to J\). On the centered fundamental cube, \(e\le\mu+|p|\) and \(|\phi_R(p)|\le C_jR^3(1+R|p|)^{-j}\), so
\[
 \int e|\phi_R|^2d^3p \ \le C R^2(1+\mu R).
\]
Weighted Cauchy–Schwarz applied to \(\int\phi_R(b_*-b)\) gives \(F_{\rm res}\ge c_0/(aR)^2\) for all sufficiently large \(R\). It allows arbitrary cutoff-dependent coupling strengths and nonlinear operators. On fixed-volume tori with the number of sites per side growing faster than \(R\), discrete Fourier orthogonality persists and the \(u\)-mesh goes to zero. The bounded angular discontinuity at the origin has zero limiting measure. Consequently a clock of shrinking proper range cannot bound the absolute inertia. The polynomial upper bound attains this range dependence up to constants. An independent finite-torus check at 128 sites per axis constructs the frequency-annulus witness explicitly and measures its pairing and weighted norm.

There is also a finite-duration construction using the actual local oscillator dynamics. For a positive unit-integral density \(g\) on \([0,T]\), take \(w(t)=\int_t^Tg(u)du\) and \(V=\partial_hH_B\) at the reference geometry. The Hermitian observable
\[
 A_T=\int_0^T w(t)e^{-iH_Bt}Ve^{iH_Bt}dt
\]
has vacuum-to-excited matrix element \(-i V_{n0}[1-\widehat g(\Delta)]/\Delta\), with \(\widehat g(\Delta)=\int_0^Tg(t)e^{-i\Delta t}dt\) and \(\Delta=E_n-E_0>0\). This follows by integration by parts. The residual fraction is exactly \(\widehat g(\Delta)\). For \(g(t)=30t^2(T-t)^2/T^5\), three integrations by parts bound its modulus by \(C\min(1,(\Delta T)^{-3})\). The same nodal integration gives \(F_{\rm res}\le C'/T^2\) and squared residual tangent density \(\le C''/T^3\), for continuum speed one. The field operators in the integrand propagate by the physical free Hamiltonian over an interval of length \(T\). Their causal support grows by at most \(T\) around each local vertex in the relativistic continuum. The lattice has the usual propagation tails. A joint Hamiltonian which calls the entire history observable instantaneously adds that interaction as a new coupling. A causal autonomous realization would have to keep a coherent memory or build the transport in real time. Classical measurement and feedback would describe a different quantum channel.

## A lower bound for every common clock connection

At finite volume project the vector \((A-\langle A\rangle)|0\rangle\) onto the subspace of pairs of quanta excited by the flat oscillator shear, leaving the other species in their vacua. This works for Hermitian many-body connections mixing all species. Denote physical volume by \(V_{\rm ph}\), write \(\int_p\) for the normalized zone measure (or finite-volume mean), and set
\[
 K(\mu)=\tfrac18\int_p(c/x)^2.
\]
The bare oscillator tangent in that subspace has norm \(\sqrt{V_{\rm ph}K(\mu)/a^3}\). All gaps there are at most \(2\sqrt{3+\mu^2}/a\). If the total positive residual action coefficient per volume stays below \(C\), the deviation of the projected connection from that tangent has squared norm at most \(2\sqrt{3+\mu^2}CV_{\rm ph}/a\). By the reverse triangle inequality,
\[
 \frac{\mathrm{Var}_0(A)}{V_{\rm ph}}
 \ge \frac1{a^3}
 \left(\sqrt{K(\mu)}-
 a\sqrt{2\sqrt{3+\mu^2}C}\right)_+^2 .
\]
Here \(K(0)>0\) with a numerical value of \(0.02015058\) per real species. For an elementary lower bound choose \(\sin^2p_x\le1/4,\ \sin^2p_y\ge3/4\), or interchange the two directions. The combined normalized measure is \(2/9\), and \(|c|/x\ge1/6\) there at zero mass. Thus \(K(0)\ge1/1296\). Finite physical size with mesh refinement gives the same conclusion by the Riemann-sum limit. It is enough to retain one real oscillator species in the projection. The bound applies to a clock coupled by a positive covariant kinetic square with the specified static product vacuum and spectral response. Adding arbitrary independent terms quadratic in a prescribed velocity changes the hypothesis.

For the exact sheared Gaussian, the Bogoliubov coefficient relative to the original vacuum is \(\sinh[\tfrac12\log(\Omega_h/\Omega_0)]\) per mode. At fixed nonzero uniform shear it approaches a nonzero directional function over a positive fraction of the high-frequency modes. The sum of its squares diverges under refinement, already at fixed physical volume. Thus this exact finite-mesh transport lacks a unitary implementation in the original continuum Fock representation. The variance lower bound alone establishes a singular vacuum domain for more general filtered connections. A theory may instead supply geometry-dependent Hilbert spaces and a rule for comparing them, or retain a physical lattice spacing.

In a time evolution test the maximum lost instantaneous ground occupation was \(0.0479855\) under the bare fast shear and \(2.6\times10^{-13}\) with the dilation. For \(m=1,\ aN=1\), the action coefficient at \(N=64\) was \(0.00485947\) against the radial continuum integral \(0.00484783\). These checks concern homogeneous shear. They leave a spatially dependent lapse, covariant constraint closure, the measured clock inertia and the physical propagation speed open. [Oscillator evolution, lattice filters and one-sided history check](scripts/tensor_oscillator_shear_connection.py)
