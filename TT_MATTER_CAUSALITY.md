# A separated matter test of the propagating tensor spin wave

The six-channel collective-spin parent has two canonical wave polarizations at every nonzero spatial momentum in its proved free limit. An interacting scalar lattice supplies independent, spatially local preparations and momentum readouts. Coupling the scalar gradient energy to the projected tensor predicts a nonzero third time derivative of a remote matter response. Its coefficient and the fast-sector response can both be calculated. [Spin parent and free convergence](TENSOR_WAVE_VOLUME_LIMIT.md) · [Interacting matter and its lattice derivatives](LATTICE_SOFT_GRAVITON_COLLISIONS.md)

## The remote commutator

Use unit propagation speed and set ℏ=1. Let the canonical field of the wave limit be \(h_{ij}\), with conjugate momentum \(p_{ij}\) and equal-time commutator \([h,p]=i\Pi\). For nonzero momentum, \(P_{ij}=\delta_{ij}-\hat k_i\hat k_j\) and
\[
 (\Pi F)_{ij}=(PFP)_{ij}-\tfrac12P_{ij}\operatorname{tr}(PF)
\]
for symmetric \(F\). Consider the scalar Hamiltonian with kinetic energy \(\pi^2/2\), local gradient energy, and any local potential \(V(\phi)\), including \(\lambda\phi^4\). Give the two systems the local coupling before tensor projection
\[
 H_{\rm int}=\frac g2\int h_{ij}\partial_i\phi\,\partial_j\phi.
\]
The pole and the interacting scalar can be specified independently. Their common units, the nonzero gain \(g\), and the choice of this interaction are additional inputs. A bounded-below completion can use spatial metric \(I+gh+g^2h^2\), whose eigenvalues are at least \(3/4\) for real symmetric \(h\).

Let \(u_A,u_B\) be real smooth compact weights with disjoint neighborhoods. Write \(\pi(u)=\int u\pi\) and \(F_X=\partial_{(i}u_X\,\partial_{j)}\phi\), with unit-weight symmetrization. At order \(g^2\), the remote commutator satisfies
\[
 \left.\frac{d^3}{dt^3}\frac{[\pi(u_B,t),\pi(u_A,0)]}{i}\right|_{0}
       =g^2(F_B,\Pi F_A).
 \tag{1}
\]
The lower three Taylor coefficients vanish. The statement can first be made in the canonical spatially regulated theory, on the polynomial domain, with the two supports separated by the combined finite-difference ranges. The mixed preparation derivative below has a finite continuum limit. This argument requires no construction of interacting four-dimensional continuum scalar field theory.

Indeed, \(\dot\pi(u_B)\) contains \(-g(h,F_B)\), and \(\ddot h=\Delta h-(g/2)\Pi(\partial\phi\otimes\partial\phi)\). The nested derivative containing \(\ddot h\) is the only term reaching the other matter port. Commuting its two scalar gradients through \(\pi(u_A)\) supplies the factor two. Every derivative of a remaining matter term up to this order is supported at \(B\) in its matter arguments. For the positive completion, the order-\(g^2\) term already has two explicit powers of the gain and can be differentiated with free geometry; it gives no remote commutator at this order.

Prepare two independent local scalar displacements, \(\phi\mapsto\phi+s_A\Phi_A+s_B\Phi_B\), by the corresponding canonical momentum unitaries. Each profile has compact support in its own lab and agrees with a quadratic of Hessian \(S=\operatorname{diag}(1,-1,0)/\sqrt2\) near the support of its own readout. The \(s_As_B\) coefficient of (1) is the state-independent number
\[
  g^2(u_BS,\Pi u_AS).                                      \tag{2}
\]
For each port, \(\partial_{(i}u\,\partial_{j)}\Phi=\partial_{(i}(u\partial_{j)}\Phi)-u\partial_i\partial_j\Phi\). The first term has zero TT projection. This step specifies actual matter preparations and readouts and retains the interaction inside each lab.

## The offsite coefficient

For lab centers separated by \(r\hat z\), the angular multiplier is
\[
 S:\Pi(k):S=\hat k_z^2+\tfrac14(\hat k_x^2-\hat k_y^2)^2.
\]
Its azimuthal average at \(\mu=\hat k_z\) equals \(A(\mu)=(1+6\mu^2+\mu^4)/8\). Away from the light cone the retarded wave Fourier transform can be evaluated by first integrating the radial momentum with an Abel regulator. For \(0<t<r\),
\[
 G_S(t,r)=\mathcal F^{-1}\!\left[(S:\Pi:S)\frac{\sin(|k|t)}{|k|}\right](r\hat z)
 =-\frac{A'(t/r)}{4\pi r^2}
 =-\frac{3t/r^3+t^3/r^5}{8\pi}.
\]
In particular \(S:\Pi(r\hat z):S=-3/(8\pi r^3)\) at nonzero separation. For nonnegative normalized weights of sufficiently small radius, (2) is strictly negative. The point-lab limit of the mixed \(t^3\) coefficient of the matter commutator divided by \(i\) is \(-g^2/(16\pi r^3)\). Smooth disjoint weights suffice to obtain a nonzero answer. Spacelike tails of the standalone TT field and cancellation with the other components of the linearized gravitational field are established results. [Chu and Liu, *The transverse-traceless spin-2 gravitational wave cannot be a standalone observable because it is acausal*](https://arxiv.org/abs/1902.03294)

## What the four fast branches contribute

For the canonical approximation before projecting the actual holomorphic spin constraint, at each fixed nonzero lattice momentum \(k\) put \(\ell=4\sum_i\sin^2(k_i/2)\), \(b_0=r_0+\ell\), with the parent pin \(r_0=L^{-4}\). Four eigendirections have \(\mu=2\ell,2\ell,4\ell,2\ell^2\) in \(C^\dagger C\). Writing \(\sigma=R^2\mu\), their exact slow-clock quadratic Hamiltonians and frequencies are
\[
 H_\mu=\tfrac12(1+\sigma)P^2+\tfrac12(b_0+\sigma)Q^2+\mathrm{const},
 \qquad \Omega^2=(1+\sigma)(b_0+\sigma).
\]
This follows because the native penalty is number preserving, \(\sigma a^\dagger a\). The retarded quadrature kernel is \((1+\sigma)\sin(\Omega t)/\Omega\) for \(t>0\). Its initial slope is \(1+\sigma\). Summing all six branches, the initial slope operator is \(I+R^2 C^\dagger C\), a finite-range stencil. Accordingly the analogue of (1) in the unprojected canonical parent vanishes for sufficiently separated ports. At finite spin the same support conclusion follows directly from the three nested commutators of finite-range terms.

For any differentiable time window vanishing at infinity with integrable first derivative, direct integration by parts gives
\[
 \left|\int_0^\infty w(t)\frac{1+\sigma}{\Omega}\sin(\Omega t)\,dt\right|
 \le \frac{|w(0)|+\|w'\|_1}{b_0+\sigma}.
\]
At fixed box size the high-frequency residues have order-one oscillation amplitudes, while this bound sends their entire response against every fixed smooth window to zero. With the unitary lattice Fourier normalization, physical field \(\Phi_m=L^{-1/2}Q_m\) and physical time \(t=t_{\rm slow}/L\), the Euclidean susceptibility becomes
\[
 \chi_\mu(i\nu)=\frac{1+\sigma}{\nu^2+L^2(1+\sigma)(b_0+\sigma)}
 \le\frac{1}{L^2(b_0+\sigma)}=O(L^2/R^2)
\]
uniformly over the nonzero lattice momenta. The same bound times \(|w(0)|+\|w'\|_1\) holds in physical time. These branches leave zero contact distribution for the canonical coordinate at the same fixed gain. Their unbounded initial slopes prevent exchanging the sharp equal-time derivative with the projection limit. The six homogeneous coordinates are kept on the finite torus in the numerical test. Their thermodynamic weight for fixed localized ports vanishes. [Physical field normalization and ordered limits](PACKET_AUTONOMOUS_RADIATIVE_LIMIT.md)

## Operational scope and checks

If the original microscopic scalar preparations and readouts stay physically local in a common finite-speed continuum, the complete response must vanish for a time interval before the two labs can communicate. Equations (1) and (2) rule out the standalone projected TT coupling with finite nonzero gain as that complete response. This result tests a common matter cone. In gravity a coordinate-local field may need a nonlocal gravitational dressing before it represents an observable; deciding what an actual lab measures requires deriving that identification. A decoupled extra factor commutes with the probes and cannot cancel (2). Other modes with suitable matter couplings, constrained matter interactions, a different operational readout, or loss of the measured pole residue change the test. The existing microscopic theorem controls free packets. Convergence of the full interacting Hamiltonian in a tunable-gain limit remains an additional question.

The checker computes (1) by exact nested sparse matrix products on two scalar oscillators and a shared strain coordinate with a positive metric completion and onsite quartic interactions. It computes (2) separately using the parent's staggered tensor projector, centered scalar gradients, and compact bump readouts of radius 0.4 at distance 1 on a periodic box of side 4. At 32, 48, 64 and 96 sites per axis the native contractions are −0.100229, −0.106015, −0.108173 and −0.109759. The limiting periodic Hessian expression evaluated independently is −0.111054. The checker also integrates the unprojected fast kernel and the Abel-regularized spacelike wave kernel. [Reproduce the calculation](scripts/tensor_tt_matter_causality.py)

The same four normal directions can carry a finite interaction when their penalty minima depend on the matter source. The common-clock causal response fixes the allowed gains in one explicit family of shifts. [Source-dependent constraint calculation](SIX_COMPONENT_CAUSAL_EXCHANGE.md)
