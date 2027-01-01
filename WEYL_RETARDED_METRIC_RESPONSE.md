# Retarded metric response to conserved Weyl packets

The nearest-neighbour Weyl Hamiltonian is \(D(k)=\sigma\cdot \sin k/a\),
where \(a\) is the lattice spacing and \(k\) is dimensionless. Fill its
negative band. For the conformal coframe ordering \(h=e^{f/2}De^{f/2}\),
the matter sees \(f=\log N-u\). Consider a dynamical real cosine amplitude
\(b\) at transverse momentum \(q\), so \(f(x)=\lambda b\cos(qy)\) to first
order. Quantize \(b\) with inertia \(M>0\) and frequency \(\Omega_q>0\).
Both parameters are inputs that can be measured by the free oscillator.
At finite cutoff one can use \(f(x)=\tanh(\lambda b)\cos(qy)\) globally.
The full matter term is then a bounded perturbation of the quantum
oscillator, and all vertices considered here are identical through second
order to the unsaturated coframe. This avoids an unbounded negative sea
energy at large oscillator displacements. [Static coframe definition](WEYL_SEA_COFRAME_RESPONSE.md)

## 1. Conserved microscopic vertex and the continuum vacuum spectrum

Let \(F_q\) be multiplication by \(e^{iqy}\), and let
\(V_q=(DF_q+F_qD)/2\). The lattice energy density obeys
\[
 [D,V_q]=(D^2F_q-F_qD^2)/2,\qquad V_0=D.
\]
This follows by multiplication on the full one-particle space and lifts
by fermion second quantization. In particular a spatially uniform source
couples to a conserved operator. With occupied energy \(-r\) and empty
energy \(r'\), the interband energy-density vertex is
\((r'-r)\langle u'_{+},u_-\rangle/2\). The optical coupling vanishes
identically for the other coframe polarization \(\log N=u\), including
time-dependent deformations in this specific Hamiltonian.

Use the positive-frequency spectral density per physical volume,
\(S(\omega,Q)=\sum_n|\langle n|d\Gamma(V_q)|0\rangle|^2
\delta(\omega-E_n+E_0)/\mathcal V\), at physical momentum magnitude
\(Q\). In the massless continuum cone let \(r=|k|,r'=|k+q|\). The negative
and positive spinors at the two momenta have squared overlap
\((Q^2-(r'-r)^2)/(4rr')\). The squared vertex is therefore
\[
 \frac{(r'-r)^2[Q^2-(r'-r)^2]}{16rr'}.
\]
At \(Q>0\), changing to \(u=r+r'\), \(v=r'-r\) transforms the measure
to \(d^3 k=\pi rr'\,du\,dv/Q\), on \(u\ge Q\), \(|v|\le Q\). Integrating
at \(u=\omega\) yields per complex Weyl cone
\[
 S(\omega,Q)=\frac{Q^4}{480\pi^2}\,\mathbf1_{\omega>Q}.
\]
The factor \((2\pi)^{-3}\) is included. The even naive cubic lattice has
eight cones. After infinite volume, convergence of lattice spectral measures
against compactly supported continuous frequency tests follows by separating
the eight nodal neighbourhoods. Bounded physical transition energy confines
both momenta to balls of radii \(O(a)\) in the Brillouin zone. On each
rescaled ball the dispersion and spinor overlaps converge almost everywhere
and the integrands are bounded. Thus this absorptive result is independent
of the high-energy completion within this particular scaling.

With \(\chi^R=-i\Theta(t)\langle[V_{-q}(t),V_q(0)]\rangle/\mathcal V\),
\(-\operatorname{Im}\chi^R=\pi S\) at positive frequency. The dispersive
integral up to a frequency cutoff gives the nonanalytic term
\[
 \frac{Q^4}{480\pi^2}\log\!\left[\frac{Q^2-(\omega+i0)^2}{\Lambda^2}\right]
\]
per cone, plus terms analytic in the infrared. The undriven sea by itself
has a two-particle continuum in this channel. Its two-point function has
no isolated massless one-particle pole. Weakly coupling an oscillator gives
its inverse linear-response kernel \(M[\Omega_q^2-(\omega+i0)^2]\) plus
the order-\(\lambda^2\) matter kernel, with the direct second derivative
of the coframe included. The real cosine combines two opposite momentum
vertices and has half the translation-invariant complex-mode spectral
weight for generic \(q\). Volume factors must correspond to the normalization
used for \(b\). The absorptive spectrum does not fix the oscillator's
inertia, a bare stiffness, or analytic contact terms.

## 2. A quantum oscillator displaced by a stationary density modulation

For nonzero generic dimensionless transverse transfer \(q\), choose
allowed momenta \(k_\pm=(sp,\pm q/2,0)\) with \(p>0\) and \(s=\pm1\).
Both positive-band energies are exactly
\(E=a^{-1}(\sin^2p+\sin^2(q/2))^{1/2}\). Their spinor overlap squared is
\(\sin^2p/(\sin^2p+\sin^2(q/2))\), so on the original lattice
\[
 |\langle k_+,+|V_q|k_-,+\rangle|=|\sin p|/a.
\]
Add one fermion in an equal superposition of these two modes to the common
sea. Choose its relative phase to maximize the real cosine density or
reverse that phase by \(\pi\). Both preparations are stationary under the
uncoupled Hamiltonian and have the same total energy. Their real-cosine
vertex expectations differ by \(A_p=|\sin p|/a\). One can remove the same
spectator valence fermion in both preparations if net charge must be fixed
at its vacuum value.

Prepare the oscillator in its ground state. To first order in \(\lambda\)
its Heisenberg equation is \(M(\ddot b+\Omega_q^2 b)=-\lambda d\Gamma(V_{\cos})\).
The source difference is constant at zeroth order, giving the actual mixed
response for all fixed times
\[
 \left.\frac{d}{d\lambda}\Delta\langle b(t)\rangle\right|_0
 =-\frac{A_p}{M\Omega_q^2}(1-\cos\Omega_q t).
\]
It is a nonzero backreaction in this specified quantized Hamiltonian.
It cannot distinguish the direction of the beam. If a separate physical
drive couples to the same matter density, its order-\(\lambda\) transfer
to \(b\) involves the product of the oscillator propagator and \(\chi^R\).
The wave-packet experiment above directly compares two different states
and has no applied matter drive.

## 3. An exchange test independent of the oscillator stiffness

Use two distinct fermion flavors, or distinguish the packets by different
conserved longitudinal momenta. Consider the elastic transition
\((k_-^A,k_+^B,0_b)\to(k_+^A,k_-^B,0_b)\). To connect the two states
by two linear vertices, one vertex must act on each packet. Both time
orderings have exactly one intermediate oscillator quantum and the same
fermionic energy as the incoming state. Since \(\langle1|b|0\rangle=
(2M\Omega_q)^{-1/2}\) and each cosine matrix element has magnitude
\(A_{p_i}/2\), the connected effective Hamiltonian matrix element obeys
\[
 |H_{fi}^{(2)}|=\frac{\lambda^2 |\sin p_A\sin p_B|}
                         {4a^2 M\Omega_q^2}.
\]
Here \(q\) and \(-q\) are distinct modes. The direct second coframe
derivative is one-body and cannot change both external packets in one
step. The filled sea is a spectator for this connected entry at this
order. The formula is unchanged on reversing just one longitudinal
direction. It uses an oscillator excitation with the stated positive
frequency; the forward zero mode of a torus plays no role.

For the Einstein comparison take the continuum paraxial limit with physical
transfer small relative to both beam momenta, retaining nonzero transverse
transfer. Each Weyl packet then supplies null dust to leading order,
\(T_s^{\mu\nu}\propto l_s^\mu l_s^\nu\), \(l_s=(1,s,0,0)\). The
momentum transfer is orthogonal to those rays, so the limiting sources are
conserved. The massless spin-two numerator between conserved sources is
\(T:T'-\operatorname{tr}(T)\operatorname{tr}(T')/2\). Its angular factor
on these two preparations is \((1-ss')^2\). Parallel beams have zero
leading numerator and opposed beams have a nonzero one. For the single
optical oscillator the ratio of the two magnitudes is exactly one for
every allowed \(q\) and either beam momentum. Changing its common scalar
propagator cannot change this leading angular test. Other metric components
and constraints would require independently derived mixed vertices and
exchange. [Graviton exchange between conserved sources](https://arxiv.org/abs/2005.01744) · [Earlier abstract two-beam test](TENSOR_PACKET_SELF_GRAVITY.md#142-two-light-beams-distinguish-a-vacuum-susceptibility-from-einstein-exchange)

## 4. Shear, shift and a transverse translation Gauss law

For the stationary packets support the beam along the \(x\) direction and
write \(c_p=|\sin p|/(\sin^2p+\sin^2(q/2))^{1/2}\). Choose relative phases
so the spinor overlap is real and positive. In this basis it equals \(c_p\)
and \(\langle u_+|\sigma_x|u_-\rangle=s\). Here the subscripts label the
two transverse momenta of positive-energy spinors. The last identity
follows either from the Pauli projectors or by writing their equatorial
spinors explicitly. Two further Hermitian bond variations distinguish
the even and odd responses on the same states.

* For diagonal spatial stretch, the bond coframe extension is
  \(D_{\boldsymbol u}=\sum_i e^{-u_i/2}D_i e^{-u_i/2}\), where
  \(D_i=\sigma_i\sin k_i/a\). Varying \(u_x=-u_z=f\) gives the shear
  vertex \(-\{f,D_x-D_z\}/2\). Its complex Fourier matrix element is
  \(-A_p\) for either direction, since \(k_z=0\).
* The local symmetric finite-difference generator of an \(x\)-shift is
  \(P_x=(T_x-T_x^*)/(2ia)\), with eigenvalue \(\sin k_x/a\) in the
  Fourier convention \(T_x=e^{ik_x}\). The corresponding shift variation
  \(\{f,P_x\}/2\) has matrix element \(s A_p c_p\). The true generator
  of rigid translations on the chosen low-momentum Fourier branch instead
  has eigenvalue \(sp/a\), giving matrix element \(s(p/a)c_p\). Both tend
  to the same oriented momentum in the continuum paraxial regime. This
  elementary shift choice specifies one local matter probe; curl-dependent
  improvements of a finite-cutoff stress tensor require additional data.

There is an exact Gauss-law implementation for translations of whole
longitudinal fibers. It requires a new link register and a choice of
gauge symmetry. At each transverse column \(Y\), Fourier transform the
same Weyl fermions around the periodic \(x\)-fiber. For the half-twisted
fiber let \(\nu=\pi/(aL_x)\) and set \(m=k_x/(a\nu)\) using signed
representatives of the allowed momenta. The integers \(m\) label the
charges of a circle action
\[
 Q_Y=\sum_{m,\sigma}m\,c^*_{m,Y,\sigma}c_{m,Y,\sigma},\qquad
 c_{m,Y,\sigma}\mapsto e^{-im\alpha_Y}c_{m,Y,\sigma}.
\]
Its discrete translations are the rigid magnetic shifts of the fiber.
The charges commute on all columns. A transverse hop of mode \(m\) from
\(Y\) to \(Y+1\) is accompanied by the rotor lowering operator
\(U_Y^{-m}\), with \([E_Y,U_Y]=U_Y\) and integer electric flux. Then
\[
 G_Y=E_Y-E_{Y-1}-Q_Y
\]
commute with one another and with every gauged hopping term. Onsite spin
matrices, longitudinal hopping and the column-dependent energy or shear
probes above respect the charges. A positive electric Hamiltonian
\(\gamma\sum_Y E_Y^2/2\), \(\gamma>0\), is gauge invariant. One can include
\(\nu^2\) in \(\gamma\) to measure sources in physical momentum units.

On an open transverse chain with zero flux at both ends, physical matter
occupations have total charge zero and determine a unique electric basis
vector, \(E_Y=\sum_{Z\le Y}Q_Z\). Attaching that vector to each occupation
basis vector is an isometry *onto* the physical space. Under this isometry
each gauged hop is the original free Weyl hop, and the electric energy
becomes the actual positive matter interaction
\[
 \frac{\gamma}{2}\sum_Y\left(\sum_{Z\le Y}Q_Z\right)^2
 =\frac{\gamma}{2}\langle Q,(-\Delta_\perp)^+Q\rangle.
\]
Here \(-\Delta_\perp\) is the positive path-graph Laplacian. The inverse is
on its mean-zero space. This is an exact reducing-sector Hamiltonian
identity for quantum matter, including arbitrary superpositions of its
occupation basis. Charged excitations require neutralizing spectators or
specified boundary fluxes. On a periodic base the nonzero-mode longitudinal
electric energy obeys the same inversion and there is also a harmonic
flux. The open-chain result does not discard a periodic flux degree of
freedom. A two-dimensional transverse base also has transverse link modes.

For a neutral nonzero Laplace mode the positive interaction couples the
two oriented momentum densities with a positive inverse-Laplacian
coefficient. Their per-packet matrix elements in physical units are
\(s(p/a)c_p\), in contrast with the unsigned \(A_p\) at the optical
port. In a weak-exchange comparison take the continuum and then the
paraxial regime. Write the attractive, sign-even coefficient as \(c_e\)
and the positive electric coefficient as \(c_o\), with the same mode,
packet and energy normalizations. The interaction on the two beams is
proportional to \(-c_e+c_o ss'\). Parallel shielding and a nonzero
opposed signal follow exactly at leading order when \(c_e=c_o>0\).
For a long-wavelength family this requires matching their momentum
dependence as well. The microscopic electric coefficient can be varied
independently of the oscillator inertia, frequency, and matter vertex.
Thus the physical sign and the odd momentum source have an explicit
origin in this reduced model; their required normalization is still an
independent condition. The result defines a Born exchange in a specified
finite or regulated geometry; it does not assert deconfined charged
scattering states on an infinite one-dimensional base.

With only the two native longitudinal sectors \(\pm p\) retained, these
charges are onsite signed occupation numbers on the transverse chain.
On the original full three-dimensional lattice one column occupies the
whole longitudinal ring and the principal-branch continuous translation
generator is nonlocal along it. Introducing independent column origins is
new microscopic structure. This construction supplies no independently
variable translations at each three-dimensional site and proves no full
spatial constraint algebra. [Physical-sector verification](scripts/tensor_weyl_fiber_gauss.py)

## 5. Classification of site charges for the original three-dimensional hopping

An ordinary Abelian link field also admits the same gauge parameter at all
vertices. It leaves the trivial link configuration invariant. Consequently
any candidate *onsite* one-body matter charge \(Q=\bigoplus_x Q_x\) for
these links must generate a global symmetry of the original trivial-link
Weyl matrix. This already excludes a low-wave-number oriented momentum
port on one cone. In fact \([Q,D]=0\) on each nearest-neighbour bond is
equivalent to \(Q_{x+e_j}=\sigma_jQ_x\sigma_j\). Scalar phases implementing
the antiperiodic twist cancel. For an even cubic torus of sides at least
four, the general Hermitian solution is
\[
 Q_x=A I+\sum_{j=1}^3 B_j(-1)^{\sum_{i\ne j}x_i}\sigma_j,
 \qquad A,B_j\in\mathbb R.
\]
Indeed \(\sigma_i\) conjugation fixes its own component and reverses the
other two. These adjoint actions commute, so the value at the origin
specifies all sites consistently. The scalar component is constant.

An insertion of \(Q_x\) at small Fourier transfer \(q\) carries the spin
component \(j\) to a distinct Brillouin-zone corner offset by \(\pi\) on
the other two axes. It has exactly zero matrix element between wave
packets at the same cone whose momenta differ by \(q\). Only the scalar
component survives there, with equal charge for both beam directions.
This gives a separate exact obstruction to replacing the fiber generator by
any onsite internal charge of the unchanged two-orbital hopping. The other
components can act between distinct cones. Selecting extra flavor labels or
an altered matter Hamiltonian is a different microscopic model.

## 6. Testing gains at arbitrary angles and under boosts

Take the transfer along \(z\) and two conduction momenta whose transverse
components agree and whose last components are \(\pm q/2\). Put
\(\mathbf t=(\sin k_x,\sin k_y,0)\), \(r=|\mathbf t|>0\),
\(\mathbf n=\mathbf t/r\), \(d=\sin(q/2)/\sqrt{r^2+\sin^2(q/2)}\).
After removing the spinor overlap phase the exact Pauli matrix element is
\[
 \langle u'|\boldsymbol\sigma|u\rangle
 =\mathbf n-i d(\hat z\times\mathbf n),\qquad
 \langle u'|u\rangle=\sqrt{1-d^2}.
\]
This follows by taking the trace of the two rank-one Pauli projectors with
one insertion. The optical probe sees \(r/a\), and the real shift probe
sees \((r/a)\sqrt{1-d^2}\,\mathbf n\). For a symmetric shear coefficient
\(e_{ij}\) the linearized bond insertion uses the midpoint anticommutator
of the smearing with \(e_{ij}\sigma_i\sin k_j/a\). Its real part reads
\((r/a)e_{ij}n_i n_j\). These are microscopic first vertices for arbitrary
directions in the transverse plane. Their relative angular dependence does
not determine which fields propagate or their strengths.

There is a way to tie two of the ports for the restricted two-beam test.
In a proposed gauge completion, let \(A_x\) be a spatial component of the
same Abelian field that gauges longitudinal fiber translations. A unit
Wilson step in the \(x\) direction changes the hopping sine to
\(\sin(k_x+a p_x A_x)/a\) in a sector of translation charge \(p_x\).
This is an added weak-field extension. Its uniform linear vertex acts by
\(p_x\cos k_x\,\sigma_x\), so the leading continuum current is
\(p_x v_x\). For an ordinary quadratic field Hamiltonian
\(g_E^2\sum E^2/2+\kappa_B\sum |\mathrm{curl}\,A|^2/2\) in common length
and time units, the wave speed squared is \(c_g^2=g_E^2\kappa_B\).
Solving electric Gauss and exchanging the transverse field gives a static
energy coefficient proportional to
\[
 \frac{g_E^2}{Q^2}\,q_Aq_B
      \left(1-\mathbf v_A\cdot\mathbf v_B/c_g^2\right),\qquad q_i=p_{i,x},
\]
for transfer orthogonal to both velocities. Thus a separately measured
\(c_g=c_{\rm Weyl}=1\) yields parallel shielding and doubled attraction
for opposite beams along \(x\), using one overall coupling. The speed is
an extra dynamical condition. Under the reduced \(x\)-independent gauge
symmetry, \(A_x\) is an invariant scalar, so even a local mass or holonomy
potential for it is allowed. Abelian Gauss alone does not protect this
particular massless Maxwell completion.

There is a direct test even after granting equal speeds and masslessness.
Grant three such positive fields with spatial-translation charges
\(q_i=\mathbf p_i\) and an isotropic sum over their internal directions.
This is a continuum exchange comparison, not a claim of three commuting
sitewise momentum generators. Write \(u=\mathbf n_A\cdot\mathbf n_B\).
After the usual unit-normalized energy factors the angular dependence of
their static energy is \(+u(1-u)\). It vanishes for orthogonal beams,
for which Einstein exchange is nonzero. Supplying an additional healthy
Maxwell field with energy charge instead adds \(+(1-u)\); the piece
required for Einstein attraction is \(-(1-u)\). Reversing the kinetic
sign of that entire field would also reverse its transverse oscillator
energy.

An on-shell boost identity measures the deficit without assuming the
Einstein action. For the long-range residue between covariantly normalized
massless one-particle states write \(E_A^2 E_B^2 F(u)\), up to the common
transverse transfer denominator. Each external incoming/outgoing pair
contributes the additional factor \(2E_i\) compared with the unit-normalized
Hamiltonian entries. A boost of infinitesimal velocity \(\mathbf w\) in
the plane of the beams leaves the spacelike transfer fixed. It changes
\(\log E_i\) by \(-\mathbf w\cdot\mathbf n_i\) and changes \(u\) by
\((u-1)\mathbf w\cdot(\mathbf n_A+\mathbf n_B)\). Hence covariance of
the *interacting* measured exchange for all such boosts demands
\[
 (u-1)F'(u)-2F(u)=0.
\]
For the observable scalar, momentum and traceless shear contributions
\(F=a_0+a_1u+a_2(u^2-1/3)\), this gives
\(a_1=-2a_2\) and \(a_0=4a_2/3\). Only an overall scale is left by
this identity. Two independent angle measurements of the boost residual
test the two conditions. The speed-matched spatial-translation model
instead has residual \(u-1\). In a finite boost example with initial
\(u=1/2\) and speed 0.4 along the first beam, its covariantly normalized
residue goes from 0.25 to 0.0357143, while \((1-u)^2\) with the same
energy normalization gives 0.25 in both frames. The free Weyl vacuum
has Lorentz symmetry in its scaling limit. The example shows explicitly
why that fact does not establish the boost identity of coupled exchanges.
[Pauli form factors and boost test](scripts/tensor_weyl_fiber_gauss.py)

## Verification

Numerical frequency-window integration of the actual lattice interband
spectrum gives ratios 0.934012, 0.983754, 0.995954 and 0.998990 to
the eight-cone prediction at spacings 0.4, 0.2, 0.1 and 0.05. The check
also differentiates full finite-time unitary evolution of five occupied
fermions among eight modes of a closed momentum orbit, coupled to a
five-level oscillator through the saturated exponential coframe. It gives
the same displacement slope \(-0.501080454\) for either direction. A
separate intermediate-state sum for two distinct packets gives exchange
magnitude per \(\lambda^2\) of 0.037025256 for both beam orientations.
The oscillator cutoff retains the ground and one-quantum states needed for
the analytical derivatives. [Reproduction script](scripts/tensor_weyl_retarded_metric.py)

For three transverse columns, two Weyl fermions in opposite momentum
sectors and two link rotors, the allowed fluxes in the neutral physical
sector are exactly \(-1,0,1\). A 324-state numerical implementation gives
36 physical states. The gauged Hamiltonian preserves their subspace
exactly, and full time evolution intertwines with Weyl hopping plus the
cumulative-charge energy to error \(8.4\times10^{-16}\). The direct
spinor check verifies the signs and magnitudes of both the shear and
shift matrix elements. [Column-translation check](scripts/tensor_weyl_fiber_gauss.py)

## Temporal resolution, local changes in the lapse, and a signed control

Consider a single spatial Fourier component of the lapse with nonzero physical momentum \(\boldsymbol q\), \(Q=|\boldsymbol q|\). Set the Weyl speed and \(\hbar\) to one. Vacuum variance below means the squared norm of the centered generator on the filled sea, per physical spatial volume in the thermodynamic limit. The complex Fourier component combines two real experiments. For a real normalized time profile \(w_d(t)=d^{-1}w(t/d)\), an interband vertex of energy \(\nu\) acquires the factor \(\hat w(d\nu)\). The unsmeared continuum spectrum in §1 gives exactly, per cone,
\[
 V_d=\frac{Q^4}{480\pi^2}\int_Q^\infty|\hat w(d\nu)|^2d\nu,\qquad
 dV_d\longrightarrow \frac{Q^4}{480\pi}\|w\|_2^2 .
\]
At fixed finite intraband energy transfer \(z\), the same gate has gain \(\hat w(dz)\to1\). In particular a nonzero one-particle matrix element of the displacement \(i[H_1,H_N]\) survives when \(z\ne0\). A bound on the vacuum derivative requires a different experiment or additional resources. These formulas concern the generator acting on the original sea. An adiabatic derivative of a gapped or regularized spectral projector includes extra energy denominators.

**Joint spatial and temporal resolution.** On the actual cubic lattice of spacing \(a\), set \(p' =p+\boldsymbol q\), \(r=|\sin(ap)|/a\), \(n=\sin(ap)/(ar)\) and likewise \(r',n'\). At time resolution \(d\) the exact integrand over physical momenta is
\[
 \frac{(r'-r)^2}{4}\frac{|n'-n|^2}{4}
            |\hat w(d(r+r'))|^2 \frac{d^3p}{(2\pi)^3}.
\]
For fixed real normalized Schwartz \(w\) and fixed \(Q>0\), the integral is \(\Theta_w(Q^4\min(a^{-1},d^{-1}))\) as both resolutions tend to zero. In each of the eight nodal cubes the distance \(P\) to the corner satisfies \(2P/\pi\le r\le P\). The bare square is bounded by \(CQ^4/(P+Q)^2\) using \(|r'-r|\le Q\) and the Lipschitz bound for a normalized vector away from zero. Radial integration with the decaying gate gives the upper bound. For the lower bound select a fixed solid angle with \(1/3<\hat p\cdot\hat q<2/3\) about the origin, on a slightly smaller closed subinterval. Uniform Taylor expansion for \(P\gg Q,\ aP\ll1\) there gives \(|r'-r|\ge cQ\) and \(|n'-n|\ge cQ/P\). Continuity of the gate near zero permits all these radii through \(c'\min(1/a,1/d)\). This lower bound also holds for normalized profiles of support length \(d\) and uniformly bounded \(L^1\) norm, independent of their shape.

If \(d/a\to\infty\), \(d V_{a,d}\) tends to eight times the one-cone answer. After rescaling \(P\) by \(d\) in each cube, the preceding decaying radial bound is integrable uniformly and the linear-cone vertex converges pointwise off its nodes. If \(d/a\to s<\infty\), the full zone enters instead. Set \(r_0=|\sin\theta|\), \(n_0=\sin\theta/r_0\), \(v_i=q_i\cos\theta_i\), \(b=n_0\cdot v\). Direct expansion at every non-node gives
\[
 \lim a V_{a,d}
 =\int_{[-\pi,\pi]^3}
 \frac{b^2(|v|^2-b^2)}{16 r_0^2}
 |\hat w(2sr_0)|^2 \frac{d^3\theta}{(2\pi)^3}.
\]
The \(CQ^4/r_0^2\) majorant is locally integrable, including at the eight cones. Separate direct-vertex and differentiated-symbol quadratures on the same 104³ grid gave \(0.00244337\) and \(0.00244329\) for \(aV\) with \(d/a=1/2,\ Q=1\) and a Gaussian gate. These numbers compare the formulas at finite quadrature resolution.

**Changes acting on onsite matter.** An improvement made from derivatives of the lapse multiplying a local matter charge or spin density adds an arbitrary momentum-independent matrix \(X(\boldsymbol q)\) at fixed transfer, paired with its adjoint at opposite transfer. Its interference with the native vertex vanishes on every *full-lattice* frequency shell. Shifting both Bloch momenta by \(\pi/a\) in two chosen axes conjugates both Weyl matrices by a Pauli matrix. Averaging these exact symmetries projects \(X\) to its scalar part. Under \(p\mapsto-p-\boldsymbol q\), the overlap square and frequency are invariant, and \(r'-r\) reverses sign. This proves the cancellation for arbitrary transfer, gate and size of \(X\) on the full Brillouin torus. Finite momentum grids respecting the shifts and inversion retain it exactly. In the continuum a Hermitian current improvement \(b_0\partial_i N\sigma_i\) adds spectral density \(b_0^2Q^2\nu^2/(24\pi^2)\) per cone. A lattice implementation \(i b_0[D,N]\) adds the pure imaginary multiplier \(i b_0(r+r')\) to the real \((r'-r)/2\) at the amplitude itself, again increasing the norm.

**All axial first-order improvements.** A larger class includes one spatial derivative acting on matter, with arbitrary derivatives of the lapse. At transfer \(\boldsymbol q=Q\hat z\) write \(K=(p+p')/2\). An arbitrary two-by-two symbol affine in \(K\), invariant under simultaneous quarter-turns of momenta and spin about \(z\), is
\[
 W=a_1 I+b_1\sigma_z+c_1K_zI+d_1 K_z\sigma_z
       +e_1\sigma\cdot K+f_1\sigma\cdot(\hat z\times K).
\]
This enumeration follows by decomposing \(I,\sigma_z\) and the planar spin vector under the quarter-turn. The coefficients can be complex at this transfer, with the conjugate-transpose condition at opposite transfer for a Hermitian detector. They may depend on the regulators. No boost symmetry has been used. The native vertex is \(e_1=1\) with all other coefficients zero.

Put \(\nu=r+r', v=r'-r\) in the continuum cone. Between the empty spinor at \(p'\) and occupied spinor at \(p\), the matrix element equals their overlap times \(P(\nu)+vL(\nu)/2\), where
\[
 P(\nu)=a_1+b_1\nu/Q+i f_1(\nu^2-Q^2)/(2Q),\qquad
 L(\nu)=e_1+c_1\nu/Q+d_1\nu^2/Q^2 .
\]
Indeed \(K_z=\nu v/(2Q)\), \(\sigma\cdot\boldsymbol q\) contributes \(\nu\) times the overlap and \(\sigma\cdot K\) contributes \(v/2\). The Pauli product \((\sigma\cdot p')(\sigma\cdot p)\) gives the last term. The symmetric integration over \(v\in[-Q,Q]\) eliminates even–odd interference. With the phase space of §1 the full positive-frequency density above threshold is exactly
\[
 S_W(\nu,Q)=\frac{Q^2}{24\pi^2}|P(\nu)|^2+
                 \frac{Q^4}{480\pi^2}|L(\nu)|^2 .
\]
This proves that no cutoff-dependent choice of these improvements can preserve a nonzero fixed low transition and keep the variance bounded for a normalized shrinking gate of bounded \(L^1\) norm. Indeed \(|\hat w_d|\ge1/2\) on an interval \([T/2,T]\) with \(T\to\infty\). On that interval the squared integral norm of any quadratic polynomial \(c_0+c_1\nu+c_2\nu^2\) is bounded below by \(cT(|c_0|^2+T^2|c_1|^2+T^4|c_2|^2)\), by rescaling to \([1/2,1]\) and positivity of its three-by-three Gram matrix. Bounded variance forces every polynomial coefficient to zero. The map to the six coefficients of \(W\) is invertible at \(Q>0\). Every fixed low-mode matrix element and its commutator with the flat energy therefore vanish. In a fixed finite family of lattice stencils converging on every bounded physical momentum region to these six independent primitives, the same conclusion follows without assuming a relation between \(a\) and \(d\). A fixed frequency annulus has a positive-definite continuum Gram matrix and first bounds all six microscopic coefficients. Pass to a convergent subsequence of coefficients, apply convergence on each bounded annulus, and then let its upper endpoint grow. The only possible limit is zero. The lattice argument uses the thermodynamic spectral measure and regular stencil convergence, including integrated Gram matrices. Singular rescalings of additional stencils with independent higher-order continuum symbols require separate analysis.

**A signed short-pulse counterexample without a gain bound.** At each finite spacing the lattice interband energies lie in \([\nu_{\min},K_a]\), where \(\nu_{\min}\ge|\sin(a\boldsymbol q)|/a\) by the sine addition rule, and \(K_a=2\sqrt3/a\). Choose a positive-band intraband transition with \(0<|z_a|\to z_*<Q\), with nonzero matrix element of the native vertex. For any normalized real even smooth compactly supported pulse \(\psi_d\) of width \(d\), set
\[
 \hat w_{a,d}(\nu)=\hat\psi_d(\nu)
       \left[1-\frac{\nu^2(\nu^2-z_a^2)^2}{K_a^6}\right]^{m_a}.
\]
Finite polynomials in frequency are differential operators on the pulse, so this is still a normalized real smooth pulse of width \(d\). Take \(\psi_d\ge0\). Its gain at \(z_a\) tends to one as \(d\to0\). At every interband frequency its absolute gain is at most \(\exp[-c m_a/K_a^6]\) for some \(c>0\) independent of \(a\). Choosing \(m_a/K_a^6\gg|\log a|\) sends even the full lattice variance to zero, since the unfiltered variance is \(O(1/a)\). Thus the selected intraband matrix element of \(i[H_1,H_N]\) survives while its clock insertion has a vanishing vacuum derivative. There is no claim of reproducing the entire geometrical action on all states. For compact support in \([-d/2,d/2]\), reality and normalization give
\[
 1-\operatorname{Re}\hat w_{a,d}(\nu)
 \le \nu^2d^2\|w_{a,d}\|_1/8.
\]
Uniform suppression already at one fixed frequency above threshold thus costs at least order \(d^{-2}\) in total absolute gain. A normalized positive detector cannot implement it. The example \(a=.05,d=.03,z_a=.772054\) has polynomial factor power \(2.38\times10^{13}\), retained gain 0.9999894 and an analytic worst-case pair gain below \(6.4\times10^{-16}\). Those numbers evaluate the frequency response and bound; no synthesis of such a control or autonomous detector is assumed. [Spin matrix tests, lattice integrals and signed-control check](scripts/tensor_weyl_lapse_resolution.py)

## Particle–hole memory after a closed frame pulse

Start the filled negative band of a flat Weyl system in its ground state. Prescribe a spatially uniform inverse coframe \(E(t)=I+\epsilon f(t)S\), with \(S\) real symmetric, \(f\) real and smooth of compact support, and positive coframe throughout. At every final time after the pulse the Hamiltonian and all its time derivatives agree with those of a system kept flat. The occupation of its positive band distinguishes the two histories.

At one continuum cone, the first-order transition at momentum \(pn\) has amplitude \(-i\epsilon \hat f(2p)\langle+|\sigma\cdot S(pn)|-\rangle\), with \(|n|=1\). Its squared spin matrix element is \(p^2[|Sn|^2-(n^TSn)^2]\). The sphere average of the bracket is \(\operatorname{tr}(S_{\rm TF}^2)/5\). The resulting post-pulse *pair number* per physical volume, counting one occupied upper-band state per particle–hole pair, has coefficient
\[
 n^{(2)}[f]=\frac{\operatorname{tr}(S_{\rm TF}^2)}{10\pi^2}
                \int_0^\infty p^4|\hat f(2p)|^2dp
 =\frac{\operatorname{tr}(S_{\rm TF}^2)}{320\pi}
                 \int_\mathbb R |f''(t)|^2dt .
\]
It multiplies \(\epsilon^2\). This is the timelike spectral density already calculated in §208 integrated against the actual pulse, with ordinary Fourier Plancherel factors restored. The density is positive for every nonzero compact pulse with nonzero shear. The final flat Hamiltonian conserves this excited population. At fixed lattice cutoff each mode evolves independently, and the probability for a finite box to return to the sea is \(\prod_k(1-P_{k,+})\), where \(P_{k,+}\) is its exact transition probability. If the thermodynamic positive-band density is positive, the product tends to zero exponentially in volume by \(1-x\le e^{-x}\). [Underlying Weyl spectral weight, §208](TENSOR_PACKET_SELF_GRAVITY.md#208-a-filled-fermion-vacuum-passes-the-full-null-beam-angular-test)

For the actual momentum-flux hopping of §207 write \(d_i=\sin(ak_i)/a\), \(C_{ii}=\cos(ak_i)\), \(r=|d|\) and \(P_\perp=I-dd^T/r^2\). The exact Born density is the full physical Brillouin integral of \(|P_\perp C S C d|^2|\hat f(2r)|^2\) with measure \(d^3k/(2\pi)^3\). The eight corners give identical continuum limits. In each nodal cube, \(r\) exceeds \(2/\pi\) times the physical distance to the node, and the vertex norm is bounded by \(\|S\|r\). Rapid temporal Fourier decay therefore supplies a uniform integrable majorant. Take the thermodynamic density and the weak-amplitude coefficient before removing the spatial cutoff. For a pulse stretched as \(f(t/T)\), changing variables in the lattice integral gives exactly \(n^{(2)}(a,T)=T^{-3}n^{(2)}(a/T,1)\). Thus the same continuum coefficient also describes temporally slow pulses relative to a fixed physical mesh. No uniform higher-order expansion in the drive is used here.

**Which conformal history leaves the sea exactly fixed?** A time-dependent scalar multiplier \(H(t)=c(t)H_0\) with \(c(t)>0\) preserves every band at all times and at every spacing. The continuum trace coframe has this property. The explicit §207 hopping at \(S=I\) has a different finite-spacing trace derivative \(C^2d=d-a^2 d^{\odot3}\), where the power is entrywise. On generic lattice momenta the cubic vector has a transverse component. Its weak pulse therefore creates pairs already at finite cutoff. Per cone the leading defect in pair density is
\[
 \lim_{a\to0} a^{-4} n_{\rm trace}^{(2)}(a)
       =\frac{1}{26880\pi}\int |f^{(4)}(t)|^2dt .
\]
Here \(n_{\rm trace}^{(2)}\) denotes one eighth of the full density. The angular average of \(\sum n_i^6-(\sum n_i^4)^2\) is \(4/105\). After dividing by \(a^4\) the remaining radial integral contains \(p^8|\hat f(2p)|^2\), for which the same dominated-limit argument applies. This trace defect scales as \(a^4T^{-7}\) in the slow-pulse limit.

The checker evolves the full finite two-component Hamiltonian at a generic momentum with a compact \(C^8\) spline pulse, sufficiently smooth for the displayed integrals. At amplitude .003 the direct shear probability divided by \(\epsilon^2\) was 0.0104488, against 0.0104703 from the Born coefficient. The native trace values were 0.000124147 and 0.000125004. The scalar multiplier gave zero within the numerical accuracy. The full-zone lattice densities at \(a=1/32\) gave 0.99986 times the shear continuum value and 1.00059 times the predicted native trace defect. [Exact mode evolution and full-zone density checks](scripts/tensor_weyl_frame_memory.py)

An instantaneous ground-state prescription still returns the negative spectral projector of the final Hamiltonian. A prescription for the actual unitarily evolved state requires the preparation history, a reset or a physical relaxation mechanism. Uniform scalar multipliers provide an exactly commuting special case. Adiabatic stretching makes the leading shear population per volume small, at the stated \(T^{-3}\) rate. The pulse result compares two explicitly prescribed frame histories and their matter dynamics. It supplies no equation selecting the frames themselves.
