# Physical graviton normalization in a local two-field spin model

An ordinary matter transition distinguishes the wave amplitude in the
original spin scaling from a wave with finite gravitational strength. A
local variation can keep the latter finite in the Gaussian theory. Its
curvature energy and matter clock fix the necessary inertia once their
relative physical units are specified. A second tensor register can make
the equal-time coframe variance finite. The resulting spatial response and
the removal of the register's physical length scale give two different
tests of the proposal.

## A matter exchange with no external drive

Use a physical unit torus, \(L^3\) cells and \(a=1/L\); in the exchange
calculation set \(\hbar=c_{\rm matter}=1\). The original Weyl matter
Hamiltonian is \(D(p)=\sigma_i\sin(p_i)/a\). Fill its negative band and
add one positive-energy fermion of each of two distinguishable species.
Use the diagonal bond coframe \(e^{-u_i/2}D_i e^{-u_i/2}\) in both
species. Select the axial graviton \(q=(0,0,2t)\), unit plus polarization
\(\operatorname{diag}(1,-1,0)/\sqrt 2\), and two matter momenta
\(p_\pm=(p,0,\pm t)\). Their energies are exactly equal. The complex
Fourier vertex in native energy units has absolute matrix element
\[
 j=\frac{|\sin p|}{\sqrt2}.
\]
Indeed \(\sigma_x\) interchanges the two positive spinors up to phase.
The varying bonds commute with the transverse momentum insertion for
this geometry. Filling the sea leaves the one-body matrix element
between the two extra-particle states unchanged.
[Underlying coframe and fermion states](WEYL_RETARDED_METRIC_RESPONSE.md#4-shear-shift-and-a-transverse-translation-gauss-law)

Consider the connected exchange matrix element
\((p_+,p_-)\longleftrightarrow(p_-,p_+)\) mediated by that polarization.
The two intermediate states each contain one graviton and have the same
energy denominator \(-\Omega\) in physical units. Each species must
change its momentum exactly once; an extra particle-hole pair cannot
reach the specified final state in two insertions. This isolates the
single-polarization term of the elastic effective Hamiltonian; the other
polarization and constraint channels are separate. The coframe in the
original spin construction is \(u=\eta Q\), and its Fourier average has
one-particle amplitude \(\eta a/\sqrt{2\Omega}\). The *physical* matter
matrix element per unit strain is \(j/a\). The exchange contribution is
\(-\eta^2j^2/\Omega^2\), hence \(O(\eta^2 a^2)\) at fixed physical
momenta. Measuring over finite physical time cannot supply a missing
power of \(1/a\) to this matrix element. A deliberately driven
single-site clock can have a finite overlap, since its source coefficient
has a different scaling in physical time.
[Spin field normalization](PACKET_AUTONOMOUS_RADIATIVE_LIMIT.md#refinement-of-the-two-point-function)
· [Driven clock](GAUSSIAN_LOCAL_COFRAME_READOUT.md#an-explicitly-driven-one-site-detector)

There is a symmetry reason for the small vertex in a larger class of
matter Hamiltonians. Suppose the flat node at zero momentum carries one
spinor doublet of the proper cubic group, the local strain is a symmetric
traceless tensor, and the Bloch vertex and its first momentum derivatives
are uniformly bounded and continuous near the node. At zero incoming
and transferred momentum the vertex is an equivariant linear map from
the strain to a Hermitian two-by-two matrix. Its scalar part could only
be proportional to the trace. Its three Pauli components transform as a
vector. Cubic half-turns force a diagonal strain to have zero vector
image; an \(xy\) strain could only give a \(z\) component, but a quarter
turn about \(z\) changes the sign of that strain and preserves the
component. Cyclic permutations exhaust the remaining strains. Thus the
entire constant TT vertex vanishes, and its norm at small
\(p,p'-p\) is \(O(|p|+|p'-p|)\). No metric-coupling axiom enters this
selection rule. Bounded finite-range hoppings with a fixed stencil and
bounded linear strain coefficients meet the regularity hypothesis.

It matters which node is being measured. For instance, a Hermitian
nearest-neighbor deformation with uniform-strain Bloch vertex
\(g\sum_i s_{ii}\cos p_i\, I_2\) respects the cubic group, time reversal
and bipartite hopping. At the original zero-momentum doublet it
vanishes for every traceless \(s\). At the mixed corner \((\pi,0,0)\)
it is \(-2g s_{xx} I_2\). This exhibits an order-one signal available
to a spectrally identical flat lattice with a different strain coupling.
Such a signal distinguishes valleys and does not describe a universal
metric measured by all the matter. Node shifts and additional elastic
couplings in microscopic Weyl systems have also been explicitly
constructed in tight binding. [Cortijo et al.](https://doi.org/10.1103/PhysRevLett.115.177202)

## A local variation with a finite physical pole

Denote by \(\mathcal K>0\) the spatial curvature stiffness in physical
energy units, defined so the energy of smooth TT strain is
\(\mathcal K\int|\nabla u|^2/2\). Use the dimensionless passive lattice
spring \(K_a(q)\) on the native transverse traceless sector. Its eigenvalues
are comparable to \(\ell(q)=4\sum_j\sin^2(q_j/2)\) uniformly and equal
\(\ell+O(\ell^{3/2})\) at small momentum. The construction works also
with the free parent \(K_a=\ell\). Hold the homogeneous geometry fixed.
Give \(u\) and a second local symmetric tensor \(y\) identical copies
of this spring and kinetic energy, and let their canonical momenta be
\(\pi_u,\pi_y\). Write \(d=\lambda^2(-\Delta_{\rm lat})/a^2\) with a
length \(\lambda>0\), using the undivided nearest-neighbor Laplacian.
Define the physical Hamiltonian
\[
 H=\sum_{s=u,y}\left[\frac{\|\pi_s\|^2}{2\mu a^3}
                  +\frac{\mathcal K a}{2}\langle s,K_a s\rangle\right]
                  +\frac{\mu a^3\nu^2}{2}\|y-d u\|^2 .
\]
All norms here sum over cells and components. In three dimensions the
matching of low-frequency speeds sets \(\mu=\mathcal K/c_{\rm matter}^2\).
Thus the inertia is fixed *conditional on* the physical normalization of
the curvature energy and a common clock. Neither that normalization nor
the extra coupling follows from the original spin exchange. In particular
this Hamiltonian changes the original slow kinetic energy even at
\(\lambda=0\). Imposing the TT sector gives the radiative calculation below.

For a polarization with spring eigenvalue \(k_a\), put
\(\Omega^2=\mathcal K k_a/(\mu a^2)\) and \(d_q=\lambda^2\ell(q)/a^2\).
The two unit normal vectors in register space are
\((1,d_q)/\sqrt{1+d_q^2}\) and \((-d_q,1)/\sqrt{1+d_q^2}\).
Their frequencies are \(\Omega\) and
\(\Omega_h=\sqrt{\Omega^2+\nu^2(1+d_q^2)}\). For the physical Fourier
average of \(u\), the light pole strength \(2\Omega|\langle1|\hat u|0\rangle|^2\)
and static susceptibility are
\[
 Z_u=\frac{\hbar}{\mu(1+d_q^2)},\qquad
 \chi_u(0,q)=\frac1\mu
  \left[\frac{1}{(1+d_q^2)\Omega^2}
              +\frac{d_q^2}{(1+d_q^2)\Omega_h^2}\right].
\]
Both weights follow from the full two-register Hamiltonian. In particular
the Weyl transition now has exchange \(-(j/a)^2\chi_u(0,q)\). For
\(p=3\pi a,\ t=2\pi a,\ \lambda=.04,\ \mu=c=1\) and \(\nu=\lambda/a^2\)
it approaches \(-9/[32(1+(4\pi\lambda)^4)]\). At \(L=256\) the measured
entry was \(-0.263046\); at unit gain the original construction gave
\(-0.000004270\) at the same momenta. These are tree-level shear
matrix elements. For two massive particles with purely longitudinal
momenta, the transverse shear vertex vanishes identically. A Newtonian
rest-mass force needs its own constraint channel.
[Microscopic massive and gauge probes](PHYSICAL_MATTER_EXCHANGE.md)

In the convention \(h_{ij}=2u_{ij}\), matter couples as \(-u:T\).
Consequently the long-wavelength static coefficient between TT stresses
is \(1/\mathcal K\). Comparison with the Einstein coefficient
\(8\pi G/c^4\) gives \(G_{\rm TT}=c^4/(8\pi\mathcal K)\). The ratio has
physical units once the curvature register and matter share one energy
standard. There is an independent, conditional comparison for rest
mass. Adding the four sourced Gauss clocks of §144 with their
Lorentz-matched gains fills out the conserved numerator
\(T_A:T_B-\operatorname{tr}_4 T_A\operatorname{tr}_4 T_B/2\).
After removing the smoothing length, this gives the static potential
\(-G_{\rm TT}m_A m_B/r\) with the same normalization. The clock charges,
their work on matter and those relative gains are extra inputs. The
two-copy model on its own does not select them.
[Clock Hamiltonian and source elimination](TENSOR_PACKET_SELF_GRAVITY.md#144-completing-the-conserved-source-pole-with-reference-clocks)

### Resolving the rest-mass and pressure channels with actual matter

At a spacelike transfer \((0,0,0,2t)\), the six independent conserved
stress components lie in the \(0,x,y\) block. Take a minimally coupled
positive-energy scalar of mass \(m>0\) with incoming and outgoing
three-momenta \((p_x,p_y,\mp t)\). In the measured continuum matter
limit, with unit-normalized particles,
\[
 T^{ab}(p)=\frac{b^a b^b+t^2\eta^{ab}}{E},\quad
 b=(E,p_x,p_y),\quad E^2=m^2+t^2+p_x^2+p_y^2,\quad
 \eta=\operatorname{diag}(-1,1,1).
\]
This follows directly by inserting the two plane waves in the canonical
massive scalar stress. The midpoint lattice lapse in the longitudinal
beam test tends to \(T^{00}=m^2/E\). The trace improvement convention
matters at nonzero transfer; the calculation uses the minimal stress.
The transverse momenta \(0,\pm(p,0),\pm(0,p),(p,p)\), at any \(p>0\),
span the six-dimensional source space whenever \(2t^2\ne m^2\).
Differences of the opposite beams isolate \(j_x,j_y\); the last beam
supplies \(S_{xy}\); the difference of the \(x,y\) beam averages supplies
\(S_{xx}-S_{yy}\). For a direction-averaged transverse beam the remaining
two components are
\[
 (\rho,\sigma)=\frac1E(m^2+p^2,\ 2t^2+p^2),\qquad \sigma=S_{xx}+S_{yy}.
\]
They are independent of the \(p=0\) pair by the determinant proportional
to \(p^2(m^2-2t^2)\). At the exceptional transfer the trace vanishes in
every beam and the rank is five. This construction combines measured
transition amplitudes of distinguishable probes linearly; it does not
require a preparable negative-density particle. The spacelike tomography
is distinct from an experiment with compact support in time.

In the conventions of §144 let \(B(A,B)\) be twice the polarized static
exchange action times \(k^2\), in canonical TT units. Write \(D\) for
unit \(\rho\) alone and \(P\) for \(S_{xx}=S_{yy}=1/2\) alone. The
six-beam experiment isolates both. At the causal gain ratios
\((\alpha,c,\beta,\gamma)=(1/4,1/4,1,1/2)\), with finite positive
site stiffness \(\lambda_s\) and magnetic stiffness \(b_s\), the
full Gaussian reference-clock response gives
\[
 B(P,P)=\frac{1}{4\lambda_s}+\frac1{2b_s},\qquad
 B(D,P)=\frac12+\frac1{4\lambda_s}.
\]
The first term in each correction comes from the site-clock displacement
and the magnetic term from the two transverse link currents. A pure TT
exchange gives zero for both entries. Einstein exchange gives zero and
\(1/2\), respectively. Inverting the original phase-space matrices and
reconstructing these channels from the beam pairs, including the mixed
interference terms, checks the three predictions independently of a
fit to a rest-force constant. For \(b_s=3\lambda_s,\ \lambda_s=12\)
the measured entries are \(0.03472222,\ 0.52083333\).
[Causal-support gain selection and the finite-stiffness obstruction](ORIGIN_CLOCK_CAUSALITY.md)

The same beams give a rank requirement for any replacement mechanism.
With the Euclidean Frobenius norm on the \(0,x,y\) block, the Einstein
static numerator has eigenvalues \(1,1,1,-1,-1,-1/2\). Its two
transverse spatial shears have eigenvalue \(1\); the two normalized
energy currents have eigenvalue \(-1\). On \((\rho,\sigma/\sqrt2)\)
its matrix is \(\left(\begin{smallmatrix}1/2&1/\sqrt2\\
1/\sqrt2&0\end{smallmatrix}\right)\). An ordinary fixed-Hilbert-space
ground susceptibility for affine Hermitian loads is positive semidefinite,
by concavity of the lowest energy. To get the measured Einstein residue
from such a term plus a negative-sign contact or constrained-sector
contribution requires negative index at least three on this source
space. With negative index at most two, the error in operator norm
is at least \(1/2\) in unit TT normalization; with negative index at
most one it is at least \(1\). Intersect the negative eigenspaces
with the nonnegative subspace of the proposed response to obtain
the bounds. A bounded local contact disappears from this pole test
as \(k\to0\). The index counts response directions at each transfer.
It does not count microscopic fields. [Earlier two-beam concavity test](TENSOR_PACKET_SELF_GRAVITY.md)

At each fixed mesh one may implement both copies with the original
collective spin coordinates, adding the existing \(R^2(CB)^\dagger(CB)\)
constraint penalties and occupation guards to each. The local locking
square is positive and has number bandwidth two. A two-state flag with
two reference rays \(|0\rangle\) and
\(\exp[-i\epsilon b(y-du)\sigma_y]|0\rangle\) realizes its quadratic
response as \(\Delta b^2(y-du)^2/2\) upon dividing its lowest energy by
\(\epsilon^2\) and taking \(\epsilon\to0\) at fixed spin and mesh.
Independent flags have orthogonal single-flip virtual states. These are
specified new interactions. With an infrared mass at fixed mesh, the
active-block large-spin argument applies with mesh-dependent constants.
Compression of the added square leaves a constant from the frozen
normal oscillators in the canonical limit. On the \(u,y\) normal
vacua of variance \(1/2\) it is
\(\mu a^3\nu^2\operatorname{Tr}_{\rm normal}(1+d^2)/4\).
At finite spin occupation there are also corrections from
\([B_\alpha,B^\dagger_\beta]\); they vanish on each fixed-occupation
cutoff as \(R\to\infty\). The comparison is in successive limits.
The TT variance below excludes those frozen modes and the homogeneous rods.
[Fixed-mesh spin compression](PACKET_AUTONOMOUS_RADIATIVE_LIMIT.md)

## Causality at a fixed smoothing length

For fixed \(\lambda\), the light-branch contribution per degree of freedom
to the point variance in infinite continuum volume is
\[
 \frac{\hbar}{2\mu c}\int\frac{d^3k}{(2\pi)^3}
       \frac{1}{|k|(1+\lambda^4|k|^4)}
       =\frac{\hbar}{16\pi\mu c\lambda^2}.
\]
At fixed torus volume the light-branch sum converges by the same
large-momentum power. The heavy contribution is bounded by
\(C_\lambda\nu^{-1}\sum_{|m|\lesssim 1/a}(1+|m|^2)^{-1}
=O_\lambda((a\nu)^{-1})\). Conversely a fixed nonzero fraction of the
Brillouin zone has \(d_q\asymp a^{-2}\) and contributes at least
\(c_\lambda/[a(a+\nu)]\). Thus keeping the site variance bounded
requires \(\nu\gtrsim1/a\) for this family, and choosing
\(\nu=c\lambda/a^2\) makes the heavy contribution vanish. The \(y\)
register still has ultraviolet variance of order \(a^{-2}\).

Although the acoustic dispersion is relativistic in the continuum, its
residue depends on spatial momentum. Take slab observables uniform in
\(y,z\), using \(\partial_x(u_{yy}-u_{zz})/\sqrt2\). These involve a
physical polarization at every contributing momentum, eliminating the
homogeneous mode and the nonlocal transverse projector from this test.
After the heavy branch decouples, the initial time derivative of their
commutator divided by its canonical factor has Fourier coefficients
\[
       \frac{k^2}{1+\lambda^4 k^4},\qquad k=2\pi n .
\]
A distribution supported at coincidence has polynomial Fourier
coefficients. This sequence decays and is nonzero. Suitable slab tests
with a positive gap between supports therefore have a nonzero initial
response slope and a response before a signal at speed \(c\) can arrive.
On the line the kernel is proportional to
\(e^{-v}(\cos v-\sin v)\), \(v=|x|/(\sqrt2\lambda)\). Periodization
gives a slope of \(-93.852534\) in units \(\mu=c=1\) at gap coordinate
\(x=.17,\lambda=.09\) for point slabs. At time \(.001\), the calculated
response divided by time is \(-93.849355\). At finite cutoff the optical
mode supplies the complementary equal-time commutator; its coordinate
weight tends to zero while its frequency increases. Taking a time
derivative and decoupling that mode need not commute.

There is also a direct frame comparison free of contact terms from the
Gauss clocks above. Choose a conserved source with only transverse
traceless \(xx,yy,xy\) components and a transfer four-vector
\((0,0,0,k)\). A boost along the transfer preserves every nonzero
stress component and the invariant transfer denominator. Its spatial
momentum becomes \(\Gamma k\), \(\Gamma=(1-v^2/c^2)^{-1/2}\).
In the limiting smoothed model the ratio of the boosted exchange
to the original exchange is
\[
 \frac{1+(\lambda k)^4}{1+(\lambda\Gamma k)^4}.
\]
Energy, momentum density and stress trace vanish for this source
in both frames, so the §144 contact terms give zero in both. No
adjustment of those gains restores boost covariance of this response
at fixed \(\lambda>0\).

For a single remaining translation-invariant axial pole with
\(\Omega=c|k|\), the same support test requires \(k^2 Z(k)\) to be
polynomial in the axial wave number if propagation between disjoint
slabs is strictly causal. The specific smoothing factor above fails
this test. Taking \(\lambda\downarrow0\) **after** the fixed-\(\lambda\)
limit gives \(Z(k)\to\hbar/\mu\), the usual causal slab response, and
finite elastic shear exchange. For any smooth zero-mean test the
two-point functions converge by the summable majorant
\(C|\hat f(k)|^2/|k|\). The two polarizations then have the desired
Gaussian continuum law as distributions. The local coframe variance
diverges in this last limit.

## Testing the positive nonlinear bond coefficient

Consider one diagonal component \(X\) of this continuum Gaussian shear,
or the average of its readings at the endpoints of one shrinking bond.
The native diagonal Weyl hopping uses a positive exponential of just
such a quantity. The most direct multiplicative calibration preserving
unit vacuum mean is \(B_a(x)=\exp[\gamma X_a(x)-\gamma^2C_a(0)/2]\),
where \(C_a\) denotes its covariance and \(\gamma\ne0\). Even after
smearing in space at one time, the vectors \(B_a(f)\Omega\) have
unbounded norms when the finite nonzero graviton residue is recovered
at every fixed momentum.

Indeed project onto vacuum in every mode except the light branch
at \(0<|k|\le K\). Gaussian independence and the unit-mean calibration
give exactly the Wick exponential of the retained field. Its squared
norm after smearing with a nonnegative smooth \(f\) contains
\[
 \int dx\,dy\, f(x)f(y)\exp[\gamma^2 C_{\le K}(x-y)] .
\]
For each fixed \(K\) one can take the successive microscopic limits
inside this finite-mode expression. The diagonal TT projector has
nonnegative weight \((1-\hat k_x^2)^2/2\), bounded below on an angular
sector of positive measure. Thus \(C_{\le K}(0)\ge cK^2\) for large
\(K\), and \(C_{\le K}(x-y)\ge cK^2/2\) when \(|x-y|\le 1/K\).
A region on which \(f\) is positive gives a lower bound
\(c_f K^{-3}\exp(c\gamma^2K^2/2)\). Taking \(K\to\infty\) proves the
claim without estimating lattice modes near cutoff. The endpoint average
has the same limit in every fixed physical band. Any scalar
multiplicative calibration with finite nonzero limiting vacuum mean
has the same obstruction.

There is a related spacetime statement. The positive energy-momentum
measure of the formal normal-ordered exponential contains mutually
orthogonal \(n\)-particle contributions. Below energy \(E\), retaining
only momenta \(|k_j|\le E/(nc)\) in each such term gives a lower
bound \(c_n E^{2n}\) at large \(E\), for every fixed \(n\), from the
same angular sector. All these contributions have total momentum
bounded by \(E/c\). A positive tempered spectral measure has
polynomially bounded mass in such balls. Consequently the spacetime
two-point function of this Gaussian exponential cannot be tempered.
This conclusion concerns a specific positive bond and the free
Gaussian vacuum. Other test-function spaces, interacting vacua and a
construction directly in terms of physical observables require their
own arguments. [Jaffe on localizability and high-energy growth](https://doi.org/10.1103/PhysRev.158.1454)

[Real-space spectrum, matter exchange, variance, slab response and low-band checks](scripts/tensor_coframe_pole_exchange.py)
