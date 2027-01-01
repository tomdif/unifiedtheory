# Boundary energy and the gravitational dressing missing from the spin model

Date: 2026-09-11

The nonlinear Einstein target requires more than the preceding free
wave cone. A localized gravitational excitation changes a long-range
metric field, and its total energy is recorded at spatial infinity.
This note constructs that tail for a smooth localized TT momentum
seed, with an explicit small-amplitude existence bound. A separate
finite-dimensional estimate quantifies why a strictly local spin
observable cannot remain a dynamical physical bulk observable when
the same physical Hamiltonian becomes a boundary operator.

**The model needs a derived gravitational dressing map.** Microscopic
spin locality can remain a hypothesis, but it cannot simply be
identified with exact locality of every physical gravitational
observable. The finite code example below demonstrates how the
distinction can arise through constraints. It is not a graviton phase.
The conformal construction uses supplied Einstein constraints and G;
it does not derive them, their evolution, or a TOE.

The relevant general restrictions are established results.
[Marolf](https://arxiv.org/pdf/1409.2509) treats boundary energy and
compatible microscopic and gravitational locality.
[Donnelly--Giddings](https://arxiv.org/pdf/1607.01025) prove a
perturbative gravitational dressing theorem for operators carrying
Poincare charges. Our additions are the explicit bounds and examples
for the repository's encoding and TT-state program.

## 1. The previously proved propagation bound is insufficient

[Local causal clocks](LOCAL_CAUSAL_CLOCK.md) have a uniform
Lieb--Robinson bound for their constraint's auxiliary flow. Their
conditional gate evolution has a separately supplied calibration.
The [joint spin Hamiltonian](PROJECTED_GEOMETRY_AND_LOCAL_DYNAMICS.md)
has a propagation bound for its actual microscopic evolution.
Neither result establishes a common ground state for H-v.P as v
varies. Neither identifies a gravitational boundary energy.

The [causal vacuum selection theorem](CAUSAL_VACUUM_SELECTION.md)
therefore remains conditional. Its local-field microcausality
interpretation is a free or suitable nongravitational limiting
statement. It must not be promoted to an assertion that all exact
diffeomorphism-invariant observables of interacting gravity commute
at spacelike separation. The dressing construction below explains
the difference without changing the free tensor dispersion.

## 2. A quantitative boundary-energy test on a physical subspace

Let P be an orthogonal projector onto a finite physical space,
Q=I-P, and H=H* preserve it: [H,P]=0. Let B=B* be a microscopic
boundary observable and O=O* a microscopic bulk observable with
disjoint supports, so [B,O]=0. Write H_P=PHP and O_P=POP,
as operators on the range of P, and set

    epsilon = ||(H-B)P||.                                (1)

Then

    ||[H_P,O_P]|| <= 2 epsilon ||O||.                    (2)

Indeed [H_P,O_P]=P[H,O]P=P[H-B,O]P. Hermiticity implies
||P(H-B)||=||(H-B)P||, which bounds both terms. Integrating
the commutator also gives

    ||exp(it H_P) O_P exp(-it H_P)-O_P||
          <= 2 |t| epsilon ||O||.                       (3)

Thus a boundary representation accurate on physical input states
forces these bulk observables to become static if epsilon -> 0.
For physical energy eigenvectors m,n, the stronger directly
observable consequence is

    |E_m-E_n| |<m|O|n>| <= 2 epsilon ||O||.              (4)

A small error in energy units must be compared with the frequency
and transition amplitude one is trying to retain. This is an
operator estimate, not a claim about the actual spin model's
unknown physical projector.

### Compression alone leaves an essential leakage term

Equality PHP=PBP is weaker than (H-B)P=0. Put
delta=||PHP-PBP||, b_leak=||QBP|| and o_leak=||QOP||.
Direct insertion of I=P+Q gives

    [PBP,POP]=POQBP-PBQOP,
    ||[H_P,O_P]|| <= 2 delta ||O_P||
                           +2 b_leak o_leak.             (5)

Compressed disjoint operators need not commute. One must not
discard the leakage terms merely because their supports were
disjoint before projection.

For an exact two-qubit example, use bulk first, boundary second,

    |0_L>=|00>,
    |1_L>=cos(theta)|10>+sin(theta)|01>,
    B=I tensor Z,           O=X tensor I.

Their compressions in this basis are

    B_P=diag(1,cos(2 theta)),       O_P=cos(theta) X,
    ||[B_P,O_P]||=2 sin(theta)^2 cos(theta),
    b_leak=2 sin(theta) cos(theta), o_leak=sin(theta),    (6)

for 0<=theta<=pi/2. Taking H=PBP+8Q makes delta=0, but
generically leaves epsilon=b_leak nonzero. This algebraic
example does not supply a local Hamiltonian for widely separated
qubits. It shows exactly which estimate an encoding must prove.

### A lower bound on the necessary dressing

Let A=A* preserve P and represent a physical excitation. Suppose
O is a bulk approximation commuting with B, and define

    eta=||(A-O)P||,         b=||BP||.

Using P[H,A]P=P[H-B,A]P+P[B,A-O]P gives

    |E_m-E_n| |<m|A|n>|
       <= 2 epsilon ||A||+2 b eta.                      (7)

An arbitrary common scalar shift of H and B can reduce b without
changing the transition energies or epsilon.

For epsilon=0, a nonzero fixed transition cannot have eta=0.
If a finite-spin boundary sum has b_R<=C R^(d-1), and an
encoding claims eta_R<=C' R^s exp(-R/xi), then its permitted
transition strength tends to zero as the boundary recedes.
The same conclusion holds for transitions falling only as a
power of R, after dividing (7) by that power and controlling
epsilon_R on the corresponding scale.

This excludes that combination of boundary representation and
uniformly exponential dressing for the specified bounded
operators. It does not exclude local microscopic spins with
a nonlocal map to physical space, changing boundary norms or
regulator scales, or a relational evolution different from H.
Unbounded continuum fields require separate domain estimates.

## 3. A local finite code illustrates the required distinction

Take N two-state occupation registers n_j=0,1 and N link registers
e_j=0,...,N. Set e_0=0. The diagonal, commuting local constraints

    C_j=e_j-e_(j-1)-n_j=0                               (8)

have exactly one link configuration per occupation string:
e_j=sum_(i<=j) n_i. Their common zero space has dimension 2^N.
A positive local Hamiltonian is

    H_code=Delta sum_j C_j^2 + omega e_N,
    Delta,omega>0.                                     (9)

It preserves the code, and on it the energy is the boundary
operator B=omega e_N=omega sum_j n_j. No approximation is
needed for the equality on code states.

Let S_l^+ increment e_l, annihilating its top state. The physical
creation operator at j is

    D_j=s_j^+ product_(l>=j) S_l^+.                      (10)

On a code state with n_j=0, none of these increments overflows.
Its adjoint also preserves the code. They act as logical raising
and lowering operators and satisfy [B,D_j]P=omega D_j P.
The bare local raising operator instead has P s_j^+ P=0.
The excitation must change every downstream link through the
boundary. A strictly local physical bulk observable cannot have
that energy-changing action.

This supplies a finite constructive example of the distinction
behind (2), using only local constraints and a boundary Hamiltonian.
It has no propagating tensor modes, gravitational metric, or
universal matter coupling. The link dimension N+1 grows; encoding
it uses growing numbers of spins, and a fixed-dimensional
thermodynamic realization is not asserted. The entire code band
is separated from violations if Delta>N omega, also a growing
parameter choice. Without that choice, exact invariance remains
true, but not separation of the entire code band.
The boundary-energy norm and constraint-penalty norms grow with
N; this example does not establish a uniform interaction bound.

## 4. A localized TT seed from the repository's prepotential map

Now consider the asymptotically flat continuum Einstein target in
three spatial dimensions, with zero cosmological constant and
c=1. Retain G explicitly. Lengths below use a fixed reference
unit. This is a different boundary condition from the earlier
[periodic backreaction test](NONLINEAR_TENSOR_BACKREACTION.md).

Apply the cubic Cotton operator of the
[prepotential construction](PREPOTENTIAL_LATTICE_BRIDGE.md) to
Z=diag(-1,-1,2) exp(-r^2/2). With the Fourier derivative convention
partial_j -> i k_j, this gives the following real tensor, up to
an irrelevant overall orientation sign:

    tau=exp(-r^2/2) *
      [[-3xyz,       3z(x^2-y^2)/2,  3y(rho^2-4)/2],
       [3z(x^2-y^2)/2, 3xyz,       -3x(rho^2-4)/2],
       [3y(rho^2-4)/2, -3x(rho^2-4)/2,          0]],
    rho^2=x^2+y^2,       r^2=rho^2+z^2.                 (11)

Exact differentiation verifies symmetry, trace zero and
partial_j tau_ij=0. It is smooth and rapidly decreasing, rather
than compactly supported. Its nonnegative squared norm is

    S=|tau|^2 =
      (9/2) rho^2 [(rho^2-4)^2+rho^2 z^2] exp(-r^2),
    integral S d^3x = 63 pi^(3/2)/2.                    (12)

Thus this is actual localized TT initial momentum data, not a
scalar positive source merely called a tensor.

## 5. A controlled nonlinear completion and its compulsory tail

Use the conformal ansatz

    q_ij=psi^4 delta_ij,
    K_ij=epsilon psi^(-2) tau_ij,       psi -> 1.         (13)

It has tr_q K=0, and conformal covariance of TT divergence
solves the momentum constraint. The vacuum scalar constraint
R(q)-|K|_q^2=0 reduces to

    Delta psi=-(epsilon^2/8) S psi^(-7).                (14)

This is the established conformal initial-data method; see
[Dilts](https://arxiv.org/abs/1507.01913) for the asymptotically
Euclidean constraint problem. Here a direct small-data proof
suffices and supplies explicit constants.

Define the positive Newton potential

    U(x)=(1/(32 pi)) integral S(y)/|x-y| d^3y.

The radial envelope S(x)<=(9/2)r^2(r^4+16)exp(-r^2)
and the spherical Newton formula imply

    0<=U(x)<=U_bar=99/16.                               (15)

Indeed a nonnegative radial source has its largest potential
at the center, where this envelope gives
(1/8) integral_0^infinity r (9/2)r^2(r^4+16)e^(-r^2) dr
=99/16.

Put gamma=epsilon^2 U_bar. On continuous functions 0<=u<=gamma,
the map

    T(u)(x)=(epsilon^2/(32 pi))
        integral S(y)(1+u(y))^(-7)/|x-y| d^3y            (16)

maps this interval into itself and has Lipschitz constant
at most 7 gamma in the uniform norm. Consequently

    7 gamma<1                                          (17)

gives a unique nonnegative fixed point there. It vanishes at
infinity, is smooth by elliptic regularity, and psi=1+u solves
the full vacuum initial-data constraints. The same potential
bound puts any nonnegative decaying solution in this interval.
Also

    ||u-epsilon^2 U||_infinity <= 7 gamma^2.             (18)

This follows from |(1+u)^(-7)-1|<=7u. It is a continuum
existence and error argument, not an inference from numerical
iteration.

The ADM energy is

    E_ADM=-(1/(2 pi G)) lim_(R->infinity)
                       integral_(S_R) partial_r psi dA
         =(epsilon^2/(16 pi G)) integral S psi^(-7)d^3x.
                                                               (19)

In particular, for nonzero epsilon,

    0 < E_bare (1+gamma)^(-7) <= E_ADM <= E_bare,
    E_bare=epsilon^2 (63 sqrt(pi))/(32 G).               (20)

The rapidly decreasing source gives

    psi=1+G E_ADM/(2r)+O(r^(-2)),
    q_ij=[1+2G E_ADM/r+O(r^(-2))] delta_ij.              (21)

The quadratic TT momentum therefore produces a metric tail
at arbitrarily large distances. At leading order its boundary
energy equals the canonical TT kinetic energy. Setting the
metric exactly flat outside the wave packet would violate the
integrated constraint.

At finite R, the conformal flux
-(1/(2 pi G)) integral_(S_R) partial_r psi equals the
source integral inside the sphere. The ADM metric surface
expression instead includes psi^3 partial_r psi; these agree
only in the R->infinity limit. The audit checks that distinction.

The elliptic constraint relates data on one slice. Comparing
two such initial data sets does not describe an instantaneous
signal or establish the causal behavior of their evolution.

This construction supplies smooth initial data, not a microscopic
preparation, a quantum dressing operator, or a derived time
evolution. G and the Einstein scalar constraint were inputs.
The boundary-energy argument is for the stated asymptotically
flat setting. Closed cosmology needs relational evolution and
the homogeneous balance already exhibited on the torus; an
ADM boundary cannot be inserted into it without changing the
problem.

## 6. Consequence for the proposed theory and next construction

The free causal selection result survives. The nonlinear extension
must additionally represent the constraint-required long-range
field of its excitations. A local tensor wave profile, a projector
onto linear gauge constraints, and an independently assigned
boundary energy are not sufficient without estimates such as
(1), (5) and (7).

The proposed model should therefore retain local microscopic
dynamics while requiring an explicitly constructed map to
gravitationally dressed physical observables. Exact locality of
all such observables is not an appropriate completion criterion.
Local curvature propagation in the free limit and controlled
approximate locality of relational measurements remain useful
targets. A nonlocal encoding is not automatically a defect, but
its constraints, energy action, preparation and physical
interpretation must be derived rather than assigned.

The immediate tensor target is an observable/state map whose
second-order response realizes (14) and whose energy is the
corresponding boundary flux on the physical sector, with
controlled cutoff and size errors. The finite prefix code shows
one algebraic mechanism for energy-changing strings, but lacks
the tensor dynamics needed to supply this target.

The microscopic phase, canonical limit, common cone and vacuum
stability, nonlinear constraint algebra, universal coupling,
Standard Model dynamics and TOE remain unproved.

## 7. Reproduction and scope of the audit

    OPENBLAS_NUM_THREADS=1 python3 -W error::RuntimeWarning scripts/gravitational_boundary_dressing_audit.py

The audit verifies the polynomial TT construction and its exact
Gaussian norm, finite operator bounds including leakage,
complete small prefix-code kernels and dressed transitions,
and the nonlinear conformal equation using an axisymmetric
Newton-potential discretization at three resolutions.

The numerical conformal solver truncates radius at 8 and uses
radial midpoint and angular Legendre quadrature. Its reported
fixed-point residual is a discrete residual. Resolution
comparisons are convergence evidence, not certified continuum
discretization error bars. Continuum existence and the mass
enclosure follow from (15)--(20). All 44 numerical cases and
the exact TT, source-norm and potential-bound identities pass.
No Lean source changes.


## 8. Two states with distinct energy and indistinguishable exteriors

The original wave parent admits a direct operational test in its
\(R=L^{32},\ r=L^{-4}\) limit. Its own Hamiltonian sharply separates
two states of finite energy while every measurement outside the
prepared spatial region has asymptotically the same outcome law.
This statement includes collective measurements and thresholded
meters with arbitrarily large unthresholded norm. The earlier
commutator test assumed a norm estimate for a proposed boundary
Hamiltonian; the following experiment also applies to a proposed
boundary POVM on the encoded states.

Let \(A=C^\dagger C\), and write \(\ell=-\Delta_{\rm lat}\). The
finite-range operator
\[
 {\cal D}=(A-2\ell I)(A-4\ell I)(A-2\ell^2 I)
\]
equals \(-16\ell^4\) times the transverse traceless projector on
every nonzero momentum and vanishes at zero. This follows directly
from the exact nonzero eigenvalues of \(A(k)\) in the wave theorem.
Use \({\cal D}\) on a compact scalar envelope in the \(xx\) component
and normalize the resulting real profile \(f\) to \(\|f\|_2=1\).
This gives a local exact TT momentum kick.

For a soft packet of width \(w\), take the envelope to be a tensor
product of twelve convolutions of the normalized \(w\)-site box in
each direction, center it in the carrier, and let
\(1\ll w\ll L\). Its support plus a fixed stencil margin has
diameter \(O(w)\). The squared Fourier envelope is proportional to
\(\prod_i|\sin(wk_i/2)/(w\sin(k_i/2))|^{24}\). Applying \({\cal D}\)
supplies a squared multiplier proportional to
\(\ell^6(\ell_y+\ell_z)^2\), where \(\ell_i=4\sin^2(k_i/2)\).
Indeed the squared TT projection of \(xx\) is
\((1-v_x^2/\ell)^2/2\), \(v_i=2\sin(k_i/2)\). For the normalized kick,
\[
              \sum_k|\widehat f(k)|^2\omega_k^2=O(w^{-2}+L^{-4}).
\]
For the numerator and denominator, rescale momenta by \(w\). Each
box factor is bounded by \(\min(1,\pi/|wk_i|)^{24}\), and the
polynomial factors in the two sums have degrees at most 18 and 16,
respectively. The resulting sums have uniform integrable majorants
as \(L/w\to\infty\). For the denominator, restricting all \(wk_i\)
to \([1,2]\) gives a positive lower bound of order
\((L/w)^3w^{-16}\) before Fourier normalization.

Write \(\Omega\) for the compressed canonical vacuum and
\(\Psi=e^{iQ(f)}\Omega\). This Weyl operator shifts the momentum by
\(f\) and acts inside the packet region in the onsite oscillator
tensor product. Every exterior reduced state therefore agrees exactly
for this pair, including the correlations of the entangled vacuum.
The reference excitation energy \(F'\) has mean \(1/2\) in \(\Psi\)
and variance \(\tfrac12\sum_k|\widehat f(k)|^2\omega_k=O(w^{-1}+L^{-2})\).
These identities use the Poisson occupations in the displaced
diagonal wave modes. The total diagonal mean occupation is at most
\(L^2/2\); projecting to the \(L^{11/2}\) count cutoff \(P_*\) costs
less than every inverse power of \(L\) in norm.

Use the near-identity isometry \(W\) of §38 for both preparations,
with normalization after \(P_*\). In the common onsite occupation
chart \(W\) differs from inclusion by \(O(L^{-12})\). A native
exterior effect compressed into the active symmetric blocks is a
positive contraction and is still exterior in this chart, by the
sitewise embedding of each block. Hence the variation distance of
the two native outcome laws is \(O(L^{-12})\), uniformly in the
choice of exterior measurement. The true ground state can replace
the encoded vacuum with an additional \(O(L^{-3})\) error.

Let \(H'=H-E_H\). The bounded two-outcome energy test with effect
\((I-\cos(2\pi H'))/2\) gives probability tending to zero on the
vacuum and to one on the packet. For the packet use
\(\|(e^{-itF'}-e^{-it/2})\Psi\|\le |t|\sqrt{\mathrm{Var}(F')}\)
and the full-output evolution comparison at \(t=2\pi\).
Every exterior surrogate for this binary test therefore incurs
worst-case probability error at least \(1/2-o(1)\) on these two
preparations. The statement is about a test of the *actual* slow
Hamiltonian. The same finite-time comparison at every fixed \(t\)
also gives weak convergence of the two excitation-energy spectral
measures to point masses at \(0\) and \(1/2\).
[Uniform spin dynamics and the onsite chart](TENSOR_PACKET_SELF_GRAVITY.md#38-autonomous-evolution-after-an-arbitrary-joint-preparation)

For the asymptotically flat classical comparison take a compact
TT seed \(F_w(x)=w^{-3/2}F(x/w)\) of unit squared norm and physical
conformal extrinsic curvature seed \(a F_w\). The Hamiltonian
constraint and its specified boundary condition give
\[
 M_{\rm ADM}=\frac{a^2}{16\pi G}\int |F_w|^2\psi^{-7},\qquad
 0\le\psi-1\le O(a^2/w).
\]
The Newton kernel gives the stated supremum bound directly; the
integral equation is a contraction for large \(w\) at fixed \(a\).
Thus the ADM mass tends to \(a^2/(16\pi G)>0\), including when every
individual strain tends to zero. One may choose \(a^2=8\pi G\)
to match the energy normalization of the test. The torus itself
has no ADM boundary. These results obstruct identifying a spatially
local exterior of its large-volume preparations with the energy
measurement of an asymptotically flat Einstein limit. A construction
using different boundary dynamics or a nonlocal encoding has to
derive that correspondence independently. If two new normalized
encoded preparations differ from the above pair by norm errors
\(\delta_0,\delta_1\) after phase alignment, their exterior variation
distance is at most \(\delta_0+\delta_1+o(1)\). Separating them with
asymptotically unit probability consequently requires
\(\delta_0+\delta_1\ge1-o(1)\).

## 9. A compensated mass reading on arbitrary low-energy spin states

There is a stronger state-independent conclusion for the *linear*
native metric assignment. Let \(A_\rho\) be a cube of side
\(2\lfloor\rho/10\rfloor+1\) centered at \(\rho e_1\) and put
\[
 u_x=\rho |A_\rho|^{-1}
       ({\bf1}_{A_\rho}(x)-{\bf1}_{A_\rho+\rho e_1}(x)),
 \qquad f_{ii}=T_i u,\qquad f_{ij}=0\quad (i\ne j).
\]
Here \(T_i\) is the forward lattice translation of the native
constraint stencil. Take integer \(\rho\to\infty,\ w\ll\rho\ll L\).
In the staggered tensor chart the diagonal phases
\(e^{ik_i}\widehat u(k)\) become the pure trace
\(\widehat u(k) I_3\). The zero Fourier coefficient vanishes exactly.
Thus this entire smearing lies in the frozen normal oscillators on
the physical reference space. Its squared norm is
\(6\rho^2/|A_\rho|=O(\rho^{-1})\).

There is a direct finite-spin estimate. On the active symmetric sector
write \(B(f)=\sum f_{xa} B_{xa}\). From the one-cell transitions,
\([B(f),B(f)^\dagger]\le \|f\|_2^2 I\): in each cell the
commutator is the squared coefficient norm times the blank projector
minus a positive excited-state operator. For \(C^\dagger z=f\),
Cauchy--Schwarz and the positive constraint part of the slow Hamiltonian
give \(\|B(f)\psi\|\le\|z\|\sqrt{\langle H\rangle}/R\). The creation
norm is bounded by \((\|B(f)\psi\|^2+\|f\|^2)^{1/2}\). Hence
\[
  \|Q_R(f)\psi\|\le
    \frac{\sqrt2}{R}\|(C^\dagger)^+ f\|\sqrt{\langle H\rangle}
           +\frac{\|f\|_2}{\sqrt2}.
\]
The pseudoinverse symbol squared on this trace smearing is
\(|\widehat u(k)|^2[1/(4\ell)+1/\ell^2]\): the longitudinal diagonal
part has tensor norm one and the transverse planar trace has squared
norm two. At \(|k|\ge 1/\rho\), Parseval gives
\(O(\rho^4\|u\|_2^2)=O(\rho^3)\) for the sum. Below this scale,
compensation of the two boxes gives
\(|\widehat u(k)|\le C \rho^2 |k|/\sqrt{L^3}\) with the unitary
discrete Fourier normalization. Summing \(|k|^{-2}/L^3\) on the
punctured ball of radius \(1/\rho\) costs \(O(1/\rho)\).
Thus \(\|(C^\dagger)^+ f\|=O(\rho^{3/2})\), uniformly for
\(1\ll\rho\ll L\).

For every collective state of absolute energy \(O(L^3)\) the mass
meter consequently has vanishing second moment. A reading of magnitude
at least \(m>0\) with probability at least \(p>0\) in a collective
state would require absolute slow energy at least
\(c_{m,p} R^2/\rho^3\) for large \(\rho\). For an arbitrary spin state
of bounded excess-energy density, the component outside the reducing
collective sector has squared norm \(O(L^3/R^2)\) by the parent gap.
Discarding it changes probabilities of any event by \(o(1)\).
Accordingly the same meter converges to zero in probability even
allowing noncollective preparations.

In an asymptotically Cartesian conformally flat end
\(h_{ij}=2GM_{\rm ADM}\delta_{ij}/r+o(r^{-1})\).
The same two exterior boxes applied to its trace give
\(6GM_{\rm ADM}\) times the difference of the mean inverse radii in
the two rescaled cubes, a strictly positive multiple of \(GM_{\rm ADM}\).
Staggering a box by one lattice step changes its limiting value
by zero. For the spreading packets above the exterior expansion
is uniform here: the monopole remainder after multiplication by
\(\rho\) is \(O(w/\rho+\rho^{-1})\) at fixed mass. Any fixed
nonzero conversion between \(Q_R\) and the linear metric leaves
the spin result zero. This rules out a visible Coulomb trace for
that metric in *all* the bounded-energy-density spin states of the
specified scaling, including arbitrary entangled dressings.
Nonlinear metric observables, other energy scalings and different
Hamiltonians require their own tests.
[Staggered stencil, compact packet and exterior checks](scripts/tensor_exterior_energy_test.py)

## 10. A local distance test for tensor spectral prices on a maximal slice

One further operational proposal is to identify the six intrinsic distances
between four spatial probes with the six wire prices of one asymptotic
spectral point. The Euclidean tensor-spectrum theorem gives the quadrilateral
inequality on every such quartet. With cyclically ordered labels it reads
\[
 d_{13}^2+d_{24}^2\le d_{12}^2+d_{23}^2+d_{34}^2+d_{41}^2.
\]
This is a property of an individual compatible set of prices. The theorem
also applies when the four sites form a finite subset of a larger spectral
configuration. [Euclidean geometry in the asymptotic spectrum of tensors, Theorem 4.3 and Eq. (4.5)](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)

Take a smooth Riemannian spatial metric, a point \(p\), and two orthonormal
tangents \(u,v\). In a convex normal neighbourhood, choose the four sites
as the exponential images of \(hu,hv,-hu,-hv\), in that order. Both
diagonals have length \(2h\). The normal-coordinate squared-distance
expansion gives each squared side as
\(2h^2-K_p(u,v)h^4/3+O(h^5)\), with the convention of positive sphere
curvature. Hence the left side minus the right side of the price inequality
is
\[
 \frac43K_p(u,v)h^4+O(h^5).
\]
For positive sectional curvature at least one of the six squared lengths
must therefore change by at least \((2/9)K_p(u,v)h^4+O(h^5)\) in any
fit by compatible wire prices. Uniform \(o(h^4)\) errors on these six
squared lengths would already be too small. At leading Euclidean order
the same quartet passes exactly, which explains why a tangent-space test
alone loses the obstruction.

If *every* sufficiently local quartet were so represented to \(o(h^4)\),
every sectional curvature would have to be nonpositive. For Einstein data
on a maximal slice with \(\rho\ge0\) and \(\Lambda\ge0\), the Hamiltonian
constraint gives
\[
 {}^{(3)}R=K_{ij}K^{ij}+16\pi G\rho+2\Lambda\ge0.
\]
In three spatial dimensions the scalar curvature is twice the sum of the
three sectional curvatures of the coordinate planes of any orthonormal
frame. All must vanish, as must \(K_{ij}\), \(\rho\) and \(\Lambda\).
In particular the time-symmetric Schwarzschild exterior, whose angular
section has \(K_p=2GM/r^3>0\), fails the test in every angular tangent
plane. Direct quadrature of the short Schwarzschild geodesics at
\(GM=0.9,r=4\) gives a defect divided by \(h^4\) of 0.037499605 for
\(h=0.025\), against the limiting coefficient 0.0375.
[Geodesic quadrature and flat-space control](scripts/schwarzschild_spectral_quartet.py)

This result permits distances obtained by minimizing lengths of paths
through many separately realized local cells. That construction needs a
gluing law and generally changes the six distances from the direct prices of
any one spectral point. A local assignment of signed curvature to a glued
complex then still requires a physical evolution law to generate forces.

## 11. Which vacuum correlations identify a transfer law

Even specifying a vacuum state and one complete time-dependent probe
propagator leaves its first nonlinear response undetermined. For an explicit
local example, take three configurations with diagonal probe values
\(q=(-1,0,1)\). Let \(H\) be the weighted graph Laplacian with rate \(a\)
on the two adjacent edges and rate \(b\) on the remaining edge. Set
\(0<b<1/2\) and \(a=1-2b\). The eigenvectors are proportional to
\((1,1,1),(-1,0,1),(1,-2,1)\), with respective energies \(0,1,3a\).
The uniform vacuum \(\Omega\) and all equal-time readouts are independent of
\(b\). The transfers \(e^{-tH}\) form a reflection-positive semigroup and
the two-time readout is \(\langle q(t)q(0)\rangle=(2/3)e^{-t}\) for every
member. Yet at three successive time separations \(x,y,z>0\),
\[
 \langle\Omega|q e^{-xH}q e^{-yH}q e^{-zH}q|\Omega\rangle
 =e^{-(x+z)}\left(\frac49+\frac29 e^{-3ay}\right).
\]
The second application of \(q\) reaches the reflection-even excited
mode that the initial probe missed. Adjusting \(b\) therefore changes the
connected four-point function, since every disconnected term is already
fixed by the two-point data.

There is also a precise sufficient data set for recovering the microscopic
generator. In a finite configuration basis with known positive vacuum
amplitudes \(\psi_x\), take the full set of projectors \(P_x=|x\rangle
\langle x|\). Two-time readouts at one time \(t>0\) give
\[
 C_{yx}(t)=\langle\psi|P_y e^{-tH}P_x|\psi\rangle
          =\psi_y\psi_x(e^{-tH})_{yx},\qquad
 H=-t^{-1}\log(D_\psi^{-1}C(t)D_\psi^{-1}).
\]
Here \(H\) is self-adjoint, the vacuum energy is fixed at zero and
\(D_\psi=\operatorname{diag}(\psi)\). Positivity of \(e^{-tH}\) selects
the unique self-adjoint logarithm. The same tomography works with known
vectors \(O_x\Omega\) spanning the Hilbert space. This identifies a finite
transfer from independent microscopic correlations. Deriving the continuum
Einstein equations would still require the scaling and constraint estimates
for that particular transfer.
