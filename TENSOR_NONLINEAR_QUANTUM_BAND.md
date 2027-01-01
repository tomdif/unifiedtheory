# Nonlinear quantum constraint bands for the geometric spin model

The real constraint squares have a shear-dependent quantum ground energy.
Adding a Clifford module gives an exact zero-energy band for *nonlinear,
noncommuting* weak-field constraint operators on a regular fixed mesh.
There is also an exact finite-spin index if the fermion and spin occupations
share a cutoff. Neither result by itself identifies the Hamiltonian acting
within the band. Two of the spatial constraints admit a stronger result on
fields with two translation symmetries, including the slow dynamics. The
constraints being quantized here are those of the
[geometric replacement](TENSOR_LOCAL_GR_PARENT.md), whose classical origin
and physical assumptions are stated there.

The [inverse-metric construction](#a-finite-quartic-spin-polynomial-for-all-classical-orders)
produces a finite quartic spin polynomial for all weak-field classical
orders by adding auxiliary pairs. For a prescribed quantum ordering the
[auxiliary number-state construction](#recovering-the-entire-regulated-weyl-hamiltonian-with-auxiliary-number-states)
recovers the entire reduced finite-mesh evolution. Its local implementation
uses a reversible program for the Einstein constraints. A separate
calculation below controls spatial refinement of the elliptic solve with
a fixed set of quantum wave modes on the curved slab.

## Noncommuting rows at fixed quantum normalization

Use a finite mesh and boundary sector in which the linearized gauge and
geometric constraints have full second-class rank $2r$. Normalize oscillator
units to $\hbar=1$. Their real linear rows $C_\mu^0$ have commutator matrix
$i\Omega$. Split the canonical phase space into its symplectic normal span
and its symplectic complement. Take an irreducible Clifford module for the
$2r$ rows, and put

$$
 Q_0=\sum_\mu\Gamma_\mu C_\mu^0,\qquad Q=Q_0+V,\qquad
 V=\sum_\mu\Gamma_\mu(C_\mu-C_\mu^0).
$$

Clifford chirality anticommutes with $Q$. Choose its sign so the free normal
vacuum has positive chirality. In the regular oscillator representation
the positive free kernel $K$ is one normal vacuum, one spinor vector, and
the *whole* transverse Hilbert space. The negative free kernel is empty.
This follows by skew-diagonalizing $\Omega$ into blocks with strengths
$\nu_j>0$ and using the oscillator and Clifford number operators.
The bottom nonzero singular value of the off-diagonal free operator is
$d=\sqrt{2\min_j\nu_j}$.

**Kernel theorem.** For any bounded odd self-adjoint $V$ with
$v=\|V\|<d$, the kernel of $Q$ is isomorphic to $K$, lies in positive
chirality, and $Q^2/2$ on its orthogonal complement has lower bound
$(d-v)^2/2$. This allows the constraint sources to act on, and fail to
commute with, physical TT variables.

To see this write $A_0: {\cal H}_+\to{\cal H}_-$ for the closed chiral
block and $E$ for the same block of $V$. On $K^\perp\cap{\cal H}_+$,
$A_0$ has a bounded inverse $B:{\cal H}_-\to K^\perp$, with
$\|B\|=1/d$. Its range belongs to the domain of $A_0$. On that
complement $A=A_0+E$ has inverse $B(1+EB)^{-1}$. If $J_0$ appends the
two free vacua, an exact embedding and its normalization are

$$
 I=J_0-B(1+EB)^{-1}EJ_0,\qquad J=I(I^\dagger I)^{-1/2}.
$$

Indeed $AI=0$, and solving the complement component of $Ax=0$ recovers
this whole graph. The inverse Gram square root exists since $I^\dagger I
\succeq1$. Finally $\|A^\dagger y\|\ge(d-v)\|y\|$. The positive spectra
of $AA^\dagger$ and $A^\dagger A$ on the kernel complement coincide by
polar decomposition. Multiplication of the fast square by $b$ therefore
increases the gap while the energy of this entire band stays exactly zero.

**Application to geometric rows.** A small physical coupling alone gives
no operator norm bound on unrestricted polynomial quadratures. Here is
one local regularization for which the hypotheses actually hold. Write a
stencil row as $g^{-1}r(gX)$ with $r(0)=0$ and linearization $\ell(X)$.
Keep $\ell$ everywhere. Multiply only the remainder by a smooth cutoff
$\chi(X/L)$ equal to one on the unit stencil ball after rescaling.
For $L\ge1$ and $|g|L$ in the smooth metric chart set

$$
 C=\ell(\widehat X)+
 {\rm Op}^{W}\!\left(\chi(X/L)[r(gX)/g-\ell(X)]\right).
$$

After $X=Lu$ the compactly supported remainder and each fixed number of
its $u$ derivatives are bounded by $C|g|L^2$ by Taylor's formula.
Its Fourier $L^1$ norm has the same bound by integration by parts, unchanged
by rescaling. Weyl quantization is an integral of unitaries, so
$v\le C_{\rm mesh}|g|L^2$. For instance $L=|g|^{-1/4}$ gives an expanding
occupation-coordinate chart and $v=O_{\rm mesh}(\sqrt{|g|})$. Thus for all
sufficiently small nonzero $g$ at this mesh the geometric rows have the
exact protected kernel, even with truly quantum transverse sources.
Retaining the free linear confining operator at large field is an explicit
choice of extension. Cutting off that entire operator would invalidate the
gap argument. The allowed $g$ depends on the mesh and its smallest normal
frequency.

## Evolution inside the quantum band

Let the positive slow energy be the quadratic form
$F=\sum_\ell S_\ell^\dagger S_\ell$, taking smooth weak-field row
extensions that are bounded perturbations of their free linear parts.
On the kernel define $F_{\rm eff}$ by the closed form

$$
 {\mathfrak f}_{\rm eff}[f]=\sum_\ell\|S_\ell J f\|^2 .
$$

For the fixed finite-mode problem this form is densely defined. For
example the zero-band spectral projection $P$ preserves the common
quadrature form domain: the commutator of each quadrature with $Q$ is
bounded (constant for a linear row and a bounded derivative symbol for
the compact remainder). A resolvent contour in the gap then gives a
bounded commutator with $P$. Projecting Schwartz vectors yields a dense
domain in the kernel. This argument uses a positive gap at the chosen
mesh, independently of any commuting-source assumption.

There are two separate limiting steps.

* For fixed $b$, embed the block-spin occupation basis in oscillator
  space. On Schwartz tests the actual collective letters converge to the
  canonical ones. For bounded compact remainder symbols this follows by
  Fourier integration of their characters and the single-letter
  comparison. The finite sums of positive forms for $bQ_R^2/2+F_R$
  converge in the strong resolvent sense. Explicitly, for a sequence
  converging weakly with bounded forms, the vectors $Q_Rv_R,S_{\ell,R}v_R$
  have weakly convergent subsequences. Testing against the common
  Schwartz core identifies their limits as $Qv,S_\ell v$ and gives the
  lower bound. Schwartz approximation gives the recovery sequence.
  On an infrared-regular carrier the joint form norm is equivalent to
  the free oscillator form norm, because the linear slow and fast rows
  together control all canonical directions. Bounded row perturbations
  preserve that core. This proves convergence of the finite-time
  unitaries on fixed inputs, with the spin cap tail removed.
* The oscillator forms increase with $b$. Their finite limiting domain
  is precisely $\ker Q\cap{\rm Dom}({\mathfrak f})$. Minimizing the
  resolvent quadratic form gives the projected limiting resolvent
  $J(F_{\rm eff}+1)^{-1}J^\dagger$. On an initial vector in the kernel
  of finite slow form energy the high-energy spectral tail is bounded
  uniformly by that energy divided by the spectral cutoff. Continuous
  functional calculus on the bounded spectral interval then gives the
  full unitary limit $Je^{-it F_{\rm eff}}J^\dagger$ on the band, and
  density extends it to all band inputs. Uniformity on bounded time
  intervals follows by the same spectral truncation.

These are ordered limits at fixed spatial regulator and fixed nonzero
weak coupling. In particular the physical transverse occupation need
not grow. The theorem determines the compressed quantum Hamiltonian as a
form. Its equality to any proposed quantization of the reduced Einstein
Hamiltonian is a further operator identity.

## Exact finite-spin index

In an ordinary finite spin space tensored with an unconstrained Clifford
module the two chiralities have equal dimension. A finite chiral matrix
can then lift every zero state. One microscopic remedy is a joint onsite
occupation bound. For six collective bosonic flavors and four fermion
bits per site keep $N_B+N_F\le R$ and grade by $(-1)^{N_F}$. This uses
auxiliary states and a different local state space from the original
six-flavor symmetric block. The signed dimension at one site is exactly

$$
 [t^{\le R}](1-t)^4(1-t)^{-6}=\binom{R+2}{2}.
$$

The notation sums coefficients through order $R$. On $V$ identical sites
the signed dimension is $\binom{R+2}{2}^{V}$. For *any* Hermitian odd
supercharge compressed to these caps, rank–nullity gives at least this
many exact zero states of positive chirality, counting the excess over
negative chirality. This statement holds at finite $R$ for the full
nonlinear geometric rows as well. It is a dimension lower bound. It does
not identify the finite-spin states as TT gravitons or give their gap.

The count is sharp for an onsite reference. With $f_i^\dagger$ the four
fermion creation operators and $B_i$ four normal collective lowerers,
$D=\sum_i f_i^\dagger B_i$ preserves the joint cap and $D^2=0$. At fixed
capacity the positive factors in $B_i=c_i\sqrt{1-(N_B-1)/R}$ on occupied
states can be removed by an invertible diagonal rescaling in $N_B$.
The resulting differential $\sum_i f_i^\dagger c_i$ has contracting
homotopy $\sum_i c_i^\dagger f_i$ divided by $N_{B,\perp}+N_F$ wherever
this number is positive. Exactly the two spectator bosonic flavors remain
in degree zero. The finite-dimensional Hodge decomposition identifies this
cohomology with the kernel of $D+D^\dagger$. The test also adds interacting,
noncommuting rows on the full 62-state joint-cap block at $R=2$.
[Finite rank and unitary checks](scripts/tensor_quantum_constraints.py)

For joint caps the preceding spin-to-oscillator form limit still applies
at fixed $b$. The cap projection tends to one on Schwartz vectors along
with their first number moments. An odd projected row is the compression
of $\Gamma_\mu C_{\mu,R}$, not the product of its separately compressed
factors. Its action on the common test core converges, which is what the
form proof uses. This conclusion does not interchange $b\to\infty$ with
$R\to\infty$ across possible high-occupation mirror states.

## A spatial spin realization of the Clifford square

Take a connected graph of rows. Include an edge whenever two stencils
overlap, and add short connecting edges if necessary. Before a joint cap
the only Clifford factors appearing in the Hamiltonian are even:

$$
 Q^2=\sum_u C_u^2-i\sum_{u<v} (i\Gamma_u\Gamma_v)[C_u,C_v].
$$

For each vertex of degree $d$, put $\lceil d/2\rceil$ qubits there and
assign its incident edges distinct anticommuting Hermitian generators
of the even-rank Clifford matrix representation. For an oriented edge
represent $i\Gamma_u\Gamma_v$ by $E_{uv}=g_{u,e}g_{v,e}$ up to a fixed
orientation sign, and put $E_{vu}=-E_{uv}$. These involutions anticommute
precisely for distinct edges sharing one endpoint. For every independent
oriented cycle of length $l$, impose $i^{-l}\prod E=1$ in cycle order.
These operators are central Hermitian involutions. Each nontrivial
product of independent cycles includes a nonempty subset of incident
generators at some site and thus has zero trace. The common projector has
trace equal to the full dimension divided by two per independent cycle.

On this code the edge products along paths give the same endpoint
bilinears as in the even Clifford algebra. For example the paths from
one root to the other $2r-1$ vertices give $2r-1$ pairwise anticommuting
involutions after choosing their phases. The two irreducible blocks of
this odd-rank complex Clifford algebra are distinguished by chirality.
The encoded chirality has zero trace on the code. To see this connect
paired row vertices by paths and multiply the corresponding edges to
represent the product of all $2r$ Majoranas. The used edge set has odd
degree at every vertex. Multiplying by any cycle product preserves that
parity, so every term in the trace against the code projector vanishes.
Both chiralities occur with equal multiplicity. The original spectrum of
the Clifford square is therefore reproduced up to a constant multiplicity.

This is a local spin Hamiltonian within a selected sector. On an open
cubic box, use a hub at each site, nearest-neighbor hub edges, and short
paths for the other stencil edges. Elementary hub plaquettes and the
cycles completing these short paths generate the cycle space. On a torus
one must also specify winding sectors. On a finite box with finite spin
capacity a sufficiently large commuting cycle penalty selects the code
as the low-energy sector. No mesh-independent penalty is derived here.
In joint caps the onsite fermion number uses onsite even bilinears.
Expand products of the projected odd rows before encoding them. Disjoint
odd rows still graded-anticommute and the surviving products are even
local words on connected neighborhoods. The required auxiliary spins
change the original microscopic Hilbert space. The four-row numerical
test constructs the loop projector and compares *all* eigenvalues for
noncommuting real rows. [Local fermion encodings](https://arxiv.org/abs/1810.05274)

## Exact removal of two geometric constraints in plane symmetry

Take fields depending only on $z$ and coordinates $x^A$ along two
commuting translations. Use the following variables for a positive
spatial metric, where $G$ is a symmetric positive two-by-two matrix:

$$
 q=\begin{pmatrix}G&Ga\\ a^TG&n^2+a^TGa\end{pmatrix},\qquad n>0.
$$

Write $j^A=\pi^{Az}$, $s=\pi^{zz}$. Contracting $\pi^{ij}dq_{ij}$ gives
the canonical momenta $P=2G(j+sa)$, $P_n=2ns$, and
$\Pi_G=(\pi^{AB})+ja^T+aj^T+saa^T$. In particular $P_A=2q_{Ai}\pi^{iz}$.
Two identities determine the full ADM kinetic numerator:

$$
 \operatorname{tr}(q\pi)=\operatorname{tr}(G\Pi_G)+nP_n/2,\qquad
 \operatorname{tr}[(q\pi)^2]=\operatorname{tr}[(G\Pi_G)^2]
       +n^2P^TG^{-1}P/2+(nP_n/2)^2 .
$$

The volume density is $n\sqrt{\det G}$. The scalar curvature is independent
of $a$ because locally $dx^A+a^A dz=d(x^A+\int^z a^A dz)$. The shifts
$\xi^A(z)$ change $a^A$ by $\partial_z\xi^A$ and leave $G,n$ fixed.
The cotangent generator is therefore $\int P_A\partial_z\xi^A$ and
the corresponding constraints are $P'_A=0$. A longitudinal shift has
generator $\int\zeta(\Pi_G:G'-nP_n'-a^A P_A')$ after integration by
parts. Choose zero transverse momentum flux and boundary or holonomy
conditions eliminating the constant vector modes. Then $P=0$, and the
remaining constraints and ADM dynamics are functions of the other four
pairs. This reduction uses the metric transformation law and the ADM
constraint. It applies to both transverse polarizations in this sector.

Quantize *in these adapted variables* and extend the remaining operators
off the vector slice independently of $a,P$. With gauge $a'=0$ and the
same full-column-rank difference $d$ on both real rows, the vector
penalty can be $\sum_{A,x}|(d B_A)_x|^2$, using the two actual collective
spin lowerers. At capacity $R$, on a site of total occupation $N$, the
squared lowering coefficient for flavor $A$ is
$n_A(1-(N-1)/R)\ge n_A/R$. Consequently the zero sector is exactly the
subspace with no vector quanta, and the gap above it is at least
$\sigma_{\min}(d)^2/R$. Every remaining collective letter and its adjoint
preserves that sector and restricts to the ordinary *four*-flavor spin
letter at the same capacity. Hence for any slow Hamiltonian made of those
letters the entire unitary on the sector equals the four-flavor unitary
already at finite $R,b$. No auxiliary Clifford factor is needed for this
step. The chosen off-slice extension and spin quantization in a new chart
are substantive model choices.

For the two-site open stencil with rows $(1,-1),(0,1)$ at $R=2$, this
gives 225 states among 784 and gap $(3-\sqrt5)/4$. The exponentiated
metric, momenta, determinant and gap are independently checked in the
script. This count removes just two vector pairs. In unrestricted three
dimensions fixed translations of gauge coordinates cannot implement all
spatial Lie derivatives. Their commutator is zero, whereas the commutator
of Lie derivatives is the Lie derivative of the vector-field bracket,
which can be nonzero even using compactly supported shifts. The plane
construction uses its commuting Killing directions essentially.

## Both polarizations and the remaining geometric constraints

In the same translation-invariant sector use the logarithmic transverse
gauge of the geometric parent on $0\le z\le L$. Fix its homogeneous
longitudinal metric data. In conformal variables set
$\gamma=\operatorname{diag}(G,1)$, $G=e^H$ for an arbitrary symmetric
traceless two-by-two $H(z)$. The TT momentum is a second symmetric
traceless matrix $\Pi(z)$. The zero transverse flux fixes $t^{Az}=0$.
Write $v=t^{zz}=p_{zz}$ and $p_{AB}=\Pi_{AB}-v\delta_{AB}/2$. If
$J_H=d\exp_H$ then $t^{AB}=[J_H^{-1}p_{AB}]^{AB}$ in matrix notation.
The trace constraint holds identically. In the momentum equation with
upper index $z$, the only Christoffel contribution is
$-\operatorname{tr}(G't^{AB})/2$. Self-adjointness of $J_H$ for the
Frobenius pairing and $G'=J_H[H']$ give the exact primitive

$$
 v(z)=v(0)+\tfrac12\int_0^z\operatorname{tr}(\Pi H')\,ds .
$$

One endpoint fixes the integration constant. Fixing both endpoint fluxes
also constrains the total translation current. Since $J_H[I]=G$, the
two nonnegative scalar coefficients in the remaining equation are

$$
 A=\tfrac14\operatorname{tr}[(G^{-1}G')^2],\qquad
 S=\|G^{1/2}J_H^{-1}[\Pi]G^{1/2}\|_F^2+\tfrac32v^2 .
$$

Indeed $\operatorname{tr}(GJ_H^{-1}[\Pi])=\operatorname{tr}\Pi=0$.
The only nonzero Christoffels of the seed metric are
$\Gamma^z_{AB}=-G'_{AB}/2$ and $\Gamma^A_{zB}=(G^{-1}G')^A{}_B/2$
with lower-index symmetry. Using $\operatorname{tr}(G^{-1}G')=0$
in the Ricci formula gives $R_\gamma=-A$ and $\Delta_\gamma\psi=\psi''$.
All four Einstein initial-data constraints on this slice now reduce to
one boundary problem with *known* $A,S$:

$$
 L_A\psi=S\psi^{-7},\qquad L_A=-8\partial_z^2-A,
 \qquad \psi(0)=\psi(L)=1.
$$

**Sharp existence criterion.** For smooth data a positive solution exists
exactly when the lowest homogeneous Dirichlet eigenvalue
$\lambda_1(L_A)>0$. It is unique. To prove necessity use the positive
Dirichlet eigenfunction $e$ in Green's identity:

$$
 0\le\int eS\psi^{-7}=\lambda_1\int e\psi+8[e'\psi]_0^L.
$$

The boundary term is strictly negative by the endpoint slopes. For
sufficiency the positive lowest eigenvalue gives the maximum principle
(test a supersolution against its negative part). Write $b$ for the
$L_A$-harmonic function with unit boundary values. Since $L_A1=-A\le0$,
$b\ge1$. A lower and upper solution are $b$ and
$b+L_{A,D}^{-1}(S b^{-7})$. Iteration between them using
$L_A+c$ with $c\ge 7\|S\|_\infty$ has a monotone right-hand side and
converges by elliptic compactness. The difference between two positive
solutions solves $(L_A+7S\xi^{-8})\delta\psi=0$ with homogeneous
boundary for an intermediate positive $\xi(z)$. Strict positivity of
the quadratic form yields uniqueness. This admits arbitrarily large
smooth momentum at fixed admissible metric data.

The conformal boundary flux per transverse coordinate area is
$\kappa E=-8[\psi']_0^L=\int(A\psi+S\psi^{-7})$. Equivalently it is the
integral of $A+S\psi^{-8}+8(\psi'/\psi)^2$. These slab statements use
unit boundary conformal factor and the prescribed seed boundary data.
They concern a boundary flux in a symmetric slab. For a finite-boundary
Hamiltonian interpretation the corresponding boundary time and fixed
induced metric must be used. This geometry differs from an isolated
localized source in three-dimensional asymptotically flat space.

Its differential also has a local adjoint formula. Let $w$ solve
$(L_A+7S\psi^{-8})w=0$ with unit boundary values. Differentiating the
scalar equation, testing with $w$ and integrating by parts gives

$$
 \kappa\,\delta E=\int w(\psi\,\delta A+\psi^{-7}\,\delta S).
$$

The maximal lapse is $N=w/\psi$: substitution gives
$(\psi^2N')'=S\psi^{-6}N$. Thus $0<N\le1$. The pullback of the canonical
one-form is $\kappa^{-1}\int\Pi:\delta H$. These formulas determine both
Hamilton derivatives on the chosen regular branch. For example with
$K_H[X]=G^{1/2}J_H^{-1}[X]G^{1/2}$, the momentum derivative giving
$\dot H$ is the traceless projection of

$$
 2w\psi^{-7}K_H^*K_H[\Pi]
  +\tfrac32H'(z)\int_z^L w\psi^{-7}v\,ds
$$

at fixed $v(0)$. At $S=0$, $H=\operatorname{diag}(mz,-mz)$, one obtains
$A=m^2/2$ and $\psi(z)=\cos(|m|(z-L/2)/4)/\cos(|m|L/8)$ on the
positive branch $|m|L<4\pi$. The branch ends precisely when the first
Dirichlet eigenvalue vanishes. The result assumes the geometric rows;
it supplies a nonlinear benchmark with unrestricted relative polarization.
[Direct unreduced ADM, adjoint, and threshold checks](scripts/tensor_geometric_constraints.py)

## Transport of the normal vacuum

Zero fast energy does not by itself fix the slow dynamics. For the two
vectors in a homogeneous shear $t$, fix one harmonic and use the widths
$d_\pm=e^{\mp t}t/\sinh t$. The normalized Gaussian for $x^2+d^2p^2$
is $(\pi d)^{-1/4}\exp[-x^2/(2d)]$ in oscillator units. The product
vacuum $\chi_t$ is real with $\langle\chi,\partial_t\chi\rangle=0$.
The variance of $x^2$ gives

$$
 \|\partial_t\chi_t\|^2=\tfrac18\sum_{\pm}(\partial_t\log d_\pm)^2
       =\tfrac14[1+(1/t-\coth t)^2].
$$

The compression of a bare $p_t^2/(2I)$ adds $\hbar^2\|\partial_t\chi\|^2/(2I)$.
Relative to zero shear the term starts at $\hbar^2t^2/(72I)$. A
dilation that transports this particular vacuum is known exactly.
With $D_i=(x_i p_i+p_ix_i)/2$, the unitary
$U=\exp[-i\sum_i(\log d_i)D_i/(2\hbar)]$ maps $\chi_0$ to $\chi_t$.
Replacing $p_t$ by $Up_tU^\dagger=p_t+\sum_i(\log d_i)'D_i/2$ removes
the extra term for this kinetic energy. The result concerns an identified
slow operator; other terms of the full constrained Hamiltonian still act.

For an inhomogeneous diagonal strain $h_i=2s\sigma(z)$, $s=\pm1$, the
upper-index geometric momentum row in a vector channel is
$M=(\partial_z+h_i')(d_i p)=p'+s(\sigma'p-\sigma p')+O(\sigma^2)$.
The accompanying gauge row is $x'$. First-order perturbation of the
normal quadratic oscillator Hamiltonian is
$bs\int[-\sigma''p^2/2-\sigma(p')^2]$. With canonical Fourier modes,
after excluding homogeneous modes the two-boson component of the vacuum
variation is

$$
 \delta\chi_{2}=\frac{s}{2}\sum_{k,l}\sigma_{k+l}
 \frac{(k+l)^2/2+kl}{k^2+l^2}\,a_k^\dagger a_l^\dagger\chi_0.
$$

The denominator is the free two-oscillator excitation energy divided by
$b$. The numerator follows by inserting $p=i(a^\dagger-a)/\sqrt2$
with the corresponding spatial Fourier waves. A fixed finite-derivative
quadratic generator in the normal fields and linear in $\sigma$ has a
polynomial symbol. The displayed quotient cannot be such a polynomial,
since at $l=ik$ its denominator vanishes while the numerator is $2ik^2$.
Thus this choice of rows needs spatially nonlocal transport already at
first order if transport is built solely from those fields. On compact
Fourier sections the derivative of the exact Gaussian precision matrix
gives an independent check. Adapted vector variables avoid this term
in the translation-invariant sector addressed above.

There is a spectral consequence even if one is free to subtract a
constant energy. In this isolated slow kinetic test give $t\in[-T,T]$
Dirichlet boundaries and set the shear to $gt$. A decoupled reference
has $p_t^2/(2I)$. The bare compressed operator adds a constant of order
$g^2$ and the potential $\hbar^2g^4t^2/(72I)+O_T(g^6)$. The unperturbed
Dirichlet modes have $\langle t^2\rangle_n=T^2(1/3-2/(n^2\pi^2))$.
Ordinary perturbation theory for these simple eigenvalues therefore gives
the shift in the lowest excitation energy

$$
 \delta(E_2-E_1)=\frac{\hbar^2 g^4T^2}{48I\pi^2}+O_T(g^6).
$$

This is a measurable distinction between two orderings of this test
Hamiltonian. Its derivation does not identify it with a graviton mass.

For arbitrary inhomogeneous *quadratic* normals on a regular finite mesh
there is an exact transport construction. Let the normal energy be
$(p^TKp+x^TLx)/2$ with real positive matrices $K,L$ depending smoothly
on background coordinates $t^a$. Its positive Gaussian precision is
$A=K^{-1/2}(K^{1/2}LK^{1/2})^{1/2}K^{-1/2}$, since $AKA=L$. Set
$S=A^{-1/2}A_{\rm ref}^{1/2}$. The change of variables
$(U_S f)(x)=(\det S)^{-1/2}f(S^{-1}x)$ transports the reference vacuum
to this one. With $V_a=(\partial_a S)S^{-1}$, the momentum

$$
 U_S p_a U_S^\dagger=p_a+
 \tfrac12[(V_a x)\cdot p+p\cdot(V_a x)]
$$

transports every vector in this Gaussian band. These covariant momenta
commute since they are simultaneous unitary conjugates. Substitution in
an ordered slow operator by the same conjugation preserves its exact
action, including the level spacings above. A background-dependent
Clifford vacuum, if present, needs its own transport. The matrix roots
generally couple distant sites.

Indeed the two-creation coefficient already rules out a translation-
covariant transport with an *absolutely summable* spatial kernel uniform
in volume for the stated upper-index/gauge row convention. Such a kernel
has a continuous Fourier symbol at $(0,0)$. The required ratio equals
$1/2+2kl/(k^2+l^2)$; along $l=k$ and $l=-2k$ it approaches $3/2$ and
$-3/10$, respectively. Neither sequence needs a homogeneous input or
output mode. Terms annihilating the vacuum cannot change this coefficient.
Equivalently the nonlocal factor has the heat representation
$kl/(k^2+l^2)=\int_0^\infty (ke^{-\tau k^2})(le^{-\tau l^2})\,d\tau$.
Truncating it at $\tau_*$ has error at most
$e^{-2k_{\min}^2\tau_*}/2$ on a finite box; along equal lowest momenta
the bound is attained. Its range grows when the infrared gap closes.

## A finite-shear loss of gauge rank in three dimensions

Consider a *constant flat* seed $\gamma=\operatorname{diag}(g_1,g_2,g_3)$,
$g_1g_2g_3=1$, with $K_{ij}=0$. In the original gauge use
$h=\log\gamma$ and $\partial_jh_{ij}=0$. For a spatial shift at wave
covector $k$, set $\eta_i=g_i\xi^i$. Let $w_{ij}$ be the logarithmic
divided difference $(\log g_i-\log g_j)/(g_i-g_j)$ with $w_{ii}=1/g_i$
and continuous values at repeated eigenvalues. The linear change in $h$,
apart from the Fourier factor $i$, has components
$w_{ij}(k_i\eta_j+k_j\eta_i)-(2/3)\delta_{ij}k^T\gamma^{-1}\eta$.
The trace subtraction comes from keeping the conformal metric unimodular.
After taking the divergence and discarding an overall sign the symbol is

$$
 P=M-\tfrac23 k k^T\gamma^{-1},\qquad
 M_{ij}=\delta_{ij}\sum_a w_{ia}k_a^2+w_{ij}k_ik_j.
$$

$M$ is positive definite: its quadratic form is half the Frobenius
inner product of $k\eta^T+\eta k^T$ with its image under $d\log_\gamma$,
whose divided differences are strictly positive. At the identity
$P=|k|^2 I+kk^T/3$. Now fix $k=(1,1/16,1/256)$ and take
$\gamma=\operatorname{diag}(2^{15},1,2^{-15})$. Direct evaluation with
$x=\log 2$ gives

$$
 \det P=\frac{5x(2899102924800 x^2-16681534095426863985 x
              +9277483930334856712)}{9670816261107224439422976}<0.
$$

The ratio $\det P/\det M$ is approximately $-1.52587259$. The exact sign
uses the rational enclosure $0.693<\log 2<0.694$. By continuity along
$\operatorname{diag}(2^s,1,2^{-s})$, $0<s<15$, the spatial symbol is
singular somewhere on this flat family at this same nonzero direction.
Multiplying $k$ by 256 gives a periodic integer mode. On this constant,
time-symmetric background the maximal time gauge does not vary under a
shift. The shift found here therefore also annihilates the full gauge
response. This is a coordinate singularity of the original log-transverse
gauge. It lies outside the preceding small-strain positivity guarantee.
[Rational sign audit](scripts/tensor_geometric_constraints.py) ·
[Lean determinant certificate](UnifiedTheory/Audit/KFTensorGaugeSymbol.lean)

## A regular physical harmonic gauge with a positive local energy

Keep maximal slicing and impose spatial harmonic coordinates on the
**physical** metric $q=\psi^4\gamma$. In a Cartesian target chart write
$U^i=\Delta_q x^i$, and fix the coordinate labels on the boundary.
For a pullback by a spatial shift, covariance of the scalar Laplacian
gives $\delta_\xi U^i=\mathcal L_\xi U^i-\Delta_q\xi^i$. On $U=0$ its
linear response is exactly three scalar Dirichlet Laplacians. A shift
also preserves zero mean curvature. In conventional ADM signs the lapse
variation of the mean curvature on a maximal vacuum slice is
$(-\Delta_q+K_{ij}K^{ij})N$. Thus the complete gauge response to shifts
and lapse is block triangular, with these four scalar elliptic operators
on the diagonal (up to row signs). The off-diagonal block from the lapse
in $\delta U$ has at most one lapse derivative. This follows by varying
the scalar Laplacian with $\delta q_{ij}=-2NK_{ij}$.

On a bounded smooth patch with Dirichlet conditions each diagonal block
is positive and invertible. In particular if $mI\preceq q\preceq MI$,
each scalar block has Rayleigh lower bound
$(m/M)^{3/2}\lambda_1(-\Delta_{\rm flat})/M$. The same bound holds for
the corresponding conforming Galerkin forms by restriction of the test
space. This proves infinitesimal gauge regularity throughout any existing
physical harmonic chart with these boundaries. Establishing a global
harmonic coordinate map with everywhere nonsingular Jacobian is a
separate issue. The estimate is for the scalar elliptic blocks of the
classical gauge response, independently of the nonlinear quantum gap.
Maximal or constant-mean-curvature spatial harmonic evolution is an
established Einstein gauge. [Andersson and Moncrief](https://arxiv.org/abs/gr-qc/0110111)

There is also a local positive energy for *this gauge*. Put $u=\log\psi$,
$A_0=\gamma^{-1}=e^{-h}$, $D_{aij}=\partial_a h_{ij}$, and
$E_i(D)=\partial_j(A_0)^{ij}+\partial_jh_{ij}$. The physical gauge is
$\partial_j(e^{2u}A_0^{ij})=0$, so $\operatorname{div}h=2A_0\nabla u+E$.
Use the bulk Christoffel contraction $B$ and crossed flat contraction $J$
of the [geometric parent](TENSOR_LOCAL_GR_PARENT.md). On asymptotically
Euclidean data with $h,u=O(r^{-1})$ and one further inverse power per
derivative, the quadratic integration-by-parts identity gives
$\int(J-|\operatorname{div}h|^2)=0$. The seed itself may have a surface
flux here. Indeed $V^k=\gamma^{ij}\Gamma^k_{ij}=-\partial_j A_0^{jk}$
and $\oint V$ equals the seed ADM flux since $\operatorname{tr}h=0$.
This term cancels the surface piece from integrating $-R_\gamma$ in
the conformal boundary energy. Thus the local representative of the
physical ADM energy has the same kinetic square as before and spatial
density

$$
 -B+\tfrac12J+8\nabla u^T A_0\nabla u
                 -\tfrac12|2A_0\nabla u+E(D)|^2 .
$$

At $h=0$ the density equals $|D|^2/4+6|\nabla u|^2$ for *all* jets.
For $r=\|h\|_{\rm op}\le\log(19/18)/5$, the previous pointwise estimate
gives $-B+J/2\ge|D|^2/8$. The integral formula for $d\exp_{-h}$ gives
$|E|\le\sqrt3(e^r-1)|D|$. Using $|a+b|^2/2\le |a|^2+|b|^2$ yields a
lower bound

$$
 [1/8-3(e^r-1)^2]|D|^2+[8e^{-r}-4e^{2r}]|\nabla u|^2
       \ \ge\ |D|^2/9+3|\nabla u|^2 .
$$

Here $e^r\le33/32$ suffices for the last inequality. The smooth positive
square root of this 18-dimensional jet Gram matrix supplies local real
rows for a microscopic construction with physical harmonic gauge. This
gauge and energy are choices of a different parent. The response above
uses the Einstein generators. Their microscopic emergence and the
quantum Hamiltonian within the nonlinear band still require derivation.
[Harmonic jet Gram and curved boundary-flux check](scripts/tensor_geometric_constraints.py)

## A finite quartic spin polynomial for all classical orders

There is a simpler metric variable in this gauge. Use the inverse
conformal metric $A=\gamma^{-1}$, define $m=I-A$, and take $w=\psi>0$.
Then the harmonic constraint gives $\operatorname{div}m=2A\nabla w/w$
*exactly*. In the argument above use the flat integration-by-parts
identity for $m$ in place of $h$. It holds for every symmetric $m$,
independently of its trace. For $D=\partial m$ the spatial density becomes

$$
 D^T G(A)D + (\nabla w/w)^T(8A-2A^2)(\nabla w/w),\qquad
 D^TG(A)D=-B(A,D)+\tfrac12 J(D).
$$

Since $\det A=1$, $\gamma=\operatorname{adj}A$. Its first derivative is
$\partial_a\gamma=\gamma D_a\gamma$. Thus the entries of the six-index
jet Gram $G$ are **polynomials** in $A$ on this manifold. It is convenient
to define $G$ on all 18 independent entries of a symmetric metric jet
before imposing the determinant constraint on its derivatives. At $A=I$
its form is $|D|_F^2/4$ even on these extra directions, by expanding the
three flat Christoffel terms. For $r=\|\log A\|_{\rm op}$,
$\|D_a\mapsto\gamma D_a\gamma\|\le e^{2r}$ and its distance from the
identity is bounded by $e^{2r}-1$. Raising the remaining connection index
costs at most $e^r$. The same contraction estimate as for log strain
now gives $|B-B(I)|\le(9/4)(e^{7r}-1)|D|_F^2$. Hence for
$r\le\log(19/18)/7$ the jet form is at least $|D|_F^2/8$. The gradient
matrix $8A-2A^2$ is positive as long as all eigenvalues of $A$ are below
four. Neither the matrix logarithm nor the exponential occurs in these
energy or constraint rows. The norm of the logarithm just describes a
neighborhood of the identity.

Use $(A_{11},A_{12},A_{13},A_{22},A_{23},w)$ as the six coordinates.
The determinant equation fixes

$$
 A_{33}=\frac{1+A_{11}A_{23}^2+A_{22}A_{13}^2-2A_{12}A_{13}A_{23}}
                   {A_{11}A_{22}-A_{12}^2} .
$$

In the regular positive chart the denominator stays positive. Write
the shape momenta as a symmetric matrix $P$ with $P_{33}=0$ and half
the off-diagonal canonical components. Then $P:dA$ is their one-form.
There is a direct polynomial reconstruction of maximal momentum:

$$
 t=-APA+\tfrac13\operatorname{tr}(AP)A,\qquad
 S=\operatorname{tr}[(AP)^2]-\tfrac13(\operatorname{tr}AP)^2 .
$$

In fact $\operatorname{tr}(\gamma t)=0$ and
$t:d\gamma=(P-\tfrac13\operatorname{tr}(AP)\gamma):dA=P:dA$ since
$\gamma:dA=0$. Also if $A=CC^T$ is its triangular Cholesky factorization,
$S=\|C^TPC-\operatorname{tr}(AP)I/3\|_F^2$. With the conformal momentum
set to zero these are the canonical variables of the regular maximal
slice. The physical canonical normalization retains the factor $1/\kappa$.

This leaves a finite algebraic list of local operations for all slow
and constraint rows. The slow rows are the Cholesky square roots of the
two spatial forms above and the kinetic rows $w^{-4}(C^TPC-\operatorname{tr}
(AP)I/3)$. Use the local constraints

$$
 \partial_j(w^2A^{ij})=0,\quad p_w=0,\quad
 \partial_jt^{ij}+\Gamma^i_{jk}t^{jk}=0,\quad
 -8\partial_i(A^{ij}\partial_jw)+(B-\partial_i\partial_j A^{ij})w-Sw^{-7}=0.
$$

The curvature expression uses $V^k=-\partial_j A^{jk}$. Any specified
consistent finite difference in these rows leaves a finite arithmetic
expression on a bounded stencil. The continuum energy identity uses
integration by parts and the metric product rule; the lattice rows
approximate those derivatives.

**Polynomial construction.** For each intermediate operation introduce
a canonical pair $(y,\pi_y)$. Addition and multiplication have real
residuals $y-a-b$ and $y-ab$. Division and a positive square root have
residuals $by-a$ and $y^2-a$. Constants and real linear combinations
are permitted. Cholesky is a finite sequence of these operations, with
strictly positive diagonal pivots on the specified chart. The sum of the
squared residuals, all $\pi_y^2$ and the squared output constraint rows
is the fast penalty. The slow energy is the sum of squared output energy
rows. Every term of the combined positive Hamiltonian has total degree
at most **four**, independently of the perturbative order or number of
lattice sites. The number of auxiliary pairs per stencil is finite and
can be substantial. In dimensionless canonical units the construction
uses rational arithmetic coefficients, including off-diagonal multiplicities
if unnormalized symmetric matrix components are used.

On the selected weak-field branch the gate Jacobian in the ordered $y$'s
is triangular. Its diagonal entries are $1$, the nonzero divisor, or
twice the positive square root. Solving the gates therefore gives exactly
the stipulated row values. On this graph $\pi_y=0$, so the pullback of
$\sum\pi_y\,dy$ vanishes, even for gates depending on physical momenta.
Both the reduced Hamiltonian and symplectic form agree with those of the
algebraic geometric parent. This proves equality of the classical motion
in the regular branch and equality of every Taylor coefficient there.
It is the elimination of auxiliary variables that generates arbitrarily
high physical vertices from the bounded-degree microscopic polynomial.
In particular this result does not truncate the gravitational interaction
at fourth order.

Weyl symmetrize each real quadratic residual in collective spin letters
and square the resulting Hermitian operator. This gives a positive matrix
at every spin capacity with interactions involving at most four letters.
The classical constrained result can be reached from the *uncut* quartic
spin unitaries at fixed mesh. Normalize canonical letters by $1/\sqrt m$
and multiply the polynomial Hamiltonian by $m$, so its effective Planck
constant is $1/m$. Fix the penalty $b$ and a classical trajectory in a
compact regular neighborhood for $0\le t\le T$. Use a Gaussian packet
translated along this trajectory, with classical action phase and with
its covariance evolved by the linearized Hamilton equations. The
constant, linear and quadratic Taylor terms acting on this packet are
precisely its phase, displacement and metaplectic evolution. Each
centered letter on the packet costs $O_T(m^{-1/2})$ in any fixed moment.
Thus the cubic and quartic Taylor remainders, multiplied by $m$, have
norm $O_{b,T}(m^{-1/2})$. For a Weyl-symmetrized real quadratic row its
square differs from the Weyl quantization of the scalar square only by
a constant of order $m^{-2}$. This bounds the residual of the packet
directly without a large-field extension of the polynomial.

Embed the spin caps in bosonic occupation space. Each unnormalized
word of length $d\le4$ differs on occupation $n$ from its oscillator
word by at most $C_d(n+d+1)^{d/2+1}/R$ by telescoping the normalized
spin lowerer/raiser coefficients. The same rough inequality holds
beyond the spin cap using the zero extension of the finite operator.
The displaced squeezed packet has all number moments of order $k$
bounded by $C_{k,T}(m+1)^k$. After the physical factor $m^{1-d/2}$ the
word error is $O_{b,T}(m^2/R)$. Projecting the Gaussian into the spin
caps discards a norm $O_{k,T}((m+1)^k/R^k)$ for every fixed $k$.
Duhamel's inequality with the exact finite-dimensional spin unitary
now yields the packet error $O_{b,T}(m^{-1/2}+m^2/R)$ for $m\ge1$ and
$R\gg m^2$. This argument uses no self-adjointness assumption on an
unbounded oscillator polynomial: the approximate packet is smooth and
the comparison evolution is the finite spin matrix.

Take this limit first. The full fast residuals are independent and
second-class on the regular branch whenever the original gauge and
geometric rows are. Indeed the auxiliary graph is symplectic, has
invertible gate Jacobian there, and pulls the old rows back to the
geometric ones. The squared penalty has positive Hessian normal to
the combined graph. The [classical stiff-flow estimate](TENSOR_LOCAL_GR_PARENT.md#propagation-with-finite-constraint-penalties)
then bounds the physical trajectory error by $O_T(b^{-1})$ for initial
centers on this graph. This gives the interacting reduced classical
evolution of this finite mesh from actual spin matrices in ordered
limits. An Einstein interpretation uses the specified geometric rows,
coordinate gauge and consistent spatial approximation. Extra canonical
pairs and selection of the regular root branch are essential. Quantum
equivalence at fixed $\hbar$ does not follow from packet convergence.
[Exact inverse-metric cotangent and quartic factor checks](scripts/tensor_quartic_harmonic_parent.py)

## Quantum arithmetic for the geometric coefficients

For the portion of the construction depending only on commuting physical
configuration variables there is a different auxiliary representation
which works **at fixed $\hbar$**. This includes the entire spatial
energy and the metric-dependent coefficients of the momentum rows.
Use a separate register $\ell^2(\mathbb N_0)$ for each arithmetic gate.
Let $T|n\rangle=|n-1\rangle$ for $n>0$, $T|0\rangle=0$. The register
observable is $Y=c+sT$, $s>0$. Its normalizable eigenvectors are exactly

$$
 |\alpha\rangle=(1-|\alpha|^2)^{1/2}\sum_{n\ge0}\alpha^n|n\rangle,
 \qquad |\alpha|<1,\qquad Y|\alpha\rangle=(c+s\alpha)|\alpha\rangle .
$$

The recursion of the eigenvector entries proves this directly. At each
gate center the disk at the value of its output at the reference metric.
Continuity and the positive pivots allow the configuration chart to be
chosen so every desired root is strictly inside its disk. For each
square root choose the disk small enough that the negative root remains
strictly outside. Use a compact subchart so the margins are uniform.
Use the same quadratic residual polynomials $r_j(Y,q)$ as above, applied
in the commuting register shifts and commuting physical coordinates.
The fast operator $D=\sum_j r_j^\dagger r_j$ is positive. At a given
configuration $q$, its kernel is precisely the product of the desired
normalized eigenvectors. To see uniqueness, solve the first equation,
then restrict each successive equation to the preceding product kernel.
A division has nonzero divisor there. For a square root the unwanted
factor $T-\beta$ is invertible by its Neumann series since $|\beta|>1$.
Thus one normalizable register state survives each step. The full kernel
allows arbitrary physical wavefunctions multiplying this product, with
their original $L^2$ norm.

The fast operator has a positive gap on this compact subchart for any
fixed circuit. The nonzero singular values of $T-\alpha$ have lower
bound $1-|\alpha|$, since $T^\dagger$ is an isometry and
$\|(T^\dagger-\bar\alpha)y\|\ge(1-|\alpha|)\|y\|$. For the unwanted
factor the lower bound is $|\beta|-1$. Including the scale and divisor
gives a uniform lower bound for each row on the previous kernel modulo
the next one. Let $P$ project onto the joint kernel of the preceding
rows. Then
$\|r_j P v\|\le\|r_j v\|+\|r_j\|\|(1-P)v\|$. Induction bounds the
distance to the final kernel by a constant times
$(\sum_j\|r_jv\|^2)^{1/2}$. All registers are bounded in a row and all
configuration coefficients are bounded on the chosen chart. If the
circuits are duplicated per stencil instead of sharing registers, their
fiber penalties at a fixed $q$ act on separate factors. The smallest
of their individual gaps works for their sum. This estimate concerns
the arithmetic registers, independently of the physical gravitational
normal frequencies.

Denote the resulting isometric embedding by $J$. For every spatial
energy row computed as an output, $Y_{\rm out}J=Js(q)$. Consequently
$J^\dagger\sum Y_{\rm out}^\dagger Y_{\rm out}J=\sum |s(q)|^2$ as a
multiplication operator. The hard-penalty limit with these bounded slow
rows gives exactly the desired evolution of the **spatial energy** on
the register band. All formulas apply to physical positions in quantum
superposition. The positive-root selection and the absence of a register
zero-point energy are consequences of the shift spectrum.

For kinetic rows the dependence of the register state on position must
also be transported. For real $\alpha$, define $K_+|n\rangle=(n+1)|n+1\rangle$,
$K_-|n\rangle=n|n-1\rangle$. Differentiating the series gives
$\partial_\alpha|\alpha\rangle=(K_+-K_-)|\alpha\rangle/(1-\alpha^2)$.
Equivalently $U(q)=\prod_j\exp[(\operatorname{arctanh}\alpha_j(q))
(K_{j,+}-K_{j,-})]$ sends the product vacuum to the computed register
state. The skew generator defines a unitary group, for example by its
tridiagonal Jacobi realization with $\sum_{n\ge0}1/(n+1)=\infty$.
Thus on a smooth compactly supported core the exact momenta are

$$
 {\cal P}_i=U p_i U^\dagger=p_i+i\hbar\sum_j
   \frac{\partial_i\alpha_j}{1-\alpha_j^2}(K_{j,+}-K_{j,-}),\qquad
 {\cal P}_i J=Jp_i .
$$

The correction is spatially local because each register computes a
fixed-stencil *explicit* function of position. Any word in the output
operators (without register adjoints) and these momenta intertwines on
this core with the corresponding ordered physical word. Taking squared
norms therefore reproduces the chosen coefficient-and-momentum row
forms exactly. This locality differs from the elliptic Einstein
constraint solve and the inhomogeneous vector normal transport. It
does not resolve those physical constraints at fixed $\hbar$.

A register truncated at $R$ has no exact eigenvector for a nonzero
$\alpha$, since its shift is nilpotent. The normalized truncated
geometric series has shift residual at most $|\alpha|^{R+1}$ divided
by its unnormalized truncated norm, and fixed differentiated errors
are bounded by a polynomial in $R$ times $\rho^R$ for $|\alpha|\le\rho<1$.
For bounded spatial rows and fixed penalty the truncated matrices
converge strongly under the occupation embedding, and so do their
finite-time unitaries by the bounded exponential series. Take the
register limit before the hard-penalty limit. The truncated shift can
be realized as the polar partial isometry of a spin lowering operator.
It changes the microscopic letters. The covariant kinetic correction
is also a local nonpolynomial operator. The finite quartic construction
in ordinary collective letters and this fixed-$\hbar$ register result
establish different claims.

## Encoding an actual elliptic Einstein constraint at fixed quantum normalization

The same register idea can impose the *spatially coupled* conformal
equation with no elliptic inverse in the microscopic rows. At a fixed
regular Dirichlet mesh let $L=-8\Delta_\gamma+R_\gamma$ on the interior
with boundary contribution $d$. Let $S_x\ge0$ be the maximal momentum
norm. First suppose the seed coefficients and sources are commuting
observables, so they can be treated as multiplication operators in
their joint representation. For each such physical input let the positive
classical solution in the chart be $w_x$:

$$
 (Lw-d)_x=S_xw_x^{-7} .
$$

Choose local shifts $Y_x=1+sT_x$, $0<s<1$, such that
$|w_x-1|\le s\rho$ for some $\rho<1$ throughout the input chart. The
bounded holomorphic inverse of $Y_x$ exists. Impose the local rows
$C_x=(LY-d)_x-S_xY_x^{-7}$. For $S=0$ the following estimate holds
with $c=\sigma_{\min}(L)$. More generally put

$$
 c=\sigma_{\min}(L)-7\max_x S_x/(1-s)^8.
$$

For $c>0$ the positive penalty $\sum C_x^\dagger C_x$ has exactly one
normal state over each input, and its gap is at least
$c^2s^2(1-\rho)^2$. To prove this, subtract the equation for $w$ and
factor each difference $Y_x^{-7}-w_x^{-7}=B_x(Y_x-w_x)$. The difference
of inverse powers is a sum of seven products of inverses of total degree
eight. Thus $\|B_x\|\le7/(1-s)^8$. On the direct sum of row spaces the
coefficient multiplying the vector $((Y_x-w_x)v)_x$ is
$L-\operatorname{diag}(S_xB_x)$ and has least norm at least $c$.
Each onsite defect in turn controls the distance from its coherent
eigenline, with constant $s(1-\rho)$. The sum of the complementary
onsite projections dominates the complement of their product. Their
joint eigenvector also satisfies all the rows, proving equality of the
kernel. The entire argument is uniform on compact input sets with the
stated margins. Multiplying each row by $Y_x^7$ preserves the kernel
and costs at most a factor $(1-s)^{14}$ in the lower bound for its
positive square. This gives polynomial local rows if desired.

In particular the conjugate-pair issue allows **two distinct terms of
the reduced gravitational Hamiltonian to be computed exactly** this way.

* On the time-symmetric slice $S=0$ a quantum superposition of TT seed
  metrics gives the multiplication operator with symbol $E(q_T,0)$.
  The original log-transverse chart has zero longitudinal momentum here
  on its regular branch. Every local spatial positive row of the geometric
  energy can evaluate $w$ by the register. For example, $\log Y_x$ is
  defined by its norm-convergent series. The hard-penalty compression of
  the row squares equals the stated discrete reduced spatial energy.
* At flat seed metric take arbitrary sufficiently small TT momenta with
  zero homogeneous flux sector as appropriate. The momentum constraint
  holds, $R_\gamma=0$, and $S_x=\operatorname{tr}(\Pi_x^2)$ consists of
  commuting momentum components. In the physical momentum representation
  the same construction gives the multiplication operator with symbol
  $E(0,p_T)$, including its nonlinear gravitational self-interaction.
  Here one computes both the $Y^{-4}\Pi$ and conformal gradient row norms.

The rows and the readout are spatially local before eliminating the
conformal register. The gravitational boundary flux is an independent
linear readout for Dirichlet unit boundary and the usual flux stencil.
On a finite grid the exact quantum comparison is with the specified
discrete symbol; a selected difference product rule need not reproduce
the continuum bulk–flux identity exactly. These two axis symbols do not
determine the mixed $q_T,p_T$ terms, and neither assertion imposes sharp
values of conjugate observables on a quantum state. In the general case
the physical source and seed operators fail to commute and the above
fiberwise proof no longer applies. [Register and elliptic-row checks](scripts/tensor_quartic_harmonic_parent.py)

## A quantum benchmark from the constraint measure

There is an independently specified operator to compare against band
compression. On a **fixed** spatial truncation use the original linear
commuting gauge coordinates $u$, their momenta $y$, and transverse
canonical pairs $z=(q_T,p_T)$. Restrict to a chart where the nonlinear
rows $G(0,y,z)=0$ have exactly one root $y=f(z)$ and
$B_{ab}=\{u^a,G_b\}$ is invertible. The bracket matrix of $(u,G)$ is
$\left(\begin{smallmatrix}0&B\\-B^T&K\end{smallmatrix}\right)$.
Its absolute Pfaffian equals $|\det B|$ for any skew $K$, since each
upper index must pair with a lower index. Thus for every test symbol
supported on this chart,

$$
 \int du\,dy\ \delta(u)\delta(G)|\det B|\,a(u,y,z)=a(0,f(z),z).
$$

This is the finite-dimensional second-class measure. The transpose
convention in $B$ does not affect the Jacobian. In physical harmonic
gauge the gauge rows need not commute. In continuum ADM the *constraint*
brackets vanish on the constraint surface, and the same Pfaffian
argument with the two blocks exchanged then applies formally. A finite
discretization of that latter gauge would have to verify its own bracket
matrix. [Senjanović's Hamiltonian measure](https://hrcak.srce.hr/en/file/489576)

For the commuting gauge, choose vanishing normal gauge coordinate at
every time node (Fourier exchange of the conformal canonical pair only
changes an endpoint term). Its conjugate contributes $y\Delta u=0$ to
the time step. Evaluate $G,F$ at the same transverse midpoint
$((q_T'+q_T)/2,p_T)$. Integrate the normal variables with the measure
above. The exact transverse step is then

$$
 T_\delta={\rm Op}^{W}_{T}\!\left[e^{-i\delta F_{\rm red}/\hbar}\right],
 \qquad F_{\rm red}(z)=F(0,f(z),z).
$$

One may use a smooth real compact cutoff on the reduced symbol within
this chart and extend it by zero. Outside its support the step is the
identity; equivalently apply the measure formula to the step minus one.
Taylor's formula, including any fixed finite number of symbol derivatives,
bounds the Fourier $L^1$ norm of the compact second-order remainder by
$C\delta^2$. Consequently $T_\delta=1-i\delta\widehat F_{\rm red}/\hbar
+O(\delta^2)$ in operator norm, and telescoping gives
$T_{t/n}^n\to e^{-it\widehat F_{\rm red}/\hbar}$ in norm for fixed $t$.
This derives one reduced quantum evolution from the local geometric rows
and a chosen integration and ordering rule. The microscopic positive
Hamiltonian instead supplies the band form $\sum\|S_\ell Jf\|^2$. The
two prescriptions can be distinguished experimentally in the shear test
above at the level of their model spectra. Identifying their full
three-dimensional generators requires an additional operator identity.

## Recovering the entire regulated Weyl Hamiltonian with auxiliary number states

There is a constructive answer for the mixed terms if the requirement
is to **realize the prescribed finite-mesh quantum theory**. The price
is a different Hamiltonian, with geometry evaluation across the mesh.
Use the real reduced Einstein symbol $F(z)$ in the regular chart of the
previous section, smoothly cut off within it. For the positive energy
choose a square cutoff so $F=\sum_\ell s_\ell^2$ with real smooth compact
rows. There are $d$ physical canonical pairs at this regulator.

For each pair append an independent oscillator with the same canonical
normalization. Then $X_j=q_j+q_{a,j}$ and $Y_j=p_j-p_{a,j}$ strongly
commute for all indices: their Weyl phases cancel. In their joint
representation one can evaluate the *full* classical geometric symbol,
including its coupled constraint solve, on simultaneous inputs. On a
compact regular small chart this solve can for example be performed by
iteration $y\mapsto y-M_0^{-1}G(0,y,z)$, where $M_0$ is the invertible
flat derivative in $y$. Shrinking the chart gives contraction constant
less than one and an invariant small ball about the flat root. The value
is obtained from the local geometric equations; it generally depends on
data across the entire mesh.

Embedding the auxiliary oscillators in their vacuum would give a Gaussian
smoothing of the prescribed symbol. The smoothing can be undone using
number states and signed linear combinations with controlled operator
norm convergence. In oscillator units set $s=\hbar(k^2+l^2)/2$ for one
Fourier covector. The compression of $\exp[i(kX+lY)]$ in auxiliary
number state $n$ equals the physical Weyl displacement times
$e^{-s/2}L_n(s)$. Normal ordering the auxiliary displacement yields this
factor directly by taking the diagonal matrix element of its raising and
lowering series. [Cahill and Glauber](https://doi.org/10.1103/PhysRev.177.1857)

For cutoff $N$, choose the signed weights

$$
 a_{n,N}=(-1)^n\sum_{j=n}^N 2^{-j}\binom jn,\qquad 0\le n\le N.
$$

The Laguerre coefficient formula and binomial inversion give
$\sum_{n=0}^j(-1)^n\binom jn L_n(s)=s^j/j!$. The combined multiplier is

$$
 m_N(s)=e^{-s/2}\sum_{j=0}^N (s/2)^j/j!,\qquad 0\le m_N\le1,
 \qquad m_N(s)\longrightarrow1.
$$

In $d$ modes take product weights $a_{\mathbf n}$ and denote insertion
of the auxiliary number state by $V_{\mathbf n}$. The physical operator
$H_N=\sum_{\mathbf n}a_{\mathbf n}V_{\mathbf n}^\dagger F(X,Y)V_{\mathbf n}$
has Fourier multiplier $\prod_{j=1}^d m_N(s_j)$ relative to Weyl
quantization. Since $\widehat F\in L^1$ and the physical characters are
unitary,

$$
 \|H_N-{\rm Op}^W(F)\|\le\int|\widehat F(k,l)|
           \big(1-\prod_j m_N(s_j)\big)\,dk\,dl\ \longrightarrow\ 0.
$$

This restores mixed operators at fixed $\hbar$, without an asymptotic
inverse-heat expansion of $F$. On bounded Fourier support the error per
mode satisfies $1-m_N(s)\le(s/2)^{N+1}/(N+1)!$. The sum of absolute
weights is $(N+1)^d$, since in one mode it is
$\sum_{j=0}^N2^{-j}\sum_n\binom jn=N+1$. Numerical error in evaluating
the energy can be amplified by this factor. Neither efficiency nor a
uniform thermodynamic limit follows from this construction.

There is a positive time-independent realization at each fixed $N$.
Give every multi-index a separate auxiliary copy. The fast Hamiltonian
is $b$ times the sum of onsite penalties for leaving their selected
number states. Its ground space is the original physical space times
that product of number states, with gap $b$. For a positive weight put
$|a_{\bf n}|F(X_{\bf n},Y_{\bf n})$ in the slow Hamiltonian. For a
negative weight use $|a_{\bf n}|(C-F(X_{\bf n},Y_{\bf n}))$ with a
constant upper bound $C$. The terms for different copies can fail to
commute. Compression is linear, so the bounded-perturbation hard limit
on the ground space is exactly $H_N+C\sum_{a_{\bf n}<0}|a_{\bf n}|$.
The scalar adds only a known overall phase.

One can start with genuine finite spin matrices. Replace each character
in the Fourier integral for each real $s_\ell$ by the product of the
physical and ancillary collective-spin displacement matrices; the two
sets of letters act on independent factors. For finite capacity the
ideal simultaneous position and momentum combinations need not commute.
Instead square each such Hermitian row and sum. This finite matrix is
positive and bounded by the capacity-independent
$C=\sum_\ell\|\widehat{s_\ell}\|_1^2$. On embedding in oscillator space
the displacement matrices converge strongly by the collective-letter
limit on finite-occupation vectors, and Fourier domination gives strong
convergence of the bounded rows and their squares. In the oscillator
limit their common spectral calculus gives precisely $F(X,Y)$. At fixed
$b,N$ the same convergence holds for finite-time evolution. Next take
$b\to\infty$ on the selected auxiliary inputs and remove the known
phase. Finally take $N\to\infty$; Duhamel bounds the unitary error by
$|t|\|H_N-{\rm Op}^W(F)\|/\hbar$. This derives the *entire chosen
regularized reduced quantum evolution* from this ordered family of
positive spin matrices.

The Fourier rows here use the solved reduced symbol, equivalently an
evaluation of the full classical boundary problem for each input. They
are spatially nonlocal. The auxiliary copies and occupation penalties
are engineered. This is a comparison Hamiltonian for the original
local quantum problem. Deriving its mixed terms from the original local
spin constraints, or controlling refinement with fixed physical input,
requires more than the construction above.

### Evaluating the geometry with finite-range spin interactions

At a fixed mesh the preceding nonlocal readout has an explicit local
implementation **if additional computation and clock spins are allowed**.
This distinguishes spatial range of a Hamiltonian term from the work
required for the elliptic solve. It also gives an actual finite-spin
prescription in which the two inputs commute before taking a limit.

For each physical mode and its auxiliary spin apply a 50–50 beam splitter
$B_R$ generated by the antisymmetric hopping word in their collective
lowering and raising operators. Choose the orientation giving output
coordinates $(q+q_a)/\sqrt2,(-q+q_a)/\sqrt2$ in the oscillator limit.
Use $\sqrt2 Q_R$ on the first output and $-\sqrt2 P_R$ on the second.
The conjugates of these two observables by $B_R$ commute exactly at
finite $R$, because the outputs belong to different spins. The hopping
generator preserves total occupation and on each fixed number sector
converges as a finite matrix to the canonical generator. Thus both
$B_R$ and its adjoint converge strongly under occupation embedding. Fourier
domination for smooth compact symbols again yields strong convergence of
this joint functional calculus to $F(X,Y)$.

Diagonalize the two output observables with one-spin rotations and
reversibly copy their eigenvalue labels to working registers. For each
auxiliary number setting compute a fixed-point approximation to $F$ on
these simultaneous data, leave the result in an output register, then
reverse the computation and the basis changes. The computation can
reconstruct the TT mesh fields, apply the flat inverse for the contraction
iteration, evaluate the local geometric rows and add their squared
values. For the chosen compact weak-field support, contraction controls
the iteration error uniformly, and finite arithmetic precision controls
each operation on that bounded region. Use the zero extension outside
the cutoff and clip the computed output to $[0,C]$. Both clipping and
uniform approximation preserve an error bound $\delta$ in the resulting
multiplication operator. This applies to quantum superpositions by
linearity of reversible computation. The finite matrices of the local
rotations may be approximated to any prescribed accuracy at fixed $R$.
No table of quantum gravitational Hamiltonian matrix elements is needed.

To make this a time-independent positive local Hamiltonian, use one
clock site for each step of the resulting gate sequence $U_1,\ldots,U_M$.
Prepare the number setting from blank auxiliary spins, sample the computed
output at clock step $j_{\mathbf n}$, and uncompute the entire branch
before the next setting. Nearest-neighbor swaps can route finite
registers and arithmetic. Place the successive unary clock bits near
the associated gates, inserting identity steps so the clock path visits
neighboring cells. Different visits to the same spatial cell can use
different clock spins. The cost grows with the program and its routing.

On the legal unary clock subspace use the sum of positive edge terms
penalizing $v_j-U_jv_{j-1}$ in the clock components. An edge term is
one half times the square of this difference. Each is implemented by
flipping the clock bit at the domain wall conditioned on its neighbors,
together with the local gate. Penalize each forbidden clock pattern
$01$, with fixed end conventions. Check each required blank workspace
spin by a positive local projector during an initial identity sweep
when the clock visits it. The ground isometry is exactly

$$
 W\psi=(M+1)^{-1/2}\sum_{j=0}^M |j\rangle
     U_j\cdots U_1(|\psi\rangle\otimes|\mathrm{blank}\rangle).
$$

Indeed each edge has to vanish, and the initial checks fix all workspace
factors while leaving every physical input free. The local propagation
preserves the legal clock sector. Positivity, finite dimension and this
kernel description give a positive gap at the selected regulator. This
is the circuit history construction. [Aharonov et al.](https://arxiv.org/abs/quant-ph/0405098)

At the sample step add the positive local diagonal term
$(M+1)|a_{\bf n}|$ times the stored energy for a positive weight, or
times its complement to $C$ for a negative weight. The legal wall flag
and output digits are placed together. Compression by $W$ averages
over clock times and cancels the factor $M+1$. Since previous branches
have been uncomputed, the result is exactly the signed sum of compressed
finite-spin readouts plus the known scalar shift, up to
$(N+1)^d\delta$. Taking the propagation penalty large at *each fixed*
circuit yields this compressed unitary. Then remove the arithmetic
error, take the spin capacity large for fixed $N$, and finally take
$N\to\infty$. On this encoded input the full fixed-mesh, compact-chart
Weyl evolution is recovered at fixed $\hbar$ using only positive,
finite-range physical interactions. The same conclusion holds with
small gate synthesis errors sent to zero at fixed circuit size.

This last locality result uses growing workspace, an explicitly programmed
constraint solver, a clock, freely increasing penalties, an encoded
physical observable algebra and a chosen Weyl ordering. It neither
establishes a homogeneous microscopic phase nor derives the Einstein
constraint or the continuum quantum dynamics from the original spin
rules. These distinctions are consequential even though every interaction
in the implementation has finite spatial range.
[Finite-spin beam splitters, ordering coefficients and a mixed geometric clock readout](scripts/tensor_quantum_weyl_readout.py)

## Removing the elliptic mesh with fixed quantum wave modes

For the two-polarization slab one spatial limit can be taken in operator
norm. Fix a finite smooth collection of transverse shape modes on
$[0,L]$, with canonical momentum modes dual to them. The finite number
of quantum pairs is $d$; their Hilbert space is still $L^2(\mathbb R^d)$.
Choose a smooth compact cutoff in the canonical coefficients $z$ and
keep its support in a regular chart with $A_{\max} L^2/64<1$ for the
slab curvature coefficient. Use the preceding explicit primitive for
$v$ and the scalar boundary problem for $w$ for all $z$ in that chart.
The time-symmetric restriction is unnecessary here.

Use centered second differences on a uniform mesh of spacing $h$, unit
conformal boundary data, and composite trapezoidal quadrature for the
primitive and for $\kappa E=\int(Aw+Sw^{-7})$. The primary smooth modes
and their derivatives can be evaluated directly at nodes. This defines
$F_h(z)$ with a second-order quadrature also at the boundary. The
elementary discrete Dirichlet barrier $x(L-x)/16$ solves
$-8\Delta_h b=1$ exactly. Hence

$$
 \|(-8\Delta_{h,D})^{-1}\|_{\infty\to\infty}\le L^2/64,
 \qquad
 \|(-8\Delta_{h,D}-A_h)^{-1}\|_{\infty\to\infty}
     \le L^2/(64-L^2 A_{\max}).
$$

Both inverses preserve positivity by the Dirichlet maximum principle
and the positive Neumann series. Adding any nonnegative diagonal
potential preserves the comparison bound (equivalently the matrices
are positive definite with nonpositive off-diagonals). Sub- and
supersolutions as in the continuum give a unique $w_h\ge1$. Inserting
the continuum solution at the nodes produces a residual $O(h^2)$
uniformly on the compact input set. This follows from smooth mode data,
standard centered Taylor remainders, and the trapezoidal estimate for
the primitive. The difference equation for $w_h-w$ has the operator
$-8\Delta_{h,D}-A_h+7S_h\xi^{-8}$ for an intermediate positive value.
The displayed comparison gives uniform $O(h^2)$ error.

The same order holds after any fixed finite number of derivatives in
$z$. Indeed the differentiated equations for the highest derivative
have the common discrete linearized operator with nonnegative addition
$7S_hw_h^{-8}$. The residual consists of the centered-difference and
quadrature errors of the smooth differentiated continuum solution and
errors already controlled at lower orders. The continuum solution and
its derivatives are uniformly smooth on the compact chart by the positive
linearized inverse and the ordinary differential equation. Induction,
the comparison bound and the final trapezoidal rule give
$\|F_h-F\|_{C^k}\le C_k h^2$ for each fixed $k$, including after
smooth cutoff. Here $F$ uses the continuum elliptic solve at these
finite physical mode inputs. With $k>2d$, integration by parts in the
Fourier transform bounds its $L^1$ error by $C h^2$. Thus

$$
 \|{\rm Op}^W(F_h)-{\rm Op}^W(F)\|\le C h^2,\qquad
 \|e^{-it{\rm Op}^W(F_h)/\hbar}-e^{-it{\rm Op}^W(F)/\hbar}\|
     \le |t|C h^2/\hbar .
$$

This includes arbitrarily many quanta in the fixed mode set and the
full mixed symbol on the compact chart. The number of *propagating*
modes, the physical domain and the cutoff remain fixed. No bound
uniform in that number or independent of the symmetry reduction is
implicit in this estimate.

## What observable would distinguish a quantum completion?

The construction of a clock readout works for any smooth cutoff reduced
energy. The choice of symbol and its ordering therefore carry physical
information that cannot be inferred from the existence of this spin
realization. There is a concrete ambiguity even after imposing continuum
coordinate covariance and matching all the classical two-derivative
Einstein vertices. In an effective action add, for example,

$$
 \delta S=\eta\hbar\ell^4\int\sqrt{-g}\,
       [(C^+_{abcd}C^{+abcd})^2+(C^-_{abcd}C^{-abcd})^2],d^4x,
$$

where $C^\pm$ are the two chiral Weyl curvatures and $\ell$ is a fixed
length. The factor $\hbar$ counts this as a quantum-order coefficient.
Around flat space each Weyl tensor begins at first order in the metric
perturbation, so the free kinetic operator and the cubic vertex are
unchanged. The correction starts at four gravitons with eight derivatives.
Its all-positive-helicity contact polynomial, apart from normalization,
is $[12]^4[34]^4+[13]^4[24]^4+[14]^4[23]^4$. This follows by contracting
the four dotted spinors in each linearized chiral Weyl tensor in pairs.
Choose dotted spinors $(1,0),(0,1),(1,1),(1,-1)$ and undotted spinors
$(-1,-1),(-1,1),(1,0),(0,1)$ in the same order. The four null momenta
sum to zero, and the polynomial is exactly $16+1+1=18$. Distinct values
of $\eta$ thus change an on-shell amplitude. This is a perturbative
effective-theory example, with no claim that an arbitrary coefficient
admits a complete ultraviolet theory. Determining the corresponding
coefficient from an intrinsic microscopic dynamics would give information
beyond the classical reconstruction and the existence of a simulator.
[Independent four-graviton effective-action calculation](https://inspirehep.net/files/bd2023087174fa177c56ee3745ecba21)
