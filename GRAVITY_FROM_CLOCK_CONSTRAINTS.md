# What would turn the microscopic spin seed into gravity?

Date: 2026-09-10

The calculation below gives a **conditional gravitational completion**
and a sharper microscopic target. It does not prove that the repository's
spin Hamiltonian reaches that target. There are three separate results:
an exact six-component extension inside the existing four-spin cell;
a diagnosis of the dynamics needed for linear waves; and a continuum
constraint calculation that recovers Einstein gravity under stated
metric, locality, and clock-consistency assumptions.

The proposed organizing principle is **independence of the local choice
of time slices**. Advancing neighboring local clocks in different orders
must differ only by a spatial relabeling, with the same rule acting on
geometry and matter. This is substantially stronger than having a partial
order or a local Hamiltonian. It is the missing dynamical principle to
test in the microscopic model, not a consequence already obtained from
the causal order.

## 1. The same four spins contain the missing scalar channel

Keep the notation of [the microscopic seed](MICROSCOPIC_SPIN_TWO_SEED.md).
In addition to the triplet-pair singlet Omega and the quintet, there is
the product of the two pair singlets,

```
|eta>=|singlet_12> tensor |singlet_34>,
P_s=(I-A^2/2)(I-B^2/2)=|eta><eta|.
```

This is a second total-spin-zero state, orthogonal to Omega. For the
microscopic exchange R=s_1.s_3, exact sixteen-state algebra gives

```
<eta|R|Omega>=-sqrt(3)/4,
b_0^dagger=-(4/sqrt(3)) P_s R P_0=|eta><Omega|.       (1)
```

Together with the old five quintet transitions b_alpha, this gives six
channels on a seven-dimensional active space. Define E_0=I/sqrt(3)
and retain the five orthonormal traceless E_alpha. These six matrices
are an orthonormal basis of all real symmetric three-by-three tensors.
The transition algebra is the old one with six flavors and
`N=P_s+P_2`. The remaining nine local states are inactive if projected
out of the transition operators. Promoting eta to a low local level
is an explicit change of the onsite Hamiltonian; it needs no new qubits.

For X_ij=sum_(alpha=0,...,5) E_alpha,ij (b_alpha+b_alpha^dagger),

```
||d_i X_ij d_j||^2=sum_alpha(d^T E_alpha d)^2=|d|^4.  (2)
```

Consequently the old direct scalar-strain stability estimate remains
valid with sufficient condition `|gamma|<kappa/4`. This is a kinematic
and stability extension, not a gravitational scalar degree of freedom:
in a successful gravitational theory the constraints must remove the
unphysical components, including the trace channel.

## 2. Linear dispersion requires a change of dynamics

There is a general obstruction to repairing the old positive hopping
band just by adjusting its short-range coefficients. Suppose K(k) is
a finite-dimensional Hermitian, twice continuously differentiable
one-particle Bloch Hamiltonian, K(k)>=0 near k=0, and P projects onto
ker K(0). For every v in that kernel and every momentum direction e,
`v^dagger K(t e)v` has a nonnegative minimum at t=0. Its first derivative
vanishes. Polarization therefore gives `P (partial_e K)(0) P=0` and

```
||P K(k) P||=O(|k|^2).
```

If the kernel has dimension m, the min-max principle using its fixed
m-dimensional trial subspace bounds the lowest m eigenvalues by
`0<=epsilon_j(k)<=C|k|^2`. Thus a positive analytic number-conserving
vacuum band cannot acquire a nonzero linear slope at that minimum.
Finite-range hopping satisfies the differentiability hypothesis. This
does not exclude interacting phases, particle-hole descriptions about
filled states, or long-range/nonanalytic Hamiltonians.

For canonical collective coordinates h,p, a possible wave Hamiltonian
is instead

```
H_wave(k)=J p^2/2+(r+g ell(k))h^2/2,
ell(k)=4 sum_i sin^2(k_i/2),       J,g>0.            (3)
```

At r=0, its frequency is sqrt(Jg ell(k)), linear at small k. With
`h=(b+b^dagger)/sqrt(2)` and `p=(b-b^dagger)/(i sqrt(2))`, its number
and pairing coefficients are

```
A(k)=(J+r+g ell(k))/2,
B(k)=(r+g ell(k)-J)/2,
omega(k)^2=A(k)^2-B(k)^2=J(r+g ell(k)).             (4)
```

Here the Hamiltonian contains `(B/2)(b_k b_-k+h.c.)`, as well as
`A b_k^dagger b_k`. Pairing breaks conservation of the old excitation
number. The mass r must be zero, or a symmetry must protect that value.
The zero momentum massless coordinate requires separate treatment.
Equation (3) initially produces six waves; gravitational constraints
are still needed to select two.

It would be incorrect to insert the single-cell hard-core b matrices
into (3) and claim that this canonical spectrum follows. For six flavors,

```
sum_alpha p_alpha^2=sum_alpha h_alpha^2=(6 P_0+N)/2. (5)
```

The proposed onsite p-squared energy is *higher* in Omega than in an
active excited state. For a positive sum of onsite p-squares and bond
h-difference squares, a product of active states has lower energy
expectation than the product of Omega states. The old vacuum expansion
is therefore not justified for that naive spin substitution.

A controlled kinematic alternative is a block of R copies of the
seven-state active cell in its permutation-symmetric sector. Collective
transitions have the exact occupation-basis action

```
B_alpha^dagger |n>=sqrt((n_alpha+1)(1-|n|/R)) |n+e_alpha>.
```

Compared with canonical creation, the norm error on |n|<=n_* is at most
`sqrt(n_*+1) n_*/R`. The commutator error is at most `2n_*/R` there.
This supplies a controlled finite-occupation canonical limit as R grows.
It does not prove the block-symmetric ground phase, finite-density
control, joint spatial locality in that limit, or a constrained quantum
gravity phase. Those cannot be inferred from a commutator estimate.

## 3. The nonlinear clock-consistency target

Now make the continuum assumptions explicit. Suppose coarse variables
include a positive spatial metric q_ij and its canonical momentum
pi^ij in three spatial dimensions. Suppose a generator D[xi] acts by
spatial Lie derivatives on all fields, and H[N] generates normal clock
advances with arbitrary lapse N. On a compact slice without boundary,
or with appropriate falloff, require

```
{D[xi],D[zeta]}=D[[xi,zeta]],
{D[xi],H[N]}=H[xi^i partial_i N],
{H[N],H[M]}=D[V],
V^i=q^ij(N partial_j M-M partial_j N).             (6)
```

The sign in the last equation is the Lorentzian convention. Its
field-dependent q^ij is essential. Mere closure with some coefficients,
or pairwise commuting linear constraints, is a weaker requirement.
Equation (6) is the hypersurface-deformation algebra: see
[Teitelboim's original derivation](https://doi.org/10.1016/0003-4916(73)90096-1)
and [Hojman, Kuchar, and Teitelboim](https://doi.org/10.1016/0003-4916(76)90112-3).
The present calculation applies this established principle to a narrow,
explicit ansatz; it is not a new discovery of the GR uniqueness program.

The microscopic task would be to derive (6), with vanishing anomalies,
as an operator or effective Poisson-bracket limit of the actual local
spin and clock generators. The previously constructed causal clock
does not supply arbitrary lapse gauge symmetry, a metric-dependent
commutator, or this representation of spatial relabelings.

## 4. Computing the constraint bracket fixes the gravity coefficients

Assume a local, time-reversal-even Hamiltonian, quadratic and ultralocal
in pi, with at most two spatial derivatives of the metric, and no
additional gravitational fields. Within the following ansatz let

```
H_g[N]=integral N [a/sqrt(q) (pi^ij pi_ij-lambda pi^2)
                         -b sqrt(q) (R^(3)-2 Lambda)],
D_g[xi]=-2 integral xi_j nabla_i pi^ij,
pi=q_ij pi^ij,          a,b>0.                    (7)
```

The supplied spatial covariance motivates the curvature term and
momentum generator. It does not derive the metric itself from spins.
Higher derivatives, extra fields, different constraint algebras, and
other phases are outside this ansatz.

All ultralocal contributions to {H_g[N],H_g[M]} cancel by antisymmetry
in N,M. The derivative part of the curvature variation is
`b sqrt(q)(q^ij nabla^2 N-nabla^i nabla^j N)`. Contracting with
`delta H_g[M]/delta pi^ij=2a M(pi_ij-lambda pi q_ij)/sqrt(q)` gives

```
{H_g[N],H_g[M]}
 =2ab integral [pi^ij(N nabla_i nabla_j M-M nabla_i nabla_j N)
          +(2lambda-1)pi(N nabla^2 M-M nabla^2 N)]
 =ab D_g[V]+2ab(1-2lambda) integral sqrt(q) V^i
                                        partial_i(pi/sqrt(q)). (8)
```

The second line follows by integration by parts, remembering that pi
is a density. Matching (6) for unrestricted phase-space data forces

```
lambda=1/2,                  ab=1.               (9)
```

The trace-gradient term is an actual obstruction. On a flat periodic
slice, take pi_xx=cos(y) and all other components zero, N=1, M=cos(y).
Then D_g[V]=0, but the integral multiplying 1-2lambda is positive.
It cannot be absorbed into the specified momentum generator. Imposing
an additional constant-trace constraint or restricting lapse functions
changes the problem and is not a realization of (6) on the stated phase
space. A common rescaling of time changes the normalization ab=1;
it does not remove the trace condition.

## 5. The same algebra forces a common scalar wave speed

For scalar species A, allow positive independent kinetic coefficients
u_A,v_A and an ultralocal potential U_A:

```
H_A[N]=integral N [u_A p_A^2/(2sqrt(q))
       +v_A sqrt(q) q^ij partial_i phi_A partial_j phi_A/2
       +sqrt(q) U_A(phi_A)],
D_A[xi]=integral p_A xi^i partial_i phi_A.          (10)
```

Direct functional differentiation yields

```
{H_A[N],H_A[M]}=u_A v_A D_A[V].                  (11)
```

The derivative on N or M supplies V; potential terms and terms
proportional to NM cancel. Mixed metric-scalar brackets likewise
cancel after antisymmetrization, since the scalar dependence on q
in (10) has no metric derivatives. Thus a *single* total algebra (6)
requires `u_A v_A=ab=1` for every species in this ansatz. All scalar
wave speeds then agree with the gravitational one. Separate positive
Hamiltonians with different speeds do not satisfy the same total
normal-deformation rule.

The individual u_A are field normalizations: with phi_A=sqrt(u_A) psi_A,
the kinetic action of psi_A is the usual scalar action for the same
metric. Potentials, particle masses, and interaction strengths are not
fixed. The shared spatial tensor transformation and the matter ansatz
are hypotheses. This calculation is not a proof that every possible
matter theory or nonminimal interaction is uniquely determined.

## 6. The resulting nonlinear dynamics is Einstein gravity

Write a=16 pi G and b=1/(16 pi G), with G>0. The ratio of the two
coefficients, and hence Newton's constant, remains undetermined by
the closure condition. Lambda also remains free.

Use the canonical action with lapse N and shift N^i. Defining
`K_ij=(dot q_ij-L_N q_ij)/(2N)`, the momentum equation from (7),(9) gives

```
pi^ij=sqrt(q)/(16 pi G) (K^ij-q^ij K).
```

Eliminating pi gives

```
S_g=(1/(16 pi G)) integral dt d^3x N sqrt(q)
                   [K_ij K^ij-K^2+R^(3)-2 Lambda]. (12)
```

This is the Einstein-Hilbert action up to the usual boundary term for

```
ds^2=-N^2 dt^2+q_ij(dx^i+N^i dt)(dx^j+N^j dt).
```

Together with the common-metric matter action, variation gives

```
G_mu nu+Lambda g_mu nu=8 pi G T_mu nu.             (13)
```

Four first-class constraints and their gauge transformations reduce
six metric canonical pairs to two propagating polarizations. Around
flat space with Lambda=0, their constrained quadratic Hamiltonian is
the positive transverse-traceless wave Hamiltonian, with linear
dispersion. The negative trace coefficient in (7) is removed from the
physical propagating sector by the constraints; it is not a stable
unconstrained oscillator energy to impose on every microscopic state.

This supplies a nonlinear gravitational theory **if the continuum
variables and exact deformation algebra are obtained**. It does not
establish a finite-spin microscopic realization of them, nor a quantum
continuum limit. The established self-coupling route of
[Deser](https://arxiv.org/abs/gr-qc/0411023) reaches the same Einstein
completion from a supplied interacting massless spin-2 gauge theory.

## 7. Static attraction needs the clock constraint, not only TT waves

For weak, static sources, set Lambda=0,
`N=1+Phi`, `q_ij=(1-2Psi)delta_ij`, and shift zero. At linear order,

```
R^(3)=4 nabla^2 Psi,
G_00=2 nabla^2 Psi,
G_ij=(partial_i partial_j-delta_ij nabla^2)(Psi-Phi).
```

The normal constraint therefore gives
`nabla^2 Psi=4 pi G rho`. Negligible spatial stress, with decaying
boundary conditions, sets Phi=Psi. For a point mass,

```
Phi(r)=-Gm/r,       F=-m_test grad Phi.            (14)
```

The sign is attractive. The spatial TT vertex alone couples to T_ij;
stationary nonrelativistic matter has leading source T_00 instead.
This explains concretely why merely obtaining two tensor waves, or
coupling the old spin tensor to scalar gradients, is insufficient.
The energy and momentum source terms of the normal and spatial
constraints are indispensable.

There is a separate scattering diagnostic for universal strength.
If a common Lorentzian continuum, a massless helicity-two pole, soft
factorization, and nonzero generic scattering amplitudes are supplied,
soft gauge invariance requires `sum_a eta_a g_a p_a^nu=0`. For elastic
A+B scattering, momentum conservation reduces this to
`(g_A-g_B) Delta p_A^nu=0`. Nonzero momentum exchange forces g_A=g_B.
This is [Weinberg's soft-graviton argument](https://journals.aps.org/pr/abstract/10.1103/PhysRev.135.B1049),
and includes self-coupling when gravitons participate. It does not
follow from conservation of separately free stress tensors or relate
completely disconnected sectors without those scattering assumptions.

## 8. The precise microscopic task left by this derivation

The second singlet supplies six microscopic transition channels.
Canonical pairing describes the required linear dynamics, but its
validity about a spin ground state must be established. The nonlinear
target is now more restrictive than a spin label or a two-mode spectrum:
local spin and clock generators must approach (6), acting on geometry
and matter together, with the source terms intact.

A successful construction needs a stable physical sector and a
controlled limit in which commutator defects vanish while the two
gravitational poles and a nonzero common coupling survive. Large finite
derivative penalties, the dilute commutator estimate alone, and tuning
a hopping gap to zero do not prove this. No such microscopic sector is
claimed here. The causal carrier, spatial dimension, metric
interpretation, clock normalization, and matter content are still inputs.

One concrete diagnostic is to compute the coarse commutator in the form
`{H[N],H[M]}=D[C^ij(N partial_j M-M partial_j N)]+remainder`.
If C is a positive, rank-three, state-dependent field and the remainder
vanishes in a controlled limit, its inverse is a candidate operational
spatial metric. Canonical conjugacy, the other brackets, and matter
coupling must also be verified. A fixed C would supply a background
propagation geometry, not by itself a dynamical gravitational field.

The free dispersion already diagnoses part of this requirement. For
locally weighted one-particle evolution with symbol N(x) epsilon(p),
the leading commutator symbol contains
`epsilon partial_p epsilon = (1/2)partial_p(epsilon^2)`. A relativistic
dispersion gives c^2 p; the quadratic seed gives
`2 t_h(mu+t_h |p|^2) p`, a momentum-dependent coefficient. At mu=0
this fails to give a nonzero constant low-momentum clock-deformation
coefficient. This is a principal-symbol diagnostic, not an exact
microscopic constraint algebra. The exact canonical scalar bracket
(11) shows why free waves can supply the background version of the
clock rule while leaving dynamical gravity unresolved.

## 9. Verification and reproducibility

The [audit](scripts/gravity_constraint_audit.py) and its
[report](data/gravity_constraint_audit.json) check the microscopic scalar
transition, all six-channel identities, block occupation algebra,
pairing coefficients, and the failed single-cell canonical substitution.
They independently evaluate the metric and scalar functional brackets
on periodic data, verify the trace anomaly witness, and check the
Legendre transform, weak-field Einstein tensor, and soft-source identity.
These are local algebra and finite functional tests alongside the
analytical derivation; no numerical experiment establishes the missing
microscopic gravitational phase.

The fifteen results in the [Lean module](UnifiedTheory/Audit/KFCausalGravityConstraint.lean)
contain supporting scalar algebra and a zero-slope minimum lemma, not
a formalization of continuum functional geometry or a microscopic
quantum-gravity theorem. Their axiom reports contain only the standard
`propext`, `Classical.choice`, and `Quot.sound` axioms.

The audit passes all 36 local transition checks and 144 collective
commutator checks in occupation matrices of dimension 210, with an
84-dimensional input sector. Eighty positive-band comparisons satisfy
the min-max bound. Twelve metric and twelve scalar bracket checks on
4,096-point periodic grids have maximum residuals below 3.6e-15 and
3.7e-16, respectively. These finite checks use a flat spatial metric;
the curved-metric identity in (8) is supplied by the analytical
functional-variation calculation.

```sh
OPENBLAS_NUM_THREADS=1 python3 -W error::RuntimeWarning scripts/gravity_constraint_audit.py
lake env lean UnifiedTheory/Audit/KFCausalGravityConstraint.lean
```

## 10. Recovering the clock metric and the Hamiltonian on curved data

Consider a canonical three-metric $g$ and momentum density $\pi$, and
use the usual spatial generator $D[\xi]=\int\pi^{ij}\mathcal L_\xi g_{ij}$.
Suppose a local lapse generator has density $\sqrt g\,h(X,Y)$ where, in
an orthonormal frame, $X=\mathrm{Ric}-R I/2$ is the spatial Einstein
tensor and $Y=\pi/\sqrt g$. Indices are identified with $g$ in this
notation. Take $h$ smooth and rotationally invariant. These two matrices
may enter jointly and nonpolynomially. This sector excludes extra fields
and spatial derivatives of $X,Y$. On an open branch suppose the exact
off-shell bracket is

$$
 \{H[N],H[M]\}=D[C(N\,dM-M\,dN)]
 \tag{12}
$$

for a positive algebraic tensor $C(g,X,Y)$ and compactly supported
lapses. The shift on the right is evaluated as a field-dependent
smearing. The clock metric and the kinetic coefficients are unknown.
Three spatial dimensions and the interpretation of $g,\pi,D$ are inputs.
The classical reconstruction problem goes back to Hojman, Kuchař and
Teitelboim; the forward construction of functions of the GR constraint
also appears in work by Mukohyama and Noui.
[Hojman, Kuchař and Teitelboim](https://doi.org/10.1016/0003-4916(76)90112-3)
· [Mukohyama and Noui](https://arxiv.org/abs/1905.02000)

**Result.** On the time-reversal-even branch through $Y=0$,
there are a nonzero real constant $a$ and a smooth local function $F$
with nonzero derivative such that

$$
 s=a\,\mathrm{tr}X+\frac{2}{a}
          \big[Y:Y-\tfrac12(\mathrm{tr}Y)^2\big],
 \qquad h=F(s),\qquad C=F'(s)^2g^{-1}.
 \tag{13}
$$

An additive constant in $s$ can be absorbed in $F$. The result is
local on the regular branch, with a single $F$ on connected level
sets of $s$. At a simple zero of $F$, the vacuum constraint fixes $s$
to a constant. Its Hamiltonian vector field there is the ADM vector
field rescaled by $F'$ at that zero. The branch fixes a cosmological
constant; the positive kinetic sign of the two waves selects the
corresponding sign of the ADM coefficient. A calibrated matter clock
below fixes the rescaling even off shell.

**Derivation.** Use the polarized cofactor
$(A\times B)_{ij}=\epsilon_{iab}\epsilon_{jcd}A_{ac}B_{bd}$.
It is symmetric in the two symmetric matrices, and $I\times B=
(\mathrm{tr}B)I-B$. Write $A=h_X$, $P=h_Y$ using Frobenius gradients.
In normal coordinates the second derivative of a metric variation
$e$ with derivative covector $t$ contributes $(tt^T)\times e/2$
to $\delta X$. Indeed the Ricci variation contributes
$(tt^Te+ett^T-|t|^2e-tt^T\mathrm{tr}e)/2$ before subtracting its
trace half. Consequently the integrated antisymmetrized bracket has
coefficient of $W_i=N\partial_i M-M\partial_i N$ equal to

$$
 \frac{\sqrt g}{2}\sum_j
       (A\times\nabla_jP-P\times\nabla_j A)_{ij}.
 \tag{14}
$$

To obtain it, vary the curvature term, integrate the two differentiated
metric variations by parts, then integrate the antisymmetric lapse Hessian
once by parts. Terms with undifferentiated $NM$ cancel, including curvature
commutators from interchanging covariant derivatives. Equality against all
lapse pairs identifies the vector coefficient pointwise: a locally constant
test lapse first gives its divergence, then variable lapses give its
contraction with arbitrary gradients.

Vary $\nabla_jY=t_j w$ with $w$ an arbitrary symmetric matrix, holding
the curvature jet fixed. The divergence form of $D$ and (14) imply

$$
 (A\times d_YP[w]-P\times d_YA[w])t=-4Cw t
$$

in the orthonormal frame, for all $t$. The left multiplication matrix
is symmetric for every $w$. Hence $Cw$ is symmetric for every symmetric
$w$. Taking $w=I$ and then all $w$ forces $C=\beta I$. Thus the spatial
conformal class follows from the momentum-gradient test. Set
$U=A/\sqrt\beta$, $V=P/\sqrt\beta$. The derivatives of the common
normalization cancel by symmetry of the cofactor product, giving

$$
 U\times d_Y V - V\times d_Y U=-4\,dY .
 \tag{15}
$$

At $Y=0$, time reversal gives $P=0$. Equation (15) forces both
$d_YV$ and the map $Z\mapsto U\times Z$ to be invertible. Use $V$
as coordinates at fixed $X$. Taking an exterior derivative of (15)
gives $(Eu)\times v=(Ev)\times u$ for $E=\partial_V U$ and all
symmetric $u,v$. Such an $E$ is a scalar multiple of the identity
on the **six-dimensional** matrix space. To prove this, put $u=I$,
$T=EI$, so $Ev=(I\times)^{-1}(T\times v)$, where
$(I\times)^{-1}w=(\mathrm{tr}w)I/2-w$. Diagonalize $T$ with diagonal
entries $t_1,t_2,t_3$. Taking $u=E_{11}$, $v=E_{22}$ in the original
identity gives $t_3-t_2=t_3-t_1=0$ from the $11$ and $22$ entries.
Thus $T$ and then $E$ are scalar. Commuting mixed derivatives of $U$
now makes this scalar independent of $V$, since the space has dimension
greater than one. Therefore $U=U_0(X)+\alpha(X)V$ on the patch.

On the even branch $\beta$ is even by the unnormalized gradient test,
$U$ is even, and $V$ odd. Hence $\alpha=0$ and (15) gives
$V=K(X)Y$ with $(U_0\times)K=-4\,\mathrm{Id}$. The curvature
gradient test fixes the $X$ dependence. At a point one can vary
$\nabla_jX=t_j w$ for every $w$ supported in $t^\perp$, with $X$
itself fixed. Add $(t\cdot z)^3e/6$ to the metric in normal coordinates
$z$ at the point. The change in the derivative of $X$ is
$t_j(tt^T\times e)/2$, which covers the stated transverse matrices.
The right side of (12) has no curvature-gradient term in divergence
form. For $w=bb^T$ every $t\perp b$ is allowed, so

$$
 Z(w)=U\times d_XV[w]-V\times d_XU[w]\ \in\mathrm{span}(bb^T).
$$

Differentiating $(U_0\times)K=-4\,\mathrm{Id}$ gives
$Z(w)=-2(d_XU_0[w])\times V$. For any nonzero symmetric $T$ the map
$V\mapsto T\times V$ has rank at least three. In a frame diagonalizing
$T$ with $t_1\ne0$, the off-diagonal $23$ channel is nonzero, and the
diagonal $22,33$ subblock has off-diagonals $t_1$ and zero diagonal.
As $V$ ranges over an open set, the one-dimensional image condition
forces $d_XU_0[bb^T]=0$. Rank-one matrices span the symmetric matrices,
so $U_0$ is constant, and rotational invariance makes it $aI$. Now
$V=(4/a)[Y-(\mathrm{tr}Y)I/2]$. The full gradient equation reads
$dh=\sqrt\beta\,ds$, proving (13) since $ds$ has nonzero trace-curvature
component. Substitution in (14) verifies sufficiency, including all
curvature-gradient terms. No expansion in momentum or curvature was used.

The result propagates on a connected domain through the even branch.
Anywhere that $d_Y V$ is invertible, the same exterior derivative argument
gives $U=U_0(X)+\alpha(X)V$ and $V=K(X)Y+b(X)$. In the curvature test
the quadratic term in $V$ is $-d_X\alpha[w](V\times V)$, the linear
term is $-2(d_XU_0[w])\times V$. For $w=bb^T$ the image must lie in
$\mathrm{span}(w)$ for every $V$ in an open set. Hence $\alpha,U_0$
are locally constant. The remaining map $w\mapsto U_0\times d_Xb[w]$
preserves every rank-one ray, so it is a scalar multiple of the identity.
For the last fact apply linearity to $(e_i+t e_j)(e_i+t e_j)^T$ for all
real $t$ and compare coefficients. Thus $d_Xb=\delta K$ for a scalar
$\delta$ which is locally constant by commuting derivatives. On a regular
component all these constants agree on overlaps and $d_YV=K$ stays
invertible up to every interior boundary point. It extends into a
regular neighborhood of that point. This excludes an interior loss of
rank on a connected branch starting at the regular time-symmetric data.

More generally, without imposing time reversal on a regular patch,
$V=K(Y+\delta X+d)$ and $U=U_0+\alpha V$. Write $Z=Y+\delta X+d$.
The one-form $\omega=dh/\sqrt\beta$ is
$U_0:dX+(KZ):dZ+(\alpha-\delta)(KZ):dX$. If $\alpha\ne\delta$,
$d\omega$ has rank twelve, while $d(dh/\sqrt\beta)$ has rank at most
two. Therefore $\alpha=\delta$. On a rotation-invariant branch the
same formula (13) holds after the canonical shift
$Y\mapsto Y+\alpha X+d_0 I$. The shift is generated by
$-\alpha\int\sqrt g\,R+2d_0\int\sqrt g$ with periodic or fixed boundary
data, so it preserves the vacuum physics. No classification of a
disconnected branch singular at every momentum is required here.

**A matter clock removes the remaining function.** Add an independent
scalar density $\sqrt g\,u(\phi,z,b)$ with
$z=\pi_\phi/\sqrt g,\ b=g^{ij}\partial_i\phi\partial_j\phi/2$.
The antisymmetrized mixed brackets vanish: the metric enters the
matter generator algebraically and the gravity generator has no
derivative of its momentum. The scalar bracket has shift coefficient
$u_z u_b/z$ relative to $g^{-1}$ where $z\ne0$.
Independent variations of the gravitational momentum gradient and of
the matter data require
$F'(s)^2=u_z u_b/z$ if both sectors use one spatial shift.
The two sides depend on independent data at fixed $g$, so both are
constant on the coupled branch. In clock units where the squared speed
is one this fixes $F'=\pm1$ (the sign can be absorbed in the choice of
$a$ and branch orientation). This permits a general scalar constitutive
law subject to that equation. Independent additive coupling is essential:
applying a single function to the *total* constraint retains the joint
lapse reparametrization.

**A test that needs both curvature and momentum.** In units $a=2$ add
$\epsilon\,\mathrm{tr}(X^2)[\mathrm{tr}(Y^2)]^2$ to $s$. Flat data
with spatially flat curvature jets and time-symmetric kinetic tests
miss the change. At $X=\mathrm{diag}(1,0,0),Y=\mathrm{diag}(0,1,0)$,
vary the $12$ and $23$ momentum gradients independently. The two
inferred squared clock coefficients are $1+2\epsilon$ and
$(1+2\epsilon)(1+\epsilon)$. At $\epsilon=1/10$ they are $6/5$
and $33/25$. Equation (12) cannot hold there. The associated exact
linear algebra and a fixed-quantum test of the geometric replacement
are reproducible locally. The off-shell clock law and the specified
canonical field content still need a microscopic justification.
[Curved clock checks](scripts/tensor_curved_clock.py)

## 11. Squaring the normal constraint in the five-replica Gram model

Take the exactly homogeneous flat three-torus with zero cosmological
constant and unit coordinate volume. The spatial momentum constraint
vanishes and every normal constraint is proportional to the same
kinetic density. In the canonical quantization of this sector use the
[ordered five-replica kinetic operator](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md#quantum-ordering-of-the-five-replica-currents),
in units that remove its common positive coefficient,
\[
 H=\sum_{ij}K_{ji}v^{-1}K_{ij}
       -\tfrac12(\operatorname{tr}K)v^{-1}(\operatorname{tr}K),
 \qquad K_{ij}=-i\hbar(D_{ij}+\tfrac52\delta_{ij}).
\]
Write \(\alpha=\log v,\ q=e^{2\alpha/3}S,\ \det S=1\), choosing a
unit reference volume. The Gram measure \(v\,dq\) is proportional to
\(e^{5\alpha}d\alpha\,d\mu(S)\), with invariant shape measure
\(d\mu\). Indeed uniform congruence scales \(dq\) by \(e^{4\alpha}\).
Multiplying wavefunctions by \(e^{5\alpha/2}\) removes the current
shifts since \(D_{ij}\alpha=\delta_{ij}\). The trace current in the
flat \(d\alpha\) measure is \(3p_\alpha=-3i\hbar\partial_\alpha\).

Let \(C=v^{1/2}Hv^{1/2}\) be the symmetrically densitized constraint.
The two current factors become \(K+i\hbar I/2\) and
\(K-i\hbar I/2\). Their constant in the trace-reversed quadratic
form is \((3-9/2)\hbar^2/4\). Removing the trace of the currents
therefore gives the exact decomposition
\[
 C=H_{\rm shape}-\tfrac32p_\alpha^2-\tfrac38\hbar^2 .
\]
\(H_{\rm shape}\) is the traceless current Casimir and annihilates
constant shape functions. For the purely radial differential
expression there is also a direct check. Before changing the
measure, every diagonal current on \(f(\alpha)\) equals
\(-i\hbar(\partial_\alpha+5/2)f\); every off-diagonal current gives
zero. After changing the measure, \(H\) on this sector is
\((3\hbar^2/2)e^{-\alpha}(\partial_\alpha^2-\partial_\alpha)\).

**Volume dependence of the positive penalty.** For any smooth
normalized packet supported on a compact regular shape chart and
compact log-volume interval, write \(T_L\psi(\alpha,S)=\psi(\alpha-L,S)\)
in the flat radial measure. Then
\[
 \|H T_L\psi\|^2=e^{-2L}\|H\psi\|^2,\qquad
 \|C T_L\psi\|^2=\|C\psi\|^2 .
\]
The first identity follows from \(H=v^{-1/2}Cv^{-1/2}\); the second
follows from translation invariance of \(C\). Thus states with a
fixed nonzero densitized violation can have arbitrarily small
expected proper-lapse squared constraint. Disjoint translates give
arbitrarily many orthogonal such states. This holds on compactly
supported test functions and persists at arbitrarily large volumes
within the finite-contact support condition. A finite sum of squared
smearings on homogeneous data only multiplies the first form by
the sum of their squared average lapses. Spatial subdivision of this
classical configuration leaves the volume dependence intact. The
quantum calculation is in the homogeneous reduction; transferring
its spectral statements to an inhomogeneous spin chain requires a
controlled embedding.

**Selecting a physical branch.** On the ideal full shape space one
can also quotient by the large orientation-preserving spatial
diffeomorphisms of the torus. Its shape space
\(SL(3,\mathbb Z)\backslash SL(3,\mathbb R)/SO(3)\) has finite
invariant volume. On its constant, delocalized shape state the
densitized squared constraint obeys \(C^2\ge(3\hbar^2/8)^2\);
the zero-shape-momentum sector is excluded from a sufficiently small
spectral window. This conclusion uses the globally extended ordering
and the invariant Laplacian domain. A shape cutoff with different
boundary conditions may change the spectrum. The translation
calculation above does not require this quotient.
[Invariant volume of unimodular lattice shapes](https://arxiv.org/abs/1604.07462)

For a self-adjoint shape Hamiltonian on that product space, the
ordinary \(L^2(d\alpha\,d\mu)\) kernel of \(C\) is empty. In the
joint Fourier and shape spectral representation, each shape energy
selects at most two values of the continuously distributed
\(p_\alpha\). At \(E>3\hbar^2/8\), group averaging can instead
evaluate test functions at \(p_\alpha=\pm\omega(E)\), with
\(\omega(E)=\sqrt{2(E-3\hbar^2/8)/3}\) and Jacobian
\(1/(3\omega(E))\) at each root. Selecting one sign gives relational
evolution in \(\alpha\) in this scale-independent model. If there
is an atom precisely at the double root, a window \(|C|\le\delta\)
weights its smooth clock packets at order \(\sqrt\delta\);
regular roots have weight of order \(\delta\). A single scalar
normalization of that window cannot retain both with finite nonzero
weight. This last statement is conditional on a threshold atom.

The interacting spatial curvature brings a further test. At fixed
shape profile \(S(x)\) and spatially uniform \(\alpha\), \(vR[q]\)
scales as \(e^{\alpha/3}\); the densitized lapse supplies another
\(e^\alpha\). In particular the pure tensor curvature cubic carries
the factor \(e^{4\alpha/3}\). For a second-order clock equation
\(p_\alpha^2\Psi=L(\alpha)\Psi\), prescribing
\(p_\alpha\Psi=B(\alpha)\Psi\) for all branch data forces
\(B^2-i\hbar B'=L\). On a fixed positive inner product with smooth
common domains, self-adjoint \(B,L\) imply \(B'=0\) as a quadratic
form. Hence a time-dependent self-adjoint square root alone cannot
give the full equation with this curvature coupling. This conclusion
applies already at a finite shape cutoff. Different clock choices,
coupled frequency branches or a moving inner product require a
separate construction.

The [ordering and clock-branch check](scripts/tensor_gram_master_constraint.py)
differentiates the original radial currents symbolically. At a
log-volume shift of six the proper squared residual falls by a factor
\(6.1442\times10^{-6}\) while the densitized residual stays fixed.
For a finite oscillator with an actual cubic matrix element between
levels zero and three, direct evolution with the instantaneous
positive root gives a second-order residual of \(0.02205\) in the
test's units, agreeing with the derivative of the square root.

## 12. A flat embedding from massive phases and its dynamical test

For a mass-one free real scalar, the complex vacuum-to-one-particle
matrix element has phase \(\exp[i(\mathbf k\cdot\mathbf x-\omega t)]\),
where \(\omega=\sqrt{1+|\mathbf k|^2}\). On the spatial torus of
period \(2\pi\), take the nineteen momenta consisting of zero, the six
signed coordinate axes and the twelve signed face diagonals. In
separate matrix elements use both real quadratures, with readout
amplitude \(a=1/\sqrt{10}\) for each mode. This normalization absorbs
the usual mode-dependent factor \(1/\sqrt{2\omega V}\). Supply one
additional timelike coordinate \(Y^0=ct\), \(c^2=59/10\). In a
flat ambient metric of signature \((1,38)\) the other coordinates are
\[
 (Y_j^1,Y_j^2)=a(\cos\theta_j,\sin\theta_j),\qquad
 \theta_j=p_{j\mu}x^\mu,\qquad p_j=(-\omega_j,\mathbf k_j).
\]
The spatial second moment of the nineteen vectors is \(10I_3\), the
mixed time-space moment vanishes and their squared frequencies sum
to \(49\). Hence \(g_{\mu\nu}=\partial_\mu Y\cdot\partial_\nu Y
=\eta_{\mu\nu}\). The clock and the axis phases recover the event
on \(\mathbb R\times T^3\); on the spatial covering space the map
is periodic. The timelike sign, clock gain and set of quadratures
are measurement inputs.

Let \(r_j=(\cos\theta_j,\sin\theta_j)\) be the unit radial vector
in plane \(j\). Each is normal to the tangent space. Since the
metric has constant components, the second fundamental forms are
\(b^{(j)}_{\mu\nu}=-a\,p_{j\mu}p_{j\nu}\), with zero components
along the remaining normals. Define \(BH=(a\,p_j^THp_j)_j\) on
symmetric \(4\times4\) matrices with the Euclidean component
Frobenius norm. This choice measures conditioning in the stated
inertial chart. The eigenvalues of \(B^TB\) on time-space,
off-diagonal spatial and diagonal traceless spatial tensors are
\(56/10,\ 8/10,\ 6/10\), of multiplicities \(3,3,2\). On the
orthonormal time-time and spatial-trace directions the block is
\[
 \frac1{10}
 \begin{pmatrix}133&28\sqrt3\\28\sqrt3&18\end{pmatrix}.
\]
Its eigenvalues are \((151\pm\sqrt{22633})/20\). The nineteen normal
curvature tensors thus span all ten components at every event, with smallest
singular value \(0.1669311\). Rank persists for perturbations of
the projected curvature matrix of operator norm below this value,
in the same norms. The property is the free-embedding condition
used in embedding gravity.
[Paston and Zaitseva, *Nontrivial isometric embeddings for flat spaces*](https://arxiv.org/abs/2111.04188)

If arbitrary smooth normal variations \(\delta Y=\sum f_j r_j\)
are dynamical, they produce \(\delta g=2B^Tf\). Terms containing
\(\partial_\mu f_j\) drop out by normality. Every compactly supported
metric variation \(h\) is realized by
\(f=\tfrac12 B(B^TB)^{-1}h\), with \(\|f\|\le 3.00\|h\|\) pointwise.
Stationarity of any differentiable **metric-only** effective action
under these variations then sets all ten components of its metric
gradient to zero. This local variational implication applies near
any immersion retaining full normal-curvature rank. Deriving such
an action and a measure on independent embedding coordinates from
the vacuum are additional dynamical conditions.

The original free-field readouts permit a sharper test of the
normal variations. Changing each prepared one-particle state
independently gives another positive-frequency Klein–Gordon
solution. In \(\delta g\) the two real quadratures combine into the
real part of a product with the conjugate background wave. Its
Fourier transfer is thus \(\pm(q-p_j)\) between two future mass-one
momenta, using their raised Lorentz vectors. Each nonzero difference
is strictly spacelike, as \(p_j\cdot q\le-1\) with equality only at
coincidence. More quantitatively, for spatial transfer
\(0<|\mathbf k|\le K\), the mean value theorem for \(\omega\) gives
\[
 \frac{|\Omega|}{|\mathbf k|}\le
 \frac{\sqrt2+K}{\sqrt{1+(\sqrt2+K)^2}}<1.
\]
This also holds for continuous momentum transfers on the covering
space; the upper bound tends to \(\sqrt{2/3}\) at long wavelength.
A nonzero null transverse gravitational wave is consequently
inaccessible by any such preparation change. An infinitesimal
variation of the separate flat linear clock alone gives a
linearized coordinate transformation of the metric. It supplies
no transverse wave. Preparing nineteen states gives access to
nineteen readouts; it does not make their spacetime profiles
independent fields in an action.

Flatness alone also leaves the rank open. Keep the same clock and
momentum aperture, but set squared amplitudes to \(2/5\) at rest,
\(1/4\) on each of \((-1,0,\pm1),(1,\pm1,0)\), and \(1/8\) on
each of \((0,\pm1,\pm1)\). All other amplitudes vanish. These
weights reproduce exactly the same three second moments and
\(g=\eta\), with normal-curvature rank nine. For example
\(H_{01}=H_{10}=-\sqrt3/6,\ H_{22}=-1,\ H_{33}=1\), all other
entries zero, is invisible. This competitor changes the calibrations.
A metric-only action takes exactly the same value on both backgrounds;
selecting one preparation requires further microscopic input. For
fully independent embedding coordinates an
affine plane is an additional local flat immersion with zero
extrinsic curvature.
[Exact ranks and direct metric variation test](scripts/tensor_massive_phase_embedding.py)

## 13. Many-body transfers and an attractive spin-two channel

Many-body preparations can give an exact null transverse signal.
For mass one take two incoming scalar particles at rest and two
outgoing particles with momenta \((1,0,1/2),(-1,0,1/2)\). Each
outgoing energy is \(3/2\); the transferred four-momentum is
\((1,0,0,1)\). The local normal-ordered operator
\(:\!\phi^2[(\partial_x\phi)^2-(\partial_y\phi)^2]\!:\) has a
nonzero matrix element. Both spatial derivatives must act on
outgoing particles, whose \(x\)-momenta have product \(-1\).
Rotating their transverse momenta through \(\pi/4\) gives the
cross polarization for the corresponding \(xy\) probe. For mass
\(m\) and arbitrary longitudinal transfer \(k>0\), the transverse
momenta can be taken as \(\pm\sqrt{mk}\), the longitudinal momenta
as \(k/2\). These signals connect excited states. From the free
vacuum the future four-momenta add, and every \(n\)-particle final
state has invariant mass at least \(nm\). In particular the free
even stress channel has threshold \(2m\).

Can a local attraction bind a tensor below this threshold? Take
\(N\) massive real scalar flavors coupled to a real spatial
symmetric traceless tensor \(h_{ij}\) through
\(\frac12 h_{ij}\sum_A\partial_i\phi_A\partial_j\phi_A\), with bare
auxiliary cost \(N\operatorname{tr}(h^2)/(2\lambda)\). Eliminating
the tensor to quadratic order in its source gives an attractive
stress-squared interaction. Use a fixed ultraviolet regulator.
One can bound the auxiliary aperture locally by \(\|h\|<1\) and
bound the bare potential from below outside a neighborhood of the
origin. An unregulated negative quartic scalar Hamiltonian would
have no ground state. The following uniform-background test uses
only that the bare potential near zero is quadratic.

For constant \(h\), the scalar vacuum energy per flavor and volume
is exact. Write \(\omega_p=\sqrt{p^2+m^2},\
y_p=p_i h_{ij}p_j,\ \int_p=\int d^3p/(2\pi)^3\). Then
\[
 V(h)=\frac{\operatorname{tr}h^2}{2\lambda}
       +\frac12\int_p(\sqrt{\omega_p^2+y_p}-\omega_p).
\]
This is the leading homogeneous saddle potential for a fluctuating
auxiliary field at large \(N\). For a rotational cutoff define
\(I_n=\int_p p^{2n}/\omega_p^{2n-1}\). Through fourth order,
\[
 V(h)=\left(\frac1{2\lambda}-\frac{I_2}{120}\right)\operatorname{tr}h^2
       +\frac{I_3}{420}\operatorname{tr}h^3
       -\frac{I_4}{1344}(\operatorname{tr}h^2)^2+O(\|h\|^5).
\]
The respective angular moments of \((\hat p h\hat p)^2\),
\((\hat p h\hat p)^3\) and \((\hat p h\hat p)^4\) are
\(2\operatorname{tr}h^2/15,\ 8\operatorname{tr}h^3/105\) and
\(4(\operatorname{tr}h^2)^2/105\). At vanishing quadratic cost
the nonderivative cubic lowers the energy along one sign of a
uniform shear. Einstein's flat-space intrinsic curvature potential
vanishes for every uniform spatial metric.

There is also a regulator-independent sign test at this tuning.
For \(0<|x|<1\),
\[
 \frac{\sqrt{1+x}+\sqrt{1-x}}2 < 1-\frac{x^2}{8}.
\]
All even powers starting with \(x^4\) in the binomial series have
negative coefficients. Apply this separately to every regulated
oscillator, with \(x=y_p/\omega_p^2\). If the bare quadratic term
cancels the vacuum Hessian in some direction, the average of
\(V(h), V(-h)\) is strictly below \(V(0)\) for sufficiently small
nonzero amplitude in that direction whenever a mode responds.
This works with arbitrary real signed form factors on the linear
vertex, including ones chosen to cancel the cubic, and with a
finite lattice mode sum. Thus this critical flat saddle cannot
be the true vacuum of this leading theory. A nonlinear microscopic
vertex or a positive bare fourth-order term changes the even-part
test; the original nonzero cubic would still have to cancel.

Binding itself is visible before criticality. For
\(\operatorname{tr}E^2=1\), the uniform traceless direction \(E\)
has subthreshold retarded susceptibility
\[
 \chi_E(z)=\int_p
 \frac{(p_iE_{ij}p_j)^2}{2\omega_p(4\omega_p^2-z^2)} .
\]
This follows from the vacuum-to-two-quanta matrix element of the
quadratic oscillator source. The leading inverse collective response
is \(\lambda^{-1}-\chi_E(z)\). For
\(\chi_E(0)<\lambda^{-1}<\chi_E(2m^-)\) there is one simple pole
at \(0<z<2m\), by strict monotonicity. This is a pole about the
uniform saddle; global vacuum stability at a chosen subcritical
coupling needs its own check. Its temporal coefficient
\(\partial_{z^2}\chi_E(0)=\int_p p^4/(240\omega_p^5)>0\) is
identical for all five shear directions. Even if extra interactions
stabilize a continuous transition, this full-rank temporal term
gives no local gauge constraints that remove the three additional
polarizations. In a derivative expansion with regular gradients
all five remain soft at the common critical mass. A conserved
source with only \(T_{xx}=T_{yy}\ne0\) for momentum along \(z\)
couples to the helicity-zero shear, while its transverse-traceless
projection vanishes.

There are large-\(N\) composite-graviton models whose action already
imposes vanishing total stress and reparametrization invariance.
After tuning they yield a massless pole and the Einstein cubic at
leading derivative order. Those microscopic hypotheses change both
the vacuum potential and the constraint count in this test.
[Carone, Erlich and Vaman](https://arxiv.org/abs/1610.08521) and
[Carone, Claringbold and Vaman](https://arxiv.org/abs/1710.09367)

The [many-body and collective-response check](scripts/tensor_massive_stress_pair.py)
verifies the transition in rational momenta. For \(m=1\) and radial
cutoff two the subthreshold pole is at \(1.5501652\) when the inverse
coupling is halfway between its two endpoint values. Direct vacuum
energy quadrature verifies the negative even part at criticality
also for a source with vanishing integrated cubic.

## 14. A gapped spin pair for the Cartan one-form and oriented plaquette energy

Let \(|s\rangle\) be the two-qubit singlet and
\(|t_i\rangle=(S_{1i}-S_{2i})|s\rangle\) the three orthonormal
Cartesian triplets, using dimensionless \(S_i=\sigma_i/2\). A
rotationally covariant positive Hamiltonian depending on three
real controls \(b_i\) is
\[
 H_0(b)=J\sum_i (|t_i\rangle-b_i|s\rangle)
                    (\langle t_i|-b_i\langle s|)
       =J[P_t+|b|^2P_s-b\cdot(S_1-S_2)] .
\]
This uses Heisenberg exchange with coefficient \(J(1-|b|^2)\),
a staggered spin field and a scalar offset \(J(3+|b|^2)/4\).
The Gram matrix of the three penalty vectors is \(I+bb^T\). The
exact spectrum is \(0,J,J,J(1+|b|^2)\) for \(J>0\). The normalized
ground is \(\psi_b=(|s\rangle+\sum b_i|t_i\rangle)/\sqrt{1+|b|^2}\).
Its first-spin density and polarization are
\[
 \rho_1=\frac{(I+b\cdot\sigma)^2}{2(1+|b|^2)}
        =I/2+m\cdot\sigma,\qquad m=\frac{b}{1+|b|^2}.
\]
The second spin has opposite polarization. The branch \(|b|<1\)
covers the open ball \(|m|<1/2\) with an invertible Jacobian.

Twist the first endpoint of the exchange and its field by \(g\in SU(2)\),
so that the ground is \(\psi(g,b)=(g\otimes I)\psi_b\).
The coefficients of \(\psi_b\) in the fixed singlet–triplet basis
are real, hence \(\langle\psi_b|d\psi_b\rangle=0\).
Writing \(g^\dagger dg=-i\sigma_i\omega^i/2\) gives the exact real-time
Berry term and its exterior derivative,
\[
 i\hbar\langle\psi|d\psi\rangle=\hbar m_i\omega^i,\qquad
 d(i\hbar\langle\psi|d\psi\rangle)=
 \hbar\,dm_i\wedge\omega^i-\tfrac{\hbar}{2}m_i
                 \epsilon^i{}_{jk}\omega^j\wedge\omega^k .
\]
This is the canonical cotangent form with body momentum \(\hbar m\)
and has rank six on the open branch. The two ends have equal flux
length, with opposite orientations after parallel transport. The
Hamiltonian and ground ray identify \(g\) with \(-g\); the displayed
spinor section is on the double cover. A link holonomy and its flux
are standard kinematic variables in discrete gravity. Here their
local symplectic form is measured by a two-spin ground family.
[Freidel and Speziale, *Twisted geometries*](https://arxiv.org/abs/1001.2748)

The same endpoint polarizations can enter a spatial curvature
energy. At a common base point take two independent polarized
endpoints \(A,B\) and a probe endpoint \(C\) in a third singlet, so
\(\rho_C=I/2\). Let a particle hop around two four-edge cycles that
share only their pinned starting site. At that site the three dimers
have their Hamiltonians \(H_0\); each virtual site costs \(\Delta I\)
on all spins. The hopping magnitude is \(t\). On both cycles the
probe transports the same four link matrices, with ordered product
\(U=u_0 I-iu\cdot\sigma\). On departure include the two ordinary
spin swaps \(P=\mathrm{SWAP}_{AC}\mathrm{SWAP}_{BC}\) on one cycle
and \(P^\dagger\) on the other. Reverse the sign of one closing
hopping on the second cycle. The two orientations of each process
are included by Hermiticity.

Eliminating the three internal sites on each cycle gives an exact
energy-dependent operator at the common base. For \(d=\Delta-E\)
away from the internal spectrum the endpoint entries of the inverse
open-chain matrix are \((d^2-t^2)/[d(d^2-2t^2)]\) on the diagonal
and \(t^2/[d(d^2-2t^2)]\) across it. A change of basis on the three
internal sites removes the link unitaries there. The base operator is
\[
 H_{\rm eff}(E)=H_{\rm base}
 -\frac{4t^2(d^2-t^2)}{d(d^2-2t^2)}I
 -\frac{t^4}{d(d^2-2t^2)}D(U),\qquad
 D(U)=U_C(P-P^\dagger)-(P-P^\dagger)U_C^\dagger .
\]
The orientation-even coefficient \(u_0\) cancels in \(D(U)\)
as an operator. In the unperturbed product ground the swap cycle
contracts to
\(\langle U_CP\rangle=\operatorname{tr}(\rho_A\rho_B U)/2\).
Consequently \(\langle D(U)\rangle
=\operatorname{Re}\operatorname{tr}([\rho_A,\rho_B]U)
=4(m_A\times m_B)\cdot u\).
The isolated lowest level, relative to the flat loop, therefore has
leading term \(-4t^4(m_A\times m_B)\cdot u/\Delta^3\).
For \(U=\exp(-iF\cdot\sigma/2)\) one has \(u=F/2+O(|F|^3)\).
This produces the oriented flux-cross-curvature numerator from
virtual spin transport at leading hopping order. The relative
minus sign and reversed swap ordering of the two paths are inputs.
At nonzero hopping the full ground Berry form can receive corrections.

The construction tests adiabatic transport when \(b,g\) vary. To
interpret it as the symplectic term of autonomous gravity, those
variables must themselves be dynamical with the requisite constraints.
Three independent link fluxes do not by themselves impose closure,
coframe matching across cells or Lorentzian simplicity. A real
compact connection supplies the spatial \(EE F\) numerator; the
proper-volume and lapse factors and the extrinsic-curvature term
of the real Lorentzian constraint require further dynamics. The
coefficient \(t^4/\Delta^3\) can be varied without changing the
isolated dimer Berry form. A finite positive-norm spin Hilbert
space also cannot carry nonzero self-adjoint generators of the
full Lorentz algebra: cyclically tracing
\([K_1,K_2]J_3=-iJ_3^2\) gives \(i\operatorname{tr}K_1^2
=-i\operatorname{tr}J_3^2\). The other generators follow by rotation.
Local time gauge, larger sectors or an infinite-dimensional limit
need an independent argument for boosts.

The [dimer and plaquette check](scripts/tensor_dimer_cartan_ring.py)
differentiates normalized ground eigenvectors and gives maximum
one- and two-form discrepancy \(4.1\times10^{-11}\). It also
diagonalizes the full 448-state two-cycle Hamiltonian with four
noncommuting transport steps. Halving the hopping twice reduces
the normalized curvature-coefficient error from \(0.01215\) to
\(0.00319\) to \(0.00081\), against the limiting signed coefficient
\(-0.16483\).

### Operator-valued link data in an autonomous finite-graph limit

The same coordinates also describe a single unconstrained dimer
state. Write its two-qubit amplitude as a two-by-two matrix acting
on the first endpoint of the singlet. On the open dense set of
full Schmidt rank, polar decomposition and a choice of ray phase
give \(g(I+b\cdot\sigma)/\sqrt{1+|b|^2}\) with \(|b|<1\);
the remaining sign of \(g\) disappears on rays. Schrödinger's
variational principle on this open subset of \(\mathbb{CP}^3\)
therefore gives the displayed compact Cartan form as an exact
state-space symplectic form. This interpretation does not require
an externally varied Hamiltonian. It also reveals a limitation of
inferring bond transport from the prepared state. Replacing a
single link \(g\) by \(-g\) preserves its density matrix on any
number of copies but flips the signed fundamental plaquette on
which it lies. The preceding virtual ring uses the bond unitaries
as microscopic operations.

A center-invariant curvature can be built from spin observables
alone. Define \(M_{ij}=-\langle\sigma_{1i}\sigma_{2j}\rangle\),
\(n=b/|b|\) and \(c=(1-|b|^2)/(1+|b|^2)\). Singlet contraction
gives \(M=R(g)[cI+(1-c)nn^T]\), continuously extended at \(b=0\).
Thus \(R(g)=M(M^TM)^{-1/2}\) where \(c>0\).
For the product \(R_\square\) of four adjoint links, with inverse
rotations on oppositely oriented edges,
\(-\epsilon_{ijk}(R_\square)_{jk}/2=\sin\theta\, n_{\square,i}\)
for signed plaquette angle \(\theta\). Its contraction with two
endpoint fluxes gives the same curvature numerator to first order
in \(\theta\). On any chart \(c\ge c_*>0\) the binomial series in
\(I-M^TM\) for the inverse square root and its first derivatives
converge uniformly. Truncation provides a local real polynomial
\(F\) of Pauli expectations approximating this Hamiltonian and
its first derivatives to any prescribed accuracy.

There is a finite-spin realization of the resulting real-time
flow for each polynomial degree and finite graph. Use \(K\) copies
of a dimer per link. For each monomial assign the factors on that
link to distinct copies and average uniformly over the assignments,
calling the resulting operator \(\widehat F_K\). For \(K\) at least
its degree this operator is Hermitian and has product-state
expectation \(F\) exactly. Take the microscopic Hamiltonian to
be \(K\widehat F_K\). It is supported on the same graph cells as
\(F\). The initial time derivative of every averaged one-copy
observable is exactly the \(\mathbb{CP}^3\) Hamiltonian derivative
at a product preparation. The commutator differentiates each
distinct factor once; products on the other copies factorize.

For completeness, choose Hermitian Pauli coordinates \(A_j\) and
let \(\bar A_j\) be their averages over copies at their respective
links. Work in time units \(\hbar=1\). Replacing the distinct-copy
average of a fixed-degree monomial by the ordered product of its
averages costs \(O(K^{-1})\) in operator norm, by counting tuples
with repeated indices. Apply this **after** commuting the
microscopic Hamiltonian with \(\bar A_j\), where the factor of \(K\)
has already canceled. The exact Heisenberg derivative is then
\(G_j(\bar A(t))+O(K^{-1})\), with \(G\) the polynomial vector
field for the product-state flow \(\dot x=G(x)\).
Set \(e=\sum_j\|(\bar A_j(t)-x_j(t))\psi_{\rm init}\|^2\).
Telescoping each ordered monomial with bounded operator prefixes
and scalar suffixes bounds its deviation on \(\psi_{\rm init}\)
by a constant times \(\sqrt e\). Consequently
\(d\sqrt e/dt\le C\sqrt e+C/K\) in the upper-derivative sense,
and the initial independent copies give \(e(0)=O(1/K)\).
For fixed times the root-mean-square error is \(O(e^{Ct}/\sqrt K)\).
The constants can depend on the graph, couplings and polynomial
degree; approximation to the exact adjoint curvature applies while
the target trajectory stays in the regular Schmidt chart.

The same script verifies adjoint link recovery to
\(1.1\times10^{-15}\). For an explicit quadratic polynomial of two
noncommuting Pauli expectations, exact symmetric-copy quantum
evolution gives local errors \(0.06871,0.03008,0.01410\) at time
\(0.65\) for \(K=4,8,16\), with exact initial derivatives. The
polynomial interaction and product preparation are choices. This
construction supplies autonomous compact-link evolution for the
chosen finite-time initial data. Ground-state selection, the
Lorentzian normal constraint and graph refinement remain separate
physical conditions.

## 15. Autonomous homogeneous packet flow on a curved Kasner trajectory

Consider the [gapped Lorentz packet](scripts/tensor_lorentz_packet_transport.py)
in its homogeneous diagonal sector. Take coordinate volume one, unit
lapse, zero shift, \(e_0=(1,0,0,0)\), spatial rods \(e_i=s_i\hat e_i\)
with \(s_i>0\), and connection links \(g_i=\exp(a b_iK_i)\), where
\(K_i=\sigma_i/2\) are the boost generators and \(a\) is the lattice
spacing. Use flat slow-coordinate inertia \(\mu>0\) per unit volume
in \(X=(s_1,s_2,s_3,b_1,b_2,b_3)\). The following is a stability result
for the classical rotor flow after restriction to its transported
band. The prescription for the physical band and the small value
of its inertia are inputs.

Write \(A_i=s_js_k\) for cyclic \(i,j,k\). The phase read by each
temporal packet has **exact** density \(-A_i\,db_i\) at finite
spacing: its link commutes with its derivative,
\(g_i^{-1}dg_i=aK_i\,db_i\), and the occupied weight is \(a^2\).
The temporal side port is the identity at \(\omega_0=0\).
Denote by \(V_a\) the sum of the three actual lowest spatial-port
levels divided by \(a^3\). On each compact regular chart, including
any fixed finite number of derivatives in \(X\),
\[
 V_a(X)=V(X)+O(a^2),\qquad V=\sum_{\rm cyclic}s_k b_i b_j .
\]
Indeed \(\log(g_i g_j g_i^{-1}g_j^{-1})\) has a rotation at order
\(a^2\) and a boost at order \(a^3\). The packet moment for
\((e_0,e_k)\) vanishes on boosts. The second power of the skew
generator in its own exponential has real expectation, and the
Gaussian packet is smooth to all orders needed here. The
coupling out of its reference is \(O(a^2)\) per cell against
gap \(a^{-4}\), so the level-repulsion correction is \(O(a^8)\)
per cell. These expansions are uniform after differentiation on
the chart.

One can use each spatial port together with its complex conjugate,
giving the two commuting Hamiltonians half weight. This leaves its
lowest energy unchanged and cancels its ground Berry form exactly.
The unpaired spatial ground also changes the limiting result only
at higher order. In the gauge with positive reference overlap its
orthogonal admixture is \(O(a^6)\) and the reference derivative is
\(O(a)\), with the same bounds after smooth parameter derivatives.
Its extra Berry form per unit volume is \(O(a^4)\). In either
version the classical band Lagrangian is
\[
 L_a=\tfrac{\mu}{2}|\dot X|^2+\theta_a(X)\dot X-V_a(X),\qquad
 \theta_a=-\sum_i A_i\,db_i+O(a^4).
\]
For conjugate-paired static ports the displayed remainder is zero.

**Limit of the actual second-order flow.** Define
\((F_a)_{mn}=\partial_m(\theta_a)_n-\partial_n(\theta_a)_m\).
For the limiting form its blocks are \(0,-J^T,J,0\), where
\(J_{ij}=\partial_{s_j} A_i\) has determinant \(2s_1s_2s_3\).
Thus \(F_a\) is uniformly invertible on a compact regular chart for
small \(a\). Set \(v_a=F_a^{-1}\nabla V_a\); the target flow has
\(\dot X=F^{-1}\nabla V\). For \(u=\dot X\) the exact finite-inertia
equation and a corrected trial velocity are
\[
 \mu\dot u=F_a u-\nabla V_a,\qquad
 W_a=v_a+\mu F_a^{-1}(Dv_a)v_a .
\]
The residual \(\mu(DW_a)W_a-F_a W_a+\nabla V_a\) is \(O(\mu^2)\).
For \(z=u-W_a\), skew symmetry of \(F_a\) therefore gives
\(d|z|/dt\le C|z|+C\mu\) in the upper-derivative sense. The
constant is independent of small \(a,\mu\) on the compact chart.
If the initial velocity differs from the limiting drift by
\(O(\mu+a^2)\), integration and Gronwall's inequality give
uniform coordinate **and velocity** errors \(O(\mu+a^2)\) on any
fixed interval whose limiting trajectory stays in the chart.
In particular one may take \(\mu=a\).

Uniformly bounded but unprepared initial velocities still give
the same coordinate bound for matching initial positions.
The preceding estimate bounds \(u\); integrating
\(u-v_a=\mu F_a^{-1}\dot u\) by parts bounds its time integral
by \(C\mu\), since the boundary term is \(\mu F_a^{-1}u\) and the
integrand in the remainder is \(\mu D(F_a^{-1})[u]u\).
A second Gronwall estimate followed by continuation in a tube around
the target path suffices. Rapid velocity oscillations may persist
for these preparations. The bounds assume smooth compact data and
do not extend through a vanishing scale factor.

The limiting equations give \(\dot s_i=b_i\) and
\(s_j\dot b_k+s_k\dot b_j=-b_jb_k\). They have the vacuum solution
\(s_i=t^{p_i}\), \(b_i=p_it^{p_i-1}\) with
\((p_1,p_2,p_3)=(-2,3,6)/7\). The two Kasner sums
\(\sum p_i=\sum p_i^2=1\) give \(V=0\); its Kretschmann scalar is
\(576/(343t^4)\). The [finite-spacing dynamics test](scripts/tensor_kasner_packet_flow.py)
integrates all twelve phase-space equations of the conjugate-paired
model on \(1\le t\le1.7\). It evaluates the Gaussian integrals and
the finite-gap lower eigenvalues at the evolving coordinates, and
checks them against the general Lorentz-packet routine. With
\(a=\mu=0.2,0.1,0.05\), maximum coordinate errors are
\(0.06865,0.02356,0.01289\); maximum velocity errors are
\(0.21707,0.12358,0.06766\).

This example follows autonomous motion in the six chosen coordinates.
Unit lapse was fixed, and initial data satisfying its vacuum
constraint were selected. The result leaves dynamical selection
of that constraint, the other Lorentz components, inhomogeneous
modes and their quantum refinement unproved.

## 16. Two local clocks and a physical plane wave in the Lorentz packet

Let the diagonal rods \(A,B,C>0\), along \(x,y,z\), depend on \(t,z\)
with periodic \(z\). The lapse is \(N(t,z)>0\), the shift is initially
zero, and the two transverse directions are Killing directions.
Retain the following connection components, with a prime denoting
\(\partial_z\):
\[
 \omega_x=b_1K_1+hJ_2,\qquad \omega_y=b_2K_2-kJ_1,\qquad
 \omega_z=b_3K_3,\qquad \omega_0=dK_3 .
\]
Here \(K_i=\sigma_i/2,\ J_i=-i\sigma_i/2\). The three additional
fields \(h,k,d\) are varied independently. Suppressing them from the
outset discards the spatial variation of the transverse rods.

The packet moment on the time links gives
\(-\sum_i A_i\dot b_i\) with \((A_1,A_2,A_3)=(BC,CA,AB)\).
Contracting the spatial plaquettes and the temporal side links with
their complementary rods gives the remaining Lagrangian density
\[
 -NV+N(Chk+A k'+B h')+d[BC h+CA k-(AB)'],\qquad
 V=C b_1b_2+B b_1b_3+A b_2b_3 .
\]
Only a periodic spatial derivative was discarded. For example the
rotation in \(F_{xy}\) is \((hk-b_1b_2)J_3\); the spatial energy
ports also read \(k'-b_2b_3\) and \(h'-b_3b_1\). The three auxiliary
equations imply \(d=N'/C,\ h=A'/C,\ k=B'/C\). In particular the
lapse-gradient boost follows from these moment contractions.

After a time integration by parts the canonical momenta are
\(P_A=C b_2+B b_3,\ P_B=C b_1+A b_3,\ P_C=B b_1+A b_2\).
This map is invertible for positive rods. The reduced lapse
generator and its proper-lapse derivative at fixed rods and momenta
are
\[
 H[N]=\int dz\left[NV+\frac{N A'B'+N'(AB)'}C\right],\qquad
 \frac{\delta H}{\delta N}
   =V+\frac{A'B'}C-\left(\frac{(AB)'}C\right)' .
\]
Varying \(P_i\) gives \(N b_i\). To see the sign in the two-clock
bracket directly, the spatial terms in \(\delta_A H[N]\) are
\(-N(B'/C)'-N'(B/C)'-N''B/C\), with \(A,B\) exchanged for the
other transverse derivative. The spatial term in \(\delta_C H[N]\)
is \(-[N A'B'+N'(AB)']/C^2\). In the antisymmetrized bracket all
terms proportional to \(NM\) cancel. Writing \(\alpha=NM'-MN'\),
the \(\alpha'\) term integrates by parts and gives
\[
 \{H[N],H[M]\}
 =\int dz\,\frac{\alpha}{C^2}
       (P_A A'+P_B B'-C P_C') .
\]
This is the generator of the longitudinal spatial shift with
\(\xi=q^{zz}\alpha=\alpha/C^2\). The minus derivative on \(P_C\)
is necessary: \(C\,dz\) is a one-form under the shift, while
\(A,B\) are scalars. The identity holds off shell in the continuum
sector.

There is an ordered-limit check from the physical link operators.
First restrict the independent canonical variables \((s,P)\),
\(s=(A,B,C)\), to a fixed set of Fourier modes and restrict to a
compact chart with positive rods. Pull back the temporal link
Berry forms and the Gaussian ground energies to the auxiliary
solution just found. Conjugate-pair the static ports as in §15,
so they contribute only their energies. The exact cell one-form
per unit volume is the sum of the pullbacks of
\(a^{-1}\operatorname{Im}\operatorname{tr}(g_i^{-1}dg_i\,
 e_j\widetilde e_k)\), where the rods in this trace are their
Hermitian Pauli matrices. Midpoint shared links give the continuum
form and its derivatives with \(O(a)\) error on this fixed chart.
Spatial and temporal-side plaquettes have the corresponding
curvatures at order \(a^2\); Gaussian ground energies and their
first variations reproduce \(H[N]\) to \(O(a)\). These estimates
follow by smooth Taylor expansion at fixed Fourier cutoff. Since
the limiting symplectic matrix on the canonical modes is invertible,
the measured Poisson matrix and its two-clock bracket converge to
their Fourier-restricted values. Sending the cutoff to infinity
next recovers the displayed continuum bracket for smooth data:
the finite canonical brackets pair orthogonal Fourier projections
of the two functional gradients, which converge in \(L^2\).

For a numerical test the [periodic link calculation](scripts/tensor_lorentz_plane_clock.py)
measures the full \(42\times42\) Berry matrix using
\(d(g^{-1}dg)=-(g^{-1}dg)\wedge(g^{-1}dg)\), varies the true
lowest levels under spatially varying lapses, and inverts the
measured matrix. With 24, 96 and 384 sites the brackets were
\(0.0044873,0.0164638,0.0195561\) against the continuum shift
\(0.0205718\). The corresponding directional lapse derivatives
were \(0.1511563,0.1685876,0.1703761\) against \(0.1707395\).
This calculation concerns reduced effective generators on a
common rotor coordinate space. At finite spacing the auxiliary
fields have been set to their continuum solutions; closure of
the uncompressed microscopic operators remains open.

**Nonlinear radiative degree of freedom.** Write \(U=AB\) and
\(\chi=\tfrac12\log(A/B)\). Eliminating \(b_i=\dot s_i/N\) at zero
shift gives the exact \(\chi\)-dependent part of the Lagrangian,
\(-CU\dot\chi^2/N+NU(\chi')^2/C\). Its equation
\(\partial_t(CU\dot\chi/N)=\partial_z(NU\chi'/C)\) has local
characteristic speed \(N/C\). On an areal patch \(U=t,\ N=C\),
\(\chi=\epsilon J_0(\ell t)\cos(\ell z)\) solves this massless
equation. The two constraints above determine the longitudinal rod,
\[
 \partial_t\log C=-\frac1{4t}+t[(\dot\chi)^2+(\chi')^2],
 \qquad \partial_z\log C=2t\dot\chi\,\chi' .
\]
Their compatibility follows from the wave equation, and the
standing wave makes the second right-hand side have zero spatial
mean. These are the polarized Gowdy data; in particular the
transverse wave is compatible with the nonlinear periodic
constraints and its stress changes \(C\). The one-dimensional
calculation does not test the second polarization or shifts out of
the symmetry sector.
[Polarized Gowdy benchmark](https://arxiv.org/abs/gr-qc/0305023)

### Measuring the two-clock commutator at finite cyclotron frequency

The two lapse energies from the Gaussian ports are real functions of the
same 42 Fourier coefficients. Their multiplication operators commute at equal
time. There is a two-dimensional quantum measurement of the spatial shift
if those coefficients admit a prepared lowest Landau band. Its relationship
to the packet calculation can be tested using its measured energies and Berry
form throughout a neighborhood of the sample.

At the sampled field let \(F\) be its measured Berry matrix and let
\(v_i=F^{-1}dH_i\) for \(i=N,M\). Their span is symplectic whenever the
two-clock bracket is nonzero. Restricting both \(F\) and the two energies to
the affine plane through these vectors preserves the full bracket at its
center, since both Hamiltonian vectors already belong to that plane.
Take orthonormal coordinates \(x,y\) there and write the measured two-form
as \(-b(x,y)dx\wedge dy\), with \(b_0=b(0,0)>0\). Exact Darboux coordinates
are \(q=\sqrt{b_0}x, p=b_0^{-1/2}\int_0^y b(x,s)ds\). Smoothly cut off
the two centered lapse energies outside a chart with positive rods and
\(b>0\). Denote these bounded symbols by \(f,g\).

Choose the planar magnetic Hamiltonian
\(H_0=[(-i\epsilon\partial_q-p)^2+(-i\epsilon\partial_p)^2]/(2\mu)\)
in these Darboux coordinates. Its vector potential \(p\,dq\) has the
measured curvature, and its flat mass metric is an extra choice. Let \(P_n\)
be its cyclotron levels, spaced by \(\epsilon\Omega\) with \(\Omega=1/\mu\). Here
\(\epsilon\) is the effective quantum of action per copy. In the coherent
ground state \(\psi\) centered at the sample, a lowest-band matrix element is
\[
 u_m(f)=\frac1{\sqrt{m!}}\int_{\mathbb C}\frac{d^2z}{\pi}
     e^{-|z|^2}z^m f(\sqrt{2\epsilon}\operatorname{Re}z,
                            \sqrt{2\epsilon}\operatorname{Im}z).
\]
Consequently the expectation of
\([P_0 f P_0,P_0 g P_0]/(i\epsilon)\) equals
\((2/\epsilon)\operatorname{Im}\sum_m\overline{u_m(f)}u_m(g)\).
For smooth compactly supported symbols this is
\(f_qg_p-f_pg_q+O(\epsilon)\) at the center. Indeed the linear Taylor
term gives \(u_1(f)=\sqrt{\epsilon/2}(f_q+if_p)+O(\epsilon^{3/2})\);
its quadratic term has only \(m=0,2\), and the Gaussian squared norm of
the Taylor remainder is \(O(\epsilon^3)\). For quadratic symbols the exact
correction is
\(\frac\epsilon2[(f_{qq}-f_{pp})g_{qp}-f_{qp}(g_{qq}-g_{pp})]\).
Cubic derivatives can also contribute at this order for the actual energies.
[Girvin and Jach's lowest-Landau-level projection](https://journals.aps.org/prb/abstract/10.1103/PhysRevB.29.5617)

The distinction can be observed in ordinary proper time. Let
\(f(t)=e^{iH_0t/\epsilon} f e^{-iH_0t/\epsilon}\) for the chosen free
cyclotron rotor. The antisymmetrized commutator response
\(\langle[f(t),g]-[g(t),f]\rangle/(2i\epsilon)\), averaged with a real
normalized window \(w\), is exactly
\[
 \frac2\epsilon\sum_{n\ge0}\operatorname{Re}\widehat w(n\Omega)\,
     \operatorname{Im}\langle f\psi,P_n g\psi\rangle .
\]
At equal time the terms sum to zero. The \(n=0\) term is the full projected
response. The sum of the other terms in absolute value after filtering is at
most
\[
 4\,\operatorname{Lip}(f)\operatorname{Lip}(g)
       \sup_{n\ge1}|\widehat w(n\Omega)|.
\]
To see this apply Cauchy–Schwarz over the mutually orthogonal \(P_n\),
subtract the symbols' central values and use the coherent position variance
\(\langle q^2+p^2\rangle=2\epsilon\). For a normalized Gaussian of time
width \(\tau\) the suppression is \(e^{-(\Omega\tau)^2/2}\). This bound
requires a prepared coherent vacuum and the specified free evolution during
the linear response. At a slowly changing background a measurement requires
\(\Omega^{-1}\ll\tau\ll T_{\rm slow}\). Isolation of the band under an
additional driving Hamiltonian requires a separate transition estimate.

One can remove the lapse-dependent plane choice for the tangent test. Freeze
the full measured \(F\) at the sample, assign a common Euclidean inertia
\(\mu\) to its 42 Fourier coordinates, and use the first jets of the two
actual lapse energies. An orthogonal decomposition of \(F\) gives 21
cyclotron planes with strengths \(b_j>0\). In a frame oriented to give
\(-b_j\,dx_j\wedge dy_j\), each plane contributes
\(c_j=(f_{x_j}g_{y_j}-f_{y_j}g_{x_j})/b_j\) to the bracket. Its affine
symbols acting on the coherent vacuum excite only the lowest and first
cyclotron levels, with opposite commutator weights. Thus the full
Gaussian-time response is exactly
\(\sum_j c_j[1-e^{-(b_j\tau/\mu)^2/2}]\) for *any* pair of first jets under
the same free rotor. At 384 sites \(0.493910\le b_j\le1.000029\). With
\(\tau\min_j b_j/\mu=0,1,4,8\) the response is \(0,0.00857054,0.01955176,
0.01955608\). This all-coordinate test freezes the Berry form and linearizes
the energies. The two-dimensional calculation below retains their field
dependence.

The calculation interpolates \(b\) from independent measured link derivatives
and integrates the original nonquadratic lapse energies in the resulting
coordinates. With 384 sites \(b_0=0.0619710\). At a coherent width
\(\sqrt{\epsilon/b_0}=0.008\), the raw response was zero to roundoff.
For \(\Omega\tau=1,4\) the responses were \(0.00769514,0.01955081\);
the lowest-band result was \(0.01955738\), the measured Poisson bracket
\(0.01955608\), and the continuum shift \(0.02057179\).
Halving the width reduced the projected discrepancy by a factor of four at
both tested mesh sizes. Quadrature and oscillator cutoff were increased
independently of the physical mesh. The controlled limits localize the probe
and isolate its band at fixed spatial mesh and Fourier cutoff before the
refinement limits above. This constructs a local two-clock quantum response.
An autonomous pin selecting this band and its metric for general lapse
families in all 42 coordinates remains to be derived.
[Numerical implementation](scripts/tensor_lorentz_landau_lapse.py)

### Cross polarization from the full Lorentz-packet response

Allow a non-diagonal transverse metric \(G=US\) of area \(U>0\),
\[
 S=\begin{pmatrix}e^P&e^P Q\\ e^P Q&e^{-P}+e^P Q^2\end{pmatrix},
 \qquad \det S=1 .
\]
Retain all 24 real rotation and boost components of the connection.
The continuum packet action is linear in their derivatives and
quadratic in their values. After integration by parts its
connection variation gives \(\epsilon_{IJKL}D_\omega(e^I\wedge e^J)=0\)
for every \(K,L\). Since internal dualization and the tetrad
are invertible, this sets the torsion to zero. Substitution gives
the shape part of the bulk Lagrangian,
\[
 L_S=-\frac{UC}{8N}\operatorname{tr}[(S^{-1}\dot S)^2]
      +\frac{UN}{8C}\operatorname{tr}[(S^{-1}S')^2] .
\]
For example the traceless part of the transverse mixed extrinsic
curvature in the time foliation is \(S^{-1}\dot S/(2N)\); the proper
four-volume and the packet's \(-1/2\) Einstein normalization give
the first coefficient. Foliating the spatial metric along \(z\)
gives \(S^{-1}S'/(2C)\) with the opposite sign in the action.
Pure area and base terms contain no shape derivatives since
\(\operatorname{tr}(S^{-1}dS)=0\).
Direct multiplication gives
\(\operatorname{tr}[(S^{-1}dS)^2]/2=dP^2+e^{2P}dQ^2\).
The relative gain and the target metric of curvature \(-1\)
therefore apply away from the diagonal-shape subspace as well.

An independent [Gaussian and connection test](scripts/tensor_lorentz_cross_wave.py)
measures the contraction on each generator from the signed slope
of the actual Gaussian overlap. It constructs the \(24\times24\)
connection Hessian \(H\) and the \(24\times4\) matrix \(B\)
coupling the connection to \(v=(\dot P,\dot Q,P',Q')\).
In these coordinates the bulk quadratic is
\(\tfrac12\omega^T H\omega+\omega^TBv\). The test solves for
\(\omega=-H^{-1}Bv\) before checking torsion or comparing with
the proposed shape coefficient. At
\((N,C,U,P,Q)=(1.17,0.86,1.31,0.47,-0.38)\)
the four measured diagonal coefficients of
\(-B^TH^{-1}B/2\) were
\((-0.24072650,-0.61625536,0.44555233,1.14060567)\).
The maximum discrepancy over all sixteen entries was
\(2.1\times10^{-10}\). With
\(v=(0.31,-0.42,0.19,0.74)\), the Jacobian determinant
\(\dot P Q'-P'\dot Q=0.3092\) establishes that the map has local
rank two in any nonsingular target coordinates. The recovered
connection had torsion residual \(5.1\times10^{-11}\).

A second test evaluates a complete periodic history in \(t,z\),
with independent smooth shape oscillations. It uses shared
spatial links, the time derivative of those links, temporal-side
holonomies and the Gaussian ports' true lowest levels. Here the
connection is obtained from the torsion equations checked above.
The history is an off-shell action test with matched endpoints,
so boundary derivatives integrate out. At \(16^2,32^2,64^2\)
time and space samples, the mean packet actions were
\(0.044760697,\ 0.047083236,\ 0.047743226\) against
\(0.047965192\) from the two-polarization metric.

There are also genuinely rank-two local-in-time vacuum solutions.
In the areal gauge of the preceding calculation, put
\(\phi=(P,Q)\) and use the displayed target metric for dot products.
The equations are
\(D_t\dot\phi+t^{-1}\dot\phi=D_z\phi'\).
The longitudinal constraints become
\[
 \partial_t\log C=-\frac1{4t}
           +\frac t4(|\dot\phi|^2+|\phi'|^2),\qquad
 \partial_z\log C=\frac t2\langle\dot\phi,\phi'\rangle .
\]
Metric compatibility gives
\(\partial_t(t\langle\dot\phi,\phi'\rangle)
=\tfrac t2\partial_z(|\dot\phi|^2+|\phi'|^2)\).
At any \(t_0>0\), prescribe \(P=P_*+p\sin z,\ Q=Q_*,\
\dot P=0,\ \dot Q=q\cos z\), with \(pq\ne0\). The longitudinal
momentum density vanishes initially while the coordinate Jacobian
is \(-pq\cos^2 z\). Smooth periodic data have a smooth local
solution by the local theory for semilinear wave equations, and
the compatibility identity keeps the spatial integral of the
momentum zero. It gives a periodic positive \(C\) and a rank-two
image on an open set. This establishes both polarizations for
the reduced continuum packet action. The tests do not prove
finite-mesh quantum propagation of these interacting modes.
[Berger and Moncrief's two-polarization Gowdy equations](https://arxiv.org/abs/gr-qc/9307032)

## 17. The closed spatial slice in the quantized polarized sector

Consider the continuum action obtained from the microscopic ports in
§16. Reduce the local constraints first, on an expanding patch where
the area \(U=AB\) is a good time coordinate. At zero shift the area
equation reads \(\partial_t(C\dot U/N)=\partial_z(NU'/C)\). Thus
\(U=t\) gives \(\partial_t(C/N)=0\); choose the spatial coordinate
and its period in conformal normalization so \(C=N\). Fix the
homogeneous transverse wave modulus before quantization and keep the
nonzero harmonics on the \(2\pi\) circle. Normalize the overall action
to positive wave energy, set \(\hbar=1\), use normalized spatial
integration \(dz/(2\pi)\), and write \(\phi=\sqrt2\,\chi\).
The canonically normalized action and longitudinal equations become
\[
 S_\phi=\tfrac12\int dt\,\langle t(\dot\phi^2-\phi'^2)\rangle,\qquad
 c' = D=\pi\phi',\qquad \dot c=-\tfrac1{4t}+H,\quad
 H=\tfrac12(\pi^2/t+t\phi'^2),\quad c=\log C,\quad \pi=t\dot\phi .
\]
These normalizations also follow by inserting the rods into §16.
The fixed homogeneous wave modulus and the overall sign convention
are additional choices. This is a quantization after symmetry and
constraint reduction.

**Quantum periodicity and finite excitation energy.** A single-valued
\(c\) requires \(\langle D\rangle_z=0\), the residual generator of
rigid spatial translations. Put \(\xi=\sqrt t\,\phi\),
\(\Pi_\xi=\dot\xi\). Its nonzero Fourier modes obey
\(\ddot\xi_n+(n^2+1/(4t^2))\xi_n=0\). Use the massless oscillator
complex structure on \((\xi,\Pi_\xi)\) at a reference \(t_0>0\).
For any finite time interval bounded away from zero the exact mode
solutions are \(\sqrt t\,J_0(|n|t),\sqrt t\,Y_0(|n|t)\). Their
negative-frequency mixing satisfies \(\beta_n=O(|n|^{-2})\). One
proof writes the interaction-picture evolution for the smooth
mass \(m^2(t)=1/(4t^2)\). Its mixing integral has coefficient
\(O(1/|n|)\) and oscillatory factor \(e^{2i|n|t}\). Integration by
parts gains another inverse power, since the remaining amplitude
and its first derivative are uniformly bounded on the interval.
Thus both the created number and \(\sum |n||\beta_n|^2\) are finite.
This unitary quantization of the polarized Gowdy model is established
in the literature. [Corichi, Cortez and Mena Marugán](https://arxiv.org/abs/gr-qc/0603006)

The translation charge is \(L=\sum_{n>0} n(N_n-N_{-n})\), up to
orientation. It commutes with the evolution since pairs are produced
at opposite momenta. On the positive space obtained by averaging
translations, a pair \((n,-n)\) survives whereas one traveling
quantum with momentum \(n\ne0\) does not. A finite cyclic average
of order \(M\) suffices on a free-energy band \(\sum |n|N_n<M\):
there \(L=0\bmod M\) forces \(L=0\). This only implements the
residual condition after the local constraints have been solved.

The same pair selection explains a useful refinement of the variable
choice. Compare local time-dependent real canonical coordinates
\((l(t)\xi,\,\Pi_\xi/l(t)+h(t)\xi)\) with positive \(l\), anchored
by \(l(t_0)=1,\ h(t_0)=0\). If \(l(t)\ne1\), the high-frequency
mixing has limiting magnitude \(|l-l^{-1}|/2\). The pair production
remains in the invariant sector, where the infinite product of
squeezed vacua also fails to define a unitary evolution in this
representation. If \(l=1\) but \(h(t)\ne0\), the extra mixing has
magnitude \(|h|/(2|n|)+O(|n|^{-2})\). The particle number is finite
but the free excitation energy diverges logarithmically. Thus finite
excitation energy selects \((\sqrt t\,\phi,\partial_t(\sqrt t\,\phi))\)
within this anchored class. At \(t_0=1,t=1.8\) the interval of
modes \(4096\le n<8192\) contributes \(1.91\times10^{-10}\) to the
canonical energy above vacuum and \(0.169836\) with \(h=0.7\);
the latter tends to \(h^2\log(2)/2\) per doubled interval.

**How finely the longitudinal metric can be read.** At finite Fourier
cutoff, symmetrize quadratic products and subtract their expectation
in the same evolving translation-invariant reference vacuum. The
field equations then imply \(\partial_t D=\partial_z H\), including
pair-creation matrix elements. A spatially constant subtraction in
\(\dot c\) is still a convention; differences between states at the
same time remove it. At \(t_0\) the pair with momenta \(\pm n\) adds
\(2|n|+1/(4|n|t_0^2)\) to the mean rate of \(c\) relative to the
vacuum. The local Fourier components of \(c\) carry momentum.
Translation-invariant readings include the average over the origin
of a squared smeared fluctuation.

Here is an exact vacuum fluctuation for a reference slice \(t=t_0\).
Define \(D_m=\langle e^{imz}D(z)\rangle_z\) and likewise \(c_m\).
For \(m\ne0\), \(D_m=-im c_m\). In the scaled variables,
\(D=\{\Pi_\xi,\xi'\}/2-(\xi^2)'/(4t)\).
For \(m>0\) the symmetric coefficient of the creation pair
\((n,m-n)\), with \(\ell=m-n,\ n\ell\ne0\), is
\[
 b_{n,\ell}=\tfrac14\big(\ell\sqrt{|n/\ell|}+n\sqrt{|\ell/n|}\big)
                  +\frac{im}{8t\sqrt{|n\ell|}} .
\]
The squared norm of \(D_m\Omega\) is \(2\sum_n|b_{n,m-n}|^2\).
The real part contributes \((m^3-m)/12\); the imaginary part uses
\(\sum_{n\ne0,m}1/|n(m-n)|=2(H_{m-1}+H_m)/m\), with \(H_j\)
the harmonic numbers and \(H_0=0\). Hence
\[
 \|c_m\Omega\|^2=
 \frac{m-m^{-1}}{12}+\frac{H_{m-1}+H_m}{16mt^2}.
\]
Different total momenta are orthogonal, and the negative harmonics
have the same vacuum power. For the nonconstant part of \(c\) a
smeared reading acts on this vacuum with finite norm exactly when
its smearing has Sobolev regularity \(H^{1/2}\). For a Gaussian
with Fourier factors \(e^{-\ell^2m^2/2}\), the variance is
asymptotic to \(1/(12\ell^2)\). At resolution \(0.01\) the direct
sum gives \(1.00266\) times that leading value. A pointwise metric
operator \(e^c\) is not established by these reconstruction
identities. The rate of \(c_m\) is more singular even for fixed \(m\):
for \(n+\ell=m\) and \(n\ell<0\), the creation coefficient of \(H_m\)
at the reference slice is
\[
 \frac{-(i/2t)(|n|+|\ell|)+1/(4t^2)}{4\sqrt{|n\ell|}}
          \ \longrightarrow\ -i/(4t).
\]
Thus its sharp-time vacuum variance grows as \(K/(4t^2)+o(K)\)
at Fourier cutoff \(K\). The finite-cutoff conservation identity
and the stated differences of mean rates do not assert strong
differentiability of \(c_m\Omega\) after cutoff removal.
[Mode propagation, periodic projection and metric tests](scripts/tensor_packet_gowdy_quantum.py)

### Does a clock filter preserve the physical quantum wave pair?

The order of two operations matters at finite quantum of action.
One can resolve all nonzero longitudinal momentum constraints by
defining the periodic primitive \(c' = D-\langle D\rangle_z\).
The remaining momentum mismatch is then uniform and equals the
single charge \(L=\langle D\rangle_z\). This gives an exact test
using just two traveling modes of momenta \(m,-m\).

On their classical phase space let \(l=m(|z_+|^2-|z_-|^2)\).
Use a Bargmann ground projection with quantum of action \(h>0\)
and write \(T_h(f)\) for the compression of multiplication by \(f\).
In number state \(n\) the distribution of \(|z|^2/h\) in this
compression is Gamma with shape \(n+1\) and scale one. Its first
two moments give the exact operators
\[
 T_h(l)=mh(N_+-N_-),\qquad
 T_h(l^2)=m^2h^2[(N_+-N_-)^2+N_++N_-+2].
\]
Thus a positive classical squared-charge reading, compressed after
the measurement, charges even the zero-momentum wave pairs. The
effect also occurs for the actual finite uniform-clock return
\(F_M\) of the previous construction. For a unit volume of equal
readings \(a^3 l\) and \(M t_0\sim a^{-7/4}\),
\[
 \sqrt a\,a^{-3}\langle T_h(F_M(a^3 l))\rangle
       \longrightarrow \langle T_h(l^2)\rangle/12 .
\]
The bound \(F_M(d)\le(Mt_0d)^2/12\) follows from
\(1-\cos y\le y^2/2\) in the two-reading sum, so the Gaussian
symbol integral admits dominated convergence. Relative to vacuum,
a balanced pair with \(N_+=N_-=1\) has a spurious unscaled energy
\(\sim m^2h^2/(6\sqrt a)\). A common vacuum subtraction cannot
retain this pair at fixed \(h\).

If the clock instead couples to the quantum generator
\(T_h(l)\) before its return is measured, the cost is
\(F_M(a^3T_h(l))\). It vanishes on every balanced number state at
every cutoff. The physical operation generating this charge in the
reduced sector is a rigid translation of the circle. For \(m=3\)
and \(h=0.1\) the scaled costs for \(0,1,3\) pairs in the other
order were \(0.0150,0.0300,0.0600\). This example establishes the
distinction at fixed \(h\); it does not assume that solving the
full microscopic constraints and quantizing commute.

There is a conditional extension to local noncommuting generators.
Suppose a common geometrical polarization \(P\) has been realized,
and each true port energy difference is compressed to the self-adjoint
\(\hat d_x=P d_x P\) on its range, with \(\|\hat d_x\|\le Ca\).
The pin-even coupling \((d_x+R d_x R)/2,\ R=2P-1\), restricts
exactly to \(\hat d_x\) there. A single uniform clock coupled to this
operator has failure operator \(F_M(\hat d_x)\) by spectral calculus.
The scalar bound \(d+F_M(d)/2\ge-O(T^{-2})\) becomes an operator
bound for each cell and can be summed without assuming that the
cells commute. The inequality
\[
 |\hat d_x|\le C\big[T^{-1}\sqrt{F_M(\hat d_x)}+aF_M(\hat d_x)\big]
\]
likewise bounds the norm of any real smeared charge **compressed to a
bounded-energy spectral window** by \(O(a^{1/4})\), if the combined
Hamiltonian bounds half the total failure cost as above. Apply
Cauchy–Schwarz to the sum of the individual expectations of \(\sqrt F\),
then take the supremum of the absolute expectation of the smeared
operator over unit vectors in the window. A common zero-charge state
has zero cost exactly. This extension requires an independently
realized polarization and local signed charge coupling on the same
geometry. Their general construction, and closure under inhomogeneous
refoliations at fixed \(h\), remain open.

## 18. Six off-shell clock brackets measured on a three-torus

Does the full inverse spatial metric enter the displacement generated by
two lapse perturbations of the Lorentz packets? This can be tested with
no spatial Killing symmetry. Fix one smooth periodic initial configuration
\((q_{ij},\pi^{ij})\) containing three axial and three oblique Fourier modes,
with all six components of each tensor available. The minimum eigenvalue
of \(q\) is approximately \(0.596\). The lower triangular coframes
\(e=\operatorname{chol}(q)\) at different points fail to commute, and the
four prescribed lapses produce shifts in all three directions. The
configuration is off shell, so the displacement has a nonzero generator.

The physical measurement uses the time-gauge reduction of §16. At each
initial field, prescribe the spatial rotation connection by
\(\partial_i e_j+\omega_i^{\rm rot}e_j=\Gamma^k{}_{ij}e_k\) (here the
internal vector \(e_j\) is a column). The spatial boost is
\(k_i{}^a=K_{ij}e^{ja}\), with
\[
 K_{ij}=\big[(q_{kl}\pi^{kl})q_{ij}
               -2q_{ik}\pi^{kl}q_{lj}\big]/\sqrt{\det q}.
\]
The time boost is \(e^{-1}dN\) in row-coframe matrix notation. Its rotation
preserves the triangular section as \(\dot q=2NK\). This prescription fixes
the continuum auxiliary solution on the set of varied data. For every
perturbation the program recomputes all shared spatial links, all three
spatial plaquettes, all three temporal-side loops, and the exact lower
Gaussian energy of each port. The two-column complex Gaussian integral
agrees with the eight-real-coordinate calculation in §16.

For cyclic \(i,j,k\) write \(A_i=-e_j e_k\) using the Hermitian spatial rod
matrices and \(\ell_i(v)=g_i^{-1}d_vg_i\). The measured one-form is
\(a^{-1}\sum_i\langle\operatorname{Im}\operatorname{tr}(\ell_i A_i)\rangle\),
where angle brackets are the spatial average. Its exterior derivative gives
an efficient way to apply the full matrix \(F\) to any tangent \(v\):
\[
 (Fv)(y)=\frac1a\sum_i\left\langle\operatorname{Im}\operatorname{tr}
 \left[\ell_i(v)d_yA_i-
 \ell_i(y)\big(d_v A_i+[\ell_i(v),A_i]\big)\right]\right\rangle .
\]
Forward differentiation produces \(d_vA_i,d_vg_i\). Reverse differentiation
returns every component of the displayed covector and each lapse-energy
gradient \(dH_\alpha\). Four independent linear solves give
\(dH_\alpha^{T}F^{-1}dH_\beta\). These solves have no input from the
continuum evolution equations. Finite differences of separately implemented
group overlaps check both the energy gradients and the two-form before its
inversion. The numerical comparison uses the independent shift generator
\[
 D[\xi]=\big\langle \pi^{ij}{\cal L}_\xi q_{ij}\big\rangle,\qquad
\xi^i=q^{ij}(N_\alpha\partial_jN_\beta-N_\beta\partial_jN_\alpha).
\]

There is an ordered-limit statement for this reduced experiment. Keep the
Fourier cutoff fixed and stay on a compact coefficient chart with \(q>0\).
Uniform Taylor expansion of the smooth midpoint links gives
\(g_i^{-1}\delta g_i=a\,\delta\omega_i+O(a^2)\). Each closed loop gives
its oriented connection curvature at order \(a^2\). The Gaussian energy
expansion in §14 then gives the spatial Palatini energy, including its
first derivatives, with \(O(a)\) error per unit volume. The limiting
temporal term is \(-\sum_i(\det e)e^{ia}\delta k_i^a\). After subtracting
an exact differential, this is \(k_i^a\delta[(\det e)e^{ia}]
=\pi^{ij}\delta q_{ij}\) for the symmetric \(K\) above. Hence the finite
Galerkin Berry form tends to its invertible canonical matrix. Eliminating
the prescribed torsion-free auxiliary connection in the limiting
plaquettes gives
\[
 H[N]=\left\langle\frac{N}{V}
  [(\operatorname{tr}q\pi)^2-2\operatorname{tr}(q\pi q\pi)]
  +\frac{NV}{2}\,{}^{(3)}R\right\rangle,\qquad V=\sqrt{\det(q_{ij})}
\]
where the traces use the spatial metric matrix \(q_{ij}\). Periodicity
removes the spatial boundary term. Ordinary finite-matrix inversion
therefore gives the Galerkin canonical brackets with \(O(a)\) error at
each fixed cutoff. Increasing that cutoff next converges for smooth data
and lapses because the projected functional gradients converge in \(L^2\).
This argument uses the connection restriction at the outset. The experiment
below computes the finite-spacing matrices directly from the links.

| Link spacing \(a\) | Independent real Fourier-collocation coordinates | Relative error of all six brackets |
|---|---:|---:|
| \(2\pi/7\), every physical vertex | 4,116 | 79.860% |
| \(2\pi/48\) | 6,144 | 9.063% |
| \(2\pi/96\) | 6,144 | 4.548% |
| \(2\pi/192\) | 6,144 and 20,736 | 2.281% |
| \(2\pi/384\) | 20,736 | 1.143% |
| \(2\pi/768\) | 20,736 | 0.572% |

At the finest spacing the measured vector was
\((0.019563,-0.020858,-0.001624,-0.045005,-0.017362,0.022975)\).
The shift generator gives
\((0.019336,-0.020848,-0.001678,-0.044799,-0.017215,0.022993)\).
The relative errors use the Euclidean norm of the six-vector. Replacing
the inverse metric in the benchmark by the identity changes it by 19.43%.
Dropping just its off-diagonal entries changes it by 15.04%. For these
data the first-order finite-spacing extrapolation from the two finest
measurements differs from the continuum shift by \(7.3\times10^{-5}\)
in relative norm.

The finer spatial cell sizes describe the separations of the points on
each physical holonomy. Smooth periodic volume averages and off-grid link
values use Fourier interpolation on \(8^3\) or \(12^3\) collocation nodes.
On the coarse \(7^3\) all-vertex lattice the poorly resolved shift required
219–223 preconditioned GMRES iterations per lapse. The finest smooth-field
calculation took five iterations per lapse at relative tolerance \(10^{-9}\).
At \(a=2\pi/192\) the two resolutions give all six measured brackets
within \(5\times10^{-6}\) componentwise. An independent six-direction test
also reads all six Gaussian levels on every site of a \(12^3\) lattice,
then refines the link spacing with separate quadrature. The full kinetic
matrix inversion concerns classical variations of reduced expectations at
this one initial field. Deriving the auxiliary connection and the quantum
constraint surface autonomously, and proving an operator algebra for
arbitrary states and lapses, remain open.
[Full three-dimensional inverse](scripts/tensor_lorentz_three_clock_inverse.py)
and [independent finite-difference calculation](scripts/tensor_lorentz_three_clock.py).

## 19. Fixed-copy quantum fluctuations of the nine packet grounds

Take a spatial torus of volume one. Each cell of side \(a\) has three
transported time pins, three temporal-side ground lines, and three spatial
plaquette ground lines. Keep one copy. Put \(t=\sqrt a\), so the active flag
probability is \(a^2=t^4\) and the number of cells is \(t^{-6}\). Around a
smooth base coframe \(e_*\) and bounded base connection \(\omega_*\), use
\(e=e_*+t h,\ \omega_i=\omega_{*,i}+\beta_i/t\) for bounded fluctuation
labels. The actual transport exponent \(a\omega_i=a\omega_{*,i}+t\beta_i\)
remains small.

For one bare pin let \(f\) be its base active Gaussian at \(t=0\).
Its active state is \(f_x(t)=f+t h_x+O(t^2)\) in Hilbert norm, where \(x\)
labels the joint fluctuation and \(h_x\) is linear in it. The transported
pins include the derivative of the group action in \(h_x\). All three
Hilbert derivatives through order three are bounded on bounded sets of
labels: they are polynomials times Gaussians with uniformly positive
precision. The common \(a\omega_*\) first enters at order \(t^2\).
The bare tagged overlap is exactly
\[
 c_t(x,y)=1+t^4\big(\langle f_x(t),f_y(t)\rangle-1\big).
\]
Calibrate the phase of each cell state by its overlap with the base state.
Then the one-pin logarithm satisfies
\[
 \log c_t(x,y)-i\arg c_t(0,y)+i\arg c_t(0,x)
 =t^6\left[\langle h_x,h_y\rangle
      -\tfrac12\|h_x\|^2-\tfrac12\|h_y\|^2\right]+O(t^7).
\]
Indeed normalization fixes the real part of the second derivative along
each ray. The first-order active phase and the imaginary single-ray second
derivatives cancel in the calibrated expression. The square of the
logarithm's \(O(t^5)\) increment first enters at order \(t^{10}\).
Dilution retains the entire active derivative \(h_x\), including its
component along \(if\), because this phase is relative to the inert flag.

The actual signed energy ground in each of the six static ports may be
used in place of its bare tagged line. If \(c\) is the tagged unitary
return, then \(|c|\ge1-2a^2\); the off-diagonal port matrix element is at
most \(1\), whereas the gap is \(a^{-4}+O(a)\). The normalized true ground
therefore differs in norm by \(O(a^4)\) after fixing its phase against
the bare line. All \(O(a^{-3})\) such replacements together cost \(O(a)\)
in product norm. This estimate is uniform in the spatial and side holonomies.
Multiplying the calibrated returns and summing the \(O(t^7)\) remainder
gives the fixed-copy limit
\[
 {\cal K}(x,y)=
 \exp\!\left({\cal G}(x,y)-\tfrac12{\cal G}(x,x)-\tfrac12{\cal G}(y,y)\right),
 \qquad
 {\cal G}(x,y)=\int d^3z\sum_{\rm nine\ pins}\langle h_x(z),h_y(z)\rangle .
\]
The accumulated local error is \(O(\sqrt a)\), in addition to the spatial
Riemann-sum error. The formula applies on every bounded smooth
finite-Fourier family in a common regular chart; uniform \(C^1\) bounds
also control midpoint sampling of the smooth labels. It is the normalized
Fock coherent-state kernel of the displayed tangent map. Fixed additional
copies multiply \({\cal G}\) by their number.

The covariance can be read from the original eight real Gaussian
coordinates. Let \(Q,P\) denote its center and modulation covector, and let
\(A\) be infinitesimal real left multiplication for the time-link boost
(\(A=0\) on each static pin). At \(Y=Q+Z\), the base probability has
\(\mathbb E[ZZ^T]=I/2\). The ratio of the active derivative to the base
Gaussian is
\[
 Z\cdot(\delta Q+AQ)+Z^T A Z
       +i(\delta P-A^TP)\cdot(Q+Z).
\]
At the flat unit rods, zero base boost and unit lapse, write \(h,\beta\) as
real three-by-three matrices, one row per rod or boost. Gaussian integration
over all nine pins gives
\[
 \begin{split}
 {\cal G}((h,\beta),(h,\beta))
    &=5\|h\|_F^2+\tfrac32\|\beta\|_F^2+\sum_i\beta_{ii}^2,\\
 2\operatorname{Im}{\cal G}((h,0),(0,\beta))
    &= \beta:\big((\operatorname{tr}h)I-h^T\big).
 \end{split}
\]
The real coframe-boost term vanishes. Each rod appears twice in the
transported pins, twice in the side pins and once in the spatial pins.
For boost \(i\), the Gaussian center and momentum contribute
\(\|\beta_i\|^2/2\), the changed precision contributes \(\|\beta_i\|^2\),
and the relative flag phase contributes \(\beta_{ii}^2\).
For a symmetric coframe and boost, the covariance symplectic eigenvalues
are \(5/(2\sqrt2)\) for the trace, \(5/\sqrt2\) for the two diagonal
shears and \(\sqrt{15/2}\) for the three off-diagonal shears. All exceed
the minimum \(1/2\). The coherent states are pure on their full Fock
space; restriction to the geometry Weyl algebra gives excess noise.
A compatible least-noise polarization would require a further physical
selection.

The normalization of this limit does not bound the physical constraint.
For example, take homogeneous diagonal \(\beta\) on the unit rods and
unit lapse. The \(ij\) holonomy starts with
\(t^2[\beta_i K_i,\beta_j K_j]\). Evaluating the true spatial port energy
gives
\[
  aH_a\longrightarrow\beta_1\beta_2+\beta_2\beta_3+\beta_3\beta_1 .
\]
At \(a=1/256\), the measured values were \(+3.003889\) for \((1,1,1)\)
and \(-1.001296\) for \((1,-1,0)\). A common constant subtraction cannot
give a bounded unscaled lapse energy in both families. Scaling proper time
by \(a\) retains the leading ultralocal boost energy. At this order the
symbols depend only on commuting boost labels at each point and have
vanishing mutual Poisson brackets. If the homogeneous quadratic symbol is
quantized as multiplication in a regular Gaussian boost representation, its
zero cone has measure zero and it has no normalizable exact zero state.
That last statement is conditional on the multiplication realization.
The measured diagonal ground energies alone do not fix a quantum
constraint operator.

For generic mixed coframes and boosts the actual nine-ground overlap at
\(512^3\) homogeneous cells was \(0.60023043+0.00209346i\), compared with
\(0.60012649+0.00225040i\) from the limiting kernel. Homogeneity allows
the exact product by exponentiation of a single cell return.
[Original Gaussian and port eigenvector calculation](scripts/tensor_lorentz_fixed_copy_kernel.py)

## 20. Resonant conversion of a counterpropagating quantum pair

Two counterpropagating \(+\) quanta and two counterpropagating
\(\times\) quanta at the same wave number have equal free energy and zero
total momentum. A quartic interaction between these states survives rigid
translation averaging and acts inside a single instantaneous free-energy
eigenspace. This permits a quantum interaction test beyond the TT Hessian.

Use the areal slice \(U=t=1,\ N=C\) of §16, normalized spatial average,
and the Hamiltonian sign giving positive wave energy. Write the transverse
shape as \(G=\exp(y_+E_++y_\times E_\times)\) with unit-Frobenius,
traceless \(2\times2\) polarization matrices and canonical momentum \(P\).
Set \(M_{ab}=\operatorname{tr}(G^{-1}\partial_aG\,G^{-1}\partial_bG)\).
The continuum shape Hamiltonian on this slice is
\[
 H=\left\langle 2P^TM^{-1}P+\tfrac18 y'^T M y'\right\rangle .
\]
In these target normal coordinates \(M_\parallel=1\) and
\(M_\perp=[\sinh(r/\sqrt2)/(r/\sqrt2)]^2\), \(r=|y|\). This follows
by diagonalizing \(y_+E_++y_\times E_\times\) and differentiating its
exponential. The pure shape cubic vanishes and the quartic term is
\[
 H_4=\left\langle-\tfrac13(y_+P_\times-y_\times P_+)^2
                 +\tfrac1{48}(y_+y'_\times-y_\times y'_+)^2\right\rangle .
\]
For each traveling oscillator \(k=\pm1\), the coordinate coefficient
of an annihilator is \(c=\sqrt{2\hbar/|k|}\) and its momentum coefficient
is \(-id,\ d=\sqrt{\hbar |k|/8}\). Creators have the conjugate coefficients.
For the incoming \(+\) pair and outgoing \(\times\) pair, each mixed
coordinate-momentum wedge supplies \(2icd=i\hbar\). The coordinate-gradient
wedge supplies \(-ic^2(k_{\rm in}+k_{\rm out})\) and vanishes for
opposite wave numbers. Multiplication gives
\[
 \langle 1_{\times,+1}1_{\times,-1}|
       \widehat H_4|1_{+,+1}1_{+,-1}\rangle
         =\tfrac43\hbar^2+\tfrac23\hbar^2=2\hbar^2 .
\]
All four oscillator labels differ. Changing Wick to symmetric ordering or
compressing a quartic multiplication symbol in a flat Gaussian band adds
only lower-degree terms, whose matrix element in this channel is zero.

With the homogeneous wave modulus fixed, these waves generate the entire
first nonvacuum translation-neutral free shell. Its four states are
\((++,+\times,\times+, \times\times)\), with the first label at \(+1\).
The same wedge calculation gives the normal-ordered block
\[
 \hbar^2\begin{pmatrix}
 0&0&0&2\\ 0&0&-2&0\\ 0&-2&0&0\\ 2&0&0&0
 \end{pmatrix}.
\]
Its eigenvalues are \(-2\hbar^2,-2\hbar^2,2\hbar^2,2\hbar^2\).
For Gaussian orderings that preserve translations and target \(O(2)\),
the induced quadratic contractions give a common diagonal shift on this
shell: the number of quanta at each wave number is fixed, and a one-body
operator commuting with all target rotations and reflections is scalar
on its polarization pair. Thus the quartic level splitting
\(4\hbar^2\) is independent of that shift. It is an instantaneous
perturbative splitting at \(t=1\); areal-time evolution has explicit
time dependence.

The finite-mesh test uses \(q=\operatorname{diag}(G,1)\) and chooses the
transverse \(\pi\) from \(\pi:\partial_a G=P_a,\ \pi:G=0\).
It evaluates the three spatial and three temporal-side **true lower
energies**, with the torsion-free auxiliary data of §18. Phase integration
of mixed differences picks out the two specified annihilators and two
creators. At \(a=2\pi/(32,64,128)\) the measured coefficients in units of
\(\hbar^2\) were \(1.996717,\ 1.999378,\ 1.999860\). At the finest
spacing the kinetic and spatial terms were \(1.334334,\ 0.665526\).
An independent polarization of all ten entries of the Hermitian
four-state block gave operator-norm discrepancies from the displayed
matrix of \(0.03850,\ 0.00962,\ 0.00239\) at 64, 128 and 256 cells.
The constant-unit longitudinal rod used for this port readout extracts
the shape term. In the continuum areal gauge the equality \(N=C\)
cancels the longitudinal conformal factor from that term. Longitudinal
constraint reconstruction on each finite mesh is an additional problem.

One can also compress the **complete** finite-spacing energy in a specified
common oscillator band. For width \(\rho\), take four independent complex
Gaussian variables with measure \(e^{-|w|^2}d^2w/\pi\), and set the real
canonical data to \(v=2\rho\operatorname{Re}\sum_j w_j V_j\), where the
\(V_j\) are the two incoming and two outgoing traveling-wave insertions
above at \(\hbar=1\). The actual Berezin matrix element is
\(\mathbb E[\prod_j\overline w_j\,H_a(v)]\). Its leading term is
\(2\rho^4\) in the spatial continuum. Dividing by \(\rho^4\) gives the
following finite-width readouts.

| Width | \(a=2\pi/32\), real part | \(a=2\pi/128\), real part | Continuum |
|---:|---:|---:|---:|
| 0.08 | 1.974572 | 1.978592 | 1.978782 |
| 0.04 | 1.990901 | 1.994258 | 1.994409 |

The finite-width refinement limit can be justified directly. Write \(R\)
for the norm of the four oscillator labels. At fixed width and wave number
the smooth coframe, its inverse, and the auxiliary connection and finitely
many spatial derivatives are bounded by a polynomial in \(R\) times
\(e^{C R}\). On \(R\le c\log(1/a)\) choose \(c\) small enough that each
link exponent is bounded. The closed loops then differ from the identity
by \(O(a^2\,\mathrm{poly}(R)e^{C'R})\). The first derivative of the
transported Gaussian return obeys the same type of bound, so the energy
density has an integrable Gaussian majorant on this region. Everywhere
the tagged diagonal energy is bounded by \(2a\) and the true-ground
mixing changes it by \(O(a^4)\) per port. The Gaussian tail beyond
\(c\log(1/a)\) therefore dominates even the global \(O(a^{-2})\)
density bound. These estimates give convergence at fixed width for the
four-mode integral with exact periodic sampling. The computation uses
11 spatial quadrature nodes and positive radial and angular Gaussian
quadratures.

There is also a three-wave check in the linear metric chart \(q=I+h\).
For \(k=(1,0,0),(0,1,0),(-1,-1,0)\) with \(+,\times,\times\)
polarizations, the measured vacuum-to-three coefficient at \(a=2\pi/256\)
was \(-0.840923+0.009277i\) in units of \(\hbar^{3/2}\). The continuum
coefficient \(-2^{-1/4}\) has kinetic part \(-1.138198\) and curvature
part \(+0.297302\). The forward plaquette's imaginary part halves under
refinement. This neutral triple has positive excitation energy. At fixed
homogeneous clock momentum, the quadratic global time constraint has
disjoint zero-energy sheets for the vacuum and triple, so the undressed
cubic cannot induce this transition inside their common shell. A real
resonant one-to-two graviton triple with nonzero momenta must instead be
collinear. Transversality kills all momentum-polarization contractions
there, and the trace of a product of three traceless symmetric transverse
\(2\times2\) polarizations vanishes.

The quartet is an equal-time matrix element of the symmetry-reduced
Hamiltonian. It uses the prescribed physical oscillator identification across
meshes and the classical connection reduction. Establishing this interacting
band inside one microscopic Hilbert space, controlling unrestricted
wave numbers and extracting the full four-dimensional scattering operator
would require further results.
[Port vertices and nonlinear coherent integrals](scripts/tensor_lorentz_quantum_vertices.py)

## 21. Which time metric does a spatially varying quantum clock select?

**Six independent local measurements.** Use the reduced torsion-free
curvature ports at zero momentum. Their positive-wave spatial potential is
\(V[N]=-\langle N v\,{}^{(3)}R/2\rangle\), \(v=\sqrt{\det q}\).
Take ordinary proper lapses, a local quadratic kinetic generator at each
site, and mutually commuting kinetic generators at different sites.
Let \({\cal K}\) denote the Hessian of its principal symbol with respect
to \(\pi\), acting from a symmetric covector to a symmetric strain.
No homogeneous boost energies are used below.
For a coordinate multiplication \(f\), the exact quantum observable
\[
  {\cal X}f=\frac{[[\widehat H[N],\widehat H[M]],f]}{\hbar^2}
\]
is differentiation of \(f\) along
\({\cal K}(M\,dV[N]-N\,dV[M])\) at that site. This follows by applying
the second-order kinetic differential expression twice with multiplication
operators. Its lower-order ordering terms and the half-divergence of the
first-order commutator drop out of this final measurement. The result
holds at finite \(\hbar\) on a common smooth test domain. Weak closure only
on solutions would be a different hypothesis: \(f\) can take a state
outside a constraint kernel.

At the observation point choose \(N=1\) and a second lapse perturbation
with \(M=dM=0,\ \nabla_i\nabla_j M=S_{ij}\). Positive lapses \(1+\epsilon M\)
implement the same differential test. Variation of the independently read
spatial curvature gives the covector
\[
 W(S)=-dV[M]=\tfrac v2
 \left[q^{-1}S q^{-1}-q^{-1}\operatorname{tr}(q^{-1}S)\right].
\]
All six symmetric \(S\) are available. The prescribed spatial displacement
with \(\xi=q^{-1}(N\,dM-M\,dN)\) has \(\xi=0\) here and
\({\cal L}_\xi q=2S\). Thus \({\cal K}W(S)=2S\) directly determines
\[
 {\cal K}(\pi)=v^{-1}\big[4q\pi q-2\operatorname{tr}(q\pi)q\big].
\]
It has one negative and five positive eigenvalues. Even if the inverse
metric in the displacement is replaced by an unknown positive symmetric
tensor \(C\), this test fixes its conformal class. In an orthonormal frame
\({\cal L}_\xi q=SC+CS\). The two maps \(S\mapsto SC+CS\) and \(W^{-1}\)
are symmetric; symmetry of their product \({\cal K}\) requires them to
commute. The trace line is a simple eigenspace of \(W^{-1}\); its image
under the other map is \(2C\). Hence \(C=\beta q^{-1}\).
For a gain depending locally only on \(q\), the first-derivative lapse
test also forces \(\beta\) to be constant on the connected branch.
Writing \(\alpha=N\,dM-M\,dN\), the actual flow on the metric is
\(2\beta\nabla_{(i}\alpha_{j)}\), whereas the proposed Lie derivative
contains the additional \(2\alpha_{(i}\partial_{j)}\beta\). Lapse
gradients and spatial metric jets may be varied independently.

In the equal-rate Markov family of the four-spin construction, write
\(\sigma=\pm1\) for the relative sign and \(m\) for the multiplicity of
the volume mark. For the flat-normalized shape clock this family gives
the proper kinetic symbol
\(v^{-1}[2\operatorname{tr}P^2+\sigma(3/2m)p_\tau^2]\),
\(\tau=\log v\). Taking \(f=\log v\) in the Hessian measurement gives
\[
 {\cal X}\log v=-\frac{2\sigma}{m}\operatorname{tr}(q^{-1}S).
\]
For \(S>0\) the required Lie derivative is strictly positive everywhere
on the positive metric cone. The relative negative clock and \(m=2\)
are determined even for finite-width wavefunctions, once the common
shape time unit is chosen. Reversing the sign of every \(\widehat H[N]\)
leaves the commutators unchanged, so they cannot select an absolute
future direction. An ultralocal ordering potential also cancels from
this site-first two-lapse test.

Numerically, six sine/cosine lapse Hessians probed the original Gaussian
curvature ports on §18's spatially inhomogeneous, nondiagonal metric.
The relative error of the six measured columns of \(W\) fell from
\(0.008234\) at \(a=2\pi/48\) to \(0.000907\) at \(2\pi/384\).
At the finest spacing the operator norm of
\({\cal K}W_{\rm measured}/2-I\) was \(0.0020\) for the signed shape
clock, \(0.1479\) for the rod-return shape metric with the correct volume
sign, \(2.1757\) for positive volume and \(1.0871\) for a single negative
volume mark. A separate finite-width test used independent Gaussian
log-volume and shear parameters on a smooth family of curved data, with
widths \(0.32,0.39\). Its signed log-volume signal was \(3.230617\)
against \(3.230720\); reversing volume gave \(-3.230617\). This latter
quadrature samples the two-parameter family. In a higher-dimensional
site Hilbert space one may approximate it with normalizable states
localized conditionally in the remaining directions.
[Direct curved-port and width tests](scripts/tensor_packet_clock_orientation.py)

**A quantum obstruction when Fourier projection comes first.** The
commuting-site premise above matters even on a fixed smooth lapse. Choose
the canonical *Fourier coefficients* as variables, integrate continuum
products exactly, retain \(|k|\le L\) on a circle of normalized volume,
and Weyl quantize in these coefficients. The volume kinetic symbol is
\(T[N]=c\langle N e^{-\tau}p^2\rangle,\ c=-3/4\). For \(p=p_\tau\)
let \(D_L(x-y)=\sum_{|k|\le L}e^{ik(x-y)}\) denote the canonical projection
kernel. The Weyl symbol of \([\widehat T[N],\widehat T[M]]/(i\hbar)\)
exceeds its classical Poisson bracket by the signed term
\[
 -\frac{\hbar^2 c^2}{2}\iint N(x)M(y)e^{-\tau(x)-\tau(y)}
        [p(x)-p(y)]D_L(x-y)^3\,dx\,dy .
\]
All integrals here use normalized volume. The formula is exact: the
third Moyal derivative pairs two position derivatives and one momentum
derivative against two momentum derivatives and one position derivative.
The three Fourier contractions give \(D_L^3\). Higher odd terms vanish
because each symbol is only quadratic in momenta. For the full
block-diagonal clock the subsequent commutator with a volume coordinate
removes all shape contributions to this correction: the mixed
momentum Hessian vanishes and the volume momentum Hessian depends only
on \(\tau\). A multiplication curvature potential cannot supply a third
Moyal term against a quadratic kinetic symbol.

Take \(f=\sqrt2\cos(nz)\), \(1\le n\le L\), \(N=1,\ M=1+\alpha f\)
and measure the double commutator on \(\tau_f=\langle f\tau\rangle\).
Its residual after subtracting the Weyl-ordered classical double bracket
is now a multiplication operator. At \(\tau=0\) it equals
\[
 \frac{\hbar^2 c^2\alpha}{2}
       [\widehat{D_L^3}(0)-\widehat{D_L^3}(n)]
 =\frac{\hbar^2 c^2\alpha n^2}{2}.
\]
Indeed the number of triples with sum \(r\), \(|r|\le L\), is
\(3L^2+3L+1-r^2\). On a three-dimensional cube cutoff with the same
external lapse the result gains a factor \((3L^2+3L+1)^2\) from the two
transverse directions. An ultralocal scalar potential counterterm
\(\hbar^2\langle N u(q)\rangle\) cannot cancel this constant-metric
test. Its mixed commutator contains a single \(D_L\), whose multipliers
at \(0\) and \(n\) agree.

The residual also has a nonzero matrix element on normalizable finite-mode
Gaussian wavefunctions. If \(\tau\) has stationary covariance \(C_L(s)\),
the one-dimensional expectation is
\[
 \frac{\hbar^2 c^2\alpha}{2}\int D_L(s)^3[1-\cos(ns)]
                               e^{C_L(0)+C_L(s)}\,ds .
\]
For rapidly decreasing positive mode variances it tends to
\(\hbar^2c^2\alpha n^2 e^{2C(0)}/2\). This follows by convolving the
smooth even weight's Fourier series with the displayed quadratic
triple count. Its omitted tails vanish for a uniformly smooth covariance.
With \(\hbar=1,\ \alpha=0.17,\ n=2\), the finite-width value at \(L=12\)
was \(0.279661926\). An independent differential-operator check composes
the Weyl quadratics directly on exponentials. At \(\hbar=1.3\) it gives
the constant-metric residual \(0.32321250\) for every tested cutoff.
With site products taken first, the projection kernel on its nodes
is a Kronecker delta and \(p(x)-p(y)\) vanishes on its support. Thus
the sign selection has an exact site-local implementation, while this
specific Fourier-first quantization introduces a quantum term visible
on low lapse modes. A continuum constraint algebra in the latter
regularization would require additional renormalization or a different
definition of the local products.
[Independent Weyl-operator and quantum-state checks](scripts/tensor_fourier_clock_anomaly.py)

There is an explicit derivative counterterm for the signed volume part.
In one spatial dimension the limiting anomaly on smooth data is
\(\tfrac12\hbar^2c^2\langle e^{-2\tau}(NM'-MN')p'\rangle\). The
potential \(-(\hbar^2c/4)\langle Ne^{-\tau}\tau''\rangle\) cancels it.
More generally, on a \(d\)-dimensional rectangular cube of modes with
common cutoff \(L\), define
\[
 A_L=3L^2+3L+1,\qquad
 B_L=\prod_{i=1}^{d}(A_L+\partial_i^2)-A_L^d,\qquad
 V_{\rm ct}[N]=-\tfrac14\hbar^2 c\langle N e^{-\tau}B_L\tau\rangle .
\]
Write \(u=e^{-\tau}\). The volume derivative is
\(-\tfrac14\hbar^2 c[B_L(Nu)-Nu B_L\tau]\). In the mixed kinetic-potential
bracket the second term cancels under \(N\leftrightarrow M\). The first
has exactly the negative of the Moyal correction because \(B_L\) and
convolution with the cube of the projection kernel, minus its constant
multiplier \(A_L^d\), agree on every retained mode. For uniformly smooth
input sequences the omitted Fourier tails decay faster than the polynomial
growth in \(L\) of these operators, so the remaining volume residual tends
to zero. Mixed fourth and sixth spatial derivatives occur when \(d=3\).
In a test with three-directional field dependence and \(L=6\), the raw
volume residual was \(-399.7484\); the Laplacian term alone left \(1.7090\),
and the full counterterm left \(-3.4\times10^{-13}\).

The counterterm is specific to these local products and cutoff coordinates.
It repairs the quantum **volume contribution** on smooth data. This
calculation does not determine the terms in the commutator proportional
to shape momenta or establish spatial covariance of the whole regulated
operator. The additional curvature-dependent terms would require a
microscopic matching condition before using the Fourier-first regulator
for the original packet.

## 22. Position-lattice quantum lapse commutator on all six metric coordinates

Consider a periodic line of length \(2\pi\), with two spatial translations
as Killing symmetries, \(n\) sites and spacing \(a=2\pi/n\). Each site has
an independent positive definite symmetric \(3\times3\) metric. Use the
six Frobenius-orthonormal coordinates at each site, including all five
shape directions and volume. On compactly supported smooth half-densities
in this chart take
\[
 H_N=-\frac{\hbar^2 n}{2}\sum_x N_x\,\partial_{xA}
      (K_x^{AB}\partial_{xB})+V_N,\qquad
 K(q)P=\frac{4qPq-2\operatorname{tr}(qP)q}{\sqrt{\det q}}.
\]
The factor \(n\) corresponds to the normalized spatial average. The
kinetic tensor here is the local reduced continuum kinetic tensor before
spatial differentiation. The potential uses the finite-spacing port
readings. This tests one proposed quantization of the reduced generators.

**Exact action on wavefunctions.** The kinetic terms at distinct sites
commute. Those at the same site are multiples of the same differential
operator. Applying the product rule to both mixed commutators gives
\[
 \frac{[H_N,H_M]}{i\hbar}=-i\hbar
 \left(X^A\partial_A+\tfrac12\partial_A X^A\right),\qquad
 X_x=nK_x(M_x\partial_x V_N-N_x\partial_x V_M).
\]
The position regulator permits an exact calculation of the multiplication
term in this commutator. Compare with the independent centered spatial
displacement \(Y\) obtained from \(2\nabla_{(i}\alpha_{j)}\), where
\(\alpha_j=N D_j M-M D_j N\). Use centered first differences for the
Christoffel symbols as well. The geometric quantum generator has action
\(-i\hbar(Y\cdot\partial+\operatorname{div}Y/2)\). Even if \(X-Y\)
is small along all smooth variations, \(\operatorname{div}(X-Y)\) traces
over all local variations, including those changing a single site.

Two independent port protocols give distinct results. The first uses
§18's three spatial and three temporal-side loops at zero momentum, with
centered spatial derivatives and shared midpoint links. The second uses
three outgoing compact spatial rings. Their rotations are selected at
unit lapse as \(r_*=-M(e)^{-1}J(D^-e)\), then read at the prescribed lapses.
Both use \(e=\operatorname{chol}(q)\) and the sign giving
\(-\langle N\sqrt q\,R/2\rangle\) in the continuum. The latter uses a
backward-difference force and three outgoing links, as in the
[spatial pin construction](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md#selecting-the-spatial-spin-connection-with-a-quantum-ground-state).

**Exact flat-background trace.** Vary the metric at a single site as
\(q_0=I+tE\), holding all others at \(I\). On its finite stencil take
the lapse \(N_j=N_0+\epsilon j\) with integer offset \(j\). Multiply the
summed physical densities on the stencil by \(a^2\). The first lapse-slope
derivative of this dimensionless reading has zero term linear in \(t\).
Its quadratic coefficient at leading order in \(a\) is

| Local rings and rotation selection | Coefficient of \(\epsilon t^2\) |
|---|---:|
| Spatial, centered prescribed connection | \(0\) |
| Temporal-side, centered prescribed connection | \(E_{33}(E_{11}+E_{22})/4\) |
| Spatial, outgoing force-selected connection | \((E_{11}E_{22}+E_{11}E_{33}+E_{22}E_{33}-3E_{12}^2)/4\) |

These polynomials follow from finite rational arithmetic. Expand the
Cholesky factor as \(I+tL+t^2L_2\), with \(L=\operatorname{low}(E)\),
\(L_2=\operatorname{low}(-LL^T)\), taking half the diagonal in
\(\operatorname{low}\). At the force-selected pin, solve successively for
the two coefficients of \(a r_*\) with \(M(I)r=(\operatorname{tr}r)I-r^T\).
For an ordered spatial loop with algebra legs \(u_j\), its logarithm
through degree two is \(\sum u_j+\tfrac12\sum_{j<k}[u_j,u_k]\).
Temporal-side loops use the adjoint transport of the lapse boost. At
flat uniform gradient the unperturbed loops are identity. The imaginary
Gaussian return through second order equals the moment of this logarithm,
since the square of an anti-self-adjoint generator has real expectation.
The lower-level correction from the gapped port is \(O(a^3)\) after
this rescaling. Checking the six basis directions and each of the fifteen
pairwise sums determines the three quadratic forms. [Exact local certificate](scripts/tensor_packet_flat_divergence.py).

In these coordinates \(\partial_A K^{AB}=3q^B/\sqrt{\det q}\).
At \(I\), the local trace therefore applies the operator
\(3\partial_I+4\sum_i\partial_{E_{ii}}^2+
2\sum_{i<j}\partial_{E_{ij}+E_{ji}}^2-2\partial_I^2\).
Its three coefficients in the table are \(0,-2,-6\), respectively.
The lapse is smooth on the circle, so replacing it on each fixed stencil
by its affine expansion costs \(O(a^2)\) in the dimensionless trace.
The constant-lapse leading terms are proportional to the lapse and cancel
under interchange. For the full prescribed and force-selected protocols,
respectively, at the exactly flat metric one obtains
\[
 \operatorname{div}X=\frac{c\,n}{a}
 \langle NM'-MN'\rangle+O(n),\qquad c=2,\ 6,\qquad
 \operatorname{div}Y=0 .
\]
Here and below the prime is the continuum spatial derivative. The centered
stencil in \(Y\) has no same-site derivative of \(q\), while derivatives
of \(q^{-1}\) there multiply \(Dq=0\). For the force-selected protocol
the leading coefficient also holds when taking the conditional ground-state
expectation at fixed \(\hbar,\lambda>0\). The dimensionless compact link
angles are \(ar_*+a\zeta\), with a centered jointly Gaussian \(\zeta\)
whose covariance and first two strain derivatives remain bounded near
\(I\). Taylor expansion in the centered noise changes the dimensionless
energy and its first two strain derivatives by \(O(a^2)\). For this
argument the finite-stencil shared-link correlations must be kept. The
calibration bias independent of the metric has zero derivative.

The flat discrepancy also tests a wider class of proposed displacement
operators. Suppose a spatial generator is bilinear and antisymmetric in
the lapses and covariant under cyclic translations and the proper rotation
\(\operatorname{diag}(-1,1,-1)\). At the isotropic flat metric its total
configuration divergence is a real bilinear form on pairs of lapse arrays.
Translation invariance makes the form circulant and this rotation makes
its kernel even. It is therefore symmetric. Antisymmetry forces it to
vanish identically. The two oriented coefficients above would violate
these requirements for any such geometric stencil.

**Transition between normalized states.** Let \(D=6n\), let
\(|\psi|^2\) be a Gaussian with covariance \(\delta^2 I_D\) centered at
\(q_*\), and let \(\phi=(|q-q_*|^2/\delta^2-D)\psi/\sqrt{2D}\). For
\(Z=X-Y\), integration by parts gives
\[
 \langle\phi,-i\hbar(Z\cdot\partial+\operatorname{div}Z/2)\psi\rangle
 =i\hbar\,\mathbb E[\operatorname{div}Z]/\sqrt{2D} .
\]
One can cut the Gaussian off inside the positive metric chart and
orthonormalize. For fixed \(n\) the change vanishes as \(\delta\to0\).
Choosing sufficiently narrow widths at successively larger \(n\) gives
normalized transitions of size asymptotic to
\(\hbar c|\langle NM'-MN'\rangle|n^{3/2}/(2\pi\sqrt{12})\) whenever
the mean is nonzero. In particular no bound uniform on all localized
states follows from smooth classical drift convergence. These
cutoff-dependent states populate short spatial wavelengths. Their energy
has no uniform bound here.

With \(N=1+.19\sin z+.11\cos 2z\),
\(M=.93+.23\cos z-.08\sin 2z\), the mean in this formula is \(-.0613\).
At 65 flat sites the two measured divergences were \(-80.641\) and
\(-245.629\) with relative configuration errors \(.00100\) and \(.00857\).
On a smooth curved off-diagonal test the prescribed ports at 81 sites gave
configuration error \(.02023\) and divergences \(-149.773\) versus
\(-1.315\). The force-selected pin means at 65 curved sites gave
\(.02417\) and \(-310.035\) versus \(-1.056\). A direct application of
the two second-order generators to a real test wavefunction at seven
sites agreed with the full half-density formula to \(3\times10^{-16}\).
An antithetic Gaussian quadrature for its normalized Hermite transition
gave \(-.04395i\hbar\) at width \(.004\), versus \(-.04394i\hbar\) in the
narrow-width limit. [Position-lattice wavefunction calculation](scripts/tensor_packet_position_wavefunction.py).

**An exactly repairable part.** Measure the force-selected spatial rings at
unit lapse, multiply each vertex's measured energy by \(N_x\), and average
the outgoing orientation with its image under the proper spatial rotation
\(\operatorname{diag}(-1,1,-1)\). This changes the finite-spacing detector.
At flat geometry translation invariance makes the map from the lapse to
the local kinetic trace a real convolution. Orientation averaging makes
its kernel even. The resulting operator \(T\) is self-adjoint, so
\(M^TTN-N^TTM=0\) exactly at every spacing, also for the conditional
expectation in a translation-invariant vacuum. The corresponding measured
flat divergence vanishes through numerical precision. At 65 curved sites
the drift error fell to \(.00852\), but the divergence was \(+3.263\)
versus the geometric \(-1.056\). The finite calculation establishes a
curved residual for this detector. The full operator concerns a specified
spatial stencil and half-density displacement; there is no independent
central term in its finite-dimensional commutator. Convergence on a common
bounded-energy state domain, a common spatial generator for arbitrary
curved lapses, and direct quantization of the full pinned kinetic band
remain open.

**Fixed physical mode matrix elements.** There is a different limit on a
specified family of states. In orthogonal site coordinates write \((s,y)\)
for retained smooth Fourier coefficients and their complement. Use the
isometry \((J\phi)(s,y)=\phi(s)\chi(s,y)\) with a real normalized smooth
conditional state and vanishing boundary flux. Then, exactly at finite
spacing,
\[
 J^\dagger\left(X\cdot\partial+\tfrac12\operatorname{div}X\right)J
 =\bar X_s\cdot\partial_s+\tfrac12\operatorname{div}_s\bar X_s,
 \qquad \bar X_s=\int |\chi(s,y)|^2 X_s(s,y)\,dy.
\]
Integration by parts combines the \(y\)-derivative of the wavefunction
with the entire \(y\)-divergence. Differentiation of \(|\chi|^2\) gives
the displayed \(s\)-divergence even if the conditional state changes
with \(s\). A complex conditional state adds the multiplication term
\(i\int\mathrm{Im}[\chi^*(X\cdot\partial\chi)]\,dy\) to this identity.

For a fixed number of smooth retained modes, choose a common real smooth
packet supported sufficiently close to a smooth transverse configuration
at each mesh. On a compact positive metric chart the projected drift
and its retained derivatives approach their values on that configuration
as the transverse width shrinks. Those finitely many values converge by
smooth finite-difference consistency: contracting \(X\) with a retained
mode evaluates the first variation of the port energy on the smooth test
\(K(q)\) applied to that mode times the other lapse. One additional smooth
variation controls the finite-dimensional trace. This yields convergence
of the compressed commutator on compact smooth retained wavefunctions in
this ordered limit. In the curved test, retaining the constant, sine and
cosine of wave number one for all six metric components gives eighteen
coordinates. At 13, 25, 41 and 65 sites the force-selected trace errors
on these modes were \(-.18365,-.10754,-.06759,-.04322\); using the
reflection pair and weighted unit-lapse ports gave \(+.01980,+.00472,
+.00167,+.00065\). These are projected traces at the packet centers.
The construction chooses the transverse state. Microscopic vacuum selection,
kinetic energy control and leakage out of that state are additional
conditions. In particular \(J^\dagger[H_N,H_M]J\) and
\([J^\dagger H_NJ,J^\dagger H_MJ]\) can differ through intermediate
excitations of the omitted modes.

## 23. Strong quantum clock tests and the spatial representation of a shift

The trace test of §22 can vanish while the clock still creates pairs of
short-wavelength metric excitations. Continue with the reflected, weighted
unit-lapse spatial ports at the mean of the unit-lapse rotation pin. Write
\(Z=X-Y\) for their measured drift minus an independently discretized
geometric displacement. At a flat center \(q_0\), put \(J=dZ(q_0)\). For a
real Gaussian with site-coordinate covariance \(\delta^2 I\), the affine
part of the half-density generator creates mutually orthogonal one- and
two-excitation states. Their norms divided by \(\hbar\) are
\[
 \frac{|Z(q_0)|}{2\delta},\qquad
 \frac{\| (J+J^T)/2\|_{\rm HS}}{\sqrt2}.
\]
This follows by applying the generator to the Gaussian and contracting
centered quadratic moments. In a specified high-mode subspace place
orthogonal projections on both sides of the symmetric matrix for the
two-high-excitation component. For covariance \(\delta^2 C\), use
\(C^{-1/2}JC^{1/2}\) in normalized coordinates. A compression between
identical spectator vacua discards these outgoing states.

**The finite spatial shift matters.** Let \(D\) be the centered first
difference and place the lapse one-form on faces,
\[
 A_{j+1/2}=(N_jM_{j+1}-M_jN_{j+1})/a,\qquad
 \alpha_j=(A_{j+1/2}+A_{j-1/2})/2=N_jDM_j-M_jDN_j.
\]
Use its face divergence for the field-independent term \(2\partial_z\alpha\).
In the metric-dependent Christoffel terms use the conservative expression
\[
 B(u,f)=\tfrac12[uDf+D(uf)-fDu]
\]
for each product \(u\,\partial_z f\), with \(u=\xi^s\) and \(f\) a metric
component. This amounts to averaging two continuum-equivalent ways of
transporting a scalar. It changes the geometric benchmark at finite
spacing. It leaves the measured plaquettes and kinetic tensor fixed.

There is a direct check of all six linearized metric equations on the
flat metric. Let \(P_l\) be the outgoing rotation plaquette energy at
site \(l\), multiplied by \(a^2\) as in §22, and averaged with its
reflection. It involves the eighteen strain components at \(l-1,l,l+1\).
Put \(g_{l,x}=\partial_xP_l\) and \(H_{l,xy}=\partial_x\partial_yP_l\).
The leading Gaussian-return part follows by expanding the Cholesky rods,
solving the two orders of \(Mr_*=-J_{\rm force}\) and composing the four
rotations. The only nonzero linear coefficients are \((1/2,-1,1/2)\) on
\(h_{11}+h_{22}\) at those sites. Consequently the **exact** flat drift is
\(X_{zz}=2(N\Delta M-M\Delta N)=2\operatorname{div}_{\rm face}A\), where
\(\Delta\) is the three-point Laplacian. All five other components vanish.
The gapped mixing term is quadratic in the loop perturbation at identity.

For the drift Jacobian, multiply by \(a^2\) and contract each local second
derivative with
\[
 (M_x N_l-N_x M_l)
 [K_x H_{l,xy}+\delta_{xy}(\partial_y K_x)g_{l,x}].
\]
Subtract the Jacobian of the displayed geometric stencil. On all local
monomial lapse pairs \((N_j,M_j)=(j^e,j^f)\) of total degree at most two,
every entry of the difference vanishes. Through degree three its
Frobenius-symmetric part still vanishes. This is a finite rational identity
in the eighteen local variables: the executable polarizes their quadratic
form to compute every Hessian entry, contracts it with the actual signed
kinetic tensor, and checks each block for \(|x-y|\le2\). The exact gapped
port correction is \(O(a^3)\) in the rescaled Hessian on this flat chart.
Multiplying by the displayed lapse difference gives \(O(a^4)\).
Taylor's theorem for smooth lapse pairs now gives \(J_{xy}=O(a)\) and
\((J+J^T)_{xy}=O(a^2)\) for the **difference** of drifts, uniformly over
these local blocks. [Exact flat-jet certificate](scripts/tensor_packet_flux_jet.py).

For \(N=1,M=\cos z\), the previous centered Christoffel product and this
conservative stencil have different ultraviolet behavior. At flat geometry
the linear metric operation is multiplied by
\(S=\operatorname{diag}(1,1,0,1,0,-1)\) in the ordered coordinates
\((11,12,13,22,23,33)\). The symmetric part of \(B(\alpha,\cdot)-\alpha D\)
connecting \(k\) to \(k+1\) tends uniformly to
\(S[1-\cos(ka)]/4\). This follows directly by inserting the centered
Fourier multiplier \(i\sin(ka)/a\). Fourier summation and the above exact
jet then give a two-high-excitation norm asymptotic to
\(\hbar\sqrt{3n/8}\) for the old geometric stencil, even if any fixed
finite set of modes is omitted. The new stencil gives the bound
\(O(\hbar a^2\sqrt n)\) for all outgoing pairs at an isotropic flat
Gaussian. At \(n=16,32,64,128,256\) the old high-pair norms in units of
\(\hbar\) were \(2.468,3.458,4.895,6.926,9.797\); the new ones were
\(.361,.132,.0469,.0166,.00585\). They include all six components with
both outgoing wave numbers greater than one in absolute value.

The full nonlinear action can also be bounded at the flat center. Choose
independent smooth cutoff Gaussians of site width \(\delta\) within a
regular chart; cutoff errors vanish exponentially as \(\delta\to0\).
The exact force-selected drift and geometric drift have a fixed stencil.
The second local strain derivatives are \(O(a^{-1})\) on a fixed compact
chart: the energy prefactor \(a^{-2}\) is multiplied by a finite-stencil
lapse difference \(O(a)\), and the compact link arguments and their strain
derivatives are bounded there. For \(Z-Z(q_0)-J(q-q_0)\), each site's
half-density contribution divided by the input Gaussian has zero mean by
integration by parts and root-mean-square \(O(\delta/a)\). Only a bounded
number of other contributions share its Gaussian coordinates. With the
face-divergence correction \(Z(q_0)=0\); hence the complete norm is
\[
 O\!\left(\hbar\sqrt n\,[a^2+\delta/a]\right).
\]
It tends to zero if \(\delta=o(a^{3/2})\). For independent site Gaussians
of uniformly bounded covariance condition number, \(O(a)\) replaces
\(O(a^2)\) in this bound, which still tends to zero. At width
\(\delta=.05a^2\), eight antithetic Gaussian pairs estimated the full
unprojected norms at 8, 16 and 32 sites as \(0.947,.448,.177\) in units of
\(\hbar\); four-pair estimates were \(1.05,.407,.159\). The rates above
use the local proof rather than the statistical estimates.
[Full wavefunction and Fourier checks](scripts/tensor_packet_position_leakage.py).

**A varying longitudinal metric distinguishes the alternatives.** In the
sector \(q=\operatorname{diag}(1,1,h(z))\), \(h>0\), put
\(l=\sqrt h\). The force source \(J_{\rm force}\) vanishes identically, so
all unperturbed rotation links are identity. A transverse strain gives
opposite signed infinitesimal rotations in the two transverse links, with
magnitude \(D^-\delta e_{ii}/l\). Taking their forward spatial differences
in the outgoing rings and reflecting gives the lapse derivative
\[
 \delta V_N=\tfrac12\langle(\delta q_{11}+\delta q_{22})
   D_{\rm face}(\overline{l^{-1}}\,D^+N)\rangle,
 \quad \overline b_{j+1/2}=(b_j+b_{j+1})/2 .
\]
The lower-level mixing correction again has vanishing first derivative.
Contraction with \(K\) gives an exact nonlinear identity at every spacing,
\[
 X_{zz}=2l\,D_{\rm face}(\overline{l^{-1}} A),\qquad X_{ij}=0
 \quad ((ij)\ne(zz)).
\]
This is a geometric discretization of \(2l\,\partial_z(\alpha/l)\), the
Lie variation of the one-dimensional metric expressed through its proper
length. Direct differentiation of the six-component compact port energies
at 32 sites reproduced the identity to \(10^{-14}\) for two lapse pairs.
It implies exact equality of the tangent longitudinal drifts for arbitrary
positive \(h\) and of the associated one-dimensional half-density
operators if this sector is reduced before quantization. The full
six-component divergence includes transverse derivatives.

The previous scalar-product prescription, even with its flat repair,
has a measurable difference on this same sector. Take \(N=\cos z\),
\(M=\sin z\), so \(A=\sin(a)/a\) is constant. The residual is exactly
\[
 Z_{zz}/A=2\sqrt h\,D(h^{-1/2})+(Dh)/(2h)-hD(h^{-1})/2.
\]
Its off-diagonal Jacobian entry from neighbor \(j+r\), \(r=\pm1\), is
\(Ar[ -\sqrt{h_j}h_{j+r}^{-3/2}+1/(2h_j)+h_j/(2h_{j+r}^2)]/(2a)\).
This tends to \(Ah'/(4h^2)\) on both sides and the central entry tends to
\(-Ah'/(2h^2)\). Squaring the three entries of the symmetric Jacobian
and summing gives the longitudinal two-excitation norm asymptotic to
\(\hbar\sqrt{(3n/16)\langle (h'/h^2)^2\rangle}\) for smooth nonconstant
\(h\), including after dropping finitely many Fourier modes. For
\(h=\exp(.4\sin z)\) its coefficient is \(.12740655\). This metric is
intrinsically flat in a spatially varying coordinate. It suffices to detect
a failure of the flat-space stencil on local excitations. Proper-length
transport removes this entire longitudinal mismatch. The general curved
shear and scale response has yet to be matched by a common spatial rule.

**Copies and physical energy.** The narrow all-site Gaussian in this test
specifies a state of the reduced metric variables. For the original
nine-tag packet with \(K\) copies in three dimensions, a change on one
whole \(z\)-slab affects at most \(C/a^2\) local pins per copy, including
the finite set of neighboring link layers. Each pair of tagged unit vectors
has overlap modulus at least \(1-2a^2\), independent of the active return.
The product overlap therefore stays bounded below by \(e^{-2CK}\) in the
limit at fixed \(K\); the local true-port corrections cost \(O(Ka^2)\)
in product norm. Two fixed, distinct slab strains cannot both be inferred
with vanishing error from these native preparations: their pure-state
trace distance stays strictly below one. This is the same scaling as the
order-\(K\) active flags expected per whole slab. In a many-copy Gaussian
rod reconstruction with independent slab variances of order \(1/K\),
\(K\gg a^{-3}\) would suffice for the narrow-width hypothesis. This is
a sufficient scaling for the stated conditional encoding, with no
selection of the gravitational wave vacuum established. No bounded-energy
estimate is supplied by the squeezing argument. The outgoing cutoff-mode
obstructions do not determine a physical finite-energy continuum norm.

### Both transverse polarizations and six finite displacement components

There is an effective finite-position realization in the full two-Killing
metric. Write its transverse metric as \(G=\rho S\), with
\(\rho=\sqrt{\det G}\) and \(\det S=1\), and put
\(v=G^{-1}q_{Az}\), \(l^2=q_{zz}-v^TGv\), \(b=l^{-1}\).
The four blocks \((\rho,S,l,v)\) contain six independent coordinates.
A horizontal displacement with covector \(\alpha\,dz\) in the continuum
transports \(l\) by \(\partial_z(\alpha/l)\), transports \(G\) by
\((\alpha/l^2)\partial_zG\), and leaves \(v\) fixed. With the orientation
and kinetic tensor above the continuum curvature potential integrates to
\[
 V[N]=\left\langle -\frac{N\det G'}{4\rho l}-\frac{N'\rho'}{l}\right\rangle.
\]
The determinant here is that of the symmetric two-by-two derivative,
whose sign can vary. In particular the unimodular shape energy is
\(N\rho\operatorname{tr}[(S^{-1}S')^2]/(8l)\).

For adjacent vertices \(x,y\) define
\[
 c_{xy}=\tfrac12\operatorname{tr}(S_x^{-1}S_y),\qquad
 f(p,r)=\frac r2-\frac p6-\frac{r^{3/2}}{3\sqrt p},
\]
\[
 w(y|x)=-\tfrac12(b_x+b_y)(\rho_y-\rho_x)
           +b_x f(\rho_x,\rho_y)+\tfrac14\rho_yb_y(c_{xy}-1).
\]
Use \([N_y w(y|x)+N_x w(x|y)]/a^2\) once per unoriented face, with the
usual spatial average. This detector is an explicitly chosen effective
potential. Its shape term is invariant under simultaneous unimodular
changes of the transverse frame. The two directions retain arbitrary
noncommuting \(S_x,S_y\). The limits
\(f(p,p+d)=-d^2/(8p)+O(d^3)\) and
\(c_{xy}-1=a^2\operatorname{tr}[(S^{-1}S')^2]/4+O(a^3)\) give the
displayed continuum potential. The term linear in \(\rho_y-\rho_x\)
gives the lapse derivative.

The radial function can be derived within this face prescription.
For a local potential derivative, the kinetic tensor gives
\(\dot\rho=-\partial_l V\) and
\(\dot l=l\,\partial_l V/(2\rho)-\partial_\rho V\), before the
antisymmetric lapse combination. Requiring the exact proper-length
face response independently of area gives
\(
 \partial_p f+f/(2p)=(r-p)/(4p),\quad f(r,r)=0.
\)
The specified solution follows by multiplying by \(\sqrt p\). The
shape part of the kinetic tensor applies the traceless projection at
\(S_x\); acting on the gradient of \(c_{xy}\) gives a multiple of
\(S_y-c_{xy}S_x\), a tangent vector to \(\det S_x=1\).

Let \(A_+=A_{x+1/2}\), \(A_-=-A_{x-1/2}\) so that the sign is already
included, and write \(y=x+s\). Direct evaluation of the two-lapse drift
gives the following **exact finite-spacing identities**, with
\(Z=\rho^{3/2}\):
\[
 X_l=\sum_{s=\pm1}\frac{A_s}{2a}(b_x+b_y),\qquad X_v=0,
\]
\[
 X_Z=\frac{b_x^2}{2a}\sum_{s=\pm1} A_s(Z_y-Z_x),\qquad
 X_S=\frac{b_x}{2a}\sum_{s=\pm1}A_s b_y\frac{\rho_y}{\rho_x}
                              (S_y-c_{xy}S_x).
\]
They follow by differentiating the remote-lapse face coefficient. Terms
proportional to the lapse at \(x\) cancel. These identities and their
half-density divergences give the complete two-clock commutator on
compactly supported smooth wavefunctions at fixed mesh for this proposed
Hamiltonian. They establish the bracket of two normal generators. A
representation of every other hypersurface bracket or an invariant
microscopic band would require further work. Tests differentiated the
potential in all six original \(q\) coordinates, then transformed the
response to blocks. With noncommuting transverse metrics, varying tilts
and nonzero amplitudes in both shape polarizations, the largest mismatch
at 96 sites was \(1.9\times10^{-13}\), also checking a full directional
Jacobian to \(3.6\times10^{-13}\).

**What the microscopic rotation ports select.** Two more nonlinear
components can be derived exactly from the existing force-selected model.
Write the Cholesky rods in an adapted frame as
\(e_z=v^Ae_A+l\hat z\). The transverse torsion equation gives
\(r_1\times e_2-r_2\times e_1=0\). The two remaining equations then give,
by uniqueness of the pin mean, \(r_A(v)=r_A(0)\) and
\(r_z(v)=r_z(0)+v^A r_A(0)\). Each \(z\)-directed link appearing in a
plaquette is based on that plaquette's own \(z\)-layer because transverse
translations are symmetries. Thus the complete dependence on \(v_x\) of
the compact readout occurs in plaquettes weighted by \(N_x\). The
antisymmetric lapse combination of its \(v_x\) derivative vanishes.
The kinetic tensor on a \(v\)-covector \(u\) gives
\(X_v=(2l/\rho)G^{-1}u\) before taking the lapse difference. This proves
\(X_v=0\) for both native tilt coordinates at every positive metric, for
the reflected compact ports at the pin means and linear external lapse
weights. In the curved test the native-minus-face shape drift fell from
\(.00506\) to \(.0000535\) RMS at 12 to 96 sites. The native tilt drift
was below \(5\times10^{-16}\) throughout. The high-high pair norm of their
difference on a narrow isotropic Gaussian in the six metric coordinates
was \(.326,.357,.507,.624\) in units of \(\hbar\) at 16, 32, 64 and 96
sites. These finite values alone do not settle a continuum norm.

There are two exact tests of microscopic inequivalence. Set
\(q=\operatorname{diag}(f^2,1,1)\), with arbitrary \(f>0\). The only
active compact ring rotates about its rod direction through
\(\Theta_i=f_{i+1}-2f_i+f_{i-1}\). Write its rescaled true energy as
\(\Phi_a(\Theta_i)/a^2\), choosing \(\Phi_a'(0)=1\). The compact return
minus one is
\(\exp[-2(1-\cos(\Theta/2))-2i\sin(\Theta/2)]-1\).
The off-diagonal mixing in the lower eigenvalue gives
\[
 \Phi_a''(0)=a^3(3/4-a^2/2).
\]
Therefore the Hessian of the rescaled energy at site \(x+1\) between
\(q_{11,x}\) and \(q_{11,x+2}\) is \(\Phi_a''(0)/4\). Only this middle
plaquette contributes at separation two. Its nonzero coefficient for
small \(a\) and an invertible kinetic tensor exclude exact equality with
any nearest-neighbor face drift for all lapse pairs. At 32 sites the
derivative was \(.0013828743172\) by both the calculus and the compact
readout. The Hessian check differentiates the squared real and imaginary
parts of the return, a smooth expression at identity.

A mismatch also survives refinement on an identified transverse strain.
Varying \(l\) in this family multiplies each transverse rod difference
by the reciprocal length in its force-selected link. For the constant face
lapse combination \(A=\sin(a)/a\), the exact native area rate is
\[
 X_{\rho,x}^{\rm native}=\frac{A}{2a}
 [(f_x-f_{x-1})\Phi_a'(\Theta_{x-1})+
  (f_{x+1}-f_x)\Phi_a'(\Theta_{x+1})] .
\]
The effective face rate is \(2A D(f^{3/2})/(3\sqrt f)\). On a fixed smooth
positive background, \(\Theta_i=O(a^2)\), \(\Phi_a'=1+O(a^4)\) and
\(\Phi_a''=O(a^2)\). Perturb \(f_i\) by \(u_i=(-1)^i\), with even \(n\).
The native first variation is \(O(a^2)\) because \(Du=0\). Differentiating
the effective rate gives \(-A(f'/f)u+O(a^2)\). With \(f=\exp(.4\sin z)\)
the RMS difference at 256 sites was \(.282724\), approaching
\(.4/\sqrt2\). This is a response to a mode at the spatial cutoff.
An exact effective six-component commutator and matching smooth drifts
therefore do not identify these two microscopic Hamiltonians or establish
convergence on a physical finite-energy domain.
[Full-coordinate face, true port and alternating-strain tests](scripts/tensor_packet_transverse_face.py)

## 24. Coordinate-midpoint clocks on arbitrarily distorted smooth axial rods

Fix a positive smooth periodic \(l(z)\) on the coordinate circle of
length \(2\pi\). Work with either measured transverse polarization in
the quadratic Hamiltonian at the force-selected rotation means. The two
spring gains \(\eta\) in the [radiative port calculation](scripts/tensor_packet_radiative_clock.py)
are nonnegative and \(O(a^5)\) for sufficiently small cell spacing.
The proper distance is \(x(z)=\int_0^z l(u)du\). For every smooth lapse
\(M\), read the kinetic coefficient at \(z_j\) and the principal spring
coefficient at \(z_j+a/2\). Under spectral identification with the
massless proper-distance wave, these normal-ordered clocks have convergent
two-clock commutators on finite-particle, finite-physical-mode inputs,
including the vacuum. The estimate sums the outgoing states of arbitrarily
high lattice frequency. The zero mode is separated as in the spring model.

**Double the lattice.** Put \(b=1/l\), \(g_j^2=(b_j+b_{j+1})/2\),
\(A=gD^+\sqrt b\), using multiplication operators for coefficients.
With \(y_j=\sqrt{l_j}\phi_j\), the principal unit-lapse spring is
\(A^\dagger A\). The two higher differences are \(F_+A,F_-A\), where
\(F_+=D^+ bT_- g^{-1}\), \(F_-=D^- b g^{-1}\), with \(T_-\) the
backward index shift. Both have norm \(O(a^{-1})\). Define
\[
 T=I+\tfrac\eta2(F_+^\dagger F_++F_-^\dagger F_-),\qquad
 A_\eta=T^{1/2}A,\qquad
 \mathcal D_\eta=\begin{pmatrix}0&A_\eta^\dagger\\ A_\eta&0\end{pmatrix}.
\]
The true unit-lapse frequency is \(\Omega=|A_\eta|\);
\(T-I=O(a^3)\) and \(A_\eta-A=O(a^2)\) in operator norm. For the actual
smeared spring write
\[
 L_M=A_\eta^\dagger M_f A_\eta+A^\dagger E_M A,\qquad
 \|E_M\|\le C_M a^3 ,
\]
where \(M_f\) denotes the face reading. Indeed the measured higher
terms have face factors \(\tfrac\eta2\sum_\pm F_\pm^\dagger M_\pm F_\pm\);
subtract \(T^{1/2}M_fT^{1/2}-M_f\) on that space. This estimate allows
either polarization and different bounded weights on the two higher terms.
On the positive-frequency complement \(\|A\Omega^{-1}\|\le1\) and
\(\|\Omega\|=O(1/a)\). Hence \(\Omega^{-1/2}A^\dagger E_M A\Omega^{-1/2}\)
has norm \(O(a^2)\). Its anticommutator with \(\Omega\) has norm
\(O(a)\) and Hilbert–Schmidt norm \(O(\sqrt a)\).

The key estimate for \(\mathcal M=M_v\oplus M_f\) is
\[
 \|\operatorname{ad}_{\mathcal D_\eta}^{,p}\mathcal M\|\le C_{p,l,M},
 \qquad 0\le p\le3 .
\]
For the principal \(A\), interleave the nodes with the faces and multiply
the face components by \(-i\). This gives the scalar operator
\(-i C(T_+-T_-)C/a\) on the doubled grid with half-spacing shifts,
where \(C_{2j}=\sqrt{b_j}\) and \(C_{2j+1}=g_j\). Replace the odd
coefficient by \(\sqrt{b(z_j+a/2)}\) temporarily. For the resulting
smooth grid coefficients, commuting any bounded local scalar stencil
\(\sum c_r(z)T^r\) with this first difference changes each coefficient
to a sum of products of smooth coefficients and their bounded divided
differences. Three iterations starting with the actual smooth
multiplication \(M(z)\) are uniformly bounded. Restoring \(g_j\) changes
the derivative by a nearest-neighbor operator of norm \(O(a)\). Its
first commutator with \(M\) is \(O(a^2)\), because a neighboring lapse
difference is \(O(a)\). The errors in the second and third commutators
are respectively \(O(a)\) and \(O(1)\), by the commutator product rule and
\(\|\mathcal D\|=O(1/a)\). Finally the \(A_\eta\) replacement is an
operator-norm change \(O(a^2)\), so its first commutator costs at most
\(O(a^2)\) and obeys the same bounds at the next two steps.

**Vacuum tail.** Let \(u_i\) be real unit node modes, with positive frequencies
\(\omega_i\), \(v_i=A_\eta u_i/\omega_i\), and
\(w_i^\pm=(u_i,\pm v_i)/\sqrt2\). The spring and kinetic parts of the
normal clock create pairs with coefficient, before the common Fock
normalization,
\[
 -2\sqrt{\omega_i\omega_j}\langle w_i^+,\mathcal M w_j^-\rangle
 +[\Omega^{-1/2}A^\dagger E_M A\Omega^{-1/2}]_{ij}.
\]
The commutator with the unit clock multiplies each entry by
\(\omega_i+\omega_j\). In the leading term let \(R=\operatorname{ad}^3_{
\mathcal D_\eta}\mathcal M\). Its opposite-sign matrix entry is
\((\omega_i+\omega_j)^3\langle w_i^+,\mathcal M w_j^-\rangle\).
Consequently the graph-weighted entry is bounded by
\(|\langle w_i^+,Rw_j^-\rangle|/(\omega_i+\omega_j)\).
Each row and each column of \(R\) has squared norm at most \(C^2\).
The positive frequencies, in increasing order with multiplicities,
satisfy \(\omega_j\ge c j\) uniformly. Indeed multiplication by \(g\)
and \(\sqrt b\) is uniformly invertible, so the singular values of
\(A\) are bounded below by fixed multiples of those of \(D^+\); the
latter are \(2|\sin(ak/2)|/a\). The correction \(T\ge I\) preserves
the lower bound. Summing the rows or columns with index above \(J\)
gives an upper bound \(C/J\) on the squared tail of the principal
commutator pair. The lifted-spring contribution has total squared norm
\(O(a)\). The proof allows both frequency branches and all modes at
the edge of the Brillouin zone.

At a fixed spectral cutoff the finite modes and their first differences
converge to the proper-circle modes. One way to see this is to use the
Rayleigh quotient \(\|gD^+\phi\|^2/\|\sqrt l\,\phi\|^2\). Bounded quotients
control the ordinary derivative of the piecewise-linear interpolants;
compactness in \(L^2\) and the weak form yield the continuum weighted
operator. Smooth samples give the matching upper eigenvalue bounds.
Eigenvalue convergence and convergence of the quadratic forms on each
isolated spectral cluster give convergence of first derivatives in
norm, with bases identified within degenerate eigenspaces. The relative
form error from \(T-I\) is \(O(a^3)\). In the limit
\(-l^{-1}\partial_z(b\partial_z)=-\partial_x^2\), so the low opposite-sign
matrix elements above converge to the continuum ones. Together with
the tail bound this proves vacuum vector convergence.

For both lapse inputs, the number-preserving kernel uses
\(\sqrt{\omega_i\omega_j}\langle w_i^+,\mathcal M w_j^+\rangle\) and the
same controlled spring remainder. On a fixed incoming mode, its high
outgoing graph-norm tail tends uniformly to zero by the third commutator,
now with denominator \(|\omega_i-\omega_j|^3\). Its action on arbitrary
one-particle states is uniformly bounded relative to \(1+\Omega\):
the same-sign block of \(\mathcal M\) is bounded together with its
commutator with \(\Omega\), and interpolation gives the corresponding
bound on the half-power domain. Pair creation and annihilation have
uniform Hilbert–Schmidt bounds and act boundedly at fixed particle number.
Thus the individual clocks converge in the graph norm of the unit clock
on finite inputs, and are uniformly bounded from that graph norm to
state norm on each finite-particle sector. For finite Fourier lapses in
proper distance the continuum intermediate state has finitely many modes.
Insert that intermediate vector between the two clocks to obtain
convergence of both products. General smooth lapses follow by smooth
Fourier approximation with the displayed estimates uniform in the
required finite derivative norms. Using normal ordering changes only
additive constants in the individual Hamiltonians.

**An endpoint-rod implementation.** If only the proper positions and
rods at the two endpoints are available, use the proper position
\[
 x_*=(x_j+x_{j+1})/2-a(l_{j+1}-l_j)/8.
\]
Taylor expansion gives \(x_*=x(z_j+a/2)+O(a^4)\) uniformly. Any uniform
\(O(a^3)\) change of the principal face lapse has the same graph-weighted
Hilbert–Schmidt error estimate \(O(\sqrt a)\) as \(E_M\) above. This
endpoint recipe therefore works for lapse profiles specified in proper
distance. The proper midpoint without the rod-gradient correction has a
generic \(O(a^2)\) placement error, and the existing Hilbert–Schmidt
lower bound detects it.

For \(l=1+.24\cos(2z)+.21\sin(3z)\) and \(M=e^{ix}\), the continuum
vacuum commutator vanishes. At 257 sites the measured first-polarization
norms in units of \(\hbar\) were \(.002021\) for the coordinate midpoint,
\(.002163\) for the endpoint-rod recipe, and \(2.4664\) for the proper
midpoint. For \(M=e^{3ix}\) the coordinate-midpoint norms were
\(4.242183\) for both polarizations, versus \(\sqrt{18}=4.242641\)
per polarization in the continuum. The calculation uses actual spring
eigenmodes on each distorted lattice. These bounds concern a specified
measurement of a quadratic wave on fixed smooth rods. They do not
select a lapse detector autonomously or treat excitations of the
fast rotation band. [Staggered operator and native-mode checks](scripts/tensor_staggered_clock_bound.py).

## 25. A sharp-time local clock has no vacuum vector in three spatial dimensions

The axial benchmark of §24 omits an angular channel present on a
three-torus. It already appears for one free massless scalar. Take the
circle lengths to be \(2\pi\), omit the homogeneous modulus, use the
standard Fock vacuum, and let \(H[M]=\tfrac12\int M(\pi^2+|\nabla\phi|^2)\)
with vacuum subtraction and the usual Fourier oscillator normalization.
For \(M=e^{ir\cdot x}\), \(r\ne0\), the two created momenta satisfy
\(k+l=r\). Write \(K=|k|\), \(L=|l|\). The coefficient before the common
creation factor \(\hbar/4\) is
\[
 A_{kl}=-\frac{KL+k\cdot l}{\sqrt{KL}}
       =-\frac{|r|^2-(K-L)^2}{2\sqrt{KL}}
       =-\frac{|r|^2-(\hat k\cdot r)^2}{2K}+O_r(K^{-2}).
\]
The squared vacuum norm is \(\hbar^2\sum_k|A_{k,r-k}|^2/8\), including
the Bose factor. The clock bracket \([H[1],H[M]]/(i\hbar)\) multiplies
each pair by \(K+L\), up to phase. Its large-momentum coefficient tends
to \(-|r|^2+(\hat k\cdot r)^2\). Collinear rays miss this term. With
both momenta below the spherical cutoff \(\Lambda\),
\[
 \|H[M]\Omega\|^2\sim\frac{\pi\hbar^2|r|^4}{15}\Lambda,\qquad
 \|[H[1],H[M]]\Omega/(i\hbar)\|^2
       \sim\frac{4\pi\hbar^2|r|^4}{45}\Lambda^3.
\]
These coefficients use the angular average \(\langle\sin^4\vartheta\rangle
=8/15\). Replacing the complex probe by its cosine divides the squared
norms by two. Distinct Fourier transfers land in orthogonal total momentum
sectors, so any nonconstant smooth lapse has a divergent vacuum pair norm.

For the scalar displacement with \(\xi=u e^{ir\cdot x}\), the high pair
coefficient, up to phase, tends to \(u\cdot[r-\hat k(\hat k\cdot r)]\).
Its squared norm grows as
\(\pi\hbar^2[|u|^2|r|^2+7|u\cdot r|^2]\Lambda^3/90\), including a
strictly positive coefficient for \(u\perp r\). For the componentwise
quadratic tensor wave compressed to its two transverse traceless modes,
the lapse and its unit-clock bracket acquire the overlap factor
\(\operatorname{tr}(P_kP_{k-r})\to2\) in the squared pair coefficient;
the two leading lapse coefficients above double. This is the radiative
wave Hamiltonian used by this model. Constraint and gauge terms in a
different full gravitational generator require their own matrix elements.

**The original four-spin wave symbol.** Take \(n\) sites on each axis,
\(a=2\pi/n\). Rescale the slow-clock Hamiltonian by \(1/a\). Its spring
components are \(d_i(k)=2\sin(ak_i/2)/a\) and its positive frequency
is \(\omega_k=\sqrt{|d(k)|^2+\mu^2}\) with \(\mu^2=n^{-4}/a^2\).
Weight each nearest-neighbor spring at its true coordinate midpoint
and each kinetic and onsite term at the node. The pair coefficient is
\[
 A^a_k=\frac{d(k)\cdot d(k-r)+\mu^2-\omega_k\omega_{k-r}}
                {\sqrt{\omega_k\omega_{k-r}}}.
\]
Here the sine of the unfolded \(k-r\) includes the appropriate
midpoint sign when the output crosses the Brillouin boundary. In the
numerical check the two polarization projections use the original
four-row constraint symbol. Equivalently take the real TT polarizations
normal to \(s_i=\sin(ak_i/2)\) and multiply their \(ij\) component by
\(e^{ia(k_i+k_j)/2}\) in the Frobenius basis. Direct null-space
projection checks this phase convention. Reality identifies the second
created polarization with the conjugate polarization at \(k-r\).
The two-projector overlap converges to two almost everywhere in the
rescaled zone by continuity of the rank-two kernel away from the origin.

The numerator can also be written as
\(-[|d(k)-d(k-r)|^2-(\omega_k-\omega_{k-r})^2]/2\).
For \(\theta=ak\) fixed away from zero, put \(t_i=r_i\cos(\theta_i/2)\)
and \(s_i=\sin(\theta_i/2)\). The graph-weighted coefficient tends to
\(-|P_{s^\perp}t|^2\). It is bounded uniformly on pairs of nonzero
modes because the frequency ratio is bounded for fixed transfer.
Thus for the scalar diagnostic the squared bracket norm divided by
\(\hbar^2n^3\) tends to \(\langle |P_{s^\perp}t|^4\rangle_{\rm BZ}/8>0\).
The TT result is twice this Brillouin-zone average. If the same outgoing
springs receive the original site's lapse, the spring products acquire
factors \(e^{\pm iar_i/2}\). Up to a common sign, \(a\) times the bracket
coefficient now tends to \(4i\sum_i r_i s_i^2\). For \(r=(0,0,1)\),
\(a^2\|[H[1],H[M]]\Omega/(i\hbar)\|^2/(\hbar^2n^3)\to3/4\) for one
scalar and \(3/2\) for the two TT modes. Thus midpoint placement removes
a stronger outgoing-site error but the ideal three-dimensional vacuum
bracket still has norm of order \(n^{3/2}\).

At \(65^3\) sites the two TT normalized squared norms were \(.069087\)
for the midpoint measurement and \(1.49694\) for the original outgoing
site convention with its additional \(a^2\) normalization. In the
independent continuum spherical sum at \(\Lambda=96\) the scalar bracket
coefficient was \(.277828\), approaching \(4\pi/45=.279253\).
[Three-dimensional pair calculation](scripts/tensor_three_space_clock_vacuum.py)
· [Four-spin parent and comparison bounds](TENSOR_WAVE_VOLUME_LIMIT.md).

**A lower bound on the uncompressed spin ground.** There is a direct
transfer of the lower bound for this named detector. In the microscopic
slow generator weight the onsite terms, positive occupation guards, and
constraint squares at their rows and the forward springs at the stated
vertices or faces. Fix \(R=n^{32}\) and denote the unweighted positive
Hamiltonian by \(H\). Bounded weights give a smeared form bounded by
\(C\|H^{1/2}u\|\|H^{1/2}v\|\) on the active symmetric sector. Use the
existing spin–oscillator comparison with an intermediate occupation
cutoff \(m=n^{11/2}\). The source's bound \(\|(N+1)^s u\|\le C_s n^{5s}\)
also holds on a normalized reference state with two wave quanta,
uniformly over its mode labels: after \(s\) quadratic number insertions
there are at most \(2s+2\) quanta in the squeezed variables. Thus tails
at \(m\) can be made smaller than any prescribed power. On this cutoff
all weighted wave operators have norm \(B=O(n^3m)\), the spin-to-oscillator
map differs from the reference kernel inclusion by \(O(m^2/R)\), and the
unshifted interaction with the fast complement has gap \(b\gtrsim n^{60}\).

The usual inverse-gap correction to the kernel preparation therefore
gives slow-Hamiltonian quasimodes of residual
\(O(n^3m^3/R+B^2/b)=O(n^{-25/2})\) for the vacuum and each two-TT
state, with reference energies \(O(n^3)\). The correction to the kernel
preparation has energy-form norm \(O(B/\sqrt b)\). The vacuum is isolated
by the known gap \(\gtrsim n^{-2}\); the true ground differs from its
quasimode by \(O(n^{-21/2})\) in norm and \(O(n^{-9})\) in energy-form
norm. Choose the exact spectral window of radius \(n^{-6}\) about each
pair's reference energy and project its quasimode into that window.
This changes its norm by \(O(n^{-13/2})\) and its energy-form norm by
\(O(n^{-5})\). For example, the form norm squared of the omitted
spectral part is bounded by its reference energy times its squared norm
plus its residual times its norm. These estimates do not require individual
pair energies to be isolated.

In a matrix element of the uniform-clock commutator from the exact ground,
the unit Hamiltonian acts on the projected pair by its reference energy
with error at most the window width. The weighted form bound makes
this error \(O(n^3 n^{-6})\) in slow units and \(O(n^{-1})\) after
physical scaling by \(a^{-2}\). In the remaining matrix element of the
smeared clock, replacing the two states by their kernel preparations costs
\(O(n^{-7/2})\) in slow units. Its weighted constraint part annihilates
both kernel states. The comparison of the bounded quadratic wave terms
with the reference costs \(O(n^3 m^3/R)\) plus cutoff tails. The exact
ground-energy discrepancy is \(O(n^{-25/2})\) by the improved vacuum
quasimode and the previously isolated ground. Altogether the error in
each physically normalized clock-bracket matrix element is \(O(n^{-1})\),
uniformly over the two-TT outputs; the slow physical gaps used here are
bounded. There are \(O(n^3)\) normalized unordered pair and polarization
labels for fixed transfer. Their trial columns stay asymptotically
orthonormal in operator norm, since the column errors relative to a
common isometric image of the orthonormal reference vectors are
\(O(n^{-13/2})\). Therefore their collectively measured outgoing norm
has error \(O(\sqrt n)\) plus a relative \(o(1)\) from the Gram matrix.
Bessel's inequality gives the corresponding lower bound on the full
spin-ground output. Extra fast excitations can increase that norm.
This argument gives no upper bound on the fast-sector output and uses
the specified local smearing of the existing positive terms.

**What can change the conclusion.** A vacuum-energy subtraction or a
central phase cannot remove orthogonal two-particle excitations. For the
scalar, even a conventional stress improvement adding a multiple of
\(\Delta\phi^2\) can cancel only the angle-independent part of the leading
fixed-transfer coefficient. The traceless angular part has mean square
\(4|r|^4/45\). More generally, any sequence matching every fixed, finite
set of these normalized two-particle matrix elements has divergent
uncompressed vacuum norm by Bessel's inequality, independent of where
its ultraviolet regulator is placed.

A measurement with a fixed smooth response in time multiplies each pair
by \(\widehat f(\omega_k+\omega_l)\). For example, decay faster than
\((1+\omega)^{-p}\) with \(p>3/2\) makes the midpoint bracket tail
square-summable in three dimensions. The lower bound
\(\omega_k\ge c|k|\) in the folded zone and bounded midpoint graph
coefficients give cutoff-uniform tails for fixed spatial transfer, hence
convergence of the wave-vacuum vector to the time-smeared continuum
vector. A Gaussian temporal response of width \(0.18\) gave a two-polarization
norm of \(3.692\) on the \(65^3\) lattice and \(3.682\) in the independent
continuum sum, with \(\hbar=1\). Sending a normalized response width to zero restores every fixed
sharp-time coefficient and hence its divergent norm. Another option is
a constraint realized as a quadratic form or on a different state domain.
A divergent *instantaneous* vector by itself says nothing conclusive
about a separately constructed finite-time unitary or the joint
matter–gravity physical state. The finite-embedding unitarity problem for
free scalar fields has also been treated directly by [Torre and Varadarajan](https://arxiv.org/abs/hep-th/9811222).

## 26. Compact rotation measurements for the staggered spatial Cartan Hessian

On the original cubic wave register the three signed outgoing plaquettes
have a negative radiative direction at a specific box momentum. Take an
even torus, \(q=(\pi,\pi,0)\), \(d_i=2\sin(q_i/2)\), and use the unit vectors
\(u=(1,-1,0)/\sqrt2,\ z=(0,0,1)\). The native spin coordinates of the
plus polarization are \(e^{i(q_i+q_j)/2}(u_i u_j-z_i z_j)/\sqrt2\)
in matrix normalization. Inserting this and the corresponding cross
polarization into the true compact-level Hessian gives the two Rayleigh
quotients, in units of \(|d|^2=8\),
\[
  -3+5a^3-3a^5,\qquad 3+2a^3 .
\]
The first increases to \(-1\) on \(0<a\le1\), since its derivative is
\(15a^2(1-a^2)\). This obstruction survives in the physical constraint
space. The following construction uses different rotation measurements
and reproduces the required spring at quadratic order.
[Original compact-level calculation](scripts/tensor_packet_oblique_spring.py).

Use the coframe placements of §67 of the tensor-packet note. In half-cell
units take \(h_{ia}\) at \(e_i+e_a\pmod2\) and \(r_{ia}\) at the
complementary parity \(1-e_i-e_a\pmod2\). Each first difference \(D_i\)
connects the two samples on either side of its target. Let
\[
 J_{ia}=\epsilon_{ijk}D_j h_{ka},\qquad
 (Mr)_{ia}=\delta_{ia}\operatorname{tr}r-r_{ai},\qquad
 {\cal C}(h,r)=2\langle r,J\rangle+\langle r,Mr\rangle .
\]
Every product in this signed first-order expression has a common
geometric location. The three diagonal rotation components meet at cube
centers, and \(r_{ij},r_{ji}\) meet at the same axial edge midpoint.
The pairing includes the periodic cell sum and the Euclidean component
contraction. These placements also give two exact finite-spacing
linear gauge identities. For a coordinate shift set
\(\delta h_{ia}=D_i\xi_a\) with \(\xi_a\) at parity \(e_a\).
Commuting differences give \(\delta J=0\). For a frame rotation set
\(\delta h_{ia}=\epsilon_{iab}\lambda_b,\ \delta r_{ia}=-D_i\lambda_a\),
with \(\lambda_b\) at \(1-e_b\). Contracting the two alternating tensors
gives \(\delta J=M D\lambda\). Summation by parts gives
\(\langle D\lambda,J\rangle=\langle D\lambda,MD\lambda\rangle=0\),
since each second entry is a curl. Thus \({\cal C}\) is invariant
under both operations, including their quadratic contributions.
[Original real-space incidence operators](scripts/tensor_staggered_spin_curl.py).

Solving the rotation force gives \(r=J^T-\tfrac12(\operatorname{tr}J)I\).
At momentum \(q\) in physical-position coordinates the curl is \(i[d\times]\)
in unit lattice spacing. For symmetric \(S=h\), \(\operatorname{tr}J=0\).
The stationary quadratic form is \(\langle J,J^T\rangle\), with
\[
 K(S)=-[d\times]S[d\times]^T .
\]
Taking \(d\) along the third coordinate in an orthonormal basis evaluates
all six eigenvalues immediately. The transverse trace has eigenvalue
\(-|d|^2\), the three coordinate gauge directions are null, and both
transverse traceless modes have eigenvalue \(+|d|^2\). Undoing the
component phases maps these last two modes precisely to the original
\(\ker C(q)\), at every nonzero momentum including the zone boundary.
The quadratic form before restriction is indefinite. Its rotation
equation is stationarity of a signed measurement. A force pin with
positive potential \(\|Mr+J\|^2\) can locate its stationary rotation.

There is a compact port realization of this entire Hessian. Let
\(E_a\) be the three rotation generators, normalized by
\([E_i,E_j]=\epsilon_{ijk}E_k\). At each rotation component's own
location take the one-axis pulse \(U_{ij}=\exp(t a r_{ij}E_j)\).
The existing tagged Gaussian energy readout \({\cal D}_a(W,e)\), in
the sign convention of the spatial-curvature measurement, has derivative
\(e\cdot v/a^2\) at \(W=\exp(t\,v\cdot E)\), \(t=0\).
For each \(r_{ij}\), use the difference of the two orientations of its
pulse, divided by two, with tag \(2atJ_{ij}e_j\). The term of order
\(t^2\) is \(2r_{ij}J_{ij}\). Reversal cancels the even second-order
level shift already present with zero tag. For each cyclic \(i,j,k\),
read two group commutators with fixed tag \(2e_k\), built respectively
from \((U_{ii},U_{jj})\) and \((U_{ij},U_{ji})\). Their leading
logarithms are \(+t^2a^2r_{ii}r_{jj} E_k\) and
\(-t^2a^2r_{ij}r_{ji} E_k\). The six reads give precisely
\(\langle r,Mr\rangle\). The first nonzero term of a commutator read
is already quadratic, so its even level correction starts at order
\(t^4\). A direct computation of the true finite-rotation energies on
random \(5^3\) fields at \(a=0.4,0.83\) reproduced the first-order
Cartan functional to \(7\times10^{-11}\) after extrapolating the
applied amplitude to zero.
[True compact energies and Ward identity checks](scripts/tensor_staggered_cartan_hessian.py).

The additional operations are the independently addressed axis pulses at
their staggered locations, a coframe difference as a rod tag, and a signed
orientation read. On an original outgoing link all three internal
components share an anchor. For example \(r_{11}\) and \(r_{12}\) here
are displaced by half a cell in two directions. A finite stencil on
the original integer lattice has a periodic Laurent-polynomial Fourier
symbol. Translation through that half-cell displacement has a
nonperiodic half-integer phase, so exact physical-position translation
at all momenta cannot be supplied by a scalar finite interpolation
on the old links. Adding or physically resolving the stipulated
placements produces an exact flat-background quadratic benchmark.
Deriving them from the original vacuum, defining their dynamical
internal frames on curved coframes, and controlling the fluctuating
rotation ground state would be required for a nonlinear microscopic result.

### The local lapse changes the sharp-time vacuum test

Place a smooth lapse \(N\) at each physical location of the Cartan
products. Since \(M\) only contracts fields at the same point, its
stationary rotation is unchanged for \(N>0\). On an arbitrary
superposition of TT waves, \(J=\operatorname{curl}h\) is symmetric
and traceless at the registered locations. Its two off-diagonal
entries related by transposition have the same position. The stationary
weighted potential on these waves is consequently
\(\tfrac12\sum N|\operatorname{curl}h|^2\), positive for \(N\ge0\).
The factor \(1/2\) matches the wave Hamiltonian normalization.
There is a positive local extension to all six components. Add
\(\tfrac12\sum N|\operatorname{div}h|^2\) with each divergence
at its own staggered vector location. For constant lapse the discrete
Hodge identity for each coframe column reads
\[
   \|\operatorname{curl}h\|^2+\|\operatorname{div}h\|^2
      =\sum_i\|D_i h\|^2 .
\]
The uniform potential is exactly the original nearest-neighbor spring,
also as a quadratic form on the finite-spin \(Q\) operators. Only the
weights assigned by a spatially varying detector have changed. In the
continuum the difference from the first detector in §25, for smooth TT
data on a torus, follows by two integrations by parts,
\[
 H_{\rm curl}[N]-H_{\rm grad}[N]
    =-\tfrac12\int(\partial_i\partial_j N)\, h_{ia}h_{ja}.
\]

This tensor term removes the leading radiative vacuum pair of §25.
For unit circular tensors \(t_\sigma(k)\) built as the symmetric square
of a circular transverse vector, \(\operatorname{curl} t_\sigma(k)
=\sigma |k|t_\sigma(k)\), \(\sigma=\pm1\), with the plane wave understood.
For transfer \(r\) use \(p=k-r,\ K=|k|,\ L=|p|\). Kinetic and curl
contributions to the pair are
\((\sigma\tau-1)\sqrt{KL}\,\langle t_\sigma(k),t_\tau(p)\rangle\)
before the common factor \(\hbar/4\). The equal-helicity channel
vanishes. In the opposite-helicity channel the magnitude of the
polarization overlap is \([(1-\hat k\cdot\hat p)/2]^2\), as follows by
squaring the circular-vector overlap. Hence the lapse pair is
\(O_r(K^{-3})\) and the unit-clock bracket pair is \(O_r(K^{-2})\);
both define vacuum Hilbert vectors in three spatial dimensions. In the
radius-\(\Lambda\) spherical cutoff of §25 the missing *squared* bracket
norm is \(8\pi\hbar^2 |r|^8/(315\Lambda)+o_r(\Lambda^{-1})\).
Indeed its high-momentum summand, with both helicities and the Bose
factor, is \(|P_{\hat k^\perp}r|^8/(64K^4)+O_r(K^{-5})\).

For the staggered sites use \(d_i(k)=2\sin(ak_i/2)/a\), with \(p\)
unfolded across the Brillouin boundary. At the true physical lapse
positions the component phases cancel in each contraction, including
when a mode wraps. The preceding calculation then uses \(d(k),d(p)\).
Their difference is bounded by \(|r|\), and \(|d(k)|\ge2|k|/\pi\)
in the folded zone. The native mass term \(\mu^2=n^{-4}/a^2\)
introduces a small equal-helicity numerator
\[
  |d(k)||d(p)|+\mu^2-\omega_k\omega_p
  =-\frac{\mu^2(|d(k)|-|d(p)|)^2}
     {\omega_k\omega_p+|d(k)||d(p)|+\mu^2}.
\]
Thus the same summable tail is uniform for each fixed transfer and the
radiative vacuum bracket converges in norm at sharp time. This
calculation omits the homogeneous modulus. For \(r=(0,0,1),\hbar=1\)
the squared norm on the \(65^3\) wave lattice is \(0.08563\);
the spherical continuum sum through \(\Lambda=96\) gives \(0.08611\),
with \(0.08695\) after adding the leading tail. The comparison concerns
the physical wave space. Excitation of fast normal modes by the actual
uncompressed spin detector would need a separate bound.

### Displacement and the missing intermediate polarizations

For \(H[1]\) and \(H[N]\), direct canonical variation in the continuum
gives \(\xi=\nabla N\) and
\[
 \{H[1],H[N]\}=-\int p_a\cdot(\xi\times\operatorname{curl}h_a)
 =\int p_{ja}\big[\xi_i\partial_i h_{ja}+h_{ia}\partial_j\xi_i\big].
\]
The second equality uses \(\partial_jp_{ja}=0\); \(a\) is the frame
index. This is the Lie derivative of the coframe as a collection of
one-forms. Symmetrizing the variation to restore symmetric coframe gauge
does not affect a TT matrix element. Treating the same chart variable
as a covariant two-index metric would add a second index term. On
oblique modes \(k=(1,2,-1), r=(2,-1,1)\), the full two-helicity
response agrees with the coframe derivative to \(1.2\times10^{-15}\);
the norm of its difference from the two-index metric derivative is \(2.689\).
Conversion to nonlinear metric and momentum variables can affect which
quadratic terms implement a displacement.

For two varying clocks a premature restriction of the intermediate
state to TT changes even a constant translation. Write
\(C_v=i[v\times]\) and \(\Pi_v\) for the TT projector on symmetric
matrices. For lapses \(e^{irx},e^{isx}\), input \(h_k\), and output
momentum \(w=k+r+s\), the coordinate action of their reduced Poisson
bracket is
\[
 \Pi_w\big[\Pi_{k+r} C_{k+r}C_k h_k
           -\Pi_{k+s} C_{k+s}C_k h_k\big].
\]
The kinetic part supplies the second, final TT projection in each path.
In a bracket taken on all six coframe pairs before evaluation on TT
states, the intermediate projections are just symmetrization, which
drops out against the final TT bra. The unrestricted difference reduces
to \(C_{r-s} C_k h_k\) followed by \(\Pi_w\), and is the coframe Lie
derivative for \(\xi=N\nabla M-M\nabla N\) after that final projection.
The divergence energy has zero first variation on incoming TT data.

The missing intermediate components can be identified exactly. For
\(u=k+r\ne0\) set \(X=C_u C_k h=(u\cdot k)h-k\otimes(hu)\).
Then \(u^T X=0\) and \(\operatorname{tr}X=0\). After also projecting its
second index transverse to \(u\), the only piece outside the TT space
is antisymmetric and pairs to zero with every final TT tensor. The
remaining missing tensor is \((X\hat u)\otimes\hat u\) with \(X\hat u\perp u\).
Its symmetric part lies in the two longitudinal shear directions of
the linear coordinate gauge generator. For \(k=(0,0,2),\ r=(1,0,1),\
s=-r\), the three exact coefficients are \(4\) for the unrestricted
bracket, \(21/5\) for the TT-only bracket, and \(-1/5\) from the missing
directions, on each polarization. The real cosine and sine lapses have
constant displacement \(r\); the corresponding derivative eigenvalues
on this mode are \(2i\) and \(21i/10\). Here the one-form and metric
Lie derivatives coincide because the shift is constant.

The flat coframe displacement itself also has a finite radiative vacuum
vector for every Fourier shift \(\xi=u e^{irx}\), including \(u\perp r\).
Use the curl expression above for this shift, justified by integration
by parts with transverse \(p\). Skew symmetry of \(u\times\) gives the
polarization factor \((\tau-\sigma)\sqrt{KL}\,
\langle t_\sigma(k),(u\times)t_\tau(k-r)\rangle\) up to a common phase
and normalization. Equal helicities cancel. With opposite helicities
one vector index is a spectator and contributes \(O(\vartheta^2)\)
at angular separation \(\vartheta\). The other index contributes
\(O(|u|\vartheta)\), since its skew contraction vanishes at coincidence.
Multiplication by \(\sqrt{KL}\) gives \(O_r(|u|K^{-2})\). For two fixed
Fourier lapses the TT-only clock product also acts on the vacuum. The
first clock creates a pair of order \(K^{-3}\). The number-preserving
part of the second shifts one momentum by a fixed amount and costs at
most \(O(K)\); its pair-creation kernel is square-summable. All outputs
are therefore normalizable. Thus the absence of the intermediate shear
changes a finite physical matrix element even when both displacement
observables have good vacuum behavior.

At finite spin let \(P\) project on the common constraint kernel and let
\(D_N\) be the row-weighted constraint squares. Since \(D_NP=PD_N=0\),
the exact identity \(P[H_N,H_M]P=P[F_N,F_M]P\) holds for
\(H_N=R^2D_N+F_N\). The canonical calculation above identifies a
specific contribution accessible to this ordering of the measurements.
Identifying the resulting wave matrix elements with a dressed quantum
ground or with a finite-time evolution is a separate limiting problem.
[Subcell, vacuum norm and exact translation checks](scripts/tensor_staggered_cartan_clock.py).
