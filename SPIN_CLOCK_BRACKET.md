# A microscopic clock bracket and a controlled metric-dilation repair

Date: 2026-09-10

This tests the missing microscopic step in
[the conditional gravity derivation](GRAVITY_FROM_CLOCK_CONSTRAINTS.md).
A stable spin-field model gives an exact local energy commutator whose
coefficient is a dynamical spin tensor. Its spatial transformation law
fails. A finite-dimensional obstruction explains why identifying a
bounded spin observable directly with the full metric cannot satisfy
that law uniformly on every state. A logarithmic metric variable repairs
one dilation generator in a controlled low-occupation limit.

The full gap is **not closed**: neither a stable gravitational phase nor
the complete metric-dependent constraint algebra follows. The new
results distinguish an exact microscopic commutator, a uniform stencil
estimate, a finite-dimensional obstruction, and a repaired single
generator from a derivation of Einstein gravity.

## 1. An explicit positive model with a dynamical spin stiffness

Use the six transitions of the four-spin cell. Write
`X_alpha=|alpha><Omega|+|Omega><alpha|`, alpha=0,...,5, and let E_alpha
be the complete Frobenius-orthonormal symmetric tensor basis. At each
cell define

```
C_s^ij=kappa delta^ij I+gamma sum_alpha E_alpha^ij X_s,alpha,
h_s=mu N_s+M(I-P_0-N_s),           mu,M>0.             (1)
```

N_s projects onto the six active excited states. The spin Hilbert space
still has dimension sixteen per cell. Different cells commute; tensor
components within a cell generally do not. The star-transition algebra
gives, for real vectors u,v,

```
||sum_ij u_i (C_s^ij-kappa delta^ij I) v_j||
 =|gamma| sqrt((|u|^2 |v|^2+(u.v)^2)/2)
 <=|gamma| |u| |v|.                                  (2)
```

In particular `u_i C_s^ij u_j >=(kappa-|gamma|)|u|^2 I`.
The tensor is dynamical: `[h_s,C_s^ij]` is generally nonzero.

On a supplied periodic carrier let Q_x,P_x be canonical scalar-field
coordinates, and D_i the centered difference with spacing a. The scalar
sector remains the canonical field supplied by the previous large-spin
construction; it is not replaced here by four-state matter qubits.
For any real lapse profile n define the local energy generator

```
H[n]=sum_s n_s [h_s+P_s^2/2+m_phi^2 Q_s^2/2
                      +(D_i Q)_s C_s^ij (D_j Q)_s/2]. (3)
```

There is one spin cell per field vertex; the choice of carrier and
local energy assignment are model inputs. The previous quintet hopping
is absent from this diagnostic extension. No gravitational constraint
is imposed by defining H[n]. These H[n] are newly specified local energy
generators; they have not been derived from the guarded history-clock
constraints in [the local causal clock](LOCAL_CAUSAL_CLOCK.md).

For kappa>|gamma| and m_phi>0,

```
H[1]>=sum_s [P_s^2+m_phi^2 Q_s^2]/2
                    +(kappa-|gamma|) sum_s |D Q_s|^2/2. (4)
```

Thus the full finite-volume matrix Schrodinger operator is bounded
below and confining, and has a ground state. This does not establish
uniqueness or an infinite-volume phase. Keeping m_phi>0 avoids discarding
the constant field coordinate: arbitrary local lapses do not preserve
the previous relative-field reduction. The mass drops out of the
commutator below. At m_phi=0 the energy lower bound remains, but the free
zero coordinates require separate treatment.

## 2. The local energy commutator is exact

Let n,m denote diagonal matrices of lapse samples. Define the
operator-valued field stiffness matrix

```
A[n]=sum_ij D_i^T diag_s(n_s C_s^ij) D_j+m_phi^2 n I_spin,
K[n,m]=m A[n]-n A[m].                                (5)
```

All statements below hold on the common Schwartz domain of the
canonical field operators tensored with the finite spin space.
Potential terms centered at distinct cells commute because their spin
supports differ and their field coordinates commute. At one cell the
two lapses multiply the very same potential operator, so its commutator
with itself vanishes even though its tensor components need not commute.
The mixed onsite-spin/potential commutators cancel with the symmetric
factor n_s m_s. Kinetic-kinetic commutators vanish. Canonical field
commutation therefore gives exactly

```
[H[n],H[m]]/i
 =1/2 sum_xy [P_x K[n,m]_xy Q_y+Q_y K[n,m]_xy P_x].    (6)
```

The mass contribution to K cancels since n and m commute. This is an
operator identity, not a ground-state or harmonic approximation of the
spin variables. It is an energy-current identity of the type appearing
in the [Dirac-Schwinger condition](https://journals.aps.org/pr/abstract/10.1103/PhysRev.158.1608).
The full covariance conditions of that literature are not inferred
from this one identity.

Formally replacing D_i by partial_i yields

```
K[n,m] Q = C^ij(n partial_i m-m partial_i n) partial_j Q.
```

This has the desired inverse-metric-shaped coefficient. It is still
only a candidate coefficient: the scalar kinetic density, volume
factor, and spatial action on C have not been shown to be those of a
common spacetime metric.

Density weights also matter. A canonical scalar coupled to a metric q
has coefficients `1/sqrt(det q)` and `sqrt(det q) q^ij` in its kinetic
and gradient terms. Absorbing the first into the lapse would identify
the gradient coefficient here with `(det q) q^ij`, a tensor density,
rather than q^ij itself. Its spatial Lie derivative includes a density
term and must be tested with the correspondingly weighted lapse.
Equation (6) alone does not choose either identification.

## 3. A uniform consistency bound needs no smooth spin configuration

The formal replacement has a stronger finite-stencil statement. Take
real smooth profiles n,m,f,g on a fixed torus, and form the coefficient
bilinear `a^3 f^T K[n,m] g`. Discrete integration by parts gives

```
a^3 f^T K[n,m] g
 =a^3 sum_sij [n_s D_i(m f)_s-m_s D_i(n f)_s] C_s^ij D_j g_s. (7)
```

The target quadrature is
`a^3 sum_sij f_s(n partial_i m-m partial_i n)_s C_s^ij partial_j g_s`.
This compares coefficient forms, not the operator norm of unbounded
field energy generators.

Centered differentiation has error
`|D_i F-partial_i F|<=a^2 ||partial_i^3 F||_infinity/6`.
Let e_0 bound the Euclidean norm of the vector with components
`(||n|| ||partial_i^3(mf)||+||m|| ||partial_i^3(nf)||)/6`;
let d_0 bound the norm of `||partial_i^3 g||/6`, g_0 bound |grad g|,
and F_0 bound `|f(n grad m-m grad n)|`. Using (2), the operator-norm
error in (7) is at most

```
Vol (kappa+|gamma|) a^2 [e_0(g_0+a^2 d_0)+F_0 d_0].  (8)
```

The constant is independent of the number or state of the spin cells.
No spatial derivative of C occurs. It does not prove that the sequence
of operator fields C_a has a smooth or state-independent continuum
limit, nor that the field response has a gravitational pole.

For this star-transition model the audit can compute the exact norm
of the coefficient-form error without constructing a huge tensor
product. Write its local contributions as
`c_s I+sum_alpha v_s,alpha X_s,alpha`. Independent cells commute and
each star has extreme eigenvalues +/-|v_s|, hence the total norm is
`|sum_s c_s|+sum_s |v_s|`. The numerical stencil check therefore tests
the full spin-space coefficient norm, not a sampled expectation value.

## 4. Why the first bracket does not establish gravity

For an externally specified classical vector field xi, the matter
momentum generator D_m[xi], constructed from P and Q, commutes with
every C_s. If C were an inverse spatial metric, the required
transformation would instead be

```
delta_xi C^ij=xi^k partial_k C^ij
                         -C^ik partial_k xi^j-C^jk partial_k xi^i. (9)
```

At a point where xi=0 and partial_i xi^j=sigma delta_i^j, this is
`delta C^ij=-2sigma C^ij`, not zero. Such a vector field can be chosen
smoothly in a coordinate neighborhood; no global torus dilation is
assumed. Extending (6) using this matter generator for prescribed xi
therefore fails the metric transformation law. The missing geometric
part is a real algebra gap. In (6) itself the effective shift contains
C: because finite-cell C components need not commute with one another,
that composite operator can act nontrivially on C. This extra action
does not construct an independent spatial generator or prove (9).
The local energies also have not been made into first-class constraints.
For the alternative density `(det q) q^ij`, the same local dilation
would give `+4sigma C^ij` in three dimensions, again incompatible with
the zero action of D_m. Changing the density convention does not
remove the missing geometric generator.

Even allowing an arbitrary finite-dimensional self-adjoint generator G
cannot realize this dilation uniformly on the full microscopic space.
For any positive matrix C and nonzero real sigma, choose a normalized
eigenvector at its largest eigenvalue. Its expectation of i[G,C] is
zero. Consequently

```
||i[G,C]+2sigma C|| >=2|sigma| ||C||.                (10)
```

The bound is sharp: G=0 attains it. For the diagonal component of (1),
`||C^ii||=kappa+|gamma|`, so increasing the Hilbert-space dimension
alone cannot make a full-space norm error vanish at fixed parameters.
Equivalently, unitary conjugation preserves ||C||, whereas finite
dilation multiplies it by exp(-2sigma t).

This is a finite/full-space obstruction, not a no-go theorem for
emergent gravity. A growing low-occupation domain need not be invariant
under a gauge generator or metric operator. Taking that limit changes
the premise behind (10), as the following explicit repair illustrates.

## 5. A logarithmic metric repairs one generator on a controlled domain

Use R copies of the vacuum and second-singlet pair inside a symmetric
spin block. Its occupation states are |n>, n=0,...,R. The collective
transition B_R^dagger acts by
`sqrt((n+1)(1-n/R))`. Define the finite dressing

```
a_R^dagger=B_R^dagger f_R(N),
f_R(n)=(1-n/R)^(-1/2) for n<R,       f_R(R)=0.
```

This is exactly the truncated oscillator creation matrix, with
coefficient sqrt(n+1) below the top state. All operators remain
explicit finite matrices on a symmetric subspace of microscopic spins.
The dressing and the symmetric block are new model choices; selecting
that block as a stable phase is not proved.

Set d=R+1 and define, for a fixed scale ell>0,

```
Q_R=(a_R+a_R^dagger)/sqrt(2),
P_R=(a_R-a_R^dagger)/(i sqrt(2)),
h_R=ell Q_R,           C_R=kappa exp(-h_R),
G_R=2sigma P_R/ell.                                  (11)
```

C_R is strictly positive. It represents one inverse-metric dilation
component, not all six spatial metric components. The exact truncated
commutator is `[Q_R,P_R]=i(I-d|R><R|)`. The derivative formula for the
matrix exponential therefore gives

```
E_R:=i[G_R,C_R]+2sigma C_R
 =2sigma kappa d integral_0^1 exp[-(1-s)ell Q_R]
                         |R><R| exp[-s ell Q_R] ds.   (12)
```

Let P_<=n project onto a fixed occupation cutoff n<R. Q_R changes
occupation by one and ||Q_R||<=sqrt(2R). Put
`x=ell sqrt(2R)` and `L=R-n`. In the exponential series, connecting
the top state to this input sector requires at least L powers. Thus,
uniformly for 0<=s<=1,

```
||P_<=n exp(-s ell Q_R)|R>|| <= exp(x) x^L/L! =:T_R,
||P_<=n E_R P_<=n|| <=2|sigma| kappa(R+1) T_R^2.      (13)
```

There is also a stronger estimate retaining every output component.
Using `||exp[-(1-s)ell Q_R]||<=exp(x)` on the other side of (12) gives

```
||E_R P_<=n|| <=2|sigma| kappa(R+1) exp(x) T_R.       (14)
```

For fixed n and ell both bounds tend to zero: Stirling's bound gives
`log T_R=-(R/2)log R+O(R)`. Thus the result concerns the full action
on the input domain, not just matrix elements within that domain.
The full-space error still obeys (10), and generally grows. Restriction
is performed after the full commutator, not before; the low-occupation
sector is not invariant under G_R. There is no contradiction with the
finite-dimensional bound.

These matrices have a consistent infinite-oscillator target under the
embeddings `|n>_R -> |n>` into a common Fock space. On each fixed input
cutoff, `Q_R^k` agrees with `Q^k` once R>=n+k, and uniformly in R

```
||Q_R^k P_<=n|| <=sqrt(2^k (n+k)!/n!).               (15)
```

The exponential series obtained by multiplying this bound by
`ell^k/k!` is summable. Dominated convergence therefore gives
`C_R P_<=n -> kappa exp(-ell Q) P_<=n` in operator norm from this
fixed finite input space to Fock space. The target is a positive,
unbounded operator, and `G_R P_<=n` eventually equals
`(2sigma/ell) P P_<=n`. Equation (14) controls the infinitesimal
dilation defect. No finite-time evolution or physical-sector
invariance is inferred from this domain statement.

An explicit bound for that metric convergence is
`2kappa sum_{k>=R-n+1} ell^k sqrt(2^k(n+k)!/n!)/k!`.
Successive summands have decreasing ratio
`ell sqrt(2(n+k+1))/(k+1)`; once it is below one, the tail is bounded
by the first summand divided by one minus that ratio. The audit
compares the finite matrix with independent normal-ordered oscillator
matrix elements and reports this bound, which also covers the omitted
output occupations in the common Fock space.

This closes one precise subproblem: a positive metric component and
its dilation action can arise as a controlled limit of finite spin
matrices. It does not prove the full spatial Lie action, a metric
canonical phase space, or the normal-deformation brackets of GR.

## 6. What the model must now change

The direct bounded identification C=kappa I+gamma X is useful as a
stable strain coefficient and yields the exact first clock bracket.
It cannot supply unrestricted metric transformations in full-space
operator norm. The revised target uses collective logarithmic metric
coordinates with a growing approximation domain. Even this requires
care: each finite block has bounded metric spectrum, the dressing can
act on the whole block, and no uniform microscopic interaction range
or symmetric-sector ground-state selection has been proved as R grows.

The remaining tasks are the complete six-component canonical and
spatial algebra, its normal-deformation generator, a stable physical
sector, matter sources, and a controlled quantum continuum with two
gravitational poles. This note establishes none of those by assuming
Einstein's Hamiltonian. The full gravitational gap remains open.

## 7. Verification

The [audit](scripts/spin_clock_bracket_audit.py) and its
[report](data/spin_clock_bracket_audit.json) check the exact finite spin
tensor, the full spin-field commutator on a low-occupation input domain
with sufficient intermediate oscillator levels, the volume-independent
coefficient estimate, the finite dilation obstruction, and the
logarithmic repair. The [Lean module](UnifiedTheory/Audit/KFCausalSpinClockBracket.lean)
provides twelve supporting matrix and scalar algebra results, all using
only the standard Lean axioms. It does not formalize the complete
operator identity or the convergence theorem. General domain,
confinement, and exponential-tail arguments remain analytical suppliers.

The finite energy-bracket audit uses three field sites, one dynamical
sixteen-state spin cell, and two supplied algebraic stencils to include
noncommuting tensor components. It compares all output rows in dimension
1,344 on 160 input states, with enough intermediate oscillator levels;
the largest residual in six lapse pairs is below `1.36e-14`. The generic
all-cell commutator is established by the analytical cancellation
argument, not by enumerating the many-cell spin Hilbert space.

The coefficient-norm audit uses four cubic grids, from 729 to 274,625
spin cells. Its errors divided by a^2 approach 0.62 for the specified
profiles and satisfy (8) at every size. Thirty arbitrary Hermitian
generators satisfy the sharp full-space dilation bound 0.54 at the
specified parameters; the zero generator attains it.

For ell=0.4, kappa=0.25, sigma=1 and input occupation at most two, the
measured full-output dilation defects at R=4,8,12,16 are respectively
`0.1234`, `6.85e-5`, `8.68e-9`, and `4.62e-13`. Larger blocks reach
floating-point roundoff. Eight block sizes through R=64 check the
Duhamel identity, the factorial bounds, and independent normal-ordered
metric matrix elements. Bounds below roundoff are consequences of the
analytical estimates, not numerically resolved measurements. Compressing
the generators before taking the commutator instead leaves an error
about 1.70, confirming why the common input-domain convention matters.

The integrated repository build passes all 8,952 jobs. The previous
136 frozen files remain unchanged, and all 266 source references across
33 audit reports verify against their recorded hashes.

```sh
OPENBLAS_NUM_THREADS=1 python3 -W error::RuntimeWarning scripts/spin_clock_bracket_audit.py
lake env lean UnifiedTheory/Audit/KFCausalSpinClockBracket.lean
```

## 8. Restoring the original mobile quintet

Restore the positive exchange on every neighboring pair,
\[
 T_{rs}=t\sum_\alpha(b^\dagger_{r\alpha}-b^\dagger_{s\alpha})
                         (b_{r\alpha}-b_{s\alpha}).
\]
Its exact one-quintet restriction is \(K=\mu I+tL\), with the unscaled positive graph Laplacian \(L\). Write the traceless part of the matter coupling in (3) as \(g\sum_s N_sX_s^\alpha O_s^\alpha\), with \(O_s^\alpha=E_\alpha^{ij}(D_iQ)_s(D_jQ)_s/2\). The singlet-trace transition can also be retained. Project onto a specified quintet polarization for the following bond calculation. [Original microscopic Hamiltonian, Eq. (7)](MICROSCOPIC_SPIN_TWO_SEED.md)

Let the bond lapse be \(\theta N_r+(1-\theta)N_s\). Evaluate the antisymmetrized mixed commutator on the spin vacuum, between identical real scalar wavefunctions. Write \(o_s=\langle O_s^\alpha\rangle\) and \(w_{rs}=N_rM_s-M_rN_s\). Its one-quintet output on this bond is exactly
\[
 g t\,w_{rs}(|s,\alpha\rangle-|r,\alpha\rangle)
          [(1-\theta)o_r+\theta o_s].
\]
Indeed \(T_{rs}X_r^\alpha\Omega=t(|r,\alpha\rangle-|s,\alpha\rangle)\), while \(T_{rs}\Omega=0\). The onsite energies cancel between the two lapse orders. Gravity alone annihilates the vacuum. In the matter commutator the scalar kinetic-gradient terms have zero expectation in a real wavefunction because their anticommutators of one momentum with one coordinate are odd under time reversal. Two spin transitions have even occupation parity and cannot reach a single quintet. In particular the noncommuting components of the hard-core frame do not contribute to this matrix element. Distinct-site scalar potentials commute, and at each one site the two lapses multiply the same potential.

Take \(N=1\), \(M_s=e^{iqx_s}\) and a constant anisotropic scalar stress. Sines and cosines give real lapse experiments. A spatial average of real displaced field packets with translated sinusoidal means realizes this stress on a periodic axis. For every choice of the bond-lapse fractions, the mixed output is \(t\lambda(q)\) times the vacuum-to-one matrix element of the matter port itself, with \(\lambda(q)=4\sum_j\sin^2(aq_j/2)\). Changing the scalar stress changes this result while keeping its mean canonical spatial momentum zero. A purely geometric spatial generator has the same expectation in the two scalar preparations. This rules out the sum of that generator and the usual matter momentum as the complete bracket for these microscopic ports.

At fixed physical volume \(V\), with measure \(a^3\) in the matter coupling, the normalized one-particle matrix element of the port is \(g_a o\sqrt V\,a^{3/2}\). The same factor multiplies the mixed output. When \(t_a a^2\to D>0\) their ratio tends to \(D|q|^2\). An absolute continuum obstruction requires a finite nonzero normalized frame vertex. For fixed bounded \(g_a\) on these single cells both matrix elements tend to zero. This calculation supplies no finite vertex in that limit.

### What can be changed by assigning a different local clock

Allow arbitrary self-adjoint gravitational lapse assignments for which the spin vacuum is an eigenvector. Let \(K_M\) denote the compression onto the one-particle readout after subtracting its vacuum eigenvalue. For the onsite matter transition and \(N=1\), cancellation on all elastic stress profiles would require
\[
                 K_M o = K M o
\]
where \(M\) multiplies site amplitudes. The scalar experiments can test all real profiles on an odd periodic axis. The centered derivative has image \(\mathbf1^\perp\) there. Differences from the undisplaced real Gaussian give the squared profiles \((D\phi)^2\). Their linear span contains the squares of every \(e_i-e_j\) and hence all site profiles on at least three sites. For the six-component coframe, an axis gradient excites a fixed vector of trace and quintet components. Compress onto that same unit vector on input and output. Its hopping coefficient is \(t\) times the nonzero squared quintet fraction, and its onsite energy is a constant. The argument also permits other lapse assignments to mix polarizations before this compression.

The exact minimum of \(\|KM-K_M\|\) over Hermitian matrices \(K_M\) is \(\|[K,M]\|/2\), attained at \(\{K,M\}/2\). Taking the skew-Hermitian part proves the lower bound. For the symmetrically weighted exchange, adding \(t\sum_s(LM)_s b_s^\dagger b_s\) to the normal generator cancels the *constant*-stress signal while leaving the uniform Hamiltonian fixed. Half that addition gives the norm-minimizing assignment. Either leaves a nonzero mixed signal on some profiles when \([K,M]\ne0\). This tests improvements of the gravity density while holding the onsite matter readout fixed.

### A filtered frame that cancels the projected mixed bracket

For \(\mu>0\) replace the one-particle readout by \(WMo\), where \(W\) is an invertible translation-invariant filter. Cancellation with a uniform first lapse for every profile forces \(K_M=KWM W^{-1}\). Self-adjointness for every real diagonal \(M\) is equivalent to \(W^\dagger K W\) commuting with every such \(M\). It must be diagonal, and translation invariance makes it a scalar. For a single polarization, a positive translation-invariant filter that preserves constant fields is consequently fixed:
\[
 W=\sqrt\mu\,K^{-1/2},\qquad K_N=K^{1/2} N K^{1/2},\qquad
 K_N W M-K_M W N=0 .
\]
A general invertible filter retains a right unitary factor. The displayed positive choice cancels the vacuum-to-one mixed term for every pair of lapses and every stress profile, including nonuniform ones.

This assignment has an explicit realization on the original spins. In each mobile polarization take \(B_y=\sum_x(K^{1/2})_{yx}b_x\), assign \(\sum_y N_y B_y^\dagger B_y\) to the gravity clock, and replace the matter transition at \(y\) by \(\sum_x W_{xy}X_x\). The uniform Hamiltonian \(\sum_y B_y^\dagger B_y=b^\dagger Kb\) is exactly the original onsite and exchange Hamiltonian in the mobile sector, including hard-core occupations. Inactive-sector penalties can retain their onsite assignments. The positive heat-kernel integral for \(K^{-1/2}\) gives entrywise nonnegative weights with each row summing to one. Thus averaging a uniformly positive bounded stiffness in this way preserves its lower bound. An immobile trace mode can retain the identity filter.

The new lapse densities and matter port generally have infinite spatial support. On the infinite lattice a scalar finite-range filter would require its Laurent symbol to obey \(w^* K w=\mathrm{const}\), which would make the nonconstant nearest-neighbor Laplacian plus mass a Laurent-polynomial unit. Only nonzero monomials are units. For fixed positive gap the matrix kernels have exponential tails, as also follows from analyticity of their symbols in a strip. When \(t_a a^2\to D\), their long-wavelength length scale is \(\sqrt{D/\mu}\). At zero gap the constant mode makes the inverse singular. For the hard-core spin algebra the exact cancellation shown above is restricted to the vacuum transition. An occupied orthogonal quintet already gives a finite residual on one bond. Full spatial covariance, the matter-only bracket of the filtered coframe, and closure on a physical interacting state remain open.

The independent test uses the original 256-dimensional eight-spin bond and all six coframe components, two three-dimensional scalar gradient stencils, uniform and nonuniform stress, and five choices of lapse sharing. A single quadratic field insertion on a displaced Gaussian uses at most two oscillator excitations, which suffice to evaluate its elastic product with a second insertion. The largest mixed-matrix error was \(2.8\times10^{-17}\). The matter-only and gravity-only matrix elements were below \(1.4\times10^{-17}\). [Mixed bracket and filtered-frame checks](scripts/tensor_spin_clock_mixed_hopping.py)

### Occupied cells and a volume-uniform error estimate

The occupied-state defect has an algebraic origin. On the two-site mobile space the dressed remote transitions have the form \(Y_2^\alpha=vX_1^\alpha+uX_2^\alpha\), where \(u,v>0\) and \(u\ne v\) for \(t>0\). For distinct polarizations \([X^\beta,[X^\beta,X^\alpha]]=X^\alpha\). The corresponding double commutator of remote transitions yields \(v^3X_1^\alpha+u^3X_2^\alpha\). These two combinations span both local transitions. If the matter experiment can vary every polarization and site's stress independently, exact mixed cancellation on all states would require each normal density to commute with all transitions at the other port. It would then commute with all local transitions on both cells. Those transitions generate the full matrix algebra on each vacuum-plus-quintet space, as is seen by multiplying transitions of distinct flavors to obtain matrix units. Both normal densities would be scalar there, contrary to the observed hopping. On the stated eight-spin test the chosen dressed generators gave a mixed norm of \(1.0\times10^{-16}\) on the vacuum and \(0.04695\) on one occupied orthogonal polarization.

There is a controlled low-occupation limit. At each site use \(R\) permutation-symmetric active copies and \(b_{x\alpha}=R^{-1/2}\sum_j b^{(j)}_{x\alpha}\). For mobile flavor indices \(\alpha,\beta\) write
\[
 [b_{x\alpha},b^\dagger_{x\beta}]
    =\delta_{\alpha\beta}-F_{x,\alpha\beta}/R,\qquad
 F_{x,\alpha\beta}=\delta_{\alpha\beta}n_x+
       \sum_j |\beta\rangle_j\langle\alpha|_j .
\]
Let \(P_{\le n}\) project onto at most \(n\) excitations across the graph. In each local occupation sector the matrix-unit sum has norm at most \(n_x\). Hence \(\sum_x\|F_x\psi\|^2\le4n^2\|\psi\|^2\). Also \(\sum_x b_{x\alpha}^\dagger b_{x\alpha}\le\sum_x n_x\). In the symmetric occupation basis a lowering has coefficient \(\sqrt{n_{x\alpha}(R-n_x+1)/R}\).

Put \(A=K^{1/2}\), \(\ell_A=\max_x\sum_y|A_{yx}|\) and \(w_{yz}=N_yM_z-M_yN_z\). Write \(P_{\rm m}\) for a matter input domain with \(O_*=\sup_{z,\beta}\|O_z^\beta P_{\rm m}\|<\infty\); the norm retains all output states. The scalar test with prescribed elastic stress can instead use \(O_*=\sup|o_z^\beta|\). The creation part of the residual for each pair of flavors has, up to sign and \(g/R\), the form \(\sum_{s,x}b_s^\dagger D_{sx}F_x\), with
\[
 D_{sx}=\sum_{y,z}A_{ys}A_{yx}W_{xz}w_{yz}O_z^\beta .
\]
Both the row sum and column sum of \(\|D_{sx}P_{\rm m}\|\) are at most \(\ell_A^2\|w\|_\infty O_*\), since \(W\) is nonnegative and stochastic. The block Schur bound controls this middle matrix. Creation synthesis on spin-number \(\le n\) has norm at most \(\sqrt{n+1}\) by the adjoint of lowering analysis. Apply these estimates in the reverse order for the annihilation term, which lowers the total spin number before the \(F\) synthesis. For \(f\) mobile polarizations the entire antisymmetrized mixed commutator obeys
\[
 \|B_{\rm mix}(P_{\le n}\otimes P_{\rm m})\|
 \le {2|g| f^2\over R}\ell_A^2\|w\|_\infty O_*
        \big[n\sqrt{n+1}+(n-1)_+\sqrt n\big] .
\]
The central term cancels exactly. On a graph of maximum degree \(z\), \(\ell_A\le2\sqrt{\mu+zt}-\sqrt\mu\). Indeed \(A\) has row sum \(\sqrt\mu\) and nonpositive off-diagonals by the heat-kernel formula for the square root, and \(A_{xx}\le\sqrt{K_{xx}}\). These constants are independent of the number of vertices. For fixed \(n,\mu,g,O_*\), in the dispersive scaling \(t_a\asymp a^{-2}\), the error vanishes if \(R a^2\to\infty\).

For a **globally bounded** stress port, the estimate also controls its time integral under the coupled evolution on a fixed graph. Let \(J\) be the driving lapse. Its number-raising block from spin number \(k\) has norm at most \(C\sqrt{k+1}\), where \(C=|g|f O_*\|J\|_2\). This uses the contraction of the stochastic symmetric \(W\) on site \(\ell^2\). The other terms preserve number or are the adjoint block. For \(p(k)=(k+1)^3\), \(p(k+1)-p(k)\le7(k+1)^2\). Estimating adjacent-sector inner products gives \(|d\langle p\rangle/dt|\le14 C\langle p\rangle\). Thus \(\langle p\rangle_T\le e^{14CT}\langle p\rangle_0\). Each residual output number has only two input numbers, so its norm on an evolving state is bounded by a constant times \(|g|f^2 O_*\ell_A^2\|w\|_\infty \langle p\rangle^{1/2}/R\). Integration over bounded time preserves the vanishing error along sequences for which the displayed constants and initial moment are uniformly controlled. For the original scalar gradient stress a finite input cutoff is insufficient for this argument, since the coupled dynamics can leave it. The filter also retains its physical length scale. The two-polarization, two-site check on all states with total occupation at most two gave \(R\|B_{\rm mix}\|=1.792,2.077,2.207,2.269,2.300\) at \(R=4,8,16,32,64\). [Collective two-site check](scripts/tensor_spin_clock_mixed_hopping.py)

## 9. What independent local clock histories actually enforce

Give every elementary clock two readings and allow a single clock to advance at each edge \(v\to w\) of the resulting graph. For a fibre gate \(U_{wv}\), the positive history Hamiltonian has quadratic form
\[
 \langle\Psi,H_{\rm hist}\Psi\rangle=\sum_{v\to w}
     \|\Psi(w)-U_{wv}\Psi(v)\|^2 .
\]
A zero-energy state is determined by one root vector fixed by every closed-path unitary; the other values are its parallel transports. This follows by transport along a spanning tree. On a square with loop eigenangle \(\chi\) the four eigenvalues are \(2-2\cos[(\chi+2\pi j)/4]\), \(j=0,1,2,3\), by diagonalizing the twisted cyclic shift. The lowest penalty is \(\chi^2/16+O(\chi^4)\) near zero. The test is sensitive to an operator loop even when its phase expectation in a chosen vacuum vanishes. The clocks and history Hamiltonian are specified microscopic degrees of freedom in this test. [Multi-time consistency](https://arxiv.org/abs/1308.1065)

**An exchange vacuum and its surviving states.** On a periodic spin-half ring take the elementary positive triplet projectors \(P_j=(1+S_{j,j+1})/2\), with \(S\) an exchange of the two spins. Advance clock \(j\) with \(U_j=e^{-i\tau P_j}\). On three neighboring sites the two neighboring gates commute on the total spin-\(3/2\) space. On the spin-\(1/2\) multiplicity doublet the two exchanges are Pauli reflections with axes of scalar product \(-1/2\): their product is a three-cycle, with eigenvalues \(e^{\pm2\pi i/3}\). The loop \(U_jU_{j+1}U_j^\dagger U_{j+1}^\dagger\) consequently has the two angles
\[
 \chi_\pm=\pm 2\arcsin\big[(\sqrt3/2)\sin^2(\tau/2)\big].
\]
This follows by multiplying the two Pauli rotations, giving half-trace \(1-3\sin^4(\tau/2)/2\). Thus for \(\tau\notin 2\pi\mathbb Z\), requiring every adjacent clock square to have zero penalty forces each consecutive triple to be symmetric. Every adjacent transposition then fixes the root state, and conversely every globally symmetric spin state defines a parallel history. On \(L\ge4\) sites the exact physical dimension is \(L+1\). All elementary clock energies are \(+1\) there. The consistency test imposed loop invariance without selecting zero scalar constraint energy.

The actual infinitesimal loop operator is \(C_j=[P_j,P_{j+1}]/i\). Its square equals \(3/16\) times the spin-\(1/2\) projector on the triple. Using the sum of the three transpositions to obtain the spin-\(3/2\) projector gives
\[
 \sum_j C_j^2=\frac1{16}
 \left[2\sum_j(1-S_{j,j+1})+\sum_j(1-S_{j,j+2})\right].
\]
The one-magnon eigenvalue is \([4(1-\cos k)+2(1-\cos 2k)]/16\sim3k^2/8\). An exact zero-penalty projection and a finite energy window therefore affect long wavelengths differently. Subtracting an arbitrary scalar reference energy from each \(P_j\) leaves every clock commutator unchanged. Adding a single common Berry phase to an adjacent loop cannot cancel both opposite nonzero eigenangles.

There is an independent spatial test. With \(H[N]=\sum_j N_jP_j\), choose lapses \(N_j=\cos(qj), M_j=\sin(qj)\) at an allowed nonzero wave number. The exact clock bracket is \([H[N],H[M]]/i=\sin q\sum_j C_j\). On a one-magnon plane wave the latter sum has eigenvalue \(\sin k(1-\cos k)\). Indeed the difference between a consecutive three-cycle and its inverse summed over all triples is \(2(T-T^{-1})-(T^2-T^{-2})\), where \(T\) is the physical one-site translation. The normal clock bracket is cubic at small \(k\), whereas \( (T-T^{-1})/(2i)\) has eigenvalue \(\sin k\). A constant gain fails for two distinct arbitrarily long wavelengths. Compensating an elementary square with \(e^{i\tau^2 C_j}\) also leaves an operator error of order \(\tau^3\), as the noncommuting gates require the higher terms of their group composition.

**A converse for freely chosen clock gates.** For any finite microscopic Hamiltonian \(H=\sum_x h_x\), take \(B(\mathbf t)=\sum_x t_xh_x\) and \(U(\mathbf t)=e^{-iB(\mathbf t)}\). Then
\[
 H_x(\mathbf t)=i(\partial_xU)U^\dagger
   =\int_0^1 e^{-isB(\mathbf t)}h_x e^{isB(\mathbf t)}ds .
\]
The exact clock curvature \(\partial_xH_y-\partial_yH_x+i[H_x,H_y]\) vanishes identically. On the diagonal \(U(t,\ldots,t)=e^{-itH}\) reproduces the given dynamics, including that of the exchange model. With finite-range interactions of bounded strength and bounded clock readings, the integral has the usual exponentially small Lieb–Robinson spatial tails. Alternatively a fixed-depth ordered product of local circuit gates gives strictly local clock-dependent generators and reproduces its prescribed circuit on the diagonal. Thus clock-dependent rules can make every microscopic fibre state give a consistent history. A refoliation test needs a physical rule relating local normal advances to a separately measurable spatial relabeling. In a parametrized continuum theory the path derivatives can also contain embedding and anomaly terms. [Continuum embedding example](MICROSCOPIC_METRIC_WARD.md)

**An obstruction to a finite-dimensional exact repair.** The three spatial circle descriptors \(d_0=\partial_x,\ d_s=\sin x\,\partial_x,\ d_c=\cos x\,\partial_x\) already satisfy \([d_0,d_s]=d_c,\ [d_s,d_c]=-d_0\). For any finite-dimensional anti-Hermitian candidates define \(R_1=[D_0,D_s]-D_c\) and \(R_2=[D_s,D_c]+D_0\). The positive Hilbert–Schmidt pairing satisfies \(\langle[A,B],C\rangle=\langle A,[B,C]\rangle\), hence
\[
 \|D_c\|_{\rm HS}^2+\|D_0\|_{\rm HS}^2
 \le\|R_1\|_{\rm HS}\|D_c\|_{\rm HS}+\|R_2\|_{\rm HS}\|D_0\|_{\rm HS}.
\]
Thus the joint defect has norm at least the joint norm of \(D_0,D_c\), also with normalized traces. Removing scalar phases by taking traceless parts gives the same bound. This rules out an exact nontrivial realization of even this global spatial triple by internal unitary matrices on the entire finite Hilbert space. Embedding derivatives, an unbounded continuum representation or convergence on a restricted portion of the Hilbert space evade this hypothesis.

**A positive oscillator with an operator-valued return.** One harmonic oscillator gives an explicit control for that distinction. On its finite-particle core define \(K_0=(N+1/2)/2,\ K_+=a^{\dagger2}/2,\ K_-=a^2/2,\ K_s=(K_++K_-)/2,\ K_c=(K_+-K_-)/(2i)\). Their Hermitian brackets divided by \(i\) satisfy the two displayed global identities and \([K_c,K_0]/i=K_s\). With occupation truncated at \(n=J\) the only defect of these three relations is \([K_s,K_c]/i+K_0\); it is diagonal, equal to \((n+1)(n+2)/8\) on \(n=J-1,J\), and exactly zero below them. Positive stable oscillator Hamiltonians can implement a squeeze by composing quarter periods of \( (p^2+\omega^2 q^2)/2\) at different \(\omega\), followed by an ordinary phase rotation.

Two perpendicular squeezes of strengths \(u,v\) have the Bogoliubov product \(g\) with \(g_{11}=\cosh u\cosh v-i\sinh u\sinh v\). Restore the vacuum covariance by composing with the inverse of the unique positive squeeze in \(g=S R\). The remaining rotation has \(\theta=\arg g_{11}=-\arctan(\tanh u\tanh v)\). On the continuously lifted oscillator it is \(e^{i\theta(N+1/2)}\), which can be tested on distinct occupation levels against the independent phase-rotation generator. At \(u=.24,v=.32\), the predicted angle is \(-0.0727589002\); a calculation retaining \(n\le75\) reproduces the output on the first five input states with norm error \(2.6\times10^{-13}\). This realizes a global noncommutative loop. Its compact generator measures the oscillator phase, and a three-dimensional spatial diffeomorphism or gauge constraint would require additional microscopic observables. The exchange-clock history and oscillator calculations use the full gate matrices. [Reproducible loop tests](scripts/tensor_local_clock_holonomy.py)
