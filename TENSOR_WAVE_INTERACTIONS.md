# Can the spin tensor waves gravitate?

The [joint free-wave limit](TENSOR_WAVE_VOLUME_LIMIT.md) controls a
one-quantum excitation. Its estimates also determine what happens when two
packets meet. In the specified limit the outgoing packets evolve freely.
For the separate candidate with the supplied curvature cubic, the leading
tree-level exchange between two crossing rays misses an entire pole at a
45-degree crossing angle. Both are tests of physical interactions.

The [nonlinear constraint calculation](#a-quadratic-source-inside-the-spin-constraint)
tests the proposed $C(B-\kappa\Gamma(B,B))$ deformation. On the regular
weak-field branch, a bounded local $\Gamma$ contributes zero to the
forward pole, including at finite static penalty.

There is a constructive weak-field result. The source kernel that restores
the missing pole can be derived from Lorentz covariance, conservation, and
the two propagating tensor polarizations. It has a spatially local
constrained realization, with one overall strength and no additional wave
modes. It is an extension of the effective theory. Its emergence from the
spin Hamiltonian remains open.

A [modified six-component model](#sourcing-the-existing-scalar-and-momentum-constraints)
recovers the Newtonian sign and the leading forward pole between two of its
own classical tensor waves. Its simplest square completion fails an
[independent helicity test](#a-finite-angle-test-of-the-squares-quartic).
The [fourth-order reconstruction](#fourth-order-reconstruction-from-helicity)
cancels that discrepancy exactly and retains the Newtonian and wave poles.
Its coefficients can also be determined from forbidden scattering channels
within a specified family of interactions.
The construction also admits a finite-spin
limit for prescribed static sources. The quantum result has a narrower scope
than the classical self-interaction calculation.

The [five-graviton calculation](TENSOR_LOCAL_GR_PARENT.md#an-independent-five-graviton-test)
disproves full Einstein tree scattering for this polynomial. A replacement
on the same six metric coordinates gives the exact weak-field classical
Hamiltonian as [local positive squares](TENSOR_LOCAL_GR_PARENT.md#a-local-sum-of-squares-to-every-order-in-weak-strain)
when supplied with the geometric constraints.

On vacuum initial data a [sixth-order energy test](#a-sixth-order-vacuum-test-and-an-exact-conformal-correction)
distinguishes the prescribed positive completion from GR and yields an
all-order correction on conformally flat maximal slices. A
[constraint-surface counterexample](#testing-the-scalar-constraints-before-gauge-fixing)
and a [construction of geometric generators](#an-ungauged-geometric-generator-on-the-same-spin-blocks)
give separate tests of the gravitational gauge symmetry.

## Packet evolution in the free spin family

Use the same $R=L^{32}$, mass regulator $r=L^{-4}$, cutoff $M=L^8$, and
slow clock as in the wave proof. Let $P_n$ here denote the subspace of at
most $n$ *physical oscillator quanta above the squeezed reference vacuum*.
The occupation cutoff in that proof instead uses the original onsite
occupation $N$. Fix $n$ independently of $L$. The claim below is in
operator norm on $P_n$, including superpositions over arbitrarily many
momentum configurations in that subspace.

Write $\chi=\chi(N/M)$ for the number cutoff, $I_R$ for the physical
isometry, $P_R$ for the actual constraint-kernel projector, $D_R$ for the
fast constraint, $F_R$ for the slow part, and $F_{\rm ref}$ for the
compressed canonical Hamiltonian. Define

$$
 J_0=I_R\chi,\quad A=(R^2D_R)^+(1-P_R)F_RJ_0,\quad J=J_0-A .
$$

The inverse only acts through occupation $2M+2$. On $P_n$, uniformly
in volume,

$$
 \|(J-1)P_n\|=O_n(L^{-12}),\qquad
 \|(H J-J F_{\rm ref})P_n\|=O_n(L^{-5}).
$$

For the first estimate the previous number-moment argument starts with
any vector in $P_n$. Each application of $N$ uses at most two additional
reference quanta; its norm there costs at most $C_n V L^2$. The fourth
moment bound gives a norm tail $O_n(L^{-12})$ at $M$. The kernel
isometry costs $O(M^2/R)$ and the correction costs $O(B_*/b)$, where
$B_*=O(L^{11})$ bounds the slow operator and $b\ge cL^{60}$ bounds the fast
gap on this window. Here $1$ denotes inclusion in the common occupation
chart.

For the second estimate expand the residual exactly:

$$
 HJ-JF_{\rm ref}
 =P_RF_RJ_0-J_0F_{\rm ref}-F_RA+A F_{\rm ref}.
$$

The first difference costs $O(VM^3/R)+O_n(L^{-9})$, using the physical
compression estimate and the cutoff commutator from the wave proof.
$F_{\rm ref}$ preserves $P_n$ and has norm $O_n(V)$ there, including
vacuum energy. The last two terms thus cost $O_n((B_*+V)B_*/b)$. These
are simultaneous operator estimates; summing separate errors over the
number of Fourier modes would give a weaker result.

On $P_n$, $J$ can be replaced by the isometry $W=J(J^\dagger J)^{-1/2}$
where the Gram operator is restricted to $P_n$. The change is
$O_n(L^{-12})$. Applying Duhamel's identity first to $J$ yields

$$
 \big\|W^\dagger e^{-it(H-E_H)}W
       -e^{-it(F_{\rm ref}-E_{\rm ref,0})}\big\|_{P_n}
 \le C_n (L^{-12}+|t|L^{-5}).
$$

Here the ground energies differ by $O(L^{-5})$. In particular, prepare two
crossing momentum packets and detect two packets in different outgoing
momentum cones disjoint from the incoming ones. The free transition
amplitude is zero. The same spin amplitude tends to zero even at growing
times, for example $|t|=L^{1/2}$ before a box crossing. For general packets
the limiting answer is exactly the symmetrized product of the two
one-particle evolutions. This test can use fixed small nonzero momenta in
lattice units as $L$ increases; it does not infer zero coupling merely
from a kinematic limit in which even the Einstein amplitude vanishes.
It concerns the selected finite-particle sector of this family. There
is no finite-box LSZ or nonperturbative quantum-gravity assumption here.

For comparison, the tree amplitude of low-energy Einstein gravity for
physical helicities $++\to++$ has magnitude $8\pi G |s^3/(tu)|$ in standard
relativistic normalization. At right-angle scattering with beam momentum
$p$, $s=4p^2$ and $t=u=-2p^2$, giving $128\pi Gp^2$. It is nonzero at
each fixed $p>0$ and $G>0$. Wave packets supported near such a configuration
can detect a connected amplitude. A regular change of field variables
that preserves the one-particle asymptotic identification preserves this
distinction. Singular identifications or new interactions require their
own dynamical test. [Einstein amplitude, Eq. 1](https://arxiv.org/pdf/hep-th/9901156)
· [Field redefinition theorem](https://doi.org/10.1016/0029-5582(61)90056-6)

### An inelastic test independent of the metric interpolator

The [one-graviton band count](TENSOR_WAVE_VOLUME_LIMIT.md#resolving-the-exact-one-graviton-doublet-at-every-nonzero-momentum)
identifies an exactly odd doublet at each nonzero momentum of the
original six-channel Hamiltonian for sufficiently large boxes. For any
operator $O$ applied to the even vacuum, its matrix element to that
doublet depends only on $(O-ZOZ)/2$. This includes nonlinear candidate
metric operators. Two independently prepared quanta from the identified
species have even total parity and three have odd total parity. More
precisely the fixed-particle encoding $W$ above intertwines the reference
and microscopic parity, since every map in its construction does.
Hence for the two- and three-particle encoded packets,
$$
 \langle W\psi_3,e^{-itH}W\psi_2\rangle=0
$$
at every time, with no constants depending on their separation. Regular
interpolators that extract the same asymptotic particles give the same
selection rule. An unfiltered product of local operators can also
prepare other particle sectors.

The possible emission of unobserved soft quanta needs a different bound.
The full-output Duhamel estimate before taking $W^\dagger$ above places
the evolved two-particle state within $C(L^{-12}+|t|L^{-5})$ in norm of
its freely evolved encoded two-particle state. For a positive detector
effect bounded by one which annihilates the encoded at-most-two-particle
space, its probability is therefore at most the square of this error.
This bound includes any number of unobserved quanta. It applies on the
stated time scale, in particular for separated packets prior to winding
around the box. It uses the free-parent comparison in addition to parity.

Einstein gravity has a nonzero real-kinematics $2\to3$ tree on an open set.
In units with the common coupling stripped, use all-outgoing null momenta
$(-6,0,0,-6),(-6,0,0,6),(3,3,0,0),(4,0,4,0),(5,-3,-4,0)$.
With $\lambda=(1,(p_x+ip_y)/(E+p_z))$ and $(0,1)$ on the second leg,
the five-point KLT expression in the repository gives exactly
$(1008+3456i)/5$ for $--+++$. The magnitude 720 uses the stated rational
spinors; little-group normalization changes that number. All pair
invariants are nonzero. Rescaling all physical momenta gives the same
nonvanishing helicity channel at arbitrarily low fixed energies in
canonical spinor normalization. Wave packets localized near one such
configuration can retain a nonzero leading transition. This is a tree
comparison, without an assumption of an infrared-finite exclusive
quantum-gravity S-matrix. A redefinition preserving the selected
asymptotic states cannot repair the zero of the microscopic dynamics.
[Independent five-point calculation](scripts/tensor_five_graviton.py) ·
[Exact rational-spinor witness](scripts/tensor_kernel_and_shell.py) ·
[Gravity tree relations](https://arxiv.org/abs/hep-th/9811140)

The infinite-volume free Fock representation explains why an even
finite-norm composite cannot supply a second copy of this particle pole.
With continuum massless dispersion the sum of two or more positive null
momenta is null only for collinear momenta pointing the same way.
That set has zero product momentum measure. The same measure-zero result
holds for the lattice dispersion: at zero mass the chord identity in the
band proof gives strict subadditivity whenever both chord lengths are
positive. The spectral projection onto the nonzero one-particle energy
surface is therefore zero on every fixed multiparticle summand and hence
on their Hilbert direct sum. A sequence with a homogeneous quantum whose
energy tends to zero is a genuine finite-box resolution issue. It need
not have a nonzero norm limit in this Fock representation. Neither
argument excludes a different phase or a different Hamiltonian.

## A forward-exchange test of the supplied cubic

Now test the classical long-wavelength, tree-level interaction of the
*different* parent with the 93-term curvature cubic. Let a hard wave
travel along a unit vector $n$ with polarization $e$, $en=0$ and
$\mathrm{tr}\,e=0$. The term with an undifferentiated, slowly varying
strain $h$ and hard field derivative $\partial_i H=n_i e$ is

$$
 C_3(h;n\otimes e,n\otimes e)
 =-\tfrac12(h_{ij}n_i n_j)\,\mathrm{tr}(e^2).
$$

It suffices by rotational covariance of the continuum curvature contraction
to take $n=\hat x$. Substituting the two arbitrary real polarization
amplitudes into the actual polynomial gives
$-h_{xx}(e_+^2+e_\times^2)/2$. The check uses the coefficient-table order
$xy,xz,yz$ after converting from the spin order $xy,yz,zx$. Terms with a
derivative on the soft field carry an extra soft momentum. The factor
multiplying the leading spatial stress is the same for both polarizations.
[Coefficient derivation](COLLECTIVE_GRAVITY_COUPLING.md)

In the canonical $U=g=1$ convention, the traveling hard wave has
$|\pi|^2=|\nabla H|^2=\mathrm{tr}(e^2)$, so its energy density is
$\mathrm{tr}(e^2)$. The parent's interaction $\chi C_3$ therefore couples
a soft tensor to this ray as $-(\chi/2)h_{ij}T_{\rm ray}^{ij}$. With the
same canonical normalization on matter, the matching below gives
$8\pi G_{\rm match}=\chi^2/4$. The completion's leading strength is thus
fixed once the supplied cubic coefficient is chosen; its value in physical
units is an additional question.

Take the small exchanged momentum along $z$ at zero energy transfer. Let
the hard beams tend to directions $n,m$ in the $xy$ plane, with angle
$\theta$. This is on-shell forward kinematics: assign opposite longitudinal
components $\mp k/2$ to the two incoming momenta and reverse them on the
outgoing legs, keeping their transverse components fixed. The energies do
not change. In the limit the spatial source on either line is proportional
to $n_i n_j$ or $m_i m_j$. For the soft TT propagator take the transverse
trace away from each source. The coefficient of its $1/k^2$ pole, apart
from the common coupling and hard energies, is

$$
 R_{\rm TT}(\theta)=\cos^2\theta-\tfrac12.
$$

For conserved null-ray stresses $T^{\mu\nu}=E(1,n)^\mu(1,n)^\nu$ the
covariant Einstein numerator instead gives

$$
 R_{\rm GR}(\theta)=(1-\cos\theta)^2 .
$$

**At $\theta=\pi/4$ the TT-only residue vanishes and the Einstein residue
is $3/2-\sqrt2>0$.** A rescaling of the cubic cannot fix a zero residue.
The other tree exchange channels are away from their poles at this
crossing angle. This benchmark can also be read directly from the exact
Einstein $++\to++$ amplitude quoted above: as $t=-k^2\to0$, $u\to-s$
and $s\to 2E_1E_2(1-\cos\theta)$. Dividing the magnitude by the external
state normalization $4E_1E_2$ gives the pole
$8\pi G E_1E_2(1-\cos\theta)^2/k^2$. A local analytic contact term on
the four external TT legs is regular in the transfer and cannot supply the missing $1/k^2$.
Normal-ordering conventions and a local classical sextic guard do not
produce this tree pole. This result tests the supplied cubic with only TT
exchange and regular contacts; constraint-mediated nonlocal quartics,
additional soft modes, and new nonperturbative phases lie outside it.
The 45 degrees is the angle *between the incident rays*. The small
scattering deflection is a separate angle.

## Deriving and realizing the missing response

Use signature $(-,+,+,+)$ and conserved symmetric stress tensors. Assume a
universal stress coupling, Lorentz covariance, and one simple massless
pole with two helicities at leading two-derivative order. The possible
pole numerator between conserved sources is proportional to
$T:T'-a\,\mathrm{tr}_4 T\,\mathrm{tr}_4 T'$. Terms containing the transfer
contracted into a source vanish. At null transfer a source with purely
transverse, isotropic two-dimensional stress has zero tensor-helicity
residue. Its contraction fixes $a=1/2$. This fixes the long-range
response up to an overall coupling; local analytic contact terms remain
free. [Propagator normalization](https://arxiv.org/abs/gr-qc/9405057)

For nonzero spatial transfer let $k=|\mathbf k|$, $u=\omega/k$,
$\rho=T^{00}$, $\mathbf j=T^{0i}$, $\tau=T^{ii}$, and $S$ be the
two-dimensional traceless transverse projection of $T^{ij}$. With the
transfer along $z$, conservation gives $j_z=u\rho$ and $T^{zi}=uj_i$.
Substitution and collection of powers of $u$ give the exact identity
off the wave pole, with the residue obtained by continuation,

$$
 \frac{T:T'-\tfrac12\mathrm{tr}_4T\,\mathrm{tr}_4T'}{k^2-\omega^2}
 =\frac{S:S'}{k^2-\omega^2}
 +\frac{\rho\rho'+\rho\tau'+\tau\rho'-4\mathbf j\cdot\mathbf j'}{2k^2}
 +\frac{(\mathbf k\cdot\mathbf j)(\mathbf k\cdot\mathbf j')}{2k^4}.
$$

The last two terms are instantaneous in time. They can be generated by
spatially local auxiliary constraints. Let $D=-\Delta$, introduce two
scalar auxiliaries and one spatial vector, and collect the sources as
$s=(\rho,\tau,\mathbf j)$. Use block diagonal stiffness

$$
 A_{\rm scalar}=D\begin{pmatrix}0&2\\2&-2\end{pmatrix},\qquad
 A_{\rm vector}=-\tfrac12(D I-\tfrac13\nabla\mathrm{div}).
$$

Supply the auxiliary Hamiltonian
$8\pi G[\langle a,Aa\rangle/2-\langle a,s\rangle]$ with primary
constraints $p_a=0$. Their preservation gives $Aa=s$. Use decay at
infinity, or mean-zero transfer on a periodic box. Inverting the scalar
block gives $D^{-1}\left(\begin{smallmatrix}1/2&1/2\\1/2&0\end{smallmatrix}\right)$.
The vector inverse has eigenvalues $-2/k^2$ transverse and $-3/(2k^2)$
longitudinal. Eliminating the auxiliaries gives
$-4\pi G\langle s,A^{-1}s\rangle$. Its cross term between two sources is
exactly $-8\pi G$ times the instantaneous part above. A normalized
propagating TT field couples through $-\sqrt{8\pi G}\,h_{ij}T^{ij}$.
Together they give the full conserved-source exchange.

The auxiliary quadratic form has both signs. Its equations are elliptic
constraints. On the constraint surface $p_a\,da=0$, so the pullback of
the canonical one-form leaves the original source and tensor brackets
intact, including for classical phase-space-dependent sources. The
constraint matrix is invertible at $k\ne0$ because $A$ is invertible
there, regardless of mutual source brackets. This supplies no additional
propagating oscillators. A positive quantum spin Hamiltonian for this
extension has yet to be constructed.

There is also a microscopic obstruction to producing these terms solely
by relaxing stable fast spins. For an isolated ground state and a
Hermitian perturbation $\lambda V[s]$ linear in an external static
source, the coefficient of $\lambda^2$ in the ground energy is
$-\sum_{b>0}|\langle b|V[s]|0\rangle|^2/(E_b-E_0)\le0$. The same sign
holds for elimination restricted to any higher-energy subspace.
In contrast, a conserved static test source varying only $T^{0x}=T^{x0}$
with wavevector along $z$ has zero TT projection and a **positive**
reduced energy $+8\pi G\langle j_x,D^{-1}j_x\rangle$. A signed test
variation of this type can be obtained by transferring intensity
between two opposite beams at equal energy. Local analytic source
contacts stay bounded as $k\to0$ and cannot supply this positive pole.
Consequently a linear coupling to ordinary stable fast spins, with no
pre-existing long-range source terms or changes of constraint, cannot
generate the required kernel even if its coupling strength is tuned.

For static dust, the TT part vanishes and the cross kernel is
$-4\pi Gm_1m_2/k^2$, or $-Gm_1m_2/d$ at separation $d$. For an
equal-energy null ray passing a static mass it gives twice the
mass–mass numerator. For two rays it restores $(1-\cos\theta)^2$ at
all crossing angles. A short-wavelength free tensor packet has the same
null-ray stress after averaging over the carrier oscillation, since its
quadratic derivative stress is proportional to its null wavevector
squared as an outer product. Using it in the universal source gives the
leading long-range tensor–tensor exchange. This external-source /
geometric-optics calculation does not specify nonlinear hard-graviton
vertices, a microscopic universal coupling, a positive-energy completion,
or the measured $G$.

The [executable checks](scripts/tensor_wave_interactions.py) evaluate the
stored cubic coefficients, the direction and polarization dependence,
the conserved-source identity, the auxiliary inverse, and the angular
counterexample. A separate Bloch-space check projects every leg with the
actual staggered spin constraint, includes central differences on all legs,
and takes hard momentum $p$ from $0.08$ to $0.005$ with transfer $k=p^2$.
For the tested polarizations the 45-degree residue stays within
$10^{-12}$ of zero throughout. The 90- and 120-degree residues approach
$-1/2$ and $-1/4$, respectively. These checks evaluate the bare lattice
vertex. The uniform packet bound above is analytic.

## A quadratic source inside the spin constraint

**Claim.** Take the canonical classical expansion of the spin parent about
its flat vacuum, with the original flavor-independent quadratic wave energy
$F_2$. Replace its fast rows by $\mathcal A=C(z-\kappa\Gamma(z,z))$, where
$z=(Q+iP)/\sqrt2$. Assume a translation-invariant bilinear $\Gamma$ with a
uniformly bounded Fourier symbol, as for a fixed finite-range stencil with
fixed coefficients. In the hard-constraint limit this can change the
physical four-wave interaction. Its contribution to the coefficient of a static
$1/|\mathbf k|^2$ transfer pole is zero for every fixed $\kappa$. A finite,
direction-dependent amplitude or a vanishing quartic are both possible.

**Eliminate the normal coordinates.** At each momentum let $N=C^+C$,
where $+$ denotes the Moore–Penrose inverse. This is the orthogonal projector
onto $(\ker C)^\perp$. Write $z=x+y$ with $x=(1-N)z$ and $y=Nz$. The exact
constraint equation becomes

$$
 y=\kappa N\Gamma(x+y,x+y),\qquad
 y=\kappa Y_2+O(x^3),\qquad Y_2=N\Gamma(x,x).
$$

The derivative of the implicit equation in $y$ at the origin is the
identity. This gives a unique local graph at each finite volume. The
four-field coefficient only uses $Y_2$, so it needs no uniform assumption
on the radius of that graph. Even though $\|C^+\|$ diverges at small
nonzero transfer, $\|C^+C\|\le1$ at every momentum. At zero transfer
$C=0$ and $N=0$.

**Restrict the action.** The real-space projector is real and orthogonal.
The canonical one-form $\vartheta(z)=i(z^\dagger dz-dz^\dagger z)/2$ splits
as $\vartheta(x)+\vartheta(y)$. The same splitting holds for $F_2$, because
both its momentum and position stiffnesses are scalars in flavor space
at each lattice momentum. Substituting the graph gives

$$
 L_{\rm red}=\vartheta(x)(\dot x)-F_2(x)
 +\kappa^2\big[\tfrac i2(Y_2^\dagger\dot Y_2-\dot Y_2^\dagger Y_2)
                    - F_2(Y_2)\big]+O(x^5),
$$

where a time derivative on an external leg counts as one field. The
reduced cubic vanishes for all three-dimensional momenta. Every four-field
coefficient is a product or sum of bounded symbols and external
frequencies. The projector can have a direction-dependent limit. Its norm
bound suffices to exclude a pole. Hold the incident momenta small and
nonzero as the transfer tends to zero, so external-leg normalizations
remain finite. There is no reduced cubic exchange and the quartic gives
$\lim_{k\to0} k^2\mathcal M_4=0$. This is a field-amplitude expansion
at fixed $\kappa$, without an extrapolation from the two-site parity test.

The absence of a first-order cubic also has a canonical oscillator check.
At $\kappa=0$ write $J_0\psi=\psi\otimes|0_N\rangle$ for a finite
tangent-mode polynomial. The linearized kernel equation admits the correction
$J_1\psi=\sum_\lambda a_{N,\lambda}^\dagger
[N\Gamma(a_T,a_T)]_\lambda J_0\psi$ in an orthonormal normal basis.
Commuting each normal annihilator through this expression gives the
required source. $J_1$ has exactly one normal quantum, while $F_2J_0$
has zero or two. Thus $J_0^\dagger J_1=0$ and
$J_1^\dagger F_2J_0+J_0^\dagger F_2J_1=0$ as forms on polynomials.
First-order isometric normalization does not generate the missing cubic.
An observable containing an explicit normal coordinate can still acquire
a nonzero mixed three-point function.

**Finite penalty at static transfer.** After diagonalizing $C^\dagger C$,
let $b=R^2\sigma^2$ for a nonzero singular value $\sigma$. For one real
normal quadrature let $a$ be its slow stiffness ($U$ or $r+g\ell$)
and $f$ the corresponding component of $N\Gamma(x,x)$ in quadrature
normalization. At four-field order the part with static transfer is
obtained by eliminating $v$ in

$$
 \tfrac12 av^2+\tfrac12 b(v-\kappa f)^2
 =\tfrac12(a+b)\left(v-\frac{b\kappa f}{a+b}\right)^2
   +\tfrac{\kappa^2 f^2}{2}\frac{ab}{a+b}.
$$

The direct quartic and the normal exchange must both be counted. The
remaining stiffness obeys $0\le ab/(a+b)\le a$, uniformly in $R$ and
transfer. Polarizing this quadratic form gives the same bound on cross
terms. This is a static statement about the canonical parent at finite
penalty. The occupation guards and ordering effects in a fixed-capacity
quantum magnet are outside this calculation.

**Comparison with Einstein exchange.** In the hard-constraint limit an
additional local slow cubic $V_3$ restricts to $V_3(x)$ at third order.
Its new fourth-order term $\kappa\,dV_3(x)[Y_2]$ is bounded at small
transfer. Thus for the supplied curvature cubic the pole still comes
solely from its transverse-traceless exchange. At finite static penalty
a regular normal source $jv$ from that cubic adds
$\kappa bfj/(a+b)-j^2/[2(a+b)]$ upon elimination. On the repository's
$R=L^{32}$ trajectory every nonzero transfer has $b\ge cL^{60}$, so these
terms likewise add zero residue. At a 45-degree crossing the resulting
normalized residue is zero. Einstein gravity gives
$(1-1/\sqrt2)^2=3/2-\sqrt2$. This single on-shell discrepancy excludes
Einstein gravity with $G>0$ as the tree-level weak-field theory of this
construction. [Einstein tree amplitude, Eq. 1](https://arxiv.org/pdf/hep-th/9901156)

**Where the missing inverse Laplacian would enter.** Let $B_F$ be the
single scalar row of $C$, and $e_s$ the unit vector selecting that row. At
every nonzero lattice momentum $B_FG_F=0$ and $B_FB_F^\dagger=2\ell^2$,
where $\ell=4\sum_i\sin^2(k_i/2)$. Consequently a prescribed scalar
density $s$ in that row has the exact minimum-norm lift

$$
 C^+ e_s s = \frac{B_F^\dagger s}{2\ell^2},\qquad
 \|C^+e_s s\|=\frac{|s|}{\sqrt{2}\,\ell}.
$$

In the staggered Cartesian tensor coordinates this lift is
$-s(I-\hat v\hat v^T)/(2\ell)$, where $v_i=2\sin(k_i/2)$ and $\hat v=v/|v|$.
Its trace is exactly $-s/\ell$.

This source satisfies all row relations for $k\ne0$. On a torus its
zero Fourier coefficient must vanish. The calculation exhibits the
distinction between row compatibility and existence of a bounded lift.
It also gives a sign check. Prescribing $CQ=e_s s$, $P=0$ and retaining
only the positive slow stiffness assigns the normal displacement energy
$(r+g\ell)|s|^2/(4\ell^2)$ per Fourier mode. For $r/\ell\to0$ its
$1/\ell$ coefficient is positive, whereas the Newtonian binding-energy
kernel for a real mass density has a negative coefficient. Generating a
density response with the correct strength and sign from the microscopic
Hamiltonian is an independent physical requirement.

### Exact compatibility at a local spin capacity

There is a finite-spin condition in addition to the linear row relations
$S(B)\in\operatorname{im}C$. Work at fixed volume and capacity $R$ with
the six flavors per site. Acting on the empty state with unnormalized
monomials in the commuting $B^\dagger$ identifies the dual multiplication
problem with the finite ring
$$
 \mathscr B_R=\bigotimes_x
   \mathbb C[z_{x,1},\ldots,z_{x,6}]/(z_{x,1},\ldots,z_{x,6})^{R+1}.
$$
Nonzero allowed monomials give a basis since all their creation amplitudes
are positive. The dimension of a common annihilator kernel is the
dimension of this ring modulo the ideal generated by its conjugate rows.
This follows by taking the orthogonal complement of the span of all
adjoint images. The monomial identification need not be isometric.

A sufficient all-volume rule is that every coefficient vector $s_M$ of
a surviving nonlinear row monomial $M$ lie in
$\sum_{x\in\operatorname{supp}M}\operatorname{im}C_x$, where $C_x$
is the block of columns at $x$. Resolve each $s_M$ using just those
columns. This gives a substitution $z_{x,\alpha}\mapsto
z_{x,\alpha}-\kappa\Gamma_{x,\alpha}$ in which every monomial in
$\Gamma_{x,\alpha}$ contains a letter from $x$. The local cap ideals
are preserved, so the substitution defines an endomorphism. It is the
identity on each associated graded piece of total degree because the
correction starts at degree two. Its difference from the identity is
nilpotent, hence it is an automorphism at every $\kappa$. It carries the
linear row ideal to the desired nonlinear one and preserves all kernel
dimensions, also after a total-occupation cutoff. Without local caps
below a total cutoff $n\le R$ the same proof works for every quadratic
lift, since total degree alone controls the cutoff.

In fact the site condition is necessary for a substitution of the
indicated form to define a ring map with identity linear part. Suppose
the lowest-degree term in the image of $z_{x,\alpha}$ containing no
letter of $x$ has degree $j\ge2$, with sum $W_j\ne0$. In the
$(R+1)$st power, at total degree $R+j$ and site degree $R$, the only
contribution is $(R+1)z_{x,\alpha}^R W_j\ne0$. Terms using no such factor
vanish by the site cap, while using at least two costs higher total
degree. This contradicts the defining relation. Accidental equality of
kernel dimensions can still occur without this specific lifting rule.

On a periodic thin chain with variation along $y$, the two site
tangential flavors can be chosen as $xz$ and $(xx-zz)/\sqrt2$ in
orthonormal tensor coordinates (the $xz$ label denotes its unit
Frobenius coordinate). For each nonzero chain momentum the other four
flavors are constrained; the zero mode is unconstrained. Consequently
the row space equals the space of nearest-neighbor differences of these
four flavors. An onsite orthogonal flavor change preserves the local cap.
The linear quotient identifies four letters across all sites; write
them as $s_1,\ldots,s_4$. The two tangential letters stay independent at
each site. For $N$ sites the exact total kernel dimension is
$$
 \sum_{j=0}^{R}{j+3\choose3}{R-j+2\choose2}^{N}.
$$
On two sites each site's columns already span $\operatorname{im} C$,
since the rows are differences. Every nonlinear monomial in that image
admits a site-preserving lift. This proves the full 82 and low-occupation
45 counts at $R=2$ for the whole quadratic class. Their persistence on
two sites provides no discrimination between candidate interactions.

For an explicit larger-volume test, designate one of the four normal
flavors $s_i$ and one tangent flavor $t_i$ at site $i$; all indices
are periodic. Replace $s_i$ by $s_i-\kappa t_{i-1}t_{i+1}$ before applying
$C$. The source satisfies every linear row relation, is invariant under
chain translations and reflection, and preserves every one-quantum
constraint solution. At $R=1$ the new quotient identifies all
$s_i-\kappa t_{i-1}t_{i+1}$ with a common letter $s$. Since $s_it_i=0$,
evaluating $st_0t_2$ in two orders on five sites gives the extra relation
$$
 \kappa t_0t_1t_2(t_4-t_3)=0 .
$$
The two monomials were independent in the free ring. Exact integer row
reduction of the creator ideals gives the full counts below. They apply
at every nonzero $\kappa$ by uniform rescaling of the letters.

| Sites | Capacity | Linear kernel | Neighbor product | $t_i(t_{i-1}+t_{i+1})$ |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 82 | 82 | 82 |
| 3 | 1 | 31 | 31 | 31 |
| 4 | 1 | 85 | 85 | 85 |
| 5 | 1 | 247 | 207 | 247 |

The same obstruction survives arbitrarily large capacity at fixed positive
$R$. On any five consecutive distinct sites the pure tangent polynomial
$t_1^R t_3^R t_2(t_0-t_4)$ vanishes in the deformed quotient, by
evaluating $st_1^R t_3^R$ in the two orders. It is nonzero in the
linear quotient. More precisely filter by descending total degree.
The leading (lowest-degree) forms of the nonlinear rows include the
original linear rows, and the additional polynomial is already homogeneous.
Thus the associated graded of the nonlinear quotient is a quotient of the
free ring with this further relation. This proves strict loss and gives
a volume bound. Let $h_j={j+2\choose2}$ and $b=\lfloor N/5\rfloor$.
The component with no common normal letters has dimension $h_R^N$ in
the free quotient. Imposing just one of the extra relations in each of
$b$ disjoint five-site blocks leaves dimension at most
$h_R^{N-5b}(h_R^5-1)^b$ in that component. The upper bounds on the
components with $j\ge1$ common normal letters remain
$\binom{j+3}{3}h_{R-j}^N$. This count applies before any further initial
relations, since the displayed extra relations have common normal degree
zero. It follows that the ratio of the nonlinear to the free total
kernel dimension tends to zero exponentially in $N$ at every fixed $R$.
The lost relative dimension concerns the full space; the total
occupation window $n\le R$ is still preserved.

The last column has an explicit microscopic similarity. Write
$J_{st,i}=c_{s,i}^\dagger c_{t,i}$ for excited-flavor transfer in
the symmetric block, and $G=\sum_i J_{st,i}(B_{t,i-1}+B_{t,i+1})$.
The collective flavor algebra gives $[J_{st,i},B_{s,i}]=-B_{t,i}$;
it commutes with all other lowerers. The double commutator with $G$
vanishes. Thus $e^{\kappa G} B_{s,i}e^{-\kappa G}
=B_{s,i}-\kappa B_{t,i}(B_{t,i-1}+B_{t,i+1})$ exactly, and applying
$C$ transports the common kernel. This changes the fast rows while
retaining a sum of positive squares.

There is a volume-independent conditioning estimate on each fixed
total occupation window $N_{\rm occ}\le n$. In an occupation column the
onsite flavor-transfer amplitude is at most $N_i$ and the neighbor
lowerer at most $\sqrt n$. In a row the adjoint neighbor amplitude is
at most $\sqrt{n+1}$. Both absolute row and column sums on the window
are thus bounded by $2n\sqrt{n+1}$. The Schur bound gives the same
operator norm bound for $G$. Its exponential and inverse preserve the
window and each has norm at most $e^{2|\kappa|n\sqrt{n+1}}$. Therefore
the smallest positive eigenvalue of the fast sum of squares **compressed
to that window** is at least $e^{-8|\kappa|n\sqrt{n+1}}$ times its
undeformed value. Indeed the collective row map intertwines the
similarity on its domain and its direct sum on the outputs, and its
smallest nonzero singular value controls distance to its kernel.
The estimate is for total occupation; the squeezed vacuum in the wave
limit has growing occupation. The bounded, local lift above still has
the zero Einstein exchange residue established earlier in this section.
[Exact full-space rank and stencil checks](scripts/tensor_kernel_and_shell.py)
· [Five-site relation in Lean](UnifiedTheory/Audit/KFTensorSpinWaveSource.lean)

The support condition also constrains a putative Poisson source.
For a fixed local matter monomial $M$, every vector in
$\sum_{x\in\operatorname{supp}M}\operatorname{im}C_x$ is supported
within the stencil radius of those sites. A scalar density localized
there and compensated by subtracting its spatial mean has coefficients
in rows throughout the box. On a large periodic cube it is in the
global image when its zero mode is removed, but has no lift of the
site-preserving substitution type just proved. Merely allowing long
range in such a substitution cannot fix the support of an individual
monomial. A coupling that implements this compensated density must
solve its finite-spin constraint problem independently.

## Sourcing the existing scalar and momentum constraints

Use units $c=1$, canonical wave normalization, and one overall coupling
$\lambda$, with $\lambda^2=8\pi G$ for comparison to gravity. Write $h_{ij}$
and $\pi_{ij}$ for the six tensor coordinates and their momenta. At nonzero
transfer use the staggered chart from the spin constraint. With wavevector
$v_i=2\sin(k_i/2)$ and $\ell=v^2$, impose the following real conditions:

$$
 v_i h_{ij}=0,\qquad B_Fh=-\lambda\rho,\qquad
 B_F\pi=0,\qquad i v_i\pi_{ij}=-\lambda j_j,\qquad
 B_Fh=(v_i v_j-\ell\delta_{ij})h_{ij}.
$$

The continuum formula uses $v=k$. The scalar constraint sources a
coordinate and the vector constraint sources a momentum. For
$\Pi=I-vv^T/\ell$, the normal parts obey
$h_N=\lambda\rho\,\Pi/(2\ell)$ and $\Pi\pi_N\Pi=0$. They occupy orthogonal
tensor subspaces. In particular $\pi_N:dh_N=0$ even if $\rho,j$ are
functions of the physical variables. The reduced canonical one-form
is exactly the TT one plus any matter one-form. The symbol of the two
vector equations agrees with the real-space $G_F^\dagger$ after its
vector staggering and factor of two.

For the slow quadratic Hamiltonian on this gauge slice take

$$
 F_2=\tfrac12\big[|\pi|^2-B|\mathrm{tr}\,\pi|^2+
             \ell(|h|^2-A|\mathrm{tr}\,h|^2)\big].
$$

Varying the relative trace coefficients leaves the two free wave
polarizations intact. Couple an external spatial stress by
$-\lambda h_{ij}T^{ij}$. Write $\tau=T^{ii}$, let $u=\omega/\sqrt\ell$,
and use conservation $j_L=u\rho$, $T_{LL}=u^2\rho$. Choose real mode
amplitudes after removing the derivative phase from $\pi$. The energy
identities extend to complex modes by Hermitian polarization. In units
of $\lambda^2/\ell$, the normal response at $A=1,\ B=1/2$ is

$$
 \underbrace{-\rho^2/4}_{\text{scalar strain}}
 +\underbrace{|j_T|^2+j_L^2/4}_{\text{momentum}}
 -\underbrace{\rho(\tau-T_{LL})/2}_{\text{spatial coupling}}
 =-\rho^2/4-\rho\tau/2+|j|^2-j_L^2/4 .
$$

Polarizing gives exactly the instantaneous conserved-source kernel derived
above. The TT waves supply the remaining transverse exchange. These values
of $A,B$ are forced **within this ansatz** once the row and spatial coupling
normalizations are fixed. Dust fixes $A$, and a conserved source with
$j_L\ne0$ fixes $B$. For two static masses the cross energy is
$-\lambda^2 m_1m_2/(2k^2)$, which transforms to $-Gm_1m_2/d$.
This sign comes from the constrained spatial trace. The transverse
oscillators retain positive wave energy. The continuum antecedent is the
canonical metric and momentum reduction of general relativity.
[Arnowitt, Deser and Misner](https://arxiv.org/abs/gr-qc/0405109)

### Using the wave's own energy and momentum

For a classical trial Hamiltonian put $D_i=\partial_i h$ and use local
quadratic sources $\rho_2=(|\pi|^2+\sum_i|D_i|^2)/2$ and
$j_{2i}=-\pi:D_i$ in the rows above. On the free TT waves these are their
energy density and energy flux. Solving the sourced constraints through
second order suffices for the fourth-order pole. The linear normal inverse
exists at every fixed nonzero transfer. A cubic correction to a normal
coordinate first enters its quadratic energy at fifth order. For packets
of nonzero total energy one may use spatial infinity; a periodic zero mode
requires a separate background constraint.

The pointwise curvature formula supplies the spatial coupling also for a
soft strain with nonzero trace. Use the following square together with
the signed trace subtraction $-\sum_i|\partial_i\mathrm{tr}\,h|^2/2$
already in $F_2$:

$$
 V_{\rm sq}=\tfrac12\sum_m\|D_m+\lambda K_m\|_F^2,\qquad
 (K_m)_{ab}=\sum_i[-h_{mi}(D_i)_{ab}
               +h_{ia}(D_i)_{mb}+h_{ib}(D_i)_{ma}].
$$

The cubic cross term is $\lambda(2 I_3-I_2)$ pointwise, where $I_a$
denotes the integrand of $\mathcal I_a$. It equals $-4\lambda$ times
the bulk Christoffel cubic $2B_I(G_1,G_2)-B_h(G_1,G_1)$ for symmetric
first jets. On the flat TT fields its integral equals
$\lambda(4\mathcal I_1+\mathcal I_2)=-4\lambda\int R_3$ in the
[exponential metric curvature derivation](REDUCED_TENSOR_HAMILTONIAN.md).
This matches the stored 93-term vertex with its coefficient $\chi=2\lambda$.
Using this polynomial away from the TT subspace specifies a local extension.
The local $\lambda^2|K|^2/2$ is a regular four-wave contact. Matching the
cubic by a positive square does not fix Einstein's full fourth-order energy.

Let $H$ be an undifferentiated soft strain and $e$ a hard-wave polarization
propagating in direction $n$. In $I_3$ a hard derivative contracts with
$en=0$. In $I_2$ the two derivatives give $H_{nn}\rho$. Thus the pointwise
square directly gives the required $-\lambda H_{nn}\rho$ for **any**
$H$, including the scalar normal strain. Derivatives of the soft leg are
subleading in the forward residue. No external density or current is
inserted in this wave calculation.

There is a useful independent control. Extending $4 I_1+I_2$ literally
off the flat TT slice couples as $(2\,\mathrm{tr}\,H-H_{nn})\rho$,
since $e^2=(I-nn^T)\mathrm{tr}(e^2)/2$ for a real TT polarization.
The same polarized bilinear holds for helicity-preserving waves.
This alternative requires the additional cubic
$-2(\mathrm{tr}\,h)\sum_i|D_i|^2$ in units of $\lambda$ to agree in
the soft limit. The pointwise square supplies the required response directly.

For two noncollinear hard waves of fixed nonzero energies and static
soft transfer perpendicular to their limiting directions, set
$c=\cos\theta$. In the normalization of the earlier ray test the result is

$$
 \underbrace{c^2-\tfrac12}_{\text{propagating TT}}
 +\underbrace{\tfrac12}_{\text{scalar strain}}
 +\underbrace{1}_{\text{strain coupling to the other wave}}
 \underbrace{-2c}_{\text{momentum constraint}}
 =(1-c)^2 .
$$

The explicit three-leg calculation takes the energy and flux bilinears
of the two hard external legs, includes each differentiated soft leg in
the cubic, and sends transfer divided by hard momentum to zero. At a
ratio of $1/640$ it gives $0.0857856$, $0.9999951$, and $2.2499982$ at
45, 90, and 120 degrees. Using the uncorrected integrated representative
shifts the limiting residue by $-4$, while preserving the pure TT cubic.
These are leading classical forward predictions.

### A finite-angle test of the square's quartic

For incoming helicities $++$ and outgoing helicities $--$, the Einstein
tree amplitude vanishes. Take unit hard momentum in the center-of-mass
frame, with incoming beams along $\pm z$ and outgoing beams along $\pm x$.
Boost all four physical momenta by $3/5$ along $y$. Their energies are
$5/4$ and their spatial momenta are the four original vectors plus
$3\hat y/4$. This keeps all three exchange channels away from zero spatial
momentum and puts every external leg on shell. The Einstein amplitude
still vanishes. [Helicity amplitudes, Eq. 1](https://arxiv.org/pdf/hep-th/9901156)

Here the trial square makes a definite, different prediction. Use the
canonical effective four-field kernel, with $\lambda=1$ and a unit
Frobenius norm for each complex polarization. In the indicated phase
convention its contributions over the three pairings are

| Term | Coefficient in units of $1/390625$ |
| --- | ---: |
| Propagating TT exchange | $-23584$ |
| Normal strain and momentum energy | $26720$ |
| Cubic evaluated on the induced scalar strain | $47040$ |
| Local quartic from $\sum_m |K_m|^2/2$ | $190464$ |
| **Total** | **$240640$** |

The calculation uses each hard pair's polarized $\rho_2,j_2$ and the
signed Fourier momenta (outgoing momenta enter with a minus). Contracting
two cubic insertions gives $-V_{a,\rm TT}:V_{b,\rm TT}/(k^2-\omega^2)$.
For each complementary pairing the normal quadratic terms give
$[-\rho_a\rho_b/2+2j_a\cdot j_b-3j_{aL}j_{bL}/2]/k^2$. The other
terms are the two scalar-strain insertions and the cross term of the
local square. There is no extra symplectic vertex in this gauge. The
reduced cubic is independent of $\pi_{\rm TT}$, so $\pi_{\rm TT}=\dot
h_{\rm TT}$ may be used on external legs at this order. The script
evaluates the contractions exactly over rational complex numbers. The
outgoing negative-helicity polarization is complex-conjugated at detection.

The resulting $48128/78125\ne0$ rules out full tree-level matching for
this trial Hamiltonian, irrespective of external-state normalizations.
Rescaling just its quartic contact by a factor $\eta$ would cancel this
one discrepancy only at $\eta=-49/186$. Thus even allowing arbitrary
nonnegative strength for that square's quartic is insufficient. Nonlinear
gauge consistency provides a known continuum mechanism relating the
remaining vertices. Showing that it emerges from the spin Hamiltonian,
including the quantum dynamics of operator-valued sources, remains open.
[Deser's spin-two self-coupling construction](https://arxiv.org/abs/gr-qc/0411023)

### Exact check of the integrated cubic

The invariants here are the integrals of
$\mathrm{tr}(hD_iD_i)$, $h_{ij}\mathrm{tr}(D_iD_j)$, and
$h_{ab}(D_a)_{df}(D_f)_{bd}$, respectively. Both identities
$\mathcal I_3=2\mathcal I_1+\mathcal I_2$ and
$-4\int R_3=4\mathcal I_1+\mathcal I_2$ can be checked by finite
polynomial interpolation. Integration selects Fourier triples of total
momentum zero. Independently, the pointwise identity for the bulk
Christoffel polynomial is linear in the six strain components and
quadratic in the eighteen symmetric jet components. Evaluating on
a strain basis and polarizing each pair of first-jet directions checks
all $6\binom{19}{2}=1026$ coefficients by integer arithmetic.
For the integrated relation rotate and rescale a triple with nonzero first leg to
$(1,0,0),(b,c,0),(-1-b,-c,0)$. For each nonzero leg $k$ put
$t=(-k_y,k_x,0)$, $z=(0,0,1)$. The two tensors $tt^T-|k|^2zz^T$ and
$tz^T+zt^T$ span its TT polarizations, including collinear triples.

For each of the eight choices the polarized contraction is a polynomial
of total degree at most six in $b,c$. Two tensors contribute at most two
powers each and there are two derivatives. The exact integer contraction
vanishes on the 28 points $b,c\ge0,\ b+c\le6$. On this set the evaluation
matrix of the basis $\binom b i\binom c j$, $i+j\le6$, is triangular
with unit diagonal when ordered by total degree. This proves both
polynomial identities. A zero momentum can carry an arbitrary homogeneous
trace-free strain, which is checked separately on its five-dimensional
basis. The all-zero triple has zero derivatives. Trilinearity and Fourier
expansion give the integrated result for smooth periodic TT fields. The
identities concern the integrated cubic. Oddness under $h\mapsto-h$ is
consistent with its occurrence as a cross term in the square.

### A finite-spin realization for prescribed static sources

Use a finite cube with an antiperiodic boundary in one direction for
the linear perturbation and its external sources to eliminate homogeneous
modes. Alternatively the classical mode response above can be examined
at nonzero periodic transfer. In real position-space coordinates set
$C=\left[\begin{smallmatrix}G_F^\dagger\\B_F\end{smallmatrix}\right]$, with real row
targets $s_q=(0,-\lambda\rho)$ and $s_p=(2\lambda j,0)$ in their
respective lattice frames. Use the symmetric block collective lowering
operators $a_R=(Q_R+iP_R)/\sqrt2$ and define

$$
 H_{R,b}=b\|Ca_R-(s_q+i s_p)/\sqrt2\|^2+
 F_2(Q_R,P_R)-\lambda\,Q_R:T+\sum_x N_x^2/R ,
 \qquad b>0 .
$$

The squared norm on operators means a sum of adjoint-times-operator
products. Position-space trace uses the diagonal staggering shifts, each
an integer translation. The trace subtraction and the occupation guard
are specified changes to the spin model. This Hamiltonian tests
externally prescribed static sources. The wave-sourced cubic theory above
is a separate classical result.

**Ordered-limit result.** At fixed finite cube, take $b$ large enough that
the canonical position and momentum Hessians $M_q,M_p$ are positive.
Such $b$ exists since the physical TT subspace is positive, the trace
has zero TT component, and $C^\dagger C$ has a positive gap on its
finite-dimensional normal subspace. For fixed $b$ and static sources,
the ground energy difference from zero sources tends as $R\to\infty$
to the corresponding canonical oscillator difference. That difference
is exactly the classical minimum-energy shift, since displacement leaves
the quadratic Hessians unchanged. Sending $b\to\infty$ gives the
constrained energy just computed. Increasing the box after these two
limits gives the infrared response.

For convergence, symmetrizing the fast squares changes the finite-spin
form by uniformly bounded commutators at fixed box and $b$. Indeed
$[a_{R,i},a_{R,j}^\dagger]$ on a block has entries
$\delta_{ij}(1-N/R)-a_j^\dagger a_i/R$ in canonical occupation notation.
Positivity of the two total Hessians absorbs the linear source terms and
gives $H_{R,b}\ge c\sum(Q_R^2+P_R^2)+\sum N_x^2/R-C_0$ with $c>0$
independent of $R$. On a six-component block the quadrature sum equals
$2N(1-N/R)+6(1-N/R)+N/R$. Thus $H_{R,b}\ge c' N_{\rm total}-C_0$.
In the common occupation embedding any bounded-energy sequence of
normalized ground states has norm-precompact subsequences by this tail
bound. On finite occupation vectors the matrix elements and the action
of $H_{R,b}$ converge to those of the shifted harmonic Hamiltonian.
Testing the eigenvalue equation there identifies any limit as a normalized
canonical eigenstate; finite occupation vectors form a core. Trial
vectors approximating the canonical ground state give the matching upper
bound. Large $b$ then enforces the linear constraints by quadratic
minimization. The proof does not exchange the order of these limits.

The one-block twisted test uses $b=2$, $\ell=4$, $\lambda=1$, a source
amplitude of $0.2$, and capacities $R=3,6,9,12$. At $R=12$ (18,564
states) the energy changes per squared source are $-0.084769$ for
density and $+0.180803$ for transverse current. At the same $b$ the
canonical values are $-0.084746$ and $+0.235294$. The finite-capacity
current still has appreciable error. Quantizing the wave's quadratic
densities makes the row offsets noncommuting, which falls outside the
displacement and compactness argument for prescribed sources.
[Prior operator-source obstruction](POLYNOMIAL_SPIN_CONSTRAINTS.md)

The [exact and numerical checks](scripts/tensor_cubic_and_source_reduction.py)
cover the interpolation, the staggered lattice lifts, the finite-transfer
wave calculation and the finite-spin ground energies.
The [Lean curvature proof](UnifiedTheory/Audit/KFTensorCubicSquare.lean)
checks the pointwise Christoffel identity, the entire expansion of the
positive square and a TT jet with distinct parity-reversed energies.
The [Lean coefficient identities](UnifiedTheory/Audit/KFTensorConstraintExchange.lean)
cover the forced trace coefficients, universal soft vertex and angular sum.

## Fourth-order reconstruction from helicity

For the same boosted $90^\circ$ experiment, both external helicities can
be reversed with a coefficient of $48128/78125$ in the original square
model. In the corrected effective Hamiltonian the coefficient is exactly
zero. The five contributions below share a denominator of $390625$. Unit
hard momentum in the center-of-mass frame and $\lambda^2=8\pi G=1$ give the
same normalization as the failed test.

| Contribution | Numerator |
| --- | ---: |
| Exchange of the original two TT polarizations | $-23584$ |
| Fourth-order spatial curvature | $-4096$ |
| Momentum in logarithmic metric coordinates | $102400$ |
| Nonlinear momentum constraint | $156800$ |
| Nonlinear scalar constraint | $-231520$ |
| **Total** | **$0$** |

### Compute the quartic before projecting the external helicities

Use the logarithmic canonical coordinates $Q,P$ on the reduced TT space,
$D_i=\partial_i Q$, $T=P:P$, $V=\sum_iD_i:D_i$, and $N=(-\Delta)^{-1}$.
Let $\mathcal V=-\Delta I-\nabla\operatorname{div}/3$ and set

$$
 F_i=P:D_i+\partial_j[P,Q]_{ij}.
$$

The commutator here is an ordinary matrix commutator of Cartesian tensor
components. Let $B_4(Q,D)$ be the quartic Christoffel bulk density in the
exponential metric; its integral is $\int R_4(Q)$. Substituting
$h=2\lambda Q,\ s=\lambda P,\ \kappa=2\lambda^2$ into the maximal-slice
scalar constraint, momentum constraint, and ADM energy gives

$$
 \frac{H_4}{\lambda^2}
 =-8\int B_4-\frac16\int |[Q,P]|_F^2
   +\langle F,\mathcal V^{-1}F\rangle
   -\frac1{16}\langle 7T-V,N(T+V)\rangle .
$$

The logarithmic kinetic term follows by expanding
$[z/(2\sinh(z/2))]^2=1-z^2/12+\cdots$. The two coefficients in the scalar
term come from the distinct powers of the conformal factor multiplying
kinetic energy and curvature in the boundary Hamiltonian. Its source
remains the positive free-wave energy $(T+V)/2$. The vector term includes
the divergence of $[P,Q]$ as well as the translation current. These signs
and coefficients follow from supplied Einstein dynamics in this derivation.
[Reduced constraint derivation, Eqs. 5–12](REDUCED_TENSOR_HAMILTONIAN.md) ·
[ADM canonical theory](https://arxiv.org/abs/gr-qc/0405109)

### An independent determination from zero amplitudes

Keep the verified quadratic and cubic Hamiltonians fixed. Allow 15
independent coefficients in the quartic. The following table gives the
column conventions and the solution in the logarithmic representative.
$G_1,G_2,G_3$ and $B_a$ are the connection coefficients and contraction
in Eqs. 9–10 of the reduced constraint derivation.

| Shapes varied independently | Inferred coefficients |
| --- | --- |
| $-8$ times $B_I(G_1,G_3),B_I(G_2,G_2),B_Q(G_1,G_2),B_{Q^2}(G_1,G_1)$ | $2,\ 1,\ -2,\ 1/2$ |
| $-\|[Q,P]\|_F^2/6$ | $1$ |
| The current–current, cross, and commutator–commutator parts of $\langle F,\mathcal V^{-1}F\rangle$ | $1,\ 1,\ 1$ |
| $\langle T,NT\rangle/2,\ \langle T,NV\rangle,\ \langle V,NV\rangle/2$ | $-7/8,\ -3/8,\ 1/8$ |
| Original $\sum_i\|K_i\|^2/2$, $(Q:Q)(P:P)$, $(Q:P)^2$, extra longitudinal current exchange | $0,\ 0,\ 0,\ 0$ |

The last column shape adds an independent $(F_{0a}\cdot k)(F_{0b}\cdot
k)/k^4$ term between two polarized translation currents $F_0$. Only
channels that Einstein gravity says must vanish are used in the solve.
Three scattering configurations, including a boost with components along
all three axes, give 30 real rational equations. **Their rank is 14.**
The original square coefficient is forced to zero as a separate quartic
contact. Fixing the coefficient of $(Q:P)^2$ to zero selects the displayed
representative. The ansatz incorporates the metric contraction shapes
and elliptic kernels as inputs. The rank statement concerns this family.

The remaining freedom is an equation-of-motion term. In the column order
above its nonzero components are $(-3,+3,-3/2)$ in curvature columns
1, 3, 4 and $(1/2,1)$ in the two local trace-product columns. Expanding
the connections reduces the spatial difference to
$4B_I(C(Q),C(Q^3))$, where $C$ is the linear Christoffel symbol. This
biquadratic identity was checked on a basis and pairwise sums for both
$Q$ and its jet, covering all $21\cdot171=3591$ coefficients. Integrating
by parts with $\operatorname{div}Q=0$ gives
$-\int \partial_i Q:\partial_i(Q^3)$. The traceless three-dimensional
Cayley–Hamilton identity expresses $Q^3=(Q:Q)Q/2+\operatorname{tr}(Q^3)I/3$.
Putting back the kinetic difference and taking $P=\dot Q$ on external
legs gives, up to spacetime boundary terms,

$$
 -\tfrac12\int (Q:Q)\,Q:(\ddot Q-\Delta Q)=0 .
$$

Thus the degeneracy has a physical explanation, and checking more on-shell
plane waves cannot select its coefficient.

**Tests withheld from the solve.** Three other angles and boosts, with all
16 physical helicity assignments in each, give 30 exact zeros and 18
nonzero amplitudes of the expected magnitude. The reference is
$\lambda^2|s^3/(tu)|$ and its crossed channels. All momenta, polarizations,
curvature contractions and exchanged normal fields are evaluated exactly
over rational complex numbers. Three additional near-forward checks give
$|t\mathcal M|/s^2=1+\tan^2(\theta_{\rm CM}/2)$ in unit coupling.
In the static-transfer ray test $T=V=\rho$ on each hard ray and the
commutator improvement carries a transfer derivative. The leading
normalized residue remains $(\cos^2\theta-1/2)+3/2-2\cos\theta
=(1-\cos\theta)^2$ for the angle between the two incoming rays.
[Exact reconstruction and scattering checks](scripts/tensor_quartic_exchange.py) ·
[Einstein helicity benchmark, Eq. 1](https://arxiv.org/pdf/hep-th/9901156)

### A local positive energy and its spin realization

Use six canonical coordinates $X$ with conjugate momenta $\Pi$. Write
$Q=X-\varphi I,\ \varphi=\operatorname{tr}X/3$ and
$Y=\Pi-I\operatorname{tr}\Pi/3$. A local gauge-fixed weak-field parent
can use the following real constraints:

$$
 \operatorname{div}Q=0,\quad \operatorname{tr}\Pi=0,\quad
 -\Delta\varphi=\tfrac{\lambda}{4}(|Y|^2+V),\quad
 \partial_jY_{ij}=\lambda\big(Y:D_i+\partial_j[Y,Q]_{ij}\big).
$$

Use decay at spatial infinity, or fixed boundary data permitting flux.
A closed periodic box with positive total energy needs a background
equation for its homogeneous mode. Write $Y=P+Lw$ with $P$ TT and
$Lw=\nabla w+(\nabla w)^T-2I\operatorname{div}w/3$. Then
$w=-\lambda\mathcal V^{-1}F+O(\text{fields}^3)$ and
$\varphi=\lambda N(T+V)/4+O(\text{fields}^3)$. Orthogonality gives
$\int\Pi:dX=\int P:dQ$ on the constraint surface and
$\|Lw\|^2/2=\langle w,\mathcal V w\rangle$. Corrections to $w$ or
$\varphi$ beyond the stated order first enter the reduced energy at
degree five. This construction fixes a weak-field gauge and supplies
local equations to the order needed here.

Let $K_i$ be the cubic strain correction in the pointwise square above.
The spatial density $A=-8B_4-\sum_i|K_i|^2/2$ is quadratic in $D$. Set
$M_i=\tfrac12\,\partial A/\partial D_i$ using the Frobenius inner product.
Euler's identity gives $\sum D_i:M_i=A$. A local positive slow energy is
the sum of the following squares, integrated over space:

$$
 \tfrac12\big\|Y-\tfrac74\lambda\varphi Y
                   -\tfrac{\lambda^2}{6}[Q,[Q,Y]]\big\|^2
 +\tfrac12\sum_i\big\|D_i+\lambda K_i+
                \tfrac14\lambda\varphi D_i+\lambda^2 M_i\big\|^2 .
$$

The $D_i:M_i$ term replaces the incorrect quartic while preserving the
cubic and positivity. The $\varphi$ terms give $-\lambda\varphi(7T-V)/4$.
The vector response comes from $\|Y\|^2/2$. The nested commutator gives
the required logarithmic kinetic correction since
$Y:[Q,[Q,Y]]=\|[Q,Y]\|_F^2$. Eliminating the constraints therefore gives
the displayed $H_4$. Terms beyond fourth order generated by these
squares are a choice of completion.

For prescribed static rest masses of coordinate density $\rho_m$, add
$\lambda\rho_m/2$ to the scalar row's right side and include the positive
local mass density $\rho_m(1-\lambda\varphi/4)^2$. The linear mass
coupling is the expansion of $\rho_m\psi^{-1}$ in the conformal
Hamiltonian, with $\varphi=2(\psi-1)/\lambda$ at this order. The
mass–mass cross energy is $-\lambda^2\langle\rho_1,N\rho_2\rangle/2$,
giving $-Gm_1m_2/d$. The mass–hard-ray cross kernel has twice the
mass–mass coefficient for equal energies.

**What finite spins realize.** Replace the spatial derivatives by local
lattice differences; for smooth fields they converge to the stated
derivatives. On each block of $R$ active seven-state cells let
$a_\alpha=(Rm)^{-1/2}\sum_j|0\rangle_j\langle\alpha|$ and identify
$(X+i\Pi)/\sqrt2$ with $a$. Symmetrize local noncommuting products inside
each row, use adjoint-times-operator squares, and add $b$ times the
squared real constraints. This specifies a positive finite-spin family.

For bounded classical amplitudes $z$, choose the product spin state with
one-cell vector $\sqrt{1-p}|0\rangle+\sum w_\alpha|\alpha\rangle$, where
$w=\sqrt{m/R}\,z/\sqrt{1-p}$ and $p(1-p)=m|z|^2/R$ on the small root.
Then $\langle a\rangle=z$ exactly. Any centered ordered product of fixed
degree $d\ge2$ is $O(m^{-d/2})$ at fixed stencil. In the cell-index sum
each retained cell must occur at least twice, leaving at most $O(R^{d/2})$
terms; each has bounded norm before the normalization $(Rm)^{-d/2}$.
The estimate includes different, noncommuting components. Consequently
the error in the coherent-state expectation of the full energy per
stencil is $O((1+b)/m)$. On the classical constraint surface the fast
energy vanishes in the limit $1\ll b\ll m\ll R$.

The product-state Berry one-form divided by $m$ equals
$i(z^\dagger dz-dz^\dagger z)/[2(1-p)]$ per site, differing from the
canonical form by $O(m/R)$ on bounded smooth paths. With generator
$mH_{R,b}$ this controls the **restricted coherent-state action**.
For fixed lattice spacing the constants depend on the stencil. A
continuum comparison on sampled smooth paths can take the spin limit
at fixed spacing and penalty, refine the differences at fixed penalty,
then impose the continuum constraints. No simultaneous uniform
long-time or ultraviolet estimate follows from this argument.
The [local square and spin checks](scripts/tensor_quartic_spin_lift.py)
also evaluate a noncommuting source square by exact cell-index counting.
At $m=\sqrt R,\ b=\sqrt m$, its weighted residual falls from $0.115777$
at $R=16$ to $0.011379$ at $R=65536$.

The vanishing-helicity conditions and the operator family are physical
inputs to this reconstruction. The following calculations test the
resulting operators on individual quanta and away from the gauge slice.

## A sixth-order vacuum test and an exact conformal correction

Consider asymptotically flat maximal initial data with conformally flat
spatial metric. Set $Q=0$ and take $Y=P$ to be any nonzero smooth
compactly supported transverse traceless momentum. The vector constraint
holds exactly. Write $T=P:P$, $c=\lambda^2/8>0$, $N=(-\Delta)^{-1}$,
$A=cNT$, and $\psi=1+\lambda\varphi/2$. The specified spin model's
classical scalar row now gives $\psi_{\rm spin}=1+A$. Its entire slow
energy on these data comes from its kinetic square,

$$
 E_{\rm spin}=\tfrac12\int T(1-\tfrac72 A)^2 .
$$

The Einstein initial-value equations in exactly these conformal seed
variables give instead

$$
 -\Delta\psi=cT\psi^{-7},\qquad \psi\longrightarrow 1,\qquad
 E_{\rm GR}=\tfrac12\int T\psi^{-7}.
$$

For example, $R(\psi^4\delta)=-8\psi^{-5}\Delta\psi$ and the trace-free
extrinsic curvature with raised indices is $\lambda\psi^{-10}P^{ij}$.
Its squared norm with the physical metric is $\lambda^2\psi^{-12}T$.
The vacuum scalar constraint equates these two expressions. The ADM
surface flux gives the energy above. Thus the power $-7$ follows from the
metric weights in the constraint. The map from the free momentum to this
seed is the one used for the fourth-order comparison.
[Reduced ADM variables, Eq. 1](REDUCED_TENSOR_HAMILTONIAN.md#1-precise-input-and-expansion) ·
[York on the conformal constraints](https://arxiv.org/abs/gr-qc/0207095)

Scale the seed to $P=\epsilon P_0$, so $T$ and $A$ have order two.
Writing $\psi=1+A-7cN(TA)+O(\epsilon^6)$ and expanding $\psi^{-7}$ gives
$1-7A+49cN(TA)+28A^2+O(\epsilon^6)$. Self-adjointness of $N$ gives
$c\int T N(TA)=\int TA^2$. Consequently

$$
 \boxed{E_{\rm GR}-E_{\rm spin}
       =\frac{259}{8}\int T A^2+O(\epsilon^8).}
$$

The integral is strictly positive for every nonzero seed and has degree
six. The order-four term agrees for all these data. At degree six the
coefficient inside the integrand after factoring out $1/2$ is $77$ for
Einstein gravity and $49/4$ for the proposed square. This is an energy
comparison at fixed conformal initial data. A six-particle scattering
amplitude would require additional evolution and exchange terms.

**Correction on the whole conformally flat maximal sector.** Use the same
local density $T w(\psi)$ for the scalar source and for twice the energy.
If positive differentiable $w$ composes under successive conformal scalings
as $w(ab)=w(a)w(b)$ and $w(1)=1$, differentiation at $b=1$ gives
$a w'(a)=w'(1)w(a)$. The already matched quartic fixes $w'(1)=-7$.
These hypotheses therefore select $w(\psi)=\psi^{-7}$ at every positive
$\psi$. The composition law and equality of active source and energy are
additional physical inputs. In spin-model variables the corrected scalar
row can be written polynomially as
$-\psi^7\Delta\varphi-\lambda T/4=0$. The corrected slow energy is the
positive square $\frac12\int|\psi^{-7/2}P|^2$.

The corrected continuum equation has a unique positive solution at
**arbitrary seed amplitude** in this sector. Put $v=\psi-1$ and minimize
over $\dot H^1(\mathbb R^3)$ the functional

$$
 \tfrac12\int|\nabla v|^2+\tfrac c6\int T\,j(v),\qquad
 j(v)=(1+v)^{-6}\ (v\ge0),\quad j(v)=1-6v\ (v<0).
$$

The integrand $j$ is positive, convex and continuously differentiable
with bounded derivative. The functional is coercive, weakly lower
semicontinuous, and strictly convex in the Dirichlet norm. Continuity of
the matter term in that norm follows from $T\in L^{6/5}$ and the Sobolev
embedding. The unique minimizer is nonnegative since truncating at zero
can only lower the energy. Its Euler equation is
$-\Delta v=cT(1+v)^{-7}$. The decaying Newton representation yields
$0\le v\le A$, regularity follows from elliptic regularity, and outside
the seed $v$ is harmonic with the ADM tail. Alternatively, the difference
of two positive solutions satisfies $(-\Delta+V)(v_1-v_2)=0$ with
$V\ge0$ by the mean-value formula. This proves exact recovery of the
initial constraint and its boundary energy throughout the stated sector.
General wave evolution takes data out of this sector.

The discrepancy also has a strong-field signature. Set $P=sP_0$ with
$s\ge1$ and fixed nonzero smooth compact support. The original square
has leading energy $(49/8)s^6\int T_0 A_0^2$. For GR put
$u_\delta=s^{-1/4}\psi_s$, $\delta=s^{-1/4}$. Then
$-\Delta u_\delta=cT_0u_\delta^{-7}$ with value $\delta$ at infinity.
For $\delta_1\ge\delta_2>0$ the maximum principle on the difference gives
$0\le u_{\delta_1}-u_{\delta_2}\le\delta_1-\delta_2$. The Newton
representation gives $u_\delta\ge cN(T_0u_1^{-7})$, bounded away from zero
on the compact support of $T_0$. Thus $u_\delta$ converges uniformly to
$u_0=cN(T_0u_0^{-7})$, with error at most $\delta$. It follows that
$E_{\rm GR}(s)=C s^{1/4}+O(1)$, where $C=\int T_0u_0^{-7}/2>0$.
The known scaling of the vacuum constraint provides an independent
strong-field comparison at fixed conformal seed. [Bai and Ó Murchadha](https://arxiv.org/abs/1212.3699)

The numerical check uses a TT sine profile on a slab with unit conformal
factor prescribed at its two ends. It solves the nonlinear equation and
independently evaluates the original square. Positivity and self-adjointness
of the slab Green operator give the same predicted coefficient.
[Vacuum-packet calculation](scripts/tensor_quantum_branch.py) ·
[Lean coefficient identity](UnifiedTheory/Audit/KFTensorScalarBracket.lean)

### A positive energy for nonconformal maximal data

The all-order sum of squares has a known geometric extension. On complete
smooth, one-ended, asymptotically flat spin initial data in three dimensions,
assume the standard positive-mass theorem falloff, no inner boundary,
vacuum constraints and $\operatorname{tr}_\gamma K=0$. Then
$R_\gamma=|K|_\gamma^2\ge0$. Take the harmonic Witten spinor
$\slashed D_\gamma\chi=0$ tending to a constant unit spinor at infinity.
The integrated Schrödinger–Lichnerowicz identity and the ADM boundary
flux give the exact formula

$$
 E_{\rm ADM}=\frac1{4\pi G}\int
 \left(|\nabla^\gamma\chi|^2+\tfrac14|K|_\gamma^2|\chi|^2\right)dV_\gamma .
$$

Here the Dirac operator is the intrinsic Riemannian one, so the boundary
charge is the energy of the spatial metric. In geometric units it is the
ADM mass. Witten's argument and the elliptic existence proof supply the
harmonic spinor under these hypotheses. Equivalently the two squares are
minimized over spinors with this asymptotic value. For a variation
decaying at infinity the cross term vanishes by
$\nabla^*\nabla\chi+R_\gamma\chi/4=\slashed D_\gamma^2\chi=0$, leaving
the nonnegative energy of the variation.
[Witten](https://www.ias.edu/sites/default/files/sns/%5B32%5DCMP_80_1981.pdf) ·
[Parker and Taubes](https://users.math.msu.edu/users/parker/Witten.pdf)

On the wave packets above $\chi=\psi^{-2}\chi_\infty$ by conformal covariance
of the Dirac operator. The two terms in $4\pi G E$ integrate in flat
coordinates to $6\int\psi^{-4}|\partial\psi|^2$ and
$2c\int T\psi^{-10}$. Multiplying $-\Delta\psi=cT\psi^{-7}$ by
$1-\psi^{-3}$ and integrating gives
$3\int\psi^{-4}|\partial\psi|^2=c\int T(\psi^{-7}-\psi^{-10})$.
Their sum is $2c\int T\psi^{-7}$, which recovers exactly the energy and
the sixth-order coefficient above. Thus the nonlinear spin connection
and an elliptically determined spinor give a local positive density for
the full classical maximal constraint surface. Eliminating that spinor
is spatially nonlocal. Its equation and the Einstein constraint are input
to this representation. The internal finite-state spins in the proposed
Hamiltonian have yet to supply this auxiliary geometric spinor.

On a regular reduced phase-space chart this also determines the *dynamics*.
Fix unit asymptotic lapse and vanishing asymptotic shift. Solve the full
Einstein scalar and momentum constraints and impose maximal and spatial
gauge as in the [reduced symplectic chart](REDUCED_TENSOR_HAMILTONIAN.md#1-precise-input-and-expansion).
Let $H_+$ be the above spinor energy minimized at each reduced phase
point. It agrees with the ADM boundary Hamiltonian as a function throughout
the chart, so $dH_+=dE_{\rm ADM}$. The reduced symplectic form is
nondegenerate. Consequently their Hamiltonian vector fields coincide, and
the classical flows coincide for their common interval of existence in
the chart. This comparison uses the same reduced symplectic form for
both energies. It supplies an all-order positive representation of
weak-field classical vacuum dynamics, conditional on the exact constraints.
The sixth-order comparison distinguishes this Hamiltonian from the specified
finite polynomial in the same chart.

## Testing the scalar constraints before gauge fixing

Use compactly supported lapses and the convention $\{X_{ij},\Pi^{kl}\}
=\delta_{(i}^{k}\delta_{j)}^{l}\delta(x-y)$. Write $S[N]$ for the integral
of $N$ times the scalar row above, with its source moved to the left.
The trace pair obeys $\{\varphi,\operatorname{tr}\Pi\}=\delta$ and
commutes with the traceless pair. The two traceless functional derivatives are
$\delta_Q S[N]=(\lambda/2)\partial_i(N\partial_i Q)$ and
$\delta_Y S[N]=-(\lambda/2)NY$. The trace term does not contribute to
the scalar–scalar bracket. Antisymmetrizing gives the exact result

$$
 \{S[N],S[M]\}=\frac{\lambda^2}{4}\int
 (N\partial_i M-M\partial_iN)\,Y:\partial_iQ.
$$

There are smooth data on which **every displayed row vanishes throughout
a patch** and this bracket is positive. Set $z=x^3$,
$e=\operatorname{diag}(1,-1,0)/\sqrt2$ and
$h=\operatorname{diag}(-1/2,-1/2,1)$. For any $\lambda\epsilon\ne0$ take

$$
 Q=\epsilon z e,\quad Y=\epsilon e+\lambda\epsilon^2 z h,\quad
 \varphi=-\lambda\epsilon^2 z^2/4-\lambda^3\epsilon^4 z^4/32,\quad
 X=Q+\varphi I,\quad\Pi=Y .
$$

Here $\operatorname{div}Q=\operatorname{tr}\Pi=[Y,Q]=0$,
$Y:\partial_iQ=\delta_{i3}\epsilon^2$, and
$\partial_jY_{ij}=\lambda\epsilon^2\delta_{i3}$. The scalar equation follows
from $|Y|^2+|\partial Q|^2=2\epsilon^2+3\lambda^2\epsilon^4z^2/2$.
Take any real nonzero smooth bump $N$ supported in the patch and $M=zN$.
Then $\{S[N],S[M]\}=(\lambda^2\epsilon^2/4)\int N^2>0$.
Local closure would have to hold against these lapses, independently of the
data outside their support. The amplitude $\epsilon$ can be arbitrarily small.
Indeed the scalar row already has a nonzero bracket with the trace gauge
condition at the vacuum, $\{S[N],\operatorname{tr}\Pi[f]\}=-\int f\Delta N$.

Thus the proposed rows themselves fail the first-class algebra, even evaluated
on their common zero set. Quantizing them with their stated classical symbols
preserves the failed leading bracket. A gauge-fixed description can admit
different generators defined before imposing the gauge conditions. Their
values on a gauge slice alone do not determine their Poisson brackets.
[Local Lean identities](UnifiedTheory/Audit/KFTensorScalarBracket.lean) ·
[Symbolic tensor witness](scripts/tensor_quantum_branch.py)

## One-quantum normalization and the stiff constraints

Keep the stated generator $K=mH_{R,b}$, fix a finite spatial lattice and let
the fields acting on unit-normalized occupation states be
$q=\sqrt m X$, $p=\sqrt m\Pi$. Then each $d$-field vertex proportional to
$\lambda^{d-2}$ in $H$ has coefficient $g^{d-2}$ in $K$, where
$g=\lambda/\sqrt m$. In the quadratic constraint squares the cross term
has coefficient $bg$ and the squared source has coefficient $bg^2$.
This follows by substitution before any vacuum or perturbation expansion.

For fixed momenta at which the linear normal rows are invertible, let $y$
be the normal phase-space variables and $g f$ their quadratic TT source in
normal coordinates. Through fourth order the part of the stiff energy with
only external TT legs is obtained from $b(y-gf)^TL(y-gf)/2$, $L>0$.
Terms with additional normal legs first enter at higher tree order because
the linear TT and normal propagators split. Let $A(\omega)$ denote the
slow quadratic and symplectic kernel at a fixed transfer frequency. Summing
the direct quartic and the normal exchange gives the matrix acting on $g f$,

$$
 bL-bL(bL+A)^{-1}bL=A-A(bL+A)^{-1}A=A+O(b^{-1}).
$$

The identity also holds when $L$ and $A$ do not commute. A slow cubic
source $g j$ for $y$ adds a finite cross term of order $g^2$ and a
self-exchange of order $g^2/b$. Ordinary TT exchange is of order $g^2$.
Consequently in the regular, fixed-momentum oscillator tree calculation
the Einstein-shaped four-leg coefficient carries $\lambda^2/m$.
For example the right-angle, helicity-preserving amplitude at unit beam
momentum has magnitude $16\lambda^2/m$ in the reduced continuum kernel.
The corresponding tree Newton coupling is $G/m$ for
$G=\lambda^2/(8\pi)$. The calculation assumes nonsingular exchanged
spatial momenta and avoids fast resonances. Spatial discretization has its
own dispersion error. The finite-spin saturation correction to any fixed
degree matrix element at bounded occupation is $O((1+b)/R)$, which is
$o(1/m)$ on the example trajectory $R=m^2$, $b=\sqrt m$.
[Tree helicity normalization](https://arxiv.org/pdf/hep-th/9901156)

### A finite-time bound for the actual evolution

Embed each symmetric spin block into oscillator occupation space with
$N_x\le R$. The actual unscaled collective lowering operator is
$B_\alpha^{(R)}=\sqrt{(1-N_x/R)_+}\,c_\alpha$, with $c_\alpha$ a canonical
annihilator. The adjoint and this operator preserve the cap, so using their
bounded extension on the full oscillator space leaves the true spin evolution
unchanged for inputs in the cap. Permutation symmetry also preserves these
blocks under the full Hamiltonian. Put $\mathcal N=\sum_xN_x$.
On occupation $n$, a degree-$d$ word is bounded by $C_d(n+d)^{d/2}$.
Replacing one letter by its saturation error costs an extra $(n+d)/R$,
using $1-\sqrt{(1-u)_+}\le u$ for $u\ge0$. The bounds extend to a sum
over occupations since a word shifts their total by at most $d$.

Write $K_{2,b}$ for the canonical quadratic generator including the penalty.
For $|g|\le1$ the actual finite-spin generator obeys on number-Schwartz vectors

$$
 \|(K_{R,b}-K_{2,b})v\|\le
 C_{\rm box}(1+b)(|g|+1/R)\|(\mathcal N+7)^3v\|.
$$

For this inequality only the quadratic words need the saturation comparison.
Every higher word already has a factor $g$ and has degree at most six.
The quadratic propagator acts linearly on the canonical variables with
coefficient norm at most $\exp(C_{\rm box}(1+b)|t|)$ by its finite linear
equations of motion. Applying it to the six factors controlling the number
moment and using Duhamel's formula gives, for any fixed finite Hermite packet
$v$ and $|t|\le T$,

$$
 \|(e^{-itK_{R,b}}-e^{-itK_{2,b}})v\|
 \le C_{v,T,\rm box}(1+b)(|g|+1/R)e^{C'_{\rm box}(1+b)T}.
$$

In particular $R=m^2$, $b=\log\log(m+e^e)$ gives convergence to the
quadratic evolution on every bounded time interval. This estimate allows
unfixed homogeneous modes and uses the full unitary on the left of the
Duhamel integrand. Quadratic evolution has zero connected four-leg
interaction. It may still squeeze a state and change its occupation.

A stronger estimate applies to a fixed carrier where $D_2$ is a positive
quadratic form on the excluded normal *canonical pairs*, and $F_2$ splits
into normal and TT parts. For example, with fields varying along one axis,
fix exterior data at an end so the longitudinal difference is invertible,
use its adjoint in the divergence and its adjoint times itself in the
Laplacian. The two transverse traceless tensor components are constant
flavor subspaces there. Three longitudinal traceless pairs and the trace
pair have positive normal penalties. The condition on $D_2$ must be
checked separately for a periodic homogeneous mode.

In the canonical polynomial generator write the cubic terms as
$gF_3+bgD_3$ and its quartic penalty as $bg^2D_4$. Put
$h_b=D_2+F_{2,\perp}/b$, with ground energy $e_b$, and let $Jv$ append its
centered Gaussian ground state to a TT state $v$. The fixed-box gap and
Gaussian moments of $h_b$ are uniform for large $b$ by positive definiteness
of its limiting quadratic form. Write $P=JJ^\dagger$ and set

$$
 \ell=J^\dagger D_3J,\quad X_b=(h_b-e_b)^+(1-P)D_3J,\quad
 I_b=J-gX_b,\quad H_{\rm eff}=F_{2,TT}+bg\ell .
$$

Each term in $D_3$ contains a normal linear row. Gaussian parity removes its
terms with one or three normal factors. Terms with two leave at most one
TT letter, so $\ell$ is a linear drive. Acting on a finite packet,
$D_3J$ creates at most three normal quanta in the diagonal oscillator basis.
The reduced inverse is uniformly bounded on this space. This controls every
fixed number moment of $X_bv$ in terms of finitely many TT moments of $v$.
In $(K_{R,b}-be_b)I_b-I_bH_{\rm eff}$ the large term
$bg(1-P)D_3J$ cancels exactly against $bg(h_b-e_b)X_b$.
Slow cubic terms and slow evolution of $X_b$ cost $O(|g|)$, while $D_4J$,
$D_3X_b$ and $X_b\ell$ carry $O(bg^2)$. Higher slow terms are $O(g^2)$.
For saturation of all words one can use four number moments by the
single-letter bound above. This contributes $O((1+b)/R)$ on these states.
The affine quadratic evolution under $H_{\rm eff}$ has uniformly bounded
moments for finite times when $b|g|$ is bounded, or when $\ell=0$.
Duhamel's formula with this intertwiner, and $I_b-J=O(g)$ at both
endpoints, now give

$$
 \sup_{|t|\le T}\|e^{-it(K_{R,b}-be_b)}Jv-J e^{-itH_{\rm eff}}v\|
 \le C_{v,T,\rm box}(|g|+bg^2+(1+b)/R).
$$

For physical spin inputs project $Jv$ into the onsite caps and normalize.
The uniform number moments bound the additional tail by $O(R^{-k})$ at
any fixed $k$. At $R=m^2$, $b=\sqrt m$, fixed $\lambda$, the error is
$O(m^{-1/2})$. The full unitary thus approaches a quadratic evolution with
at most a linear force for these few-quanta packets. Neither finite-time
estimate is uniform in spatial volume or scattering time. The executable
check compares the bare and dressed residuals on a two-flavor scalar-source
square, using its exact finite-spin coefficients on the probe's support.
[Finite-spin residual and exchange checks](scripts/tensor_quantum_branch.py)

### Keeping the coupling of individual quanta fixed

One can change the microscopic parameters to $\lambda_m=\sqrt m\,g_0$.
Then $mH_{R,b}$ in occupation variables depends on $g_0,b,R$ with no
remaining $m$ in its coefficients. There is a perturbative quantum result
for this *different sequence*, at fixed spatial cutoff, penalty and time.
On symmetric blocks the finite-spin Dyson coefficients of orders zero,
one and two converge to the corresponding canonical oscillator coefficients
on fixed packets. This assertion concerns derivatives at $g_0=0$.

To verify it, at zero coupling the finite-spin quadratic generator changes
total occupation by at most two. Its matrix block on occupation $n$ has
norm at most $C_b(n+2)$ uniformly in $R$. For each integer $k$, commuting
it with $(\mathcal N+7)^{2k}$ costs at most
$C_{b,k}(\mathcal N+7)^{2k}$ in quadratic forms, by the bounded occupation
shifts and the difference of consecutive weights. Grönwall's inequality
thus propagates all fixed number moments uniformly on $[-T,T]$. Weighted
Duhamel comparison to the canonical free propagator costs $O_{b,T,k}(1/R)$
on Schwartz packets, allowing two extra number moments on the input for
the saturated quadratic letters. A finite word insertion obeys the same
comparison with finitely many additional moments. At order two the Dyson
integrals contain a single quartic insertion or two time-ordered cubic
insertions. Telescoping across each propagator and insertion, then integrating
over the finite time simplexes, gives $O_{v,b,T}(1/R)$ convergence of
these coefficients. Additional finite free-field insertions for external
packets obey the same estimate. No definition of an interacting oscillator
propagator at finite coupling is needed for this coefficient argument.

For a Gaussian free state, a connected four-leg contraction at order two
has either one quartic vertex or two cubic vertices joined by one line.
The regular-transfer oscillator tree kernel is therefore the one computed
above, now multiplied by $g_0^2$. The formal reduced continuum right-angle
coefficient is $16g_0^2$ in magnitude. This change of scaling preserves a
nonzero few-particle tree coupling. The previous bounded-field coherent
expansion assumed fixed $\lambda$. Convergence of the perturbation series,
uniform scattering limits and a quantum constraint algebra remain open.

## An ungauged geometric generator on the same spin blocks

There is a constructive alternative with a different microscopic generator.
First determine its continuum form. Let $\gamma_{ij}$ be a positive spatial
metric, $\pi^{ij}$ its conjugate momentum density, $\pi=\gamma_{ij}\pi^{ij}$,
and take $a>0$ and a smooth function $f$. In three spatial dimensions set

$$
 H[N]=\int N\left[\frac{a}{\sqrt\gamma}
       (\pi^{ij}\pi_{ij}-\eta\pi^2)-\sqrt\gamma\, f(\mathcal R)\right],
 \qquad D[\xi]=\int\pi^{ij}\mathcal L_\xi\gamma_{ij}.
$$

Here $\mathcal R$ is the intrinsic scalar curvature. On compactly supported
smearings $D[\xi]=-2\int \xi_j\nabla_i\pi^{ij}$, with $\nabla$ acting on
weight-one densities. Set $W_j=N\partial_jM-M\partial_jN$,
$u=f'(\mathcal R)$, and $P^{ij}=\pi^{ij}-(1-2\eta)\pi\gamma^{ij}$.
The derivative terms in the metric variation of the curvature potential
are $\sqrt\gamma(\gamma^{ij}\Delta-\nabla^i\nabla^j)(Nu)$. All terms
proportional to $NM$ cancel upon antisymmetrizing. Contracting with the
momentum variation, expanding the two derivatives of $Nu$, and integrating
once by parts gives

$$
 \{H[N],H[M]\}=-2a\int W_j\big(u\nabla_iP^{ij}-P^{ij}\partial_i u\big).
$$

For the geometric identity $\{H[N],H[M]\}=D[\gamma^{-1}W]$ on unrestricted
data, take $\pi^{ij}=0$ at a point and vary its first derivatives there.
The divergence of its traceless part and the gradient of its trace can
be prescribed independently. The coefficient test forces $au=1$ and
$\eta=1/2$. Arbitrary local metric jets realize arbitrary scalar curvature.
Thus $f(\mathcal R)=(\mathcal R-2\Lambda)/a$ on the curvature domain.
Substitution makes the bracket identity exact. Since $D$ generates Lie
derivatives and the Hamiltonian integrand is a scalar density, the other
two brackets are $D[[\xi,\zeta]]$ and $H[\xi^i\partial_i N]$.
With $a=16\pi G$ these are the ADM constraints. Eliminating $\pi$ gives
the Einstein–Hilbert action up to a boundary term, as in the earlier
[canonical action calculation](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#6-the-resulting-nonlinear-dynamics-is-einstein-gravity).
This extends that calculation to a general curvature function inside this
ansatz. $G$ and $\Lambda$ remain free. The spacetime deformation rule
and metric phase space are physical inputs.
[ADM](https://arxiv.org/abs/gr-qc/0405109) ·
[Teitelboim](https://doi.org/10.1016/0003-4916(73)90096-1)

### Ordered semiclassical realization of the full bracket

At fixed spacing $h$, use a periodic cubic lattice. On the sampled phase
space take $\gamma_x=\exp X_x$ and
$\pi_x=h^{-3}(d\exp_{X_x})^{-*}P_x$, so
$\sum_x P_x:dX_x=h^3\sum_x\pi_x:d\gamma_x$.
Use centered differences for partial derivatives in the Christoffel and
Ricci formulas and in $\mathcal L_\xi\gamma$. Sum the local densities with
weight $h^3$. This defines specific classical lattice generators
$H_h[N],D_h[\xi]$. To quantize them, choose smooth cutoffs on each stencil
equal to one on a neighborhood of the sampled fields under consideration.
Multiply each local symbol by its cutoff. This makes its Fourier transform
rapidly decreasing. The cutoffs may be enlarged at each fixed lattice
before the subsequent spatial limit.

On the permutation-symmetric blocks use the actual spin quadratures
$V_R=(X_R,P_R)$ built from $B^{(R)}/\sqrt m$ above, in a Frobenius
orthonormal basis. For a stencil symbol $F$ define the bounded operator

$$
 {\cal Q}_{R,m}(F)=\int \widehat F(k)\exp(i k\cdot V_R)\,dk ,
$$

with the Fourier normalization absorbed into $\widehat F$. Real symbols
give Hermitian operators. Sums of stencil operators preserve spatial
locality. The continuum lapse generator can have either sign, as required
for arbitrary lapse. It replaces the earlier positive penalty Hamiltonian.

The corresponding oscillator quadratures $V_\infty$ have commutator
$[X_\alpha,P_\beta]=i\delta_{\alpha\beta}/m$. Their Weyl product law gives

$$
 \left\|\frac m i[{\cal Q}_{\infty,m}(F),{\cal Q}_{\infty,m}(G)]
      -{\cal Q}_{\infty,m}(\{F,G\}_{h})\right\|=O_{F,G,h}(m^{-2}).
$$

Indeed, for two Fourier characters the coefficient of the commutator is
$-2m\sin(k^T Jl/(2m))$ and that of their Poisson bracket is $-k^TJl$,
where $J$ is the canonical Poisson tensor. Integrate the cubic Taylor
remainder against the two rapidly decreasing Fourier transforms.

For an oscillator packet $v$ with
$\|(\mathcal N+1)^{3/2}v\|\le C m^{3/2}$ the saturation estimate above
gives $\|(k\cdot V_R-k\cdot V_\infty)v\|
\le C|k|m/R$. Apply Duhamel's formula to the two Fourier characters.
The intervening oscillator character displaces each annihilator by
$O(|k|/\sqrt m)$, so it preserves the same moment bound up to a polynomial
in $|k|$. Fourier integration gives
$\|({\cal Q}_{R,m}-{\cal Q}_{\infty,m})(F)v\|=O_{F,h}(m/R)$.
Products of two such operators satisfy the same comparison by telescoping,
since oscillator Fourier characters preserve the needed moments and the
spin operators are bounded in norm by $\|\widehat F\|_1$.

Now take canonical coherent packets centered on the prescribed $(X_x,P_x)$,
project to the spin caps and normalize. At fixed lattice size their tail above
a cap is exponentially small when $R/m\to\infty$, by the Poisson occupation
law. Oscillator coherent expectation of a smooth Weyl observable differs
from its value at the center by $O(1/m)$, by its Gaussian characteristic
function. Thus on these **actual finite-spin states**, for any two of the
supplied generators,

$$
 \frac m i\langle[\widehat F_R,\widehat G_R]\rangle
 =\{F,G\}_h(X,P)+O_{F,G,h}(1/m+m^2/R).
$$

Take $m\to\infty$ and $R/m^2\to\infty$ at fixed $h$, then $h\to0$.
For smooth periodic fields, discrete variational derivatives converge to
the Euler derivatives. Explicitly, variation of each local difference
gives its transpose on the differentiated coefficient in the lattice sum.
Centered differences are antisymmetric under that sum. Smooth stencils
sampled from smooth fields have ordinary Taylor expansions with smooth
coefficient functions, also after the finitely many transpose differences.
The resulting Euler expressions have $O(h^2)$ truncation error, and the
volume factors cancel against the cell momentum convention. The final sum
is a Riemann sum. This proves all three **nonlinear continuum brackets in
coherent-state matrix elements**, for arbitrary smooth off-shell metric
data, with the indicated order of limits. The metric-dependent shift on
the right is evaluated as a whole classical symbol.

The same comparison also controls **unrestricted evolution at fixed
lattice size** for the replacement. For a fixed cutoff lattice lapse
Hamiltonian $F$, evolve the oscillator packet with $m{\cal Q}_{\infty,m}(F)$.
Its number moments of order $d/2$ stay $O_T(m^{d/2})$ for fixed $d,T$.
To see this, commute a word of $d$ creation or annihilation operators
through the generator. Terms with $j\ge1$ commutations are bounded
derivative symbols times $O(m^{1-j/2})$ times a word of length $d-j$,
by the Fourier displacement law. Duhamel and induction in $d$ prove the
bound for each word. Summing words controls the number moment. Consequently
the two unitary evolutions differ in norm on the initial packet by
$O_{F,T,h}(m^2/R)$, using the single-symbol comparison in the Duhamel
integrand. For a smooth compactly supported observable, transport its
symbol by the classical cutoff lattice flow. Differentiating along the
flow and using the Weyl commutator remainder gives an $O_{F,T,h}(m^{-2})$
Heisenberg error in the oscillator theory. The transported observable has
bounded Fourier moments on bounded time intervals. Combining these estimates
gives an $O_{F,T,h}(1/m+m^2/R)$ error in the expectation of the observable
along the actual spin evolution. The classical comparator here is the
**fixed-lattice** flow. Continuum evolution would also require stability of
the chosen discrete evolution and control of its time and spatial cutoffs.

For a numerical check, take
$\gamma=\operatorname{diag}(e^{2u(z)},e^{2v(z)},e^{2w(z)})$ with nonconstant
$u,v,w$ and independent nonconstant momenta. The exact target includes
the varying inverse metric $e^{-2w}$. On 24, 48, 96 and 192 sites the
absolute lapse-bracket defects were $0.0041764,0.0010962,0.0002774,
0.00006956$. On 192 sites changing $\eta$ to $0.3$ gives $0.3877$, and
using $f(\mathcal R)=\mathcal R+0.2\mathcal R^2$ gives $0.01308$.
These are independent discretizations of a bracket and its target.
[Reproducible off-shell check](scripts/tensor_quantum_branch.py)

### Eliminating the auxiliary spinor on a finite lattice

There is a positive operator construction for the boundary **energy**.
On a fixed meshed ball choose a smooth orthonormal frame, fix the spinor
at the boundary, and discretize the two Witten squares above. At a sampled
classical geometry $z$ they have the form $\|A(z)v+B(z)\|^2$ with interior
spinor coefficients $v$. Metric weights and $1/(4\pi G)$ are included
in the rows. Conforming piecewise affine spinors give local Gram matrices
on each simplex. Positive quadrature on smooth metric coefficients is
another way to construct the rows. Add $\mu\|v\|^2$ with $\mu>0$.

Quantize the row entries by the stencil rule above. On the microscopic
spin Hilbert space $\mathcal H_R$, $B_R$ acts on a single vector $s$,
while $A_R$ acts on a column of copies of $\mathcal H_R$, one per interior
spinor component. The exact Schur complement

$$
 K^+_{R,\mu}=B_R^\dagger B_R-
 B_R^\dagger A_R(A_R^\dagger A_R+\mu I)^{-1}A_R^\dagger B_R
$$

is positive for noncommuting spin entries. Its quadratic form on $s$
is exactly $\min_v(\|A_Rv+B_Rs\|^2+\mu\|v\|^2)$. The minimizer is
$-(A_R^\dagger A_R+\mu I)^{-1}A_R^\dagger B_Rs$ by completing the
square. The resulting operator acts on $\mathcal H_R$ alone. The
spinor index labels an elliptic solve. The resulting intersite operator
is spatially nonlocal.

For any fixed smooth cutoff entry $f$ and a coherent packet centered at
$z$, the Fourier displacement estimate gives
$\|(\mathcal Q_{R,m}(f)-f(z))s\|=O(m^{-1/2}+m/R)$, including oscillator
variance. The entries are uniformly bounded, so finite products have the
same packet estimate by telescoping. For the inverse use the resolvent
identity on $s$ tensor an ordinary coefficient vector. The inverse norm
is at most $1/\mu$. Thus $K^+_{R,\mu}s$ differs in norm from the classical
regularized minimum times $s$ by $O_{\mu,h,z}(m^{-1/2}+m/R)$. Take the
spin limit first, then $\mu\downarrow0$ at fixed mesh. This gives the
discrete spinor minimum with its prescribed boundary values.

For spatial convergence, integrate the classical quadratic form on
conforming trial spaces. Its local stiffness matrices are Gram matrices,
hence factor into squares. Continuous matrix square roots suffice for this
energy limit. First approximate continuous cutoff entries uniformly
by smooth entries on a compact geometry patch, with the approximation
removed after the spin limit. Refinement recovers the Dirichlet minimum
by density of the trial spaces in $H^1$. Finally exhaust the end by balls.
Cutting off the decaying part of the harmonic spinor in an outer annulus
costs $o(1)$ in the squares by its $O(r^{-1})$ decay and $O(r^{-2})$
derivative. Extending a finite-ball trial spinor by its asymptotic constant
costs $o(1)$ outside the ball by the metric and curvature falloff. These
give both bounds on the limiting minimum, which is $E_{\rm ADM}$ on maximal
vacuum data. Smooth positive metric interpolation can be achieved by
interpolating log metrics before exponentiating. Uniform convergence of
the metric and its first derivatives elementwise and of $K$ on a fixed
ball changes the quadratic forms by $o(1)$ on bounded $H^1$ sets.
Fixed-boundary coercivity follows from ellipticity and absence of a nonzero
parallel spinor of zero boundary value. It bounds the minimizing sequences.

A second implementation controls a specified *reduced* canonical lattice
flow. Solve the classical regulated spinor system first. Let $r_j(z)$ be
the real and imaginary components of its residual and of $\sqrt{\mu}\,v(z)$,
so the minimized energy is $\sum_j r_j^2$. Take smooth row coefficients
on a regular reduced chart and smoothly cut off the symbols. Define the
positive microscopic operator $\sum_j\mathcal Q_{R,m}(r_j)^2$.
In the oscillator Weyl product the $1/m$ term of $r_j\star r_j$ vanishes
by antisymmetry. The squared oscillator operator therefore differs from
$\mathcal Q_{\infty,m}(r_j^2)$ by $O(m^{-2})$, by expanding the Fourier
phase. On the evolved packet the comparison of each spin and oscillator
product costs $O(m/R)$. Duhamel gives an $O_T(m^{-1}+m^2/R)$ state error
against evolution by the Weyl-quantized classical energy at fixed lattice
and $\mu$. The observable estimate above then proves its finite-time
classical limit. This implementation supplies the reduced geometry in its
coefficients and can be nonlocal even before quantization.

On a conformally flat slab with $P$ transverse and $\psi=1$ at the ends,
the spinor profile $w$ minimizes the one-dimensional quadratic form
$\int[\psi^2|w'|^2+(2|\psi'|^2+2cT\psi^{-6})|w|^2]$. Solving its
interior linear system independently tests both its energy and the
continuum solution $w=\psi^{-2}$. From 16 to 128 intervals the energy
error fell from $8.66\times10^{-5}$ to $1.57\times10^{-6}$. A separate
test takes two noncommuting residual rows on entire symmetric spin blocks,
evaluates both sides of the operator minimization, and compares their
coherent energies to the scalar minimum. [Spinor and finite-spin checks](scripts/tensor_quantum_branch.py)

The replacement demonstrates what the same local spin Hilbert spaces can
realize when one supplies how the lapse and spatial metric enter the
Hamiltonian. The constraint-surface counterexample applies to the original
rows. Derivation of the geometric generator from those microscopic dynamics,
finite-quantum closure, and an interacting continuum scattering theory at
nonzero Newton coupling remain unresolved.

## Curvature sourced by wave energy on the finite spin blocks

Let $U_x$ be the annihilation part of the local pair energy
$H_x^{\rm pair}=U_x+U_x^\dagger$ in the [wave calculation](TENSOR_WAVE_VOLUME_LIMIT.md#stationary-energy-and-directed-flux-from-local-spin-letters).
Use real $\lambda$, the original six spin letters per site and the following
finite-range rows on the connected periodic lattice:

$$
 A_v=G_F^\dagger B,\qquad
 A_{s,i}=\nabla_i\big[B_F B+\sqrt2\,\lambda U\big],\qquad
 D(\lambda)=\sum_\mu A_\mu^\dagger A_\mu .
$$

The extra difference removes the spatially constant equation locally.
All rows commute. At zero coupling they have the original joint kernel.
The scalar eigenvalue of the one-letter penalty changes from $2\ell^2$
to $2\ell^3$, where $\ell=4\sum_i\sin^2(k_i/2)$.

**Exact compressed identity.** Let $P_\lambda$ be any orthogonal
projection onto a subspace of the joint kernel. With $Q=(B+B^\dagger)/\sqrt2$,
at every nonzero transfer $k$,

$$
 P_\lambda (B_FQ)(k)P_\lambda=-\lambda P_\lambda H^{\rm pair}(k)P_\lambda,
 \qquad
 P_\lambda \operatorname{tr}Q(k)P_\lambda
 =\frac{\lambda}{\ell(k)}P_\lambda H^{\rm pair}(k)P_\lambda .
 \tag{S1}
$$

The trace uses the staggered tensor chart. Between any two kernel
vectors the annihilation equation gives the ket half of the first
identity and the adjoint equation at $-k$ gives the bra half. The
vector rows similarly set the divergence of $Q$ to zero in compression.
Then $B_FQ=-\ell\,\mathrm{tr}Q$. These identities use the physical
finite-spin inner product, at arbitrary finite capacity and coupling.

There are enough exact zero states to test (S1). On total occupation
$N\le n\le R$, the dual creator ring is the polynomial ring in $6V$
variables truncated above degree $n$. In this ring substitute
$z\mapsto z+\sqrt2\,\lambda C^+e_s(U-\bar U)(z)$ using the original
matrix $C$ and the spatial mean $\bar U$. The scalar part of $C$
maps the added polynomial onto the desired mean-zero source and the
vector part annihilates it. Applying the scalar differences reproduces
the local rows. The substitution is the identity on the associated
graded ring, hence invertible for every real $\lambda$. It takes the
free row ideal to the sourced one. Orthogonal complementation gives
exact kernel dimension $\binom{2V+4+n}{n}$ in this window. Constant
rank gives an analytic choice of orthonormal kernel frame near zero,
with any prescribed orthonormal initial vectors. Only this proof uses
the inverse of $C$.

Take the canonical single waves with fixed different primitive indices
and equal frequency $\omega$. Use the normalized states $I_R\chi u$
from the wave calculation at $\lambda=0$, with $R=L^{32}$,
$M=L^8,\ n=2M$. These are exact free fast-kernel states. Continue
them in the analytic frame. Differentiating (S1) differentiates only
the explicit factor of $\lambda$ on the right at zero. For the
site-summed transferring Fourier mode this gives

$$
 \left.\partial_\lambda\langle\mathrm{tr}Q(q-p)\rangle_{qp}
       \right|_0
 =\frac{(1-\omega^2)\langle q|T(q-p)|p\rangle_{\rm can}
                  +O(L^{-5})}{\ell(q-p)} .
 \tag{S2}
$$

The cutoff and spin comparison used here is the two-letter bound
$O(VM^3/R)=O(L^{-5})$ on the prepared vectors. Higher number moments
control the omitted tail as in the [free wave proof](TENSOR_WAVE_VOLUME_LIMIT.md#3-following-a-physical-wave-for-a-crossing-time).
The derivative is independent of frame transport. For $h=2\pi/L$,
choose $p=(h,0,0),q=(0,h,0)$ and diagonal unit polarizations
$(0,1,-1)/\sqrt2,(1,0,-1)/\sqrt2$. Their overlap is $1/2$.
Writing $d^2=4\sin^2(h/2)$, $r=L^{-4}$, one has
$\omega^2=d^2+r,\ \ell(q-p)=2d^2$. The predicted trace derivative is
$(1-\omega^2)(\omega^2+r)/(8\omega d^2)+O(L^{-3})$. After division
by $L$ it tends to $1/(16\pi)$. The coupling and the scalar source
are choices in the Hamiltonian. Equation (S2) controls a derivative at
zero on specified prepared states. Uniform spectral isolation at fixed
coupling, the homogeneous equation, and the sign of the binding energy
require further input.

## The directed momentum source and the constraint commutators

The oriented nearest-neighbor current has the correct elastic flux.
Inserting it directly in a vector annihilation row can destroy a
graviton even at first order. Write $b(p)=V^{-1/2}\sum_x e^{-ipx}B_x$.
In the link-centered convention the mixed current at transfer $k$
has one-letter kernel $M_j(l,p)=\sin[(l_j+p_j)/2]I,\ p=l+k$.
If a scalar row keeps its holomorphic source, the order-$\lambda$
scalar–vector commutator between a bare single TT letter and the vacuum
is, after removal of any outer difference factors,

$$
 C_s(l)M_j(l,p)e(p),\qquad C_s=B_F .
 \tag{S3}
$$

The scalar correction commutes with every free annihilator. The
one-letter action of $B^\dagger B$ and the vacuum matrix element
of $B$ are exactly canonical for every $R\ge1$.
Take $l=h\hat x,\ p=h\hat y,\ k=p-l,\ j=x$ and
$e=\operatorname{diag}(1,0,-1)/\sqrt2$. The right side of (S3)
is $4\sin^3(h/2)/\sqrt2$. The outer scalar difference has a
nonzero component. A continuous family of joint zero states through
this state would make the commutator divided by $\lambda$ vanish at
zero. Its vacuum matrix element gives a contradiction.

There is a locality obstruction even if the mixed current is allowed a
different bounded stencil. Assume its site density is Hermitian, its
coefficients and range are bounded uniformly in $L$, and all nonzero
bare TT modes continue. Equation (S3) must vanish for every $l\ne0$
and physical input $e(p)$. Omitting a possible zero vector transfer
$k=0$ changes at most one sample for fixed $p$. Strip the common link
phase. A trigonometric polynomial of bounded degree on a sufficiently
large grid cannot be supported at one point, since its discrete inverse
transform would have full support. Fourier interpolation then gives
the identity at all real $l$ for each sampled $p$. Taking $l$
to zero through every direction shows $M_j(0,p)e(p)=0$.
Indeed its output $X$ would have $n^TXn=\mathrm{tr}X$ for every
unit $n$, which forces $X=0$ in three dimensions.

Use the two real axis polarizations of (S2), with their nonzero
components unstaggered along their own axes. The contracted kernel
$e_q:M_j(s\hat y,t\hat x)e_p$ vanishes on $s=0$ by this result and
on $t=0$ by Hermiticity and one-dimensional interpolation. Its bounded
mixed derivative therefore makes it $O(st)$. Interchanging the axes
gives the same bound. For the equal-energy pairs $p\to q$ and
$-q\to-p$, the half-difference of the two one-wave mixed form factors
is half the difference of the two bare contracted kernels, since
$u^2-v^2=1$. Any additional holomorphic quadratic and its adjoint
give equal readings on the two pairs. The reversal-odd part of the
available current is thus $O(h^2)$. The required $x$ flux is
$\sin(h/2)/2$. Retaining a purely holomorphic scalar source rules
out this class of Hermitian local momentum couplings.

### A coupled first-order solution for continuum wave letters

Use canonical symmetric-tensor annihilators $b(p)$, with the
Frobenius inner product. Strip the constant phase and factor from the
linear divergence row so that the symbols are
$C_n(k)e=k^Te n$ and $C_s(k)e=k^Te k-k^2\mathrm{tr}e$.
For $p=l+k$, a mixed source in row $\nu$ at transfer $k$
has term $b^\dagger(l):M_\nu(l,p)b(p)$, summed over $l$.
First-order compatibility on every free physical state is

$$
 C_\mu(l) M_\nu(l,p)e=C_\nu(k)M_\mu(k,p)e
 \quad(e\in\ker C(p)).
 \tag{S4}
$$

This follows by commuting the free rows through a single creator.
The following polynomials satisfy all vector–vector, scalar–vector
and scalar–scalar instances of (S4). Write $a\odot b=ab^T+ba^T$,
$d=p-l$, $n$ a constant vector smearing, and $I$ the identity:

$$
 \begin{aligned}
 2M_n(l,p)e={}& ((p+l)\cdot n)e-d\odot(e n)+n\odot(e d)
      -[n^Te l]I-\tfrac12(\mathrm{tr}e)(p\odot n),\\
 M_s(l,p)e={}&(-p^2+3p\cdot l-2l^2)e
        +\tfrac12[l^Te l+l^2\mathrm{tr}e]I .
 \end{aligned}
 \tag{S5}
$$

The vector kernel is Hermitian under interchange of its two legs.
The scalar mixed term is in a complex annihilation row. For TT input
put $w=e l=-e k,\ s=l^Te l=k^Te k$. Direct contraction gives

$$
 \begin{aligned}
 2C_m(l)M_n(l,p)e
   &=(p\cdot n)(m\cdot w)-(p\cdot m)(n\cdot w)
       -(l\cdot k)m^Te n-(m\cdot n)s,\\
 C_s(l)M_n(l,p)e
   &=\tfrac12(k\cdot n)s+(l^2-l\cdot k)n\cdot w
     = C_n(k)M_s(k,p)e,\\
 C_s(k)M_s(k,p)e&=(-p^2+3k\cdot l)s .
 \end{aligned}
$$

The first expression is invariant under $(l,m)\leftrightarrow(k,n)$
with $w\mapsto-w$. The last is invariant under $k\leftrightarrow l$.
At $p=0$, $k=-l$, the extra $l^2\mathrm{tr}e$ term in (S5)
supplies the mixed identity for arbitrary homogeneous input.
The companion script checks all three identities as polynomials.

For real TT polarizations $e=e(p)$, $f=e(q)$, projecting the
vector source onto both gives the elastic one-wave current

$$
 \mathbf j(q,p)=\tfrac12(p+q)(f:e)+[f,e](p-q).
 \tag{S6}
$$

The commutator of symmetric polarization matrices is antisymmetric.
Its current is divergence-free and vanishes on a forward reading. It
can change the polarization at nonzero transfer. For $p=h\hat x$,
$q=h\hat y$, $e=(\hat y\odot\hat z)/\sqrt2$ and
$f=(\hat x\odot\hat z)/\sqrt2$, the ordinary overlap is zero and
the current is $-h(\hat x+\hat y)/2$.

On an elastic pair the TT-to-TT scalar mixed coefficient is
$-3|q-p|^2(f:e)/2$. In the scalar row one may add
$+3|q-p|^2(b:b)(q-p)/2$ in addition to the original holomorphic
energy. This is a local Laplacian and leaves (S4) intact. Taking the
same Fourier convention for both sources, the resulting error in the
annihilation-row elastic form factor is
$-3|q-p|^2\omega(f:e)/2$, since $u^2+v^2-2uv=\omega$.
This keeps the leading long-wavelength energy normalization.

There is also a sufficiency argument for (S4) at first order.
On a finite set of continuum Fourier modes, retain only nonzero
constraint transfers and project products onto the retained modes.
Invert the four independent rows on their normal subspace at each
transfer. In orthonormal normal annihilators $a_\alpha$, the linear
dressing equation becomes $a_\alpha\psi_1=-t_\alpha$, where
$t_\alpha$ is the lifted quadratic source applied to a free physical
polynomial. It has at most one normal creator. Equation (S4) gives
$a_\beta t_\alpha=a_\alpha t_\beta$.
Writing $P$ for normal-vacuum projection, a solution is

$$
 \psi_1=-\sum_\alpha a_\alpha^\dagger P t_\alpha
  -\tfrac12\sum_{\alpha\beta}a_\alpha^\dagger a_\beta^\dagger
                        P a_\beta t_\alpha .
$$

Applying one normal annihilator verifies the formula directly.
This part uses canonical commutators and continuum differential
symbols. Finite-spin commutators above one occupation and exact
lattice differences introduce additional terms.

### What fails at second order

For the rows with precisely the vector terms of (S5), choose two
vector rows at $l=\hat x,\ k=\hat y$, smeared by $\hat x,\hat y$
respectively. Set $d=l+k$. Their commutator to first order is exactly
$\lambda C_{(\hat x-\hat y)/2}(d)b(d)$, on arbitrary input tensors.
Subtract $\lambda$ times the full row with that smearing. The remainder
is quadratic in $\lambda$. On one bare letter at $p=\hat z$ with
$e=\hat x\odot\hat y$, its outgoing tensor at $q=p-d$, divided by
$\lambda^2$, is

$$
 M_{\hat x}(q,q+l)M_{\hat y}(q+l,p)e
 -M_{\hat y}(q,q+k)M_{\hat x}(q+k,p)e
 -M_{(\hat x-\hat y)/2}(q,p)e
 =\operatorname{diag}(-1,1,0).
 \tag{S7}
$$

The remainder operator must annihilate every joint zero state. Dividing out
the coupling and taking a continuous limit excludes this input from an
exactly continued kernel of these quadratic-only rows. Changing the
scalar row alone cannot change this vector–vector witness.

There is a geometric way to preserve the measured transverse current
while completing the *spatial vector* transformations. On classical
continuum metric fields use $g=\exp(2\lambda H)$ and local chart
$Y=H+\lambda(\mathrm{tr}H)H/2$ near zero. Transport the ordinary
metric variation $\mathcal L_\xi g$ into $Y$. Its action as a
derivation on functionals of $Y$, scaled by $\lambda$, closes under
commutators at every order by the Lie derivative identity and the
chain rule (with the sign chosen for the pullback action). To see
what a wave measures, put $A^i{}_j=\partial_j\xi^i$. Through terms
linear in $H$, the unscaled variation of $H$ is

$$
 \delta H=\frac{A+A^T}{2\lambda}+\xi\cdot\partial H
                  +\tfrac12[H,A-A^T]+O(\lambda H^2\partial\xi).
$$

The change to $Y$ adds $(\partial\cdot\xi)H/2$ and a term
proportional to $\mathrm{tr}H$ at this order. For input and output
TT tensors the advection and divergence terms give
$(p+q)(f:e)/2$; the rotation commutator gives precisely
$[f,e](p-q)$. Thus (S6) has an all-orders spatial transformation
with the same radiative matrix element. The off-physical row
coefficients differ from (S5). This construction supplies the metric
transformation law as input.

### An exact test of a covariant scalar completion

Can the same geometric choice give the normal-deformation bracket?
On the classical canonical pair $(g_{ij},\pi^{ij})$ let
$v^{ij}=2\lambda\pi^{ij}/\sqrt{\det g}$, with $\pi$ a tensor density.
In the $Y$ chart, $v$ at the flat metric equals the momentum
conjugate to $Y$, the classical symbol for the differentiation letter.
There is a direct covariant candidate:

$$
 \begin{split}
 H[N]=\int \sqrt{\det g}\,\bigg\{&
   (g_{ij}\Delta_g N-\nabla_i\nabla_jN)v^{ij}\\
   &+\sqrt2\,\lambda N
   \left(r\,v:v+\tfrac12\nabla v:\nabla v-\tfrac12 v:\Delta_g v\right)
   \bigg\}\,d^3x .
 \end{split}
 \tag{S8}
$$

All indices contract with $g$. Freezing $g$ at the identity gives
the scalar annihilation row and the continuum version of its selected
holomorphic energy. With $D[\xi]=\int\pi:\mathcal L_\xi g$,
$\{g,D[\xi]\}=\mathcal L_\xi g$. Integration of a Lie derivative
of a density on a torus proves $\{D[\xi],H[N]\}=H[\xi\cdot\partial N]$
exactly. This also works for any scalar-density completion with
the same lapse covariance. It is a classical Poisson identity.

The scalar–scalar bracket gives a sharper test. At $\pi=0$, remove the
common $2\lambda$ from the metric vector field of $H[N]$; the result is
$V_N(g)=g\Delta_g N-\mathrm{Hess}_g N$. The zero section is invariant,
since $H[N](g,0)=0$ for every $g$. Thus any modification of order at
least two in $\pi$ leaves the commutator of the metric flows there
unchanged. At the identity, for $N=N(x)$, $V_N=\mathrm{diag}(0,N'',N'')$.
Along $g_s=\mathrm{diag}(1,v,v)$ with $v=1+sN''$,

$$
 (V_M(g_s))_{yy}=v M''+\tfrac12 v'M',\qquad
 [V_N,V_M]_{yy}\big|_{I}=\tfrac12(N'''M'-M'''N').
$$

The $zz$ component is identical. At $N=e^{ix},M=e^{2ix}$, the
coefficient is $-3e^{3ix}$, with the displayed ordering of flows.
Complex lapses just polarize the real bilinear test. Every spatial Lie
derivative of the flat metric with transfer $3\hat x$ has zero $yy$
and $zz$ components. Consequently (S8) fails the normal–normal
Einstein bracket even on the flat zero section. The mismatch survives
every change only to terms quadratic or higher in the momenta while
the displayed linear term and $H(g,0)=0$ are retained. A candidate
must change those hypotheses to remove this transverse term. Regulating
such a generator on the spin lattice and deriving the null-area dynamics
are further requirements.

The constant lapse gives a more general obstruction. Suppose $H(g,0)=0$,
the induced $V_N(g)$ on the zero section is a smooth natural finite-order
local differential operator, and $V_N(I)=I\Delta N-\mathrm{Hess}\,N$.
Then $V_1(I)=0$. Every constant positive metric is locally the pullback
of the Euclidean metric by a linear coordinate map, so $V_1$ vanishes
on every such metric. Its linearization $DV_1(I)$ has zero zeroth-order
symbol. On $M=e^{ikx}$, the metric bracket $[V_1,V_M](I)$ is therefore
$-DV_1(I)V_M(I)=O(|k|^3)$. The Einstein bracket acts on the flat metric
as $\pm2\,\mathrm{Hess}\,M$, of order $|k|^2$. This rules out the
whole specified class at long wavelength. It uses constant lapse and
uniform local coefficients in the continuum theory.

### The conjugate momentum supplies the missing flat response

In classical canonical GR, a lapse gradient changes the metric momentum
even on initially flat, time-symmetric data. In units $16\pi G=1$
with zero cosmological constant,
$\delta_N g|_{I,0}=0$ and
$\delta_N\pi|_{I,0}=\mathrm{Hess}\,N-I\Delta N$.
The latter is the variation of the smeared intrinsic curvature. The
kinetic term then changes the metric by twice the trace-reversed
momentum. Applied to the force, trace reversal gives exactly
$\mathrm{Hess}\,N$ in three dimensions. The two orderings leave
$2(M\,\mathrm{Hess}\,N-N\,\mathrm{Hess}\,M)$, the spatial Lie derivative
with shift $M\nabla N-N\nabla M$ for this ordering. The full classical
bracket and the assumptions fixing the kinetic coefficients are given
in the [geometric generator calculation](#an-ungauged-geometric-generator-on-the-same-spin-blocks).
[Arnowitt, Deser and Misner](https://arxiv.org/abs/gr-qc/0405109)

One can test this mechanism on the original six collective spin
channels without assuming canonical commutators there. At a site use
Frobenius coordinates $u=(1,1,1,0,0,0)^T$, a real symmetric $6\times6$
matrix $K$, and $F(K)=P^TKP/2$. For the empty spin block,

$$
 \langle0|[[Q_b,F(K)],Q_a]|0\rangle
   =\left[\left(1-\frac{3}{4R}\right)K
                    -\frac{\mathrm{Tr}_6 K}{4R}I_6\right]_{ab}.
 \tag{S9}
$$

Indeed $[Q_b,P_i]=iS_{bi}$, with
$S_{bi}|0\rangle=\delta_{bi}|0\rangle$ and
$S_{bi}|j\rangle=(1-1/R)\delta_{bi}|j\rangle
 -(\delta_{bj}|i\rangle+\delta_{ij}|b\rangle)/(2R)$.
Insert this in $[Q_b,F]$ and use
$Q_a|0\rangle=|a\rangle/\sqrt2,\ P_a|0\rangle=i|a\rangle/\sqrt2$.
This proves (S9) for every integer capacity $R\ge1$.

Put $K_*=I_6-uu^T/2$, the three-dimensional trace-reversal map.
The unique kinetic matrix giving exactly $K_*$ in (S9) is

$$
 K_R=\frac{4R}{4R-3}\left(K_*+
                     \frac{\mathrm{Tr}_6 K_*}{4R-9}I_6\right).
 \tag{S10}
$$

The denominators are nonzero at every integer $R\ge1$. To specify
the measurement, choose a local symmetric difference Hessian $H_aN$
(centered second differences on the diagonal) and
$c_N=H_aN-I\,\mathrm{tr}(H_aN)$. Use the Hermitian probe generators
$\mathcal H_R[N]=\sum_x[c_N(x):Q(x)+2N(x)F_x(K_R)]$.
Then at a site $x$ the product-vacuum double commutator is exactly

$$
 \langle [[\mathcal H_R[N],\mathcal H_R[M]],Q(x)]\rangle_0
   =2\,[M(x)H_aN(x)-N(x)H_aM(x)] .
 \tag{S11}
$$

Distinct sites commute. The purely kinetic commutator is zero, and
the term with two coordinate sources has zero vacuum reading by parity.
Equation (S9) gives the cross terms. In particular the transverse
components vanish for the two collinear lapse modes used above, and the
longitudinal component is generically nonzero. This test inserts both
the force and the kinetic matrix as independent probe coefficients.

For $R$ large and total occupation $n+4\le R/2$, the same reading
holds on the number window with an operator-norm error at each site
bounded by

$$
 \frac{C(n+4)^3}{R}
 \left(|M|\,|c_N|+|N|\,|c_M|+|c_N|\,|c_M|\right).
$$

Each local spin letter on the input and intermediate sectors differs
from its canonical letter by at most $C(n+4)^{3/2}/R$. Telescope
the products of up to four letters, each of norm $O(\sqrt{n+4})$;
$\|K_R-K_*\|=O(1/R)$. In the canonical chart the double commutator
is (S11) times the identity. At $n=2L^8,\ R=L^{32}$ the prefactor
is $O(L^{-8})$. Exact state-independent equality on the entire
finite Hilbert space would contradict the zero trace of a commutator.
For instance, at $R=2$, on a single $yz$ letter, choose
$Q_b=Q_{yy}+Q_{zz}$, $Q_a=Q_{yy}$. The left side of (S9) with
$K_R$ now equals $5/2$; the vacuum value is zero. This distinguishes
the flat low-occupation test from an exact finite-dimensional constraint
algebra. The interacting wave Hamiltonian still needs a derivation of
the same conjugate-momentum dynamics.

There is a sharp obstruction for a **positive onsite quadratic kinetic
matrix**. Denote the map in (S9) by $T_R$, put $s=4R$, and let
$P_t=I_6-uu^T/3$ project onto the five traceless directions.
For every integer $R\ge5$,

$$
 \inf_{K\succeq0}\|T_R(K)-K_*\|_{\rm op}
       =\frac{s-18}{2(s-3)}.
 \tag{S12}
$$

For any symmetric $A$, let $a_0=u^TAu/3$ and
$a_t=\mathrm{Tr}_6(P_tA)/5$. Applied to $A=T_R(K)$, the functional
$a_0+5a_t/(s-8)$ equals
$(s-3)(s-9)k_0/[s(s-8)]$, nonnegative for $K\succeq0$.
Its value on $K_*$ is $-(s-18)/[2(s-8)]$, and its norm dual to
operator norm is $1+5/(s-8)$. This gives the lower bound on all
matrices, including anisotropic ones. The positive semidefinite matrix
$K=3sP_t/[2(s-3)]$ attains it; its response exceeds $K_*$ by
exactly that scalar times $I_6$. In the large-capacity limit the
smallest possible error is $1/2$ in the fixed normalization of (S11).
A signed trace direction is necessary within this probe ansatz. This
restriction concerns a constraint generator; it places no positivity
condition on the energy of the two radiative polarizations.
[Finite-spin and symbolic commutator checks](scripts/tensor_sourced_constraints.py)
· [Two-sided matrix calibration in Lean](UnifiedTheory/Audit/KFTensorSpinWaveSource.lean)
· [Independent null-area benchmark, Eq. (3.25f)](https://arxiv.org/pdf/2611.34924#page=15)

## Clock commutators at fixed quantum normalization on curved fields

The preceding geometric replacement has a stronger property in affine
metric coordinates than the coherent-state estimate alone. Fix a spatial
mesh of spacing $h$, $\hbar>0$, and canonical coordinates $q_x$ for the
six metric components, with $p_x$ the momenta **per cell**. On an open
set of uniformly positive metrics the ADM lapse symbol has the form

$$
 H_h[N]=\sum_x N_x\,[K_x(q_x,p_x)+U_x(q)],\qquad
 K_x=\tfrac12 p_x^TA_x(q_x)p_x.
 \tag{Q1}
$$

Cell volumes are included in $A_x,U_x$. The curvature potential is a
configuration function on a finite stencil. Smoothly extend the
coefficients in the configurations, with the kinetic coefficient still
onsite. They can have bounded derivatives of all orders and agree with
the geometric coefficients on a neighborhood of the tested metrics.
Use Weyl ordering on Schwartz functions; momentum cutoffs would change
the following identity. At **every** fixed mesh and $\hbar$,

$$
 [\widehat H_h[N],\widehat H_h[M]]/(i\hbar)
     =\mathrm{Op}^W(\{H_h[N],H_h[M]\}_h).
 \tag{Q2}
$$

The kinetic operators at distinct sites commute, and the contribution
from the same kinetic operator cancels between lapse orderings.
Configuration multipliers commute. For a kinetic–potential pair the
antisymmetrized Weyl product uses only odd derivatives of the momentum
polynomial on the kinetic side. Only its first derivative survives.
Equivalently one can commute the two ordinary momentum derivatives
through the multiplier and symmetrize the resulting first-order
operator. The same reasoning works for arbitrary configuration
potentials in (Q1). For a **prescribed** spatial shift the lattice
Lie derivative of the affine metric is linear in $q$, and its generator
is bilinear in $(q,p)$. Its commutator with either type of generator
also equals the Weyl operator of the lattice Poisson bracket. These
identities preserve lattice discretization errors. They do not set a
discrete Poisson bracket equal to its continuum value.

There is a continuum **weak** normal–normal identity at fixed $\hbar$.
Write $r_h(q)$ for the vector field coefficient of the linear-in-$p$
symbol
$\{H_h[N],H_h[M]\}_h-D_h[g^{-1}W_h]$, where
$W_h=N\,d_h M-M\,d_h N$. Quantize the field-dependent shift as part of
this whole symbol. For smooth lapses and smooth uniformly positive sampled
metrics, $\|r_h(q)\|_\infty=O(h^2)$, with a constant controlled by
finitely many uniform derivatives of the metric, its inverse and the
lapses. To see the order, differentiate the discrete potential with
respect to the metric: the transpose of each centered difference acts
on the sampled coefficient. Centered first and second differences are
second-order consistent; Taylor expansion on smooth fields, including
the finitely many subsequent transpose differences, preserves this
order. The kinetic factor $h^{-3}$ cancels the potential cell volume.
The leading coefficient is the continuum metric variation under the
shift by the ADM bracket. This proof requires a second-order consistent
stencil, as in the centered geometric discretization above.

Take a common probability law on smooth metrics. For example, start
with independent real periodic smooth Gaussian fields for each
component with positive exponentially decaying Fourier variances.
Add a small multiple of their componentwise hyperbolic tangents to
a fixed uniformly positive curved metric. Choose the multiplier small
enough that the resulting field takes values in a fixed compact subset
of positive matrices. All required derivative norms have finite moments
(bound the differentiated Fourier series in absolute sum). The sampled
law has a smooth density $\rho_h$; its square root extends smoothly by
zero at the faces of its bounded range. At fixed mesh this follows by
the nonsingular finite-dimensional Gaussian change of variables: the
Gaussian decay in the inverse hyperbolic tangents dominates every
fixed power of inverse distance to a face.

Form actual normalized wave functions from $\sqrt{\rho_h}$ times smooth
cylinder amplitudes, i.e. smooth bounded functions of finitely many
metric smearings discretized by cell quadrature. Their component
derivatives per site are $O(h^3)$ for bounded first derivatives of the
outer functions. For two such amplitudes $f_h,g_h$, Weyl ordering of a
linear momentum and integration by parts give exactly

$$
 \langle f_h\sqrt{\rho_h},\mathrm{Op}^W(r_h\cdot p)\,
                    g_h\sqrt{\rho_h}\rangle
 =-\frac{i\hbar}{2}\,\mathbb E_{\rho_h}
 \big[\bar f_h\,r_h\cdot\partial g_h-
          (r_h\cdot\partial\bar f_h)\,g_h\big].
 \tag{Q3}
$$

This avoids differentiating a sequence of ultraviolet probability
densities in the bound. There are $O(h^{-3})$ sites, hence the right
side is $O(\hbar h^2)$. The target shift matrix element itself has a
limit given by the same formula with the continuum Lie derivative and
ordinary metric smearings. All metric fluctuations in this test keep
their common probability law through refinement. Complex phases
$e^{iS(q)/\hbar}$ with smooth cylinder $S$ also probe the real
pairing of the shift with the momentum gradient $dS$.

These matrix elements admit a six-channel finite-spin regulator. For
the geometric replacement one explicit choice is the tensor product
Hermite projection onto local total occupation at most $R$ of each
ordered stencil operator. Identify the occupations with the same
collective spin blocks as before. The matrices remain local, and local
matrix units can be written as raising and lowering products around
the empty-site projector, with their known nonzero amplitudes divided
out. At fixed mesh both the half densities and their operator images
are Schwartz. Hermite truncation converges in every Schwartz seminorm,
so products of the two compressed operators converge on these test
states, with error $O_{h,s}(R^{-s})$ for each fixed $s$. This proves
the iterated spin-capacity then spatial-mesh limit of (Q3), at fixed
quantum normalization. The estimates also allow a diagonal capacity
choice for any fixed finite collection of tests. This construction
specifies the new generator by its metric Hamiltonian. The result
controls weak commutators; existence of the individual continuum
generators on a common Hilbert-space domain is a separate question.

The companion script checks the Weyl identity on a two-site
configuration-dependent kinetic/gradient example at three nonzero
values of $\hbar$, including a raw-spin saturation comparison. On the
curved diagonal slab with three log metrics it computes the scalar
bracket by complex-step variation of the integrated curvature. Across
twelve smooth profiles the maximum smeared coefficient error falls
from $0.007098$ at 24 sites to $0.0001143$ at 192 sites. This slab
test evaluates the integrand in (Q3); it is independent of the
integration-by-parts proof and is not a construction of a continuum
generator domain. [Reproducible curved clock checks](scripts/tensor_curved_clock.py)

### A domain obstruction from two spatial deformations

On a three-torus of period $2\pi$, let $u$ be a commuting transverse
metric readout that transforms as a scalar under
$\xi_1=\sin y\,\partial_y$ and $\xi_2=\sin y\,\partial_z$.
For a smooth positive metric one example is $u=\tfrac12\log g_{xx}$:
both shifts are independent of $x$ and neither has an $x$ component.
Only the Fourier modes with zero $x$ momentum are used. Suppose their
marginal in a state $\Omega$ is a stationary Gaussian with finite,
strictly positive variances for individual modes. No decay assumption
on those variances and no independence from other tensor components
are needed. Then $\Omega$ cannot belong to the domains of **both**
spatial generators with their usual weak commutator action on quadratic
readouts.

Fix integers $m\ge1,\ n\ge m+1$. Let $U_n,V_n$ be the coefficients of
the real modes $\sqrt2\cos(my+nz)$ and $\sqrt2\cos((m+1)y+nz)$, with
variances $c_n,c'_n$. Translation invariance gives orthogonality of
different modes. Put $r_n=\sqrt{c_n/c'_n}$, $k=(m,n)$ and
$k'=(m+1,n)$. Apply the two Lie derivatives to
$O_n=U_nV_n/\sqrt{c_nc'_n}$. The expected variations are the two
components of

$$
 \big(\langle\delta_{\xi_1}O_n\rangle,\langle\delta_{\xi_2}O_n\rangle\big)
       =(k r_n-k'/r_n)/2 .
 \tag{Q4}
$$

Indeed $\sin y\,\partial_a$ sends the first cosine into the second
with coefficient $k_a/2$ and the second back to the first with
coefficient $-k'_a/2$. The other harmonics have zero covariance with
the partner in $O_n$. Equation (Q4) uses only two-point data.
Optimizing over the arbitrary variance ratio gives

$$
 \inf_{r>0}|kr-k'/r|^2
    =\frac{2n^2}{|k|\,|k'|+k\cdot k'}\ \ge\ \tfrac12 .
$$

In the Gaussian marginal the vectors $O_n\Omega$ form an orthonormal
set. The weak commutator is bounded in magnitude by
$2|\langle O_n\Omega,(D_a-\langle D_a\rangle)\Omega\rangle|/\hbar$.
Bessel's inequality therefore gives, for any set of $J$ such mode
pairs,

$$
 \sum_{a=1}^2\|(D_a-\langle D_a\rangle)\Omega\|^2
        \ \ge\ \hbar^2 J/32 .
 \tag{Q5}
$$

The divergence survives arbitrary constant subtractions from the
generators. The same obstruction holds for a non-Gaussian marginal
whose centered normalized product vectors have a uniform upper
Gram-matrix bound $B$, with $32B$ in the denominator. For an exactly
invariant state, (Q4) alone is contradictory whenever both variances
exist and are positive and the quadratic Ward identity holds. The
$z$ shift would require $c_n=c'_n$ and the $y$ shift would require
$m c_n=(m+1)c'_n$. These statements concern coordinate-labelled fields
and a state in the generator domains. They neither exclude a theory
on reduced variables nor establish strong convergence from (Q3).
Chandrasekaran solves the null constraints before introducing the
Gaussian radiative and corner variables. [Null-cone construction, §§3–4](https://arxiv.org/pdf/2611.34924)

### A geometric readout that passes these two tests

An explicit alternative uses metric-defined spatial coordinates.
Let $X^i$ be harmonic functions of winding one in the three coordinate
directions on the marked torus, with constants fixed at the marked
origin. Work where their Jacobian is nonsingular. Under a pullback
$g\mapsto\phi^*g$ isotopic to the identity and fixing the origin,
$X\mapsto X\circ\phi$ by elliptic uniqueness. With
$E_A^i=(\partial X)^{-1\,i}{}_A$, take Fourier coefficients in $X$ of
$\tfrac12\log[g_{ij} E_x^i E_x^j]$, integrating with the Jacobian
of $X$. Change of variables proves invariance under both spatial
deformations. At the flat metric the rod variation obeys
$\Delta\,\delta X^i=\partial_j h_{ji}-\partial_i\mathrm{tr}h/2$.
It vanishes for either transverse-traceless polarization. The dressed
observable thus keeps the linear TT reading while changing its action
on coordinate deformations.

For an all-orders check take a curved base metric with densitized inverse
$A=\sqrt g\,g^{-1}$ block diagonal. Put $A_{xx}=1$ and
$A_\perp=I+\epsilon(\Delta\psi\, I-\mathrm{Hess}\,\psi)$ in the $yz$
plane. This tensor has zero divergence, so the base coordinates are
harmonic. With $\psi=-\cos(2y+3z)$ and $\epsilon=0.3/13$ it is positive,
and $g_{xx}=\det A_\perp=1+0.3\cos(2y+3z)$. Apply the torus map
$(y,z)\mapsto(y+s\sin y,z+t\sin y)$, $|s|<1$. It fixes the origin
and gives the pulled-back metric's harmonic coordinates exactly. At
$(s,t)=(0.25,0.3)$ the ordinary neighboring cosine reading increases
from zero to $0.04160$. The harmonic reading of that neighbor stays
zero and the original mode stays $0.07677$. The change-of-variables
proof is exact; the numbers use periodic quadrature. This is a
classical spatial dressing on a specified curved patch. An independent
elliptic solve in the script receives only the pulled-back metric
coefficients and recovers the two harmonic coordinates.
[Spatial Ward and harmonic-coordinate checks](scripts/tensor_curved_clock.py)

This observable also has a **fixed-$\hbar$ spatial commutator bound** on
the geometric spin regulator. Choose an odd periodic grid and let $I_h$
be real trigonometric interpolation of the affine metric samples. Define
$\mathcal U_h(q)=\mathcal U(I_hq)$, where $\mathcal U$ is the harmonic
Fourier readout above with unit-volume normalization. Work in a smooth
patch about a fixed metric with a nonsingular harmonic map. On a compact
interior set extend $\mathcal U_h$ smoothly in the finite configuration
variables, with a cutoff equal to one on a neighborhood of the tested
support. The observable is a multiplication operator. For a prescribed
smooth shift fixing the marked point, the exact first-order Weyl
generator gives

$$
 \frac{[\widehat{\mathcal U}_h,\widehat D_h[\xi]]}{i\hbar}
 =d\mathcal U(I_hq)\big[I_h\mathcal L_{\xi,h}q
                                  -\mathcal L_\xi(I_h q)\big]
 \tag{Q6}
$$

as a multiplication operator on the patch. Here $\mathcal L_{\xi,h}$
uses the local centered difference. The subtracted direction is zero
under $d\mathcal U$ by exact pullback invariance. Only the readout
reconstructs the metric nonlocally.

For uniform smoothness bounds on the reconstructed metrics, the
bracketed direction in (Q6) is $O(h^2)$ in any prescribed fixed low
Sobolev norm, given sufficiently many uniform higher derivatives.
This follows from centered-difference consistency and the Fourier
tail bound for interpolation of smooth products, also with derivatives.
The readout derivative is uniformly bounded on a sufficiently small
patch. In fact the variation of each harmonic coordinate solves
$\partial_i(A^{ij}\partial_j\delta X^a)
=-\partial_i(\delta A^{ij}\partial_j X^a)$ with its constant fixed.
The elliptic inverse on zero-mean functions, Sobolev embedding and a
positive lower bound on $\det dX$ control the coordinate variation,
its anchor correction and the inverse Jacobian in $\mathcal U$.
The inverse bounds persist on a sufficiently small high-Sobolev
neighborhood by the bounded inverse perturbation lemma.

Concrete packet families with this support exist at every refinement:
use real tensor Fourier coordinates about the base metric, independent
smooth compactly supported one-dimensional amplitudes, and positive
widths decreasing exponentially with wave number. Choose the overall
width small and truncate at the grid Fourier cutoff. The support then
has all the required uniform derivative bounds and each finite-grid
packet is Schwartz. Equation (Q6) gives a **norm** error $O(\hbar h^2)$
on each normalized packet. Hermite compression on the six spin channels
adds an error tending to zero at fixed $h$ in norm on the packet,
including both operator products, by the same Schwartz argument as
for (Q3). Unlike a strong limit for $D_h\Omega$ itself, this estimate
needs no derivatives of the narrowing ultraviolet wave functions.

For an explicit transition take the flat base, a nonzero mode with
$k_x=0$, and give the unit TT direction $e$ with $e_{xx}\ne0$ the
coefficient $\epsilon a_k t\cos(k\cdot x)$. Here $t$ is one independent
centered even packet coordinate with variance $\sigma^2>0$; all other
widths also scale with $\epsilon$. Use the unit ket $t\Omega/\sigma$
and bra $\Omega$. The linear harmonic readout is
$\int\cos(k\cdot x)(h_{xx}-2\partial_x\delta X^x)/2$ in normalized
volume. The derivative integrates to zero and the other centered modes
are orthogonal to the chosen ket. Thus its matrix element is
$\epsilon a_k e_{xx}\sigma/4+O(\epsilon^2)$, uniformly in mesh size
once the mode is resolved, followed by the vanishing spin-compression
error. The two spatial Ward tests and a nonzero tensor transition
therefore coexist on the *same* prepared finite-quantum families.
The states are prepared metric packets. Dynamical one-graviton poles,
normal-time dressing and an interacting physical Hilbert space have
not been identified by this spatial construction.
