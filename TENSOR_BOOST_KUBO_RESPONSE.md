# Actual boosts and the conserved-source tensor residue

The first spatial moment of the free continuum tensor-wave energy
transports the two graviton polarizations correctly on the radiation
pole. A common boost of two massive scalar packets gives a different
answer off that pole. On a spacelike transfer held fixed by the
boost, the bare tensor-wave exchange changes from zero to a term
proportional to \(1/|k|^2\). The associated nonradiative response
is an independent dynamical requirement.

## Inferring the boost from the wave energy

Start with the quadratic long-wavelength Hamiltonian on canonical
TT fields, \(H=\int (p_{ij}p_{ij}+\partial_lh_{ij}\partial_lh_{ij})/2\).
Use the site's energy density in its first spatial moment \(K_i\)
at time zero. In the continuum work initially on smooth one-particle
packets supported away from \(p=0\). Subtract the vacuum energy.
The real symmetric orthonormal polarization tensor \(e(p)\) labels
a unit \(d^3p\)-normalized mode. Direct quantization of this fixed
energy gives the one-particle matrix element of a lapse probe as
\[
 \widetilde N(p'-p)\,
 \frac{|p'||p|+p'\cdot p}{2\sqrt{|p'||p|}}\,
                 e(p'):e(p).
\]
For the first moment the delta function is differentiated once.
The pair-creation numerator \(-|p'||p|-p'\cdot p\) and its first
derivative vanish at \(p'=-p\), so this particular generator
preserves the one-particle sector. In the spatial tensor realization
the resulting operator is
\[
 K_i=i\left[|p|\Pi(p)\partial_{p_i}+\frac{p_i}{2|p|}\right],
\]
up to the convention for the sign of rapidity. The second term
normalizes the Jacobian of the momentum flow. \(\Pi\) is the TT
subspace projection from the wave parent's constraints. A transformed
polarization was not assumed to obtain this generator.

Along a boost of unit direction \(a\), \(dp/d\eta=|p|a\). Write
\(n=p/|p|\) and make two TT polarizations from an orthonormal pair
of screen vectors \(e_1,e_2\) perpendicular to \(n\). Their evolution
is
\[
 \frac{dn}{d\eta}=a-n(a\cdot n),\qquad
 \frac{de_A}{d\eta}=-n\left(e_A\cdot\frac{dn}{d\eta}\right).
\]
These equations preserve their orthonormality and give the required
parallel transport \(\Pi\,de^{\rm TT}/d\eta=0\). Independently, Lorentz
boost a four-vector \((0,e_A)\) and the null momentum \(k\), then
subtract \((B e_A)^0 Bk/(Bk)^0\) from the boosted screen vector.
Its derivative is precisely the displayed equation. For example,
an initial positive \(z\) ray and \(x\) screen vector boosted along
\(x\) give screen components \((\operatorname{sech}\eta,0,
-\tanh\eta)\). This derivation also applies to successive nonparallel
boosts.

With first-order force \(-h_{ij}T^{ij}\), each normalized retarded
coordinate response has residue one when written with denominator
\(|k|^2-(\omega+i0)^2\). A change of temporal gauge in the boosted
tensor adds terms containing a null momentum index. They contract
to zero with any conserved stress. Thus the on-shell square of
the two measured matrix elements is Lorentz invariant under the
actual continuum boost generator. On the strict null cone it equals
\(T_{\mu\nu}^* T^{\mu\nu}-|\operatorname{tr}_4T|^2/2\). This last
identity also follows immediately in a frame with the null ray
along \(z\) by eliminating the longitudinal components with
\(k_\mu T^{\mu\nu}=0\).

The executable test uses a nonzero conserved quadrupole load
\(T^{\mu\nu}=C^\mu_i S^{ij}C^\nu_j\), with
\(C_i=(k\cdot u)e_i-(k\cdot e_i)u\) and a real traceless rest
quadrupole \(S\). It is the double-divergence stress of a prescribed
quadrupole. The rest four-spin singlet-to-quintet transitions
supply traceless quadrupole matrix elements. Coupling matter
universally to this wave force remains a separate step. Numerically,
two nonparallel boosts of rapidities .73 and −.49 transported both
screen vectors to within \(2.4\,10^{-13}\) of the independent
four-vector calculation. The radiation-pole numerator changed
by \(3.9\,10^{-13}\). The published wave-limit estimates control
uniform-time excitations. They do not by themselves prove convergence
of an unbounded energy moment or its finite boost on the original
spin Hilbert spaces.
[Wave parent and its scaling estimates](TENSOR_WAVE_VOLUME_LIMIT.md)

## Static exchange of two physically boosted scalar packets

Let \(p,p'\) be positive-energy on-shell momenta of a free
Klein–Gordon particle of mass \(m>0\), with metric signature \((-+++)\).
The symmetric Noether stress matrix element in covariant state
normalization is
\[
 T^{\mu\nu}=p'^\mu p^\nu+p'^\nu p^\mu
           -\eta^{\mu\nu}(p'\cdot p+m^2).
\]
Contracting with \(p'-p\) gives zero. For a spinless packet the
same physical energy-centroid construction gives the generator
\(i(E\partial_{p_i}+p_i/(2E))\), where
\(E=\sqrt{m^2+|p|^2}\). Its momentum flow is the ordinary Lorentz
boost and its Jacobian accounts for the scalar state normalization.
Choose Breit momenta \(p,p'=(E,0,0,\mp k/2)\). Their transfer
\((0,0,0,k)\) is exactly unchanged by a common boost along \(x\).
In the incoming frame \(T=\operatorname{diag}(a,b,b,0)\), where
\(a=2m^2\), \(b=k^2/2\); the spatial stress has zero TT overlap.
In the outgoing frame \(T'_{xx}-T'_{yy}=(a+b)\sinh^2\eta\). The
canonical TT exchange sampled by two identical, distinguishable
test transitions therefore changes from zero to
\[
 \frac{(a+b)^2\sinh^4\eta}{2k^2}.
\]
The covariant Einstein contraction is instead
\((a^2/2+2ab)/k^2\) in either frame. At \(m=1.2,k=.47,\eta=.86\)
the wave-parent answers are 0 and 17.9197965, while the covariant
value is 21.6541059. A strictly local analytic contact term in the
source and transfer cannot compensate the difference as \(k\to0\).
An inverse-spatial-Laplacian constraint response can do so without
another radiation pole. Recovering that response from a microscopic
Hamiltonian requires a separate source channel or a modification of
the native force, with fixed coupling. This conclusion concerns the
tested spatial wave coupling to the actual stress and does not
exclude such an extension.

## A finite-mass rest multiplet and a boost at nonzero momentum

The full harmonic reference before freezing its normal modes has,
at eigenvalue \(\lambda\) of \(C^\dagger C\), the Hamiltonian
\((D_p P^2+D_q Q^2)/2\), with \(D_p=1+R^2\lambda\) and
\(D_q=r+\ell+R^2\lambda\). Its retarded Kubo response to the force
\(-fQ\) is exactly
\[
 \chi_{QQ}(\omega)=\frac{D_p}
        {D_pD_q-(\omega+i0)^2}.
\]
At zero momentum, \(C=0\), so the six coordinates all have the
reference rest pole \(\sqrt r\). At nonzero axial momentum the two
shears with one longitudinal index have \(\lambda=2\ell\). The two
TT modes have \(\lambda=0\). A finite-mass genuine boost of the rest
quadrupole with normalized \(xz\) entry to a timelike momentum along
\(z\) has spatial \(xz\) coefficient proportional to \(\cosh\eta\),
and time-space component proportional to \(\sinh\eta\). Its invariant
norm is preserved and the boosted source is conserved. At the putative
boosted pole \(\omega^2=r+\ell\), the actual bare longitudinal
susceptibility has exactly zero pole residue. The orthogonal
\(xx-yy\) rest shear continues to have a pole there. A regular contact
cannot restore a missing pole. This tests boosting a massive rest
multiplet. In the joint wave limit there is no massless rest frame,
and the minimum nonzero periodic lattice momentum exceeds \(\sqrt r\).
The radiation calculation above uses the strict null cone instead.

More generally, if a normalized positive rest spin-two multiplet with
a tensor source really does have unitary boosts, spatial rotations fix
the sum of its squared rest matrix elements to
\(g_2^2[\operatorname{tr}(S^\dagger S)-|\operatorname{tr}S|^2/3]\).
This is just the Euclidean norm of a traceless symmetric rest tensor.
Since a conserved tensor has zero temporal components in a timelike
transfer's rest frame, the invariant continuation is
\(g_2^2[T^*:T-|\operatorname{tr}_4T|^2/3]\). Each independent
positive spin-zero rest state adds a nonnegative multiple of
\(|\operatorname{tr}_4T|^2\). At fixed TT normalization the
strictly massless coefficient \(-1/2\) thus cannot be obtained by
continuing such a positive massive multiplet with bounded trace-source
matrix elements and no other long-range exchange. The discrepancy
is the familiar flat-space massive-to-massless spin-two discontinuity.
[Linear spin-two exchange and its flat-space discontinuity](https://www.sciencedirect.com/science/article/pii/S0370269300013800)

## Untruncated spectral response on the two-site spin parent

At collective capacity two, diagonalize the actual 784-state generator
\(R^2D_R+F_R\), including both occupation guards. Form the field-free
ground's staggered and uniform coordinate spectra directly from the
transition elements \(|\langle n|Q|\Omega\rangle|^2\). The two-site
circle is along \(y\), so \(xy\) is longitudinal-transverse and
\(xz\) is TT. With the repository's fixed parameters, the largest
ordinary spectral lines and total weight below gap six are

| Probe | Dominant gap | Fraction below six |
|---|---:|---:|
| Uniform \(xy\) | 0.321376 | 0.69996 |
| Uniform \(xz\) | 0.171939 | 0.99384 |
| Staggered \(xy\) | 16.412992 | below \(4\,10^{-30}\) |
| Staggered \(xz\) | 0.661089 | 0.95504 |

The Kubo measure also includes the numerator factor \(2(E_n-E_0)\).
With that weight the two staggered low-band fractions are below
\(2\,10^{-31}\) and 0.48154, respectively. The uniform ordinary
lines split substantially on this small non-isotropic lattice.
A separate actual local-clock impulse uses the half-difference of
the two site energies, dividing the symmetric links equally and
assigning each local constraint square to its own stencil anchor.
On the strongest uniform \(xy\) and \(xz\) states, squared transition
norms into gaps below six as fractions of their *entire* impulse
norms are respectively below \(2\,10^{-25}\) and 0.73860. This
two-site energy dipole is a microscopic clock test. A two-site
torus has no exact continuum boost group.
[Executable boost, matter-pair and finite-spin Kubo checks](scripts/tensor_boost_kubo_response.py)

## Completing the linear exchange with the four existing normal rows

There is a constructive source deformation of the harmonic parent
that restores the spacelike and off-shell exchange for conserved
external matter. Use the same three divergence rows and one scalar
row. Shift their normal-coordinate and normal-momentum targets
inside their existing positive squares. At a nonzero Fourier mode
write \(k=|\mathbf k|\), \(n=\mathbf k/k\),
\(P=I-nn^T\), \(j_T=Pj\), \(w=\omega/k\), and
\(\sigma=P:S\). Set
\[
 h n=0,\qquad p n=i j/k,\qquad
 k^2 P:h=\rho,\qquad k^2 P:p=-i\mathbf k\cdot j.
\]
The phase in the vector row makes the real-space derivative local.
Reversing its sign has no effect on the response calculated here.
Both scalar right-hand sides are local in the matter variables,
and the last one equals \(\partial_t\rho\) by conservation.
The unchanged left sides are the parent's divergence and linear
spatial-curvature rows, up to conventional signs and factors.
In the slow action take the spatial stress work
\(h:S+(\rho/2)\operatorname{tr}h\). The extra term is an explicit
coupling of the trace clock to matter energy. Smearings must respect
any zero-mode compatibility conditions of the periodic stencil.

In the stiff limit the spatial normal coordinate is
\(h_\perp=\rho P/(2k^2)\). Its transverse trace momentum equals
\(\partial_t h_\perp\). The other momentum components are the
ones prescribed by \(pn\). Substitute into the real action
\(p:\dot h-(\|p\|^2+k^2\|h\|^2)/2+h:S+(\rho/2)\operatorname{tr}h\).
In twice the normal action, units of \(k^{-2}\) give

| Contribution | Numerator |
|---|---|
| Transverse area gradient | \(-|\rho|^2/2\) |
| Area clock work | \(+|\rho|^2\) |
| Transverse trace momentum and its symplectic term | \(+w^2|\rho|^2/2\) |
| Longitudinal-index momentum components | \(-2|j_T|^2-w^2|\rho|^2\) |
| Work of the transverse spatial pressure | \(\operatorname{Re}(\rho^*\sigma)\) |

Adding the unmodified TT response gives
\[
 2\mathcal L=
 \frac{\|S^{\rm TT}\|^2}{k^2-\omega^2}
 +\frac{(1-w^2)|\rho|^2/2+
          \operatorname{Re}(\rho^*\sigma)-2\|j_T\|^2}{k^2}
 =\frac{T^*:T-|\operatorname{tr}_4 T|^2/2}{k^2-\omega^2}.
\]
The equality follows using \(Sn=w j\) and \(n\cdot j=w\rho\).
There is no additional finite-frequency radiation pole in this
fixed-nonzero-mode stiff limit. The inverse spatial Laplacian in
the nonradiative term arises when the constrained native rows are
solved. Its effect cannot be reproduced by local analytic source
counterterms alone.

At finite stiffness \(s\) write \(c_h,c_p\) for the four row targets,
\(u=S+(\rho/2)I\), \(D_q=k^2I+s C^\dagger C\) and
\(D_p=I+s C^\dagger C\). For the conventional rows
\((2khn,k^2P:h)\), \(c_h=(0,0,0,\rho)\),
\(c_p=(2ij,-i\mathbf k\cdot j)\). Set
\(b=(u+sC^\dagger c_h,s C^\dagger c_p)\). Direct phase-space
inversion gives the full frequency response
\[
 b^\dagger
 \begin{pmatrix}D_q&-i\omega I\\i\omega I&D_p\end{pmatrix}^{-1}
 b-s(\|c_h\|^2+\|c_p\|^2).
\]
The final subtraction is the direct quadratic term of the source
square. It cancels large local pieces of the inverse response.
One may use the upper half-plane prescription for the retarded
boundary value. At stiffness 200,000 the original scalar Breit
packets, their common transverse boost and the subsequent common
longitudinal boost yield 21.654119, 21.656061 and 21.656009. The last
case has nonzero energy transfer. All three approach 21.654106.
Across the six tested stress preparations the worst error normalized
by \(1+|\mathcal L_{\rm target}^{(2)}|\), where the target is twice the
exchange action, falls from 0.00862 to 0.0000863 as stiffness rises
from 2,000 to 200,000.

The connected order-\(g^2\) exchange of two distinguishable dynamical
matter systems can be tested at fixed cutoff and stiffness. Each
system has one current insertion, and operators of different systems
commute. The current matrix elements may therefore be the actual
Klein–Gordon transitions above. The source square supplies an
equal-time cross term in the two-body response. This statement
neither takes stiffness to infinity at fixed coupling nor treats all
higher products as commuting. The source shifts, scalar-momentum
target and area clock work are additional physical couplings.
Original finite-spin lowering matrices are nilpotent, so their
exact common eigenvalue cannot be a nonzero prescribed classical
source at finite capacity.

### Noncommuting shifts at fourth order

Two positive normal oscillators already distinguish the tree
calculation from a strong quantum constraint. Consider
\[
 H_f=s\{(a-gX)^\dagger(a-gX)+(b-gZ)^\dagger(b-gZ)\},
\]
with Hermitian operators \(X,Z\) on the matter sector. The leading
vacuum vector for a matter state \(u\) starts as
\(|00\rangle u+g(|10\rangle Xu+|01\rangle Zu)\). At second order
in the state choose the two quanta on a single oscillator as
\(X^2u/\sqrt2\) and \(Z^2u/\sqrt2\). For the mixed two-quantum
state, the two residuals require both \(XZ u\) and \(ZX u\).
The minimum squared sum is \(\|[X,Z]u\|^2/2\), attained at their
arithmetic mean. Different leading one-quantum gauge choices
cannot change these two residuals. Thus the first obligatory
penalty at that order on the vacuum branch is
\(s g^4\|[X,Z]u\|^2/2\). For Pauli \(X,Z\) this gives coefficient
2 for every matter state. There is no exact common kernel at nonzero
coupling since their commutator is invertible. Direct finite-level
diagonalization gives \(E_0/(s g^4)=1.986775\) at \(g=.05\),
approaching 2.

Conjugating all normal annihilators by a single matter-dependent
unitary preserves their algebra and kernel, and produces nonlinear
terms missing from the naive shifted squares. To reproduce the
displayed *differential* row targets at first order by this device
requires lifting the scalar density and the momentum to normal modes
as \(\rho/k^2\) and \(j/k\). A uniformly bounded-range displacement
unitary cannot supply those inverse symbols for arbitrary long-wave
sources. A local nonlinear gauge mechanism for the physical matter
currents would have to justify the strong limit and the clock work
independently.
