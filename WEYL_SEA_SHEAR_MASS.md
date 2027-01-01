# A shear instability of the native Weyl sea and a balanced vacuum

The finite-range coframe hopping in §207 provides a microscopic test
of the two polarizations of the spin wave propagating in the \(z\)
direction. Work in unit lattice spacing and slow-clock units. In
formulas below \(d_i=\sin k_i\), \(C=\operatorname{diag}(\cos k_i)\),
\(w=|d|\), and all Brillouin-zone integrals use \(d^3k/(2\pi)^3\).
The plus and cross matrices are
\(S_+=\operatorname{diag}(1,-1,0)/\sqrt2\) and
\(S_\times=(e_x e_y^T+e_y e_x^T)/\sqrt2\). Both satisfy
\(\operatorname{tr} S^2=1\). A real strain \(Q\) has linear vertex
\(g\sigma\cdot v\), \(v=CSCd\).

## A static mass split in the filled band

For the affine port \(E=I+gQS\), the exact filled energy per cell
at homogeneous strain is \(e(Q)=-\int |d+gQv|\). Its first derivative
vanishes by the cubic lattice symmetries. Its second derivative is
\[
 e''(0)=-g^2\chi_S,\qquad
 \chi_S=\int (|v|^2-|(d/w)\cdot v|^2)/w >0 .
\]
The nodes are harmless since \( |v|\le w/\sqrt2\).
For a twice differentiable unimodular coframe through \(I\) with
\(E'(0)=gS\), differentiating \(\log\det E=0\) gives
\(\operatorname{tr}E''(0)=g^2\). Cubic symmetry of
\(\int (d/w)\cdot C E''(0) C d\) therefore subtracts the same additional
mass from both modes. A cosmological volume term is constant on this
family. These results use the stated coframe hopping at finite strain.
Additional microscopic quadratic hopping vertices can change them.

The two masses differ even in infinite volume. Put \(a,b,c=\cos^2 k_i\),
\(x=1-a, y=1-b, z=1-c, p=x+y+z\). The numerators of
\(2p^{3/2}\chi_+\) and \(2p^{3/2}\chi_\times\), interpreted before
integration, are \(p(a^2x+b^2y)-(ax-by)^2\) and
\(pab(x+y)-4abxy\). Expand \(p^{-3/2}=3^{-3/2}(1-u)^{-3/2}\) for
\(u=(a+b+c)/3\). Each susceptibility separately has nonnegative
summands. Its relative pointwise remainder above order \(M\) is at
most \(2^{3/2}u^{(M+1)/2}\). This follows by taking this power out
of the series and summing the full positive series at \(\sqrt u\).
Since the full integrand is at most \(\sqrt p/2\), the integrated
error is bounded by \(\sqrt2\,\mathbb E(\sqrt p e^{-t p})\),
\(t=(M+1)/6\). On each monotone quadrant
\(\sin k\ge 2 k/\pi\), so
\(\mathbb E e^{-s p}\le (\sqrt\pi/(2\sqrt s))^3\).
Splitting \(e^{-tp}\) into two equal factors and maximizing
\(\sqrt p\,e^{-tp/2}\) bounds the remainder by
\(\pi^{3/2}/(2\sqrt e\, t^2)<72/(M+1)^2\).

At \(M=96\) the signed truncated integral is \(J/(6\sqrt3)\).
Using \(\mathbb E a^j=4^{-j}\binom{2j}{j}\), the executable evaluates
\(J\) with rational arithmetic and verifies \(J>27/200\).
Only the cross-mode tail needs to be subtracted from this lower
bound. In particular \(\chi_+-\chi_\times>1/200\).
The numerical values on a \(96^3\) mesh are \(0.05080673\) and
\(0.03732727\). The common unimodular contribution is \(0.11000069\).
[Exact moment certificate](scripts/tensor_weyl_sea_shear_mass.py)

For a strain varying along \(z\), \(v\) depends only on the two
tangential momenta. The interband Hessian at nonzero normal transfer
\(q\) has integrand bounded by \(2|v|^2/(w_k+w_{k+q})\le w_k\).
Dominated convergence gives the same two constants as \(q\to0\).
The two bare spin-wave squared frequencies along that direction agree
and approach zero. At fixed \(g\ne0\), their common \(r=L^{-4}\)
cannot cancel even one of these finite negative matter Hessians
as \(L\to\infty\). A single polarization-independent counterterm
cannot cancel both. This is a static instability of the filled-sea
surface and the quadratic, order-\(g^2\) correction about the
decoupled vacuum. The interacting ground of the full spin lattice
can reorganize.

## A true quantum uniform-mode limit

For an independent test of the static inference retain a quantum
uniform shear with kinetic energy \(P_Q^2/(2V)\), where \(V=L^3\).
Take \(E(Q)=\exp[gS\tanh Q]\) and bare potential \(Vr_L Q^2/2\).
Fill the finite Weyl system at half filling. The exact joint
Hamiltonian is bounded below by multiplication by
\(V v_L(Q)\), \(v_L(Q)=r_L Q^2/2+e_L(Q)\), since the fermion ground
at fixed \(Q\) gives a fiberwise lower bound. Choose twists excluding
exact nodes. The Riemann sums \(e_L\) converge uniformly in \(Q\)
because the hopping depends on the compact parameter \(\tanh Q\).
The negative curvature exhibits a fixed \(Q_0\ne0\) and a neighborhood
of zero whose energy density remains a fixed positive amount above
\(\min v_L\) at large \(L\) and \(r_L\to0\).

For an upper bound hold the fermions in their minimizing state at
a minimizing \(Q_L\) and put a smooth oscillator packet of width
\(V^{-2/3}\) there. The energy excess per cell is \(O(V^{-2/3})\).
Indeed the hopping varies by at most a constant times the packet
width per cell, the kinetic cost is \(O(V^{-2}\mathrm{width}^{-2})\),
and \(r_L Q_L^2\) stays bounded by comparison to \(Q=0\).
The fiberwise lower bound now proves that every true ground state
has probability \(O(V^{-2/3})\) in the fixed neighborhood of zero.
This test has a single uniform quantum coordinate. It gives no
invariant-subspace claim for an inhomogeneous interacting spin model.
At one Weyl momentum \(k=(\pi/4,\pi/4,0)\), a separate finite
oscillator and replicated filled-level calculation gives probabilities
0.2120, 0.0332 and 0.00017 of \( |Q|<1/2\) for 2, 8 and 24 copies of
the bounded affine shear port. [Quantum check](scripts/tensor_weyl_sea_shear_mass.py)

## Canceling the mass while retaining a positive spatial stiffness

Add two real scalar oscillators per site. Write the two-component Weyl
hopping as \(h=\sum_i\sigma_i F_i\), where each \(F_i\) is Hermitian
and purely imaginary in the real position basis. Both real oscillators
have frequency-squared matrix \(D=\sum_i F_i^2\). At flat geometry
these oscillators have the same eight cones as the Weyl fermion.
Antiperiodic real boundary twists can exclude their exact zero modes.
This adds degrees of freedom to the original spin system.

At zero chemical potential the fermion energy is
\(-\operatorname{Tr}|h|/2\) since \(\operatorname{Tr}h=0\).
The bosonic ground energy is \(+\operatorname{Tr}\sqrt D\). Averaging
\(h^2\) under conjugation by the four spin Pauli matrices, including
the identity, gives \(I_2\otimes D\). Concavity of matrix square root
therefore proves the exact finite inequality
\[
 E_{\rm bal}=\operatorname{Tr}\sqrt D-\tfrac12\operatorname{Tr}|h|
 \ \ge\ 0 .
\]
It vanishes for uniform coframes because the \(F_i\) commute. It
also vanishes for other commuting \(F_i\). Zero modes may be handled
as infima or by a common mass in both square roots. This matching is
an explicit microscopic condition. The native forward-difference
spin dispersions have a different nodal set.

For \(Q=Q(z)\) set \(F_{x,y}=d_{x,y}+g v_{x,y}Q\), \(F_z=d_z\),
with \(S=S_+\) or \(S_\times\).
Optionally replace \(Q\) by \(\{f_m(D_0),Q\}/2\),
\(f_m(p)=(1-p/3)^m, D_0=\sum_i d_i^2\), at integer \(m\ge0\).
This is still finite range at every \(m\), preserves real oscillators
and leaves the uniform cone velocities unchanged to first order in
strain. Write \(f_{kl}=(f_m(w_k^2)+f_m(w_l^2))/2\). The Hessian of
the true static matter ground energy around the flat geometry is
\[
 E''_{\rm bal}=
 \frac{g^2}{2}\sum_{k,l}
 \frac{|Q_{kl}|^2 f_{kl}^2 |v|^2 (d_z(k)-d_z(l))^2}
 {w_k w_l(w_k+w_l)} .
\]
Here \(k,l\) have identical transverse momenta. To derive it, expand
\(h^2=D I+J\). The Pauli-valued first variation of \(J\) is, up
to sign, \(i g (\sigma_y v_x-\sigma_x v_y)[d_z,\{f_m,Q\}/2]\).
Its spin trace vanishes, as do the mixed Hessians with the spin-scalar
variation of \(D\). The divided difference of the derivative of
square root is \(-1/[2w_k w_l(w_k+w_l)]\). Taking the spin trace gives
the displayed Hessian. A finite-ring check diagonalizes both original
operators before comparing to the expression.

The low-frequency and long-wavelength coefficients per balanced
pair and per cell are
\[
 I_m=g^2\int\frac{f_m^2|v|^2}{4w^3},\qquad
 K_m=g^2\int\frac{\cos^2 k_z\,f_m^2|v|^2}{4w^3}.
\]
For \(K_m\), divide the preceding Hessian by the squared normal
wave number and take the limit. On the nodal regions \( |v|\\) is
bounded by both \(w_k/\sqrt2\) and \(w_l/\sqrt2\), so the divided
integrand is bounded by a constant times \(1/w_k\), which is integrable.
For \(I_m\), subtract the static value of the homogeneous Euclidean
susceptibility from its value at frequency \(\nu\). An excitation with
gap \(2w\) and strain matrix element \(V_{n0}\) contributes
\(2|V_{n0}|^2\nu^2/[(2w)((2w)^2+\nu^2)]\). The fermion interband
transition contributes \(g^2 f_m^2 |v_\perp|^2\); the two real
oscillator squeeze transitions together contribute
\(g^2 f_m^2 |(d/w)\cdot v|^2\).
They add to \(g^2 f_m^2 |v|^2\), giving the formula by dominated
convergence.

## Retarded exchange of a quantum strain in an ordered fluctuation limit

There is also a closed expression at finite frequency and wave number.
Use \(l=k+q e_z,\ \Delta=w_k+w_l,\ \delta=d_z(l)-d_z(k)\).
The Pauli projectors give the squared fermion transition, with the
common \(g^2 f_{kl}^2\) removed, as
\(\tfrac12|v|^2(1+\hat d_k\cdot\hat d_l)
-(\hat d_k\cdot v)(\hat d_l\cdot v)\).
The two real bosons add
\(((d_k+d_l)\cdot v)^2/(4w_kw_l)\), by the pair creation part of
their potential. Since \(v_z=0\), these last two terms cancel
exactly. Adding the preceding static Hessian to the dynamical spectral
variation yields, with \(\zeta=\omega+i0\),
\[
 \Gamma_R(\omega,q)=g^2\int f_{kl}^2 |v|^2
 \frac{\Delta}{2w_kw_l}
 \frac{\delta^2-\zeta^2}{\Delta^2-\zeta^2}.
\]
The algebra uses \(\Delta^2-\delta^2
=2w_kw_l(1+\hat d_k\cdot\hat d_l)\). In a linear continuum cone
\(\delta=q\). The lattice retains the actual sine dispersion in
both numerator and denominator. A separate finite-ring calculation
compares this expression against the eigenspinor interband and
boson pair terms at nonzero real frequency.

To give inverse response a microscopic meaning, take one real TT
profile normalized to unit squared norm in the finite spatial box.
Give its coordinate \(Q\) a positive bare inertia \(N I_b\) and
restoring coefficient \(N K_b \widehat q^2\), where
\(\widehat q=2\sin(q/2)\). Couple it to \(N\) independent balanced
copies through the local hopping above and use \(X=\sqrt N Q\).
At fixed finite Euclidean time, fixed spatial regulator and fixed
filter, pin \(X\) at the ends and prepare all fast endpoint states
in their flat vacuum. For each continuous real path \(X(t)\) in
the bare Gaussian bridge, denote the one-copy fast vacuum matrix
element of Euclidean evolution by \(L[X/\sqrt N]\). Independence
makes the exact factor \(L[X/\sqrt N]^N\). The static balance inequality
proves that the full fast Hamiltonian is nonnegative at every
instantaneous \(Q\). Products of its Euclidean contractions therefore
give \(|L|\le1\).

At fixed mesh with twisted boundary conditions the one-copy \(L[tX]\)
is analytic about \(t=0\) for each bounded path and \(L[0]=1\).
For the finite fermion matrices this follows from the time-ordered
expansion. For finitely many harmonic modes, write the linear and
quadratic insertions as quadratic coordinate forms in the free
oscillator Gaussian measure. Its covariance is bounded on the
finite time interval and \(\|X\|_\infty<\infty\). Wick's bound on
\(2j\) fields grows at most as \((2j-1)!!\,C_X^j\), so the perturbation
series divided by \(j!\) converges for sufficiently small \(t\).
The linear term vanishes by the flat stationary energy and time
translation of its vacuum. Thus the limit of \(L[X/\sqrt N]^N\)
is the exponential of its quadratic connected term. The bound
\(|L|\le1\) and the bare Gaussian bridge give dominated convergence
of normalized cylinder correlations as well. For a single real
profile its vacuum quadratic kernel is real and time symmetric.
Taking the long-time limit **after** this Gaussian limit gives
the fluctuation propagator with inverse
\(K_b\widehat q^2-I_b\zeta^2+\Gamma_R(\omega,q)\). This construction
does not exchange the finite-model ground-state and large-\(N\) limits.

In infinite volume \(\Delta\ge |\sin q|\), because
\(|\sin(u+q)|+|\sin u|\ge|\sin q|\). The fermion and boson continua
have no weight below this threshold. At any fixed filter and
\(\omega/q\) in a compact subset of \((-1,1)\), the exact kernel is
\(K_m q^2-I_m\omega^2+o(q^2)\), uniformly. Indeed
\(\Delta^2/|\Delta^2-\omega^2|\) is bounded there, and
\(|v|^2/(w_kw_l\Delta)\) is dominated by an integrable multiple of
\(1/w_k\) as above. The derivative with respect to \(\omega^2\)
converges to \(-I_m\) by the same bound. Its spectral representation
is decreasing below the threshold. If
\(c^2=(K_b+K_m)/(I_b+I_m)<1\), the inverse changes sign on either
side of \(c q\) and its derivative stays negative. There is therefore
a simple real fluctuation pole below the continuum, of positive
normalization \(1/(I_b+I_m)+o(1)\). The bare coefficients can be
taken down after this ordered limit to isolate the induced result.
This pole describes the named TT profile, not the constraint response
to a rest mass.

## Nodal filtering and the normalization of the residue

At every finite \(m\), \(0<K_m/I_m<1\). The small-frequency TT
speed in an induced-only quadratic action is below the Weyl speed.
In the region of a cone set \(r=|k-k_\star|\) and let \(n\) denote
its unit direction. Rotations and sign changes put the squared vertex
in the form \(r^2 |Sn|^2+O(r^4)\). The weight \(f_m^2\) approaches
\(\exp[-2mr^2/3]\) in the rescaled variable \(r\sqrt m\), with
exponentially small tails away from the corners. Using
\(\langle |Sn|^2\rangle=1/3\),
\(\langle n_z^2|Sn|^2\rangle=1/15\), and eight cones gives
\[
 I_m/g^2\sim\frac{1}{4\pi^2 m},\qquad
 1-K_m/I_m\sim\frac{3}{10m}.
\]
For \(N\) identical balanced copies, the inverse model kernel is
\(1/[N(I_m\nu^2+K_m q^2)]\) at quadratic order. Two independently
normalized soft stress probes with vertex \(g\) see temporal pole
normalization \(g^2/(N I_m)\sim 4\pi^2m/N\). Thus at fixed lattice
units \(N/m\to c>0\) retains a finite quadratic residue as the two
speeds coincide. The source momentum must be inside the shrinking
window \( |k-k_\star|\ll m^{-1/2}\). These are ordered low-frequency,
long-wavelength limits. The polynomial stencil has range \(O(m)\).
The fixed-filter Gaussian proof does not furnish uniform error bounds
along the simultaneous diagonal \(N/m\to c\). Finite-residue matching
on that diagonal is a statement about the quadratic coefficients.
If spacing \(a\\) is restored at fixed light speed and dimensionless
strain, \(I_{\rm phys}=N I_m/a^2\). Holding \(m a^2\) fixed introduces
a fixed physical smoothing scale. A strictly shrinking maximum
spatial range instead requires \(ma\to0\).

## A flat spatial metric still costs energy

The same construction has a coordinate-invariance test beyond the
two TT polarizations. Apply the spatial diffeomorphism
\((x,y,z)\mapsto(x+\epsilon b(z),y,z)\) to a flat metric. Its
determinant stays one and its intrinsic and spacetime curvature
vanish. In a symmetric coframe its first variation is proportional
to \(S_L b'(z)\), \(S_L=(e_xe_z^T+e_ze_x^T)/\sqrt2\).
Use the §207 vertex \(v=CS_L C d\) with endpoint-symmetrized
orderings for a varying strain. With transfer along \(z\), all
tangential flat derivatives commute with the strain operator.
The linearized commutators of the three \(F_i\) see only \(v_x,v_y\).
Their long-wave static coefficient is therefore
\[
 K_{L,m}=g^2\int
  \frac{\cos^2 k_z\,f_m^2 (|v_x|^2+|v_y|^2)}{4w^3}>0 .
\]
The symmetric vertex at nonzero transfer has the same zero-transfer
limit. The general first variation of the balanced static energy
vanishes at flat \(F\). Following an exactly flat metric through
second order consequently gives the same Hessian as using its
linear tangent in this hopping-plus-scalar prescription.

There is in fact an exact coefficient identity at finite filter order.
By interchanging \(x,y\), the plus-mode stiffness is
\((g^2/4)\int C_z^2 C_x^4 d_x^2 f_m^2/w^3\), whereas the
coordinate-shear stiffness is
\((g^2/8)\int C_x^2 C_z^4 d_z^2 f_m^2/w^3\).
Interchanging \(x,z\) proves \(K_{L,m}=K_{+,m}/2\) for any filter
depending only on \(w^2\). In the nodal limit the cross-mode TT
stiffness also agrees with the plus mode at leading order. For
nonconstant \(b'\) this gives a finite restoring energy relative to
the physical TT stiffness in the same units. A spatially covariant vacuum must be insensitive to
the coordinate change of the flat geometry when the regulator and
probes transform with it. The fixed-reference hopping and its scalar
partner distinguish that change even when the two TT speeds converge
to the Weyl speed. This test also leaves open constructions in which
the geometry includes independent frame transport or a transformed
physical regulator.

There is a finite-lattice control for the same experiment. The measured
charge of §207 generates \(U_b=\exp[i b(z) P_x^E]\), where
\(P_x^E=d_x\cos k_x\) commutes with multiplication by \(b(z)\).
This is a real orthogonal one-particle map in position space. Take
\(F_i^b=U_b d_i U_b^\dagger\). All three commute exactly. Both the
bosonic and fermionic operators are conjugates of the original ones,
so their individual spectra and the balanced ground price stay flat.
The generator is local for fixed bounded \(b\); its finite evolution
can have tails. On the continuum envelopes this map is a translation
by \(b(z)\) along \(x\). In its triangular coframe only \(F_z\) changes.
The spatial metric to first order is the same as in the symmetric
coframe experiment, after choosing the sign and scale of \(b\).
Their different responses isolate a failure of local frame covariance
of this microscopic balanced prescription. Defining a general transfer
by conjugating a known flat Hamiltonian would not recover curved
geometries or gauge constraints.

## Minimizing the same vacuum energy over frame orientation

A change of the microscopic configuration space can repair the static
coordinate test. Allow \(E\mapsto R E,\ R\in SO(3)\), at fixed metric
\(E^TE\). Use the same finite-range balanced hopping also for these
oriented coframes, in a neighborhood of the identity, and introduce no
extra static price for orientation. For the exact flat metric made by
\(x\mapsto x+b(z)\), an admissible triangular coframe is
\(E=I+e_z e_x^T h(z)\), with the sign of \(h\) fixed by the metric
convention. Its positive polar factor has the same metric. This
triangular choice only changes \(F_z\). It commutes with \(d_x,d_y\)
since \(h\) depends only on \(z\), and the tangential stencils are
Fourier multipliers. Each static eigenvalue of \(F_z\) may change,
but the balanced ground price is exactly zero at every mesh. Positivity
proves that this is an actual minimum over all the orientations.

For one long normal wave the general static result in the isotropic
nodal limit is proportional to
\(\|P_\perp(S+A)\|_F^2\), where \(A^T=-A\) is the infinitesimal
rotation and \(P_\perp=I-\hat q\hat q^T\). Indeed the commutators
see only rows perpendicular to \(q\), and the physical momentum
direction has second moment \(I/3\). In a transverse-plus-normal
split write
\[
 S=\begin{pmatrix}B&b\\ b^T&c\end{pmatrix},\qquad
 A=\begin{pmatrix}aJ&u\\-u^T&0\end{pmatrix},
\]
where \(J\) is the antisymmetric unit rotation generator in two
dimensions. The cost is \(\|B\|_F^2+2a^2+|b+u|^2\), so its minimum
is \(\|P_\perp S P_\perp\|_F^2\). A pure spatial coordinate change
has \(P_\perp S P_\perp=0\) for each Fourier component and both TT
polarizations retain their full stiffness. This is static minimization
of the actual balanced matter vacuum. A finite kinetic energy for
orientation also allows quantum fluctuations. A static rotor ground
can be localized at minimizers by the same replicated-detector
variational bound used for a uniform strain above.

Time dependence distinguishes this mechanism from a local spatial
gauge law. The uniform-frequency inertia includes
\(\|\dot S+\dot A\|_F^2=\|\dot S\|_F^2+\|\dot A\|_F^2\).
For the shear vector \(b\) and its orientational partner \(u\), the
quadratic kernel in the nodal limit is therefore proportional to
\(2\nu^2(|b|^2+|u|^2)+q^2|b+u|^2\). The combination \(b-u\) has
nonzero time inertia at zero spatial cost. The transverse trace of
\(B\) also costs positive static energy. Removing these channels or
coupling them correctly to a rest source requires additional dynamics.

This cancellation explains how one can protect a static shear and
induce a positive spatial stiffness in an explicit enlarged vacuum.
It supplies neither the rest-source constraint measured in §209 nor
a nonperturbative proof of a coupled massless graviton. The results
concern two TT planar strains. [Finite and full-zone checks](scripts/tensor_weyl_sea_shear_mass.py)
