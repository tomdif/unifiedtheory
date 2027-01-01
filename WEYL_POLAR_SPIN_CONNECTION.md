# A finite-strain spin test for the common Weyl cones

Let \(E_{ai}\) be a smooth positive-orientation inverse coframe, with
\(e_a=E_{ai}\partial_i\). A common principal symbol at the eight corners
of the cubic Weyl lattice is \(\gamma_v^a E_{ai}p_i\), where
\(\gamma_v^a=s_a\sigma_a\), \(s_a=\pm1\) and \(\chi_v=\prod_a s_a\).
The two-clock current prescription can give this symbol while giving a
different finite-strain wave evolution from metric spin transport.

## 1. The missing scalar and an explicit periodic measurement

Symmetric endpoint ordering alone gives the time-zero continuum operator
\[
 D_{\rm sym}=-i\gamma_v^a\left(E_{ai}\partial_i+
                                    \tfrac12\partial_i E_{ai}\right).
\]
Define \(c_{ab}{}^c\) by \([e_a,e_b]=c_{ab}{}^c e_c\). In the same
coordinate-volume Hilbert space the densitized Levi-Civita operator differs
by the scalar \(\chi_v V\), with
\[
  V=-\tfrac18\epsilon^{abc} c_{ab}{}^c.
\]
For a derivation let \(2\Gamma_{abc}=c_{ab}{}^c-c_{bc}{}^a+c_{ca}{}^b\)
be the orthonormal-frame Koszul formula, and write the spin connection as
\(\omega_{abc}=\Gamma_{acb}\). Expanding
\(-i\gamma_v^a\omega_{abc}\gamma_v^b\gamma_v^c/4\) gives scalar
\(\chi_v\epsilon^{abc}\omega_{abc}/4=\chi_v V\). The vector terms,
including the conjugation from geometric volume to coordinate volume,
give the divergence in \(D_{\rm sym}\). This sign can also be checked
with a pure rotating orthonormal frame. For \(E=R_z(\theta(z))\), rotation
of the flat Hamiltonian by \(U=e^{-i\theta\sigma_z/2}\) supplies
\(+\theta'/2\) in the positive-orientation cone.

Now take a *symmetric positive* coframe
\[
 E(z)=R_z(\theta(z))\operatorname{diag}(\lambda,\mu,1)R_z(\theta(z))^T,
 \qquad \lambda,\mu>0.
\]
Its determinant is constant and every frame-vector divergence vanishes.
Writing \(B\) for its planar block and \(M=B'B^{-1}\) gives
\([e_3,e_i]=M_{ij}e_j\), hence
\[
 V=-(M_{12}-M_{21})/4
   =-\frac{(\lambda-\mu)^2}{4\lambda\mu}\,\theta'(z).
\]
The principal-symbol hopping alone is exactly blind on modes at the corner
momenta in the \(x,y\) directions and propagating along \(z\). Every altered
bond contains an \(x\) or \(y\) derivative, which vanishes on those modes,
and its coefficient only varies in \(z\). The correct metric Weyl operator
in this sector is \(-i\gamma^3_v\partial_z+\chi_v V\). If the principal
axes wind by \(\pi\), the coframe and metric are periodic but
\(\int V\,dz=-\pi(\lambda-\mu)^2/(4\lambda\mu)\) is generally nonzero.
At fixed energy it produces a direction- and cone-dependent propagation
phase around the circle. A single geometry-independent energy offset
cannot remove opposite-chirality shifts across all corners and all shapes.

There is an independent spectral measurement. For the elliptic two-component
continuum operator on a closed oriented three-manifold, the local coefficient
of the quadratic term in the positive-energy counting function vanishes for
metric massless Dirac. Together with scalar subprincipal symbol this
characterizes that operator. Use the smoothed local spectral function when
the dynamical nonperiodicity condition for a sharp expansion is unavailable.
A scalar change \(U\) changes this coefficient by
\(-U/(2\pi^2\det E)\), since the leading cubic coefficient is
\(1/(6\pi^2\det E)\). Consequently the uncorrected operator above has
coefficient \(\chi_v V/(2\pi^2\det E)\). This is a valley-resolved test
in a continuum spectral window. The full bipartite hopping anticommutes
with \((-1)^{x+y+z}\), pairing signs across opposite corners. The scalar
repair below preserves that anticommutation, so a summed positive/negative
pairing check cannot distinguish the alternatives. [Chervova, Downes and Vassiliev, Theorems 1.1–1.2](https://arxiv.org/abs/1209.3510)

## 2. What local polar alignment supplies

For adjacent inverse coframes \(E_L,E_R\), the unique proper rotation
maximizing \(\operatorname{Tr}[R^T E_R E_L^{-1}]\) is the proper polar
factor of \(E_R E_L^{-1}\). This requires an operational rule aligning
the two frames. For independent orthonormal rechartings on the left and
right it has the correct group covariance. For neighbours in direction
\(i\), let \(M_i=(\partial_i E)E^{-1}\). The factor is
\(I+a A_i+O(a^2)\), \(A_i=(M_i-M_i^T)/2\).

Use its inverse spin lift to compare the neighbour spinor in a symmetric
Weyl difference. For \(\gamma^a=\sigma^a\) its connection is
\(\Omega_i=-(A_i)_{bc}\sigma^b\sigma^c/4\). The change to the symmetric
operator is entirely scalar,
\[
 -\tfrac i2 E_{ai}\{\sigma^a,\Omega_i\}
 =-\tfrac14\epsilon^{abc}E_{ai}(M_i)_{bc}=V.
\]
The last equality follows directly from
\(c_{ab}{}^c=E_{ai}(M_i)_{bc}-E_{bi}(M_i)_{ac}\). Thus local polar
alignment with the correct spin lift reproduces the lower-order term of
the densitized spatial Weyl operator at any smooth strain. It need not
give the full Levi-Civita spin connection as a connection on paths.
For example on a nonflat conformal metric \(E=e^{-u}I\) every polar link
is the identity. In that case the contracted Weyl operator already has
all its lower-order information in the divergence.

Opposite cubic corners require different representations of the same
rotation: its generators contain \(\gamma_v^b\gamma_v^c=s_b s_c
\sigma^b\sigma^c\). A single unfiltered onsite spin lift does not supply
this dependence. For recovery of the *contracted* operator, there is a
finite-range scalar implementation. Let \(C_i=(T_i+T_i^*)/2\) and
add \(\{V_a,C_1 C_2 C_3\}/2\), where a local finite-difference or
polar-link approximation \(V_a\) tends to \(V\). The product has symbol
\(\prod_i\cos k_i\), equal to \(\chi_v\) at each corner. This addition
vanishes for every constant frame and leaves its principal velocity and
light cone unchanged. The procedure selects the metric spatial Weyl
limit after specifying the local alignment and chirality readout.

For \(\lambda=2,\mu=1\), successive polar links give spin angles
\(-0.368360,-0.391126,-0.392601,-0.392693\) on 12, 48, 192 and 768
intervals; the limit is \(-\pi/8=-0.392699\). A separate check expands
the full Koszul spin matrices and densitization on twelve sets of
non-diagonal local frame jets at all eight corners. Its maximum residual
against the scalar formula is \(4.0\times10^{-15}\).
[Spin connection and holonomy checks](scripts/tensor_weyl_polar_spin.py)

## 3. What a finite homogeneous strain experiment could select

For a homogeneous rod strain \(E\), denote by \(L(E)\) the principal
velocity matrix independently measured with the Weyl matter. If successive
physical strains act compositionally, \(L(EF)=L(E)L(F)\) on \(GL^+(3)\),
and the one-strain pulse gives \(dL_I(A)=A\), then \(L(E)=E\). Indeed a
smooth homomorphism maps every \(\exp A\) to \(\exp(dL_I A)\), and the
connected group is generated by exponentials. If strain data are given only
on symmetric matrices, this argument additionally requires a rule for the
rotations generated by their products.

The single-pulse calibration and ordinary rotation covariance alone allow
\(L_\alpha(E)=E\exp[\alpha(\log(E^T E))^2]\), for any real \(\alpha\).
It is positive on positive symmetric frames, respects orthogonal frame
changes, and has the same flat differential. For consecutive isotropic
stretches \(e^s I,e^t I\), its composition discrepancy is the factor
\(e^{8\alpha st}\). This gives a two-strain test of the stronger physical
input. Exact dilations cannot themselves be inner conjugations of a nonzero
bounded current on a fixed Hilbert space, since unitaries preserve its
operator norm. The transfer, clocks or encoding must change with strain.

## 4. A filled-band mechanism selecting the polar alignment

Consider two Weyl detector cells and match their coordinate momenta.
In a shell of measured left energy \(a>0\), write
\(n=E_Lp/|E_Lp|\), \(F=E_R E_L^{-1}\), \(m=Fn/|Fn|\) and
\(b=a|Fn|\). The continuum momentum measure on the fixed energy shell is
isotropic in \(n\), by the linear change of variables \(p\mapsto E_Lp\).
The shell energy \(a\) in this section is independent of the lattice
spacing used above. Let the link register rotate the left spin by \(R\)
and tunnel with real amplitude \(t>0\). Couple to the right cell's
oppositely signed Weyl partner. The full four-state one-particle matrix
for this pair of modes is unitarily equivalent to
\[
 H_R=\begin{pmatrix}a(Rn)\cdot\sigma&tI\\tI&-b m\cdot\sigma\end{pmatrix}.
\]
Its half-filled ground energy, for fixed link orientation, is exactly
\[
 -f((Rn)\cdot m),\qquad
 f(x)=\sqrt{a^2+b^2+2t^2+2\sqrt{a^2b^2+t^4+2abt^2x}}.
\]
The two off-diagonal blocks of \(H_R^2\) are
\(t(aRn-bm)\cdot\sigma\). The two squared roots have sum
\(a^2+b^2+2t^2\) and product \(a^2b^2+t^4+2abt^2x\).
Time reversal of each Pauli spin combined with the opposite sign on the
two cells pairs the positive and negative energies. This proves the
filled-band formula, including the limiting value when a level touches
zero. At the aligned configuration a shell with nonzero minimum energies
is gapped against such crossings. Both square roots in \(f\) are
increasing and concave as functions of their nonnegative arguments.

Write \(F=R_*S\) with \(S>0\) and choose the principal-axis basis of
\(S\). For a candidate \(R=R_*O\), average over the eight coordinate sign
choices at fixed magnitudes \(|n_j|\). The value of \(b\) is fixed, and
\[
 \overline{(Rn)\cdot m}
 =\frac{\sum_j S_j O_{jj} n_j^2}{|Sn|}
 \le \frac{\sum_j S_j n_j^2}{|Sn|}=(R_*n)\cdot m.
\]
Jensen's inequality and monotonicity imply
\(\overline{f((Rn)\cdot m)}\le f((R_*n)\cdot m)\). Full angular support
makes equality possible only for \(O=I\). Thus the unique energy-minimizing
orientation is the local polar transporter. This conclusion holds at
finite tunneling strength and for positive shell weights depending on
\(a\) and \(b\). Opposite signed cones can be coupled by the native
bipartite factor \(Z=(-1)^{x+y+z}\). Ordinary same-valley tunneling has
\(-2abt^2x\) in the inner square root instead. In perturbation theory its
orientation-dependent ground energy has the opposite sign, illustrating
why specifying the actual link matters.

The detector model does not yet select an orientation in the original
unmodified spin Hamiltonian. The tunneling channels and the measured
energy shell must be physically supplied. At nonzero \(t\) even two
aligned opposite cones have a mass splitting, so those same doubled modes
cannot be assumed to retain their ungapped matter dispersion. For detector
shells with energies bounded away from zero, one possible static scaling
uses \(K\) independent copies, \(t\to0\) and \(Kt^2\) fixed. Each pair's
band distortion vanishes while the orientation-dependent vacuum potential
survives, with higher-order corrections \(O(Kt^4)\). Motion of a quantum
link register then requires its own inertia and tracking estimates.

In the full eight-cone lattice the desired rotation in physical Pauli
space at corner \(v\) is \(S_v R S_v\), \(S_v=\operatorname{diag}(s_i)\).
An unfiltered onsite link implements the same rotation on all corners,
which generally fails this requirement. The finite-range filters
\(W_v(k)=\prod_i(1+s_i\cos k_i)/2\) are one at \(v\) and zero at the
other corners. The tunneling \(tZ\sum_v W_v U_v(R)\), with \(U_v\) a
spin lift of \(S_v R S_v\), implements the required matching asymptotically
in smooth physical shells near the corners. The hopping includes its
Hermitian conjugate. The unweighted coordinate-scale Brillouin sea does
not have the physical shell's isotropic angular measure, and the energy
minimum for that ultraviolet model is a separate question. Direct
diagonalization and sign-complete angular sums verify the detector energy
formula. [Filled-band alignment check](scripts/tensor_weyl_polar_spin.py)

A clock-resolved experiment can select low-energy directions without
assuming that all momenta of the filled sea have a physical shell measure.
Weak harmonic tunneling at measured frequency \(\omega\) between *same*
Weyl partners gives a positive-frequency transition rate proportional to
\(\int[1-(Rn)\cdot m]\delta(\omega-a-b)\,d^3p\). In the low-energy
continuum cone, integrating \(a^2 da\) leaves angular weight proportional
to \(\omega^2/(1+|Fn|)^3\). It is positive and invariant under principal-axis
sign flips, so the unique minimum of this absorption rate is the same polar
orientation. Opposite partners interchange minimum and maximum. This is a
frequency-resolved readout of relative frames, with corner selection as
above. An externally modulated readout has not thereby turned the bare
vacuum energy into an aligning potential.

## 5. The unweighted microscopic sea selects a different rotation

This distinction can be tested with the homogeneous all-corner symbol
itself. At unit lattice spacing write \(d_i=\sin k_i\), \(c_i=\cos k_i\),
\(C=\operatorname{diag}(c_i)\), so the left Pauli vector is
\(u=(I-C^2+CEC)d\). Put \(E=\operatorname{diag}(2,1,1)\) and rotate
its principal axes by an infinitesimal angle \(\theta\) on the right.
Then
\[
 u=((1+c_x^2)d_x,d_y,d_z),\qquad
 \partial_\theta u_R=(c_xc_y d_y,c_xc_y d_x,0).
\]
Choose opposite-valley tunneling. Near equal frames its alignment energy
starts with the quadratic angular mismatch of the two unit Pauli vectors,
weighted by \(f'(1)\) from §4. Radial terms are independent of the link
rotation. For a rotation by \(\alpha\) about \(z\), the mixed coefficient
involves \((\hat z\times u)\cdot\partial_\theta u_R\), so the projection
of \(\partial_\theta u_R\) perpendicular to \(u\) may be omitted in that
product. Reflections eliminate the other two rotational directions. The
minimizing slope is
\[
 \frac{d\alpha}{d\theta}
 =\frac{\int w\, c_x c_y (u_xd_x-u_yd_y)\,d^3k}
        {\int w\,(u_x^2+u_y^2)\,d^3k},
 \qquad w=(|u|^2+t^2)^{-3/2}.
\]
For a single spin register the numerator changes sign under
\(k_x\mapsto k_x+\pi\), so this raw sea has exactly zero response to
the frame twist. In contrast, the derivative of the correct polar angle is
\(-1/4\). Even an idealized rotation that treats each momentum as belonging
to its nearest corner, conjugating its physical spin by the corresponding
axis signs, does not generally fix the full coordinate sea. That assignment
replaces \(c_xc_y\) in the numerator by \(|c_xc_y|\). Numerically this
gives slopes \(+0.01925,+0.02681\) at \(t=0.01,0.3\), respectively.

There is a rigorous wrong-sign example at finite tunneling. For the ideal
corner assignment use quarter-period symmetry so \(c_x,c_y\ge0\), and
multiply \(w\) by \(t^3\). The mean of the unweighted numerator factor is
\(8/(15\pi^2)>0\). Indeed the symmetric terms in \(x,y\) cancel and the
remaining factor is \(c_x^3 d_x^2 c_y\). Its mean follows from
\(\int_0^{\pi/2}\cos^3 x\sin^2 x\,dx=2/15\).
Since \(|u|^2\le6\), \(|1-t^3 w|\le9/t^2\). The absolute numerator factor
is at most 2, so \(t=20\) already makes the exact weighted numerator
strictly positive. This counterexample to unweighted-sea selection uses the
same constant-frame cone metrics. The working selecting model of §4 uses a
physical energy shell and the appropriate corner spin representation.
[Coordinate-zone twist check](scripts/tensor_weyl_polar_spin.py)

## 6. A local auxiliary band that selects alignment in the autonomous vacuum

It is possible to realize the needed low-energy weighting by an additional
finite-range quantum Hamiltonian. Use two copies of each cell's spinor
orbitals, with its same local Weyl matrix \(h\) on both. Fix a positive
energy \(\Lambda\) and add a positive local penalty
\[
 \mathcal H(h)=I_2\otimes h+M L^*L,\qquad L=(h/\Lambda, I).
\]
For every normalized eigenmode \(hu=xu\), a normalized vector in the null
space of \(L\) is \((u,-xu/\Lambda)/\sqrt{1+x^2/\Lambda^2}\), of energy
\(x\). Its bright partner has energy \(x+M(1+x^2/\Lambda^2)\ge
M-\Lambda^2/(4M)\). Tunnel the first orbitals of adjacent detector cells
by the staggered, corner-resolved link of §4. In the large-penalty limit
the actual negative band survives and its tunneling amplitude becomes
\[
 t_{\rm eff}(a,b)=\frac{t}{\sqrt{1+a^2/\Lambda^2}\sqrt{1+b^2/\Lambda^2}}.
\]
Here \(a,b\) are the two positive Weyl energies. Uniformly in the link
orientation the tunneling matrix has norm at most \(t\), as the corner blend
is a convex combination of unitary matrices. At fixed cutoff, eliminating
the high positive bands costs at most \(O(t^2/[M-O(\|h\|)])\) per retained
state for sufficiently large \(M\), by the block Schur complement or
quadratic-form completion. One can take this limit first. With physical
length units held fixed and lattice spacing \(h_{\rm lat}\to0\), the
simple sufficient bound \(h_{\rm lat}^3 M\to\infty\) makes this total
error per physical volume vanish. The couplings of the model before that
limit are finite range. Independent bands and their penalty are new
microscopic degrees of freedom.

Fill all negative modes at fixed geometry and subtract the uncoupled-cell
energy, which is independent of the link rotation. No external shell
restriction is imposed. For uniformly elliptic bounded homogeneous
coframes, the two energies on a corner patch are comparable to the
distance \(r\) from its corner in *physical* momentum units, uniformly up
to the boundary of the patch. This follows from the lower and upper
singular values of \(I-C^2+CEC\), and the elementary sine bounds between
neighbouring nodes. At \(r\gg\Lambda,t\) the projected contact is
\(O(r^{-2})\) and the gap between sign sectors is \(\gtrsim r\). Its first
variation of the occupied trace is zero because the contact is off
diagonal between cells. Consequently the change in the negative trace is
bounded by \(O(r^{-5})\). This estimates the sum of occupied energies,
including any degeneracy inside the occupied space. Integrating its
uniform upper bound proves that the tail above physical momentum \(P\)
contributes \(O(P^{-2})\) per physical volume in three dimensions.

In infinite volume, on every bounded physical momentum patch the matrices
converge to their continuum coframe values and the corner blend converges
to the correct individual spin lift. The negative trace, or equivalently
the sum of the two lowest eigenvalues of the projected block here, is
continuous and uniformly Lipschitz in finite matrix norm. The integral
therefore converges uniformly on the compact group of link rotations by
first bounding its tail and then the finite patch. The limiting orientation
energy is the convergent integral of the formula of §4 with \(t_{\rm eff}\)
above. The isotropic left physical energy-shell argument applies at
*every* energy, because \(t_{\rm eff}\) depends only on \(a,b\).
Each shell is minimized at \(R_*\) and their integral has this same unique
proper-rotation minimum. This is a static selection theorem for a named
local augmented detector, including its full coordinate-regulated sea.

The finite-lattice twist check retains the actual blend of the corner
spin rotations. For rotations around \(z\) its spin matrix at momentum
\(k\) is \(\cos(\alpha/2)I-i c_x c_y\sin(\alpha/2)\sigma_z\). Its singular
value changes at second order away from a corner and contributes to the
angular stiffness. Including that change with \(t=0.3,\Lambda=1\) gives
vacuum twist slopes \(-0.01371,-0.07897,-0.16227,-0.21677,-0.23934,
-0.24683\) as the lattice spacing is halved from 1 to \(1/32\).
The predicted limiting value is \(-1/4\). A separate eight-state
calculation of the auxiliary Hamiltonian shows ground-energy errors
0.00203, 0.000220 and 0.0000222 against the compressed dark-band formula
at penalties 10, 100 and 1000. [Auxiliary-band and full-zone checks](scripts/tensor_weyl_polar_spin.py)

**Quantum link selection.** Promote the rotation to a compact \(SU(2)\)
rotor, with fixed positive Laplace kinetic energy, and use \(K\) independent
copies of the detector. The two lifts of the desired proper rotation have
the same vacuum energy. At any fixed finite regulator write \(e(R)\) for
one detector's true lowest occupied energy at orientation \(R\), with fixed
filling. The full Hamiltonian is bounded below by multiplication by
\(K e(R)\). For an upper bound, hold the fast detectors in a product of
their ground states at a minimizing orientation, and localize a smooth
rotor trial packet there to width \(\delta\). Per detector the energy excess
is at most \(C\delta+C'/(K\delta^2)\), by smoothness of the finite matrices.
Taking \(\delta=K^{-1/3}\) sends this to zero. If the static surface has a
gap \(g>0\) outside an orientation neighbourhood, the probability there
in every actual joint ground state is bounded by the per-detector energy
excess divided by \(g\). This proves vacuum concentration without assuming
the moving rotor adiabatically tracks an instantaneous fermion state.
First control the regulator and penalty so the uniform orientation-energy
limit has a positive gap away from the two desired lifts, then take enough
copies, at that regulator, to dominate its kinetic and smoothness
constants. Overall volume normalization of the detector energy likewise
has to be fixed or absorbed in the number of copies. The conclusion
concerns ground-state selection; it does not establish tracking at a
specified finite rate for varying coframes or the dynamics of the coframes
themselves. [Finite quantum rotor check](scripts/tensor_weyl_polar_spin.py)

## 7. What two lapse pulses measure on a varying spatial frame

Two independently chosen local rates measure both the inverse spatial metric
and the spin transport of a Weyl probe. The distinction is observable on a
smooth rotating stretch even when both microscopic hoppings have the same
dispersion at every point.

Fix a smooth invertible frame and one corner with
\(B^i=\gamma_v^a E_{ai}\), \(\gamma_v^a=s_a\sigma_a\),
\(\sigma_1\sigma_2=i\sigma_3\), and
\(\{B^i,B^j\}=2q^{ij}I\), where \(q=E^TE\).
All formulas act on smooth spinor half-densities in coordinate volume.
Write \(D=D_{\rm sym}+U\) for a Hermitian matrix multiplication \(U\),
and \(H_N=\{N,D\}/2\). For real lapse functions put
\(C_f=B^i\partial_i f\), \(b=N\,dM-M\,dN\), \(C(b)=B^ib_i\), and
\(v^i=q^{ij}b_j\). The commutator convention is \(K=i[H_N,H_M]\).
Using \([D,f]=-iC_f\) and expanding \(H_N=ND-iC_N/2\) gives
\[
 K=\tfrac i2\bigl(N[D^2,M]-M[D^2,N]\bigr)-\tfrac i4[C_N,C_M].
\]
Substitution of the first-order operator gives
\[
 K=-i(v^i\partial_i+\tfrac12\partial_i v^i)
   -\tfrac i4[C_N,C_M]-\tfrac i4 b_k[B^j,\partial_jB^k]
   +\tfrac12\{C(b),U\}.
\]
In particular \(i[K,f]=v^i\partial_i f\) for any scalar position probe.
This recovers the same \(q^{ij}\) that determines the squared propagation
speed \(q^{ij}p_ip_j\), including where the frame varies. The full
spinor response, including its scalar phase, distinguishes every Hermitian zero-order addition \(U\)
once the frame is fixed. The three anticommutators with the independent
Pauli directions determine its scalar and vector coefficients.

For the metric choice \(U=\chi_vV\) in §2, denote the Levi-Civita
spin connection of the **ordinary** spinor by \(\Omega_i\), so that
\(\nabla_i=\partial_i+\Omega_i\). The metric Weyl square in physical
volume is \(\nabla^*\nabla+R/4\). Its commutator with a scalar function
retains only the derivative terms. Conjugation from physical to
coordinate volume turns the divergence into \(\partial_i v^i\). Hence
\[
 K_{\rm met}=-i\left[
  v^i(\partial_i+\Omega_i)+\tfrac12\partial_i v^i
  +\tfrac14[C_N,C_M]\right].
\]
The last term inside the brackets is
\(\nabla_{[i}v_{j]}B^iB^j/4\), where brackets on two indices include
the factor \(1/2\),
because \(v^\flat=b\). This is the Kosmann spinor derivative with its
half-density divergence. For the bare hopping the discrepancy is
\(K_{\rm sym}-K_{\rm met}=-\chi_vV C(b)\). These identities concern a
supplied spatial frame. Additional dynamical generators would be needed
to transport the frame itself or establish the gravitational constraint
algebra. [Spinor Lie derivatives](https://arxiv.org/abs/math/0504366)

The lattice check uses the rotating stretch of §1 with \(\lambda=2\),
\(\mu=1\), \(\theta(z)=z/2+0.19\sin z\) on a circle of length \(2\pi\).
Take \(N=1+0.22\sin z\), \(M=e^{ix}\) (a combination of two real pulses)
and the incident envelope \(e^{i(x-y+2z)}(1,i)^T/\sqrt2\). At fixed
transverse momentum the §207 hopping has the planar vector
\(d_\perp+C_\perp(E_\perp-I)C_\perp d_\perp\) and the centered \(z\)
difference. The repaired hopping adds the finite stencil
\(\{V_h,C_1C_2C_3\}/2\) from §2. The independent prediction uses the
continuum Koszul connection of the given frame. A separate commutator
with the position probe \(e^{iy}\) compares the actual transport with
\(q^{yi}b_i\) for both hoppings. The table gives maximum errors over
all eight corners, divided by the incident norm.

| Sites per axis | Repaired spinor response | Bare response against metric transport | Position transport, both hoppings |
|---:|---:|---:|---:|
| 64 | 0.210573 | 0.244773 | 0.063736 |
| 128 | 0.053723 | 0.130056 | 0.016170 |
| 256 | 0.013499 | 0.116869 | 0.004057 |
| 512 | 0.003379 | 0.115492 | 0.001015 |

The scalar position and repaired spinor errors fall quadratically with
the lattice spacing. Subtracting the predicted bare discrepancy also
restores quadratic convergence. This tests fixed smooth envelopes. The
filled sea includes momenta outside those envelopes and requires its own
limit. [Two-lapse stencil and Koszul check](scripts/tensor_weyl_polar_spin.py)

## 8. An absolute static curvature energy from spin transport around a plaquette

There is a local detector whose *single ground energy* tends to the
lapse-weighted spatial Einstein potential. It uses the uncontracted
Levi-Civita spin links, an oriented Clifford bivector fixed by the
coframe, and matched boson and fermion frequencies. This is a different
microscopic Hamiltonian from the occupied Weyl hopping. Its Hamiltonian
contains a product of spin transporters around a square. Its definition
requires neither a prescribed value of \(R\) nor a subtraction between
two settings.

Work on a periodic three-dimensional coordinate mesh of spacing \(a\) in
a smooth oriented frame. Write \(v=\sqrt{\det q_{ij}}\) and use the
Hermitian \(B^i\) of §7. For each \(i<j\) set
\[
 C_{ij}=[B^i,B^j]/2,\qquad
 L_{ij}=\sqrt{q^{ii}q^{jj}-(q^{ij})^2},\qquad J_{ij}=C_{ij}/L_{ij}.
\]
The coframe is nonsingular, so \(L_{ij}>0\). The matrix \(J_{ij}\) is
traceless, anti-Hermitian and special unitary. A spinor parallel
transporter from the next site to the base has first-order term
\(+a\Omega_i\) in the convention \(\nabla=\partial+\Omega\).
Let \(W\) be the product around the square in directions \(i,j,-i,-j\),
all transporters composed back to the base. It obeys
\(W=I+a^2F_{ij}+O(a^3)\), \(F_{ij}=[\nabla_i,\nabla_j]\).
Use a second square based at the same site in directions
\(-i,-j,i,j\). Both have the same curvature term. Their third-order
terms are opposite. These expansions can be differentiated in smooth
families. Exact link parallel transports suffice. A local implementation
in a smooth frame uses centered metric and coframe differences in the
Koszul connection, averages that connection at the two endpoints,
exponentiates its product with \(a\), and uses the inverse link for the
opposite direction. The link errors start at third order with smooth
coefficients; opposite sides give an \(O(a^4)\) loop error. Exact
transport also gives exact endpoint frame covariance. Once links are
supplied, conjugation at the base leaves the following cell spectrum
invariant.

Each oriented cell has two fermion orbitals with a spin doublet and
four real oscillator modes. In energy units \(\Lambda>0\) the
one-particle fermion Hamiltonian is
\[
 {\cal H}_F=\begin{pmatrix}0&Q\\Q^\dagger&0\end{pmatrix},\qquad
 Q=I+\eta WJ_{ij}^\dagger,\qquad 0<\eta<1 .
\]
All four oscillators have energy \(\Lambda\sqrt{1+\eta^2}(n+1/2)\) per
mode. Multiply the complete cell Hamiltonian by \(NvL_{ij}/2\) at its
base; the factor \(1/2\) assigns equal weight to the two squares. This
common scaling specifies the physical lapse and volume coupling.
For an \(SU(2)\) matrix \(A\), \(A+A^\dagger=\operatorname{tr}(A)I\).
Consequently the fermion levels are
\(\pm\Lambda\sqrt{1+\eta^2+\eta t}\), each twice, where
\(t=\operatorname{tr}(WJ_{ij}^\dagger)\). Filling the two negative levels
and taking all four oscillator vacua gives the true nondegenerate
ground. Before the common scaling its energy is exactly
\[
 -\frac{2\Lambda\eta t}
 {\sqrt{1+\eta^2+\eta t}+\sqrt{1+\eta^2}} .
\]
For a trivial loop this vanishes at *every* finite spacing. Removing
the oscillator zero-point term from the Hamiltonian would leave an
additional geometry-dependent energy. The chosen matching is a
physical part of this construction. The same product ground serves
every positive lapse at a given geometry. Its gap is bounded below
by \(\Lambda(1-\eta)\min_{x,i<j}(NvL_{ij})/2\).

Set \(\Lambda\eta=g a\) with \(g>0\) and take, for example,
\(\Lambda=a^{-1}\), \(\eta=g a^2\) in fixed units. In the convention of
§7 the spin curvature contraction is
\(-\sum_{i<j} C_{ij}F_{ij}=R I/4\), obtained by squaring
\(-iB^j\nabla_j\) in an orthonormal normal frame. Since \(J^\dagger=-J\),
the average over the two circuits therefore satisfies
\(\sum_{i<j}L_{ij}\,\overline t_{ij}=a^2R/2+O(a^4)\). The exact root
denominator and the periodic Riemann sum give
\[
 E_a[N,q]=-\frac{g}{2}\int d^3x\,NvR+O(a^2),\qquad
 \partial_s E_a[N_s,q_s]=
 -\frac{g}{2}\partial_s\int d^3x\,N_sv_sR_s+O(a^2).
\]
The constants are uniform on compact smooth test families with lapse
and metric bounded away from degeneracy and bounded spatial and
parameter derivatives. Indeed \(t=O(a^2)\) and \(\partial_s t=O(a^2)\)
because \(\operatorname{tr}J=0\) for every frame. The averaged loop
Taylor error and its parameter derivative are \(O(a^4)\) per square.
Multiplication by \(ga\) and summation over \(O(a^{-3})\) cells gives
the claimed bound. The same argument controls the derivative of the
root denominator. This is a fixed-background Hamiltonian limit with
finite-range interactions at each cutoff, independent of a Euclidean
determinant regulator.

For \(q_{ij}=e^{2u(z)}\delta_{ij}\), the true spin connection is
\(\Omega_i=[\sigma_i,\sigma\cdot\nabla u]/4\), even though the polar
alignment between bare conformal frames is the identity. With
\(u=s(\sin z+0.17\cos 2z)\) and
\(N=1+0.25\sin z-0.16\cos 2z+\epsilon\cos(z+0.37)\), the continuum
at \(s=0.41,\epsilon=0.07,g=1\) gives the energy and its two derivatives
per transverse coordinate area
\[
 (E,\partial_s E,\partial_\epsilon E)
   =(-0.92551749,-3.74972727,0.87573853).
\]
Direct plaquette energies on 256 sites per axis gave
\((-0.92554201,-3.74972490,0.87561786)\). The maximum errors at
32, 64, 128 and 256 sites were \(0.008365,0.001969,0.000485,0.000121\).

The detector distinguishes prescribed metric transport from dynamical
connection selection. On the flat unit coframe and unit lapse, give
independent links the constant values \(U_x=e^{iab\sigma_x}\),
\(U_y=e^{-iab\sigma_y}\), \(U_z=I\). For both \(xy\) circuits exact
matrix multiplication gives \(t=\sin^2(2ab)\); the other two planes
give zero. Thus a neighborhood of nonzero \(b\) has *lower* true
ground energy than the torsion-free value. For fixed \(b\) the
energy density tends to \(-4g b^2\). A separate microscopic condition
is required to select Levi-Civita links if they are independent
variables. The static coefficient is fixed by the chosen hopping
strength \(g\). A physical metric kinetic generator would be needed to
compare it with an inertia measured in the same vacuum.
[Plaquette ground, variations and free-link test](scripts/tensor_spin_plaquette_vacuum.py)

### Transported rods, independent links and a varying lapse

Consider the penalty \(\lambda\int Nv\sum_{i<j}|T_{ij}|^2\), where
\(T\) is the Cartan torsion of the rods and the independent rotation
connection. Indices in this norm are in an oriented orthonormal frame.
The exact critical stiffness for the smooth connection at constant lapse
is \(\lambda=g/2\). A nonconstant lapse supplies a force already *linear*
in the torsion. The two cases give different answers even on flat rods.

Write the spin connection as \(\Omega=-iA^a\sigma_a/2\).
For the difference \(K=A-A_{\rm LC}\), let \(K_{ia}\) be internal
component \(a\) on frame vector \(i\), and let \(e_i\) be the
corresponding orthonormal rod. At each point
\[
 T_{ij}=K_i\times e_j-K_j\times e_i,\qquad
 t_{ka}=\tfrac12\epsilon_{kij}T^a_{ij}
       =(\operatorname{tr}K)\delta_{ka}-K_{ak}.
\]
This is an invertible nine-component linear map. The independent-link
curvature has a derivative of \(K\) and the term \(K_i\times K_j\).
Relative to the metric energy of §8 the latter contributes
\[
 g\sum_{i<j}(e_i\times e_j)\cdot(K_i\times K_j)
  =\tfrac g2[(\operatorname{tr}K)^2-\operatorname{tr}(K^2)]
  =g[(\operatorname{tr}t)^2/4-\operatorname{tr}(t^2)/2]
\]
per unit \(Nv\). On a closed slice, integration by parts of the
derivative term with the Levi-Civita connection gives
\(-g\int v\,\nabla N\cdot d\), \(d_i=\epsilon_{ijk}t_{jk}\). The
derivative of the orthonormal tensors under this connection is zero.
Thus at constant lapse, after adding \(\lambda\|t\|_F^2\), the three
quadratic eigenvalues on unit Frobenius directions are
\(\lambda-g/2\) on the five traceless symmetric components,
\(\lambda+g/2\) on the three skew components and \(\lambda+g/4\)
on the trace. The connection minimum at zero torsion is unique for
\(\lambda>g/2\); at equality the five shear directions are flat.

For \(\lambda>g/2\) and nonconstant \(N>0\), the trace and symmetric
traceless parts still minimize at zero. Since
\(\|t_{\rm skew}\|_F^2=|d|^2/2\), completing the square gives
\[
 d_{\min}=\frac{g}{\lambda+g/2}\nabla\log N,\qquad
 E_{\min}[N,q]=-\frac g2\int NvR-
   \frac{g^2}{2\lambda+g}\int v\,\frac{|\nabla N|^2}{N}.
\]
Here the connection is relaxed independently at fixed smooth \(q,N\).
A separately supplied coupling \(+g\int v\,\nabla N\cdot d\), or the
equivalent local divergence in the normal energy density, would cancel
the linear force and vanish on the torsion-free geometry. A finite
positive square with zero residual there has zero first derivative
and cannot supply this coupling.

There is also an exact finite-spacing distinction. Denote by \(R_i(x)\)
the vector rotation of the spin link from \(x+a\hat i\) to \(x\).
For coordinate coframe rods \(e_j(x)\) use the forward closure
\[
 \tau_{ij}(x)=
 \frac{R_i(x)e_j(x+a\hat i)-e_j(x)
       -R_j(x)e_i(x+a\hat j)+e_i(x)}{a}.
\]
A positive quadratic cost uses \(a^3 Nv\) and the metric norm on the
two indices. On smooth torsion-free links \(\tau=O(a)\); the cost and
its derivative along smooth torsion-free families are \(O(\lambda a^2)\).
At the flat unit frame and constant lapse, the unpenalized first
variation at identity links is a telescoping lattice curl. For link
perturbations \(U_i=\exp(-iasK_i\cdot\sigma/2)\) the rod cost Hessian
at \(s=0\) is at least \(2\lambda a^3\sum_{x,i}|K_i(x)|^2\) in
unit lapse, by the linear map above. The negative curvature Hessian
has magnitude bounded by \(8g a^3\sum_{x,i}|K_i(x)|^2\): for a
four-edge product,
\(|\operatorname{tr}(W''J^\dagger)|\le 2a^2\sum_{\rm edges}|K_i|^2\)
by the product rule, and the averaged squares use each lattice edge
four times. The exact negative square-root energy is convex in its
trace argument, so its second derivative in that argument adds a
nonnegative term. Thus \(\lambda>4g\) suffices for an exact strict
local minimum at identity, including mesh-scale perturbations. This
last constant is a sufficient bound, distinct from the sharp smooth
threshold.

For a lattice lapse \(N(z)\), perturb only
\(U_x=\exp[-ias f(z)\sigma_y/2]\). In the two \(xz\) squares the
derivative at zero of the averaged trace is
\(-a^2\nabla^c_z f\), where \(\nabla^c\) is the centered difference.
Both the torsion and its positive cost vanish at the reference. The
exact total energy derivative is therefore
\[
 -\frac g{\sqrt{1+\eta^2}}\sum_x a^3 f\,\nabla_z^c N .
\]
Taking \(f=\nabla^c_z N\) gives strict descent whenever this difference
is nonzero. In the finite test the derivative per transverse area was
\(-0.400340318\) for penalties \(0,1,100\). This example excludes exact
finite-penalty enforcement for arbitrary local rates. It leaves open
whether another microscopic interaction supplies the required divergence.

Imposing exact rod closure as a kinematic condition does determine the
links locally near a regular smooth coframe. At each vertex the nine
equations involve only the three *outgoing* rotations and the sampled
rods. At constant unit rods their Jacobian with respect to rotation
angles, using the unscaled closure \(a\tau\), is precisely the invertible
map \(K\mapsto t\) above. At other constant nonsingular frames a change
of basis gives the same invertibility. The implicit function theorem
therefore supplies a unique smooth branch of small exactly closing
rotations for sufficiently close neighboring rods. The residual
\(a\tau\) of the sampled Levi-Civita links is \(O(a^2)\), so the
inferred link angles differ from those links by \(O(a^2)\), uniformly
on regular compact test families with bounded derivatives. This is a
first-order approximation to the connection after division by \(a\).
For conformal rods a direct solution of all nine equations, initialized
at identity, gave link-angle errors \(0.001812,0.000458,0.000115,
0.0000288\) at 64, 128, 256 and 512 sites. The kinematic condition
removes the independent link directions in which the energy decreases.
Producing that condition through finite physical dynamics for every
lapse remains open. [Rod Hessian, lapse force and exact closure checks](scripts/tensor_spin_plaquette_vacuum.py)
