# A traceful exchange test for a local tensor stiffness model

At leading order in the coupling to conserved matter, a positive
trace-free spatial tensor oscillator and two fast scalar-source channels
reproduce the full massless Einstein exchange on nonzero Fourier modes.
The construction below uses finite-range Hamiltonian terms and derives
the vector constraint coefficients from the tensor divergence. It is a
linear model with chosen couplings and fast-mode limits.

## Why an extra massive scalar wave cannot supply the pressure repulsion

For a Lorentz-invariant positive-norm massive spin-two pole in four
dimensions, its polarization sum between conserved sources gives
\(T:T'-TT'/3\); \(T\) without indices denotes the spacetime trace.
This follows in its rest frame by projecting a symmetric three-dimensional
tensor onto its traceless part. A massless helicity-two pole instead
projects onto traceless tensors of a two-dimensional screen, giving
\(T:T'-TT'/2\). At fixed traceless-source normalization the difference
includes \(TT'/6\), surviving arbitrarily small positive masses. For
static dust the two numerators are \(2\rho\rho'/3\) and \(\rho\rho'/2\).
Additional positive-norm scalar spectral weights can only add to the
massive trace response. This statement assumes ordinary conserved-source
coupling, a Lorentz-invariant linear spectral decomposition and no existing
massless tensor pole of the missing weight. Analytic local counterterms
cannot change the residue. [van Dam and Veltman, original pole comparison](https://doi.org/10.1016/0550-3213(70)90416-5).

There is also a finite Hamiltonian sign test. Coupling a Hermitian
trace port \(fO\) to a passive ground state with excitation energies
\(\Delta_n>0\), its retarded exchange kernel, in the attractive-energy
convention, is
\[
 C(z)-\sum_n {2\Delta_n|\langle n|O|0\rangle|^2\over\Delta_n^2-z^2}.
\]
Here \(C\) is a contact contribution analytic at the wave pole. Thus
adding an independent passive trace oscillator with a real coupling
cannot remove a nonzero helicity-zero wave residue from the original
theory. In the local construction the repulsive pressure is carried
by high-frequency constrained variables. Only two polarizations have the
finite tensor wave pole. The standard vDVZ comparison does not apply to
a sequence that never has a Lorentz-invariant massive spin-two multiplet.

## Exact decomposition fixed by conservation

Take \(c=1\), metric \(\operatorname{diag}(-1,1,1,1)\), and a real
nonzero spatial wavevector \(q\). The same calculation holds with the
lattice wavevector \(\hat q_i=2\sin(k_i h/2)/h\). Use \(q\) for either
choice below. Let \(\rho=T^{00}\), \(j_i=T^{0i}\), \(P=T^{ii}\)
(spatial trace), and let \(\tau\) be the transverse-traceless projection
of \(T^{ij}\). Assume source symmetry and
\(-\omega T^{0\nu}+q_iT^{i\nu}=0\). Put \(D=q^2-\omega^2\);
retarded continuation is understood. Then, for two conserved sources,
\[
 -{T_A:T_B-T_A T_B/2\over D}
 =-{\tau_A:\tau_B\over D}
 +{1\over q^2}\left[
       2j_{A,T}\cdot j_{B,T}+\tfrac32 j_{A,L}\cdot j_{B,L}
      -\tfrac12(\rho_A+P_A)(\rho_B+P_B)+\tfrac12 P_A P_B
            \right].                                           \tag{1}
\]
For complex transitions conjugate all entries of source \(A\). To check
it take \(q\) along \(z\), \(v=\omega/|q|\). Conservation gives
\(j_z=v\rho,\ T^{zA}=v j_A,\ T^{zz}=v^2\rho\) for transverse
indices \(A\). The transverse spatial trace is \(P-v^2\rho\).
Splitting the two-dimensional transverse block into trace and traceless
parts and collecting powers of \(1-v^2\) gives (1). It holds at timelike
as well as spacelike transfer away from the pole. The residue at the
light pole is the TT term for arbitrary conserved traceful sources.

Equivalently, if Lorentz covariance of a single nonanalytic pole is
independently required, its momentum-independent conserved-source
numerator is \(a\,T:T'+b\,TT'\). Matching its measured two-polarization
residue fixes \(b=-a/2\). Equation (1) then specifies which instantaneous
pieces are required to complete it. A local Hamiltonian's free matter
cone alone does not impose this condition on its interacting response.

## One trace-free tensor supplies the waves and the momentum constraint

Let \(Q_{ij},E_{ij}\) be a real symmetric traceless canonical tensor pair
with the Frobenius inner product and choose \(B E=\partial_j E_{ij}\).
The positive free Hamiltonian and real source terms are
\[
 H_{\rm ten}=\tfrac12\big(\|E\|^2+
          \Lambda\|BE-\lambda j\|^2+\|\nabla Q\|^2+
                         K\|BQ\|^2\big)+\lambda (Q,T^{ij}).
\]
One can place all diagonal components at lattice sites, each off-diagonal
pair at its plaquette center and the divergence at link centers. Then
local forward/backward differences have symbol \(i\hat q\) in their own
centered Fourier bases, and the trace constraint is on-site.
The adjoint of \(B\) uses the symmetric traceless projection of
\(-\partial_i j_j\), so
\[
 BB^\dagger={q^2\over2}I+{qq^T\over6},\qquad
 (BB^\dagger)^{-1}={2\Pi_T+(3/2)\Pi_L\over q^2}.
\]
Thus the relative momentum-channel weights in (1) follow from the
three-dimensional trace-free tensor alone.

For a nonzero mode the two-dimensional kernel of \(B\) has exact
frequency \(|q|\) and source \(\lambda\tau\) at every finite stiffness.
For each complementary singular value \(\sqrt b\), with
\(b=q^2/2,q^2/2,2q^2/3\), the canonical momentum and coordinate
stiffnesses are \(k_E=1+\Lambda b,\ k_Q=q^2+K b\).
Its frequency is \(\sqrt{k_E k_Q}\). The Schur complement of the
canonical frequency block
\[
 \begin{pmatrix}k_Q&-i\omega\\i\omega&k_E\end{pmatrix}
\]
gives, after the direct \(\Lambda j^2\) term, a vector kernel
\((1-\omega^2/k_Q)/(b+(1-\omega^2/k_Q)/\Lambda)\), apart from the
common \(\lambda^2\). It tends to \(1/b\). The complementary
stress-stress and stress-current terms vanish as \(K\to\infty\)
at fixed nonzero \(q,\omega\). This computes the tree-level quantum
exchange too: the oscillators are Gaussian, and the two time orderings
use exactly this canonical propagator between the external matter
transitions. The local matter densities need not commute.

For the remaining scalar parts add two independent components:

* A real fast scalar with Hamiltonian
  \((C^2\|\pi\|^2+\|\nabla\phi\|^2)/2+
  \lambda(\phi,\rho+P)/\sqrt2\) contributes
  \(-\lambda^2(\rho+P)^2/[2(q^2-\omega^2/C^2)]\) as a bilinear
  exchange between sources.
* A canonical link pair with Hamiltonian
  \((\|E_s\|^2+\Lambda\|\operatorname{div}E_s-\lambda P/\sqrt2\|^2+
  \Omega^2\|A_s\|^2)/2\) contributes
  \(\lambda^2P^2(1-\omega^2/\Omega^2)/
  [2(q^2+(1-\omega^2/\Omega^2)/\Lambda)]\).

The latter finite-strength contact and virtual mode generate a positive
elliptic pressure term when \(\Omega,\Lambda\to\infty\). Its propagating
pole does not remain at the tensor frequency. Neither scalar coupling
has a negative kinetic energy. The weights of these two ports are model
choices calibrated by (1). The displayed source-linear Hamiltonians
define Gaussian probe exchange in external sources; with unbounded
dynamical matter a lower bound on the full interacting Hamiltonian
also requires controlling large source amplitudes. Free mediator
positivity is sufficient for the order-\(\lambda^2\) calculation.

For the massive Klein–Gordon matter below there is a local semibounded
large-field completion at fixed lattice cutoff. In each independent
coordinate port replace \(\lambda Q\) by \(a\tanh(\lambda Q/a)\),
and likewise for the fast scalar. Place the real bounded coefficient
next to its local Hermitian matter stress. Each matter stress is a
finite linear combination of symmetrized products of canonical field
coordinates, momenta and finite spatial differences. A bounded
coefficient on the mediator factor commutes with these variables, so
Cauchy–Schwarz bounds each product form by \(a\) times the sum of the
two matter squares with its fixed numerical weight. At \(M>0\) the
massive lattice matter Hamiltonian controls all these squares, and
bounded coordination controls the sum of overlaps. This gives a
relative form bound \(a\,C(h,M)\) plus an extensive normal-ordering
constant, with \(C\) independent of the number of sites. Choose the
height \(a\) small enough to absorb, for instance, half the free
matter form. The divergence penalties remain positive squares; their
sums can be defined by their closed graph forms (or Friedrichs
extension of the semibounded finite-lattice operator on the common
Schwartz core). Fix the spatial zero modes as above. This yields a
semibounded dynamical model with bounded coordinate couplings.
The replacement has identical first derivative and zero second
derivative at \(\lambda=0\) on oscillator test vectors, so it preserves
the two-source tree calculation. This choice supplies no nonperturbative
continuum statement at finite coupling.

For \(|\omega|\le v|q|\), \(q_{\min}\le|q|\le q_{\max}\), the absolute
error in the non-TT exchange multiplied by \(q^2\) is bounded by a
constant, depending on \(v\) and the source norms, times
\[
 K^{-1}+C^{-2}+q_{\max}^2/\Omega^2+1/(\Lambda q_{\min}^2).
\]
Indeed \(b\asymp q^2\); the mixed canonical inverse entry contributes
at most \(O_v(1/(Kq^2))\) once \(\Lambda q^2\) is large. The other
bounds follow directly from the displayed scalar fractions and tensor
block. The TT pole and its residue are already exact, with the other
finite poles outside this band for sufficiently large parameters.
At growing box size one needs \(\Lambda q_{\min}^2\to\infty\) for this
uniform estimate. The homogeneous mode is excluded or fixed separately.
The elliptic terms are instantaneous individually; their sum obeys
(1) on conserved sources. This is a limit with a preferred-time local
regulator whose fast modes decouple, not an exact nonlinear
diffeomorphism symmetry.

## A necessary infrared stiffness bound from static traceful pressure

For a passive finite-volume ground \(\Psi\) at zero external source,
use the unperturbed state as a trial vector for both signs of a real
source amplitude \(s\). If the Hamiltonian has a quadratic contact,
the centered upper second difference of its ground energy satisfies
\[
 \limsup_{s\to0}
 {E(s)+E(-s)-2E(0)\over s^2}
 \ \le\ \langle\Psi,H''(0)\Psi\rangle .
\]
This requires the stated trial form expansion but no spectral gap
or Gaussian approximation. A uniformly bounded fixed-range spatial
contact gives a volume-independent upper bound on the right-hand
side for unit-normalized source profiles: apply Cauchy–Schwarz to the
finite set of shifts of the normalized profile. The source Hilbert
space and the available trial state must remain the same as \(s\)
varies.

Take a static real Fourier profile with \(q\) along \(x\),
\(T^{00}=\rho,\ T^{xx}=0,\ T^{yy}=T^{zz}=-\rho/2,\ j=0\).
It is conserved and has \(\tau=0,\ P=-\rho\). Equation (1) gives
the *positive* self-kernel \(\|\rho\|^2/(2q^2)\). Thus if the exchange
is to agree uniformly down to the smallest box momentum, the contact
upper bound must grow at least as \(q_{\min}^{-2}\), up to the common
coupling and choice of source norm. This necessity applies to static
ground responses to this class of independent conserved stress probes.
For the explicit model its pressure-electric contact grows with
\(\Lambda\). With fixed \(\Lambda\) the repulsive electric contribution
is at most \(\Lambda\|\rho\|^2/2\) and its ratio to the target tends to
zero as \(q\to0\); the residual coordinate exchange is nonpositive.
In fact the spatial STF part of this source is purely longitudinal with
squared norm \(\|\rho\|^2/6\). Its coordinate stiffness is
\(q^2(1+2K/3)\). Division of the total static response by the Einstein
target gives the exact ratio
\[
 \frac{\Lambda q^2}{1+\Lambda q^2}-\frac{1}{3+2K}.
\]
The relative deficit is a sum of positive terms. Thus
\(\Lambda q_{\min}^2\to\infty\) and \(K\to\infty\) are separately
necessary for this source. An exactly source-dependent
gauge sector, a prescribed nonlocal contact or a different measurement
can invalidate the trial-state premise. In particular this is not a
general impossibility theorem for an arbitrary quantum theory of gravity.

## Actual traceful matter transitions

A nearest-neighbor free complex Klein–Gordon lattice with continuum
time supplies independent traceful test states. Its one-particle energy
is \(E_k^2=M^2+\sum_i[2\sin(k_i h/2)/h]^2\). For \(k'=k+K\),
\(\omega=E_{k'}-E_k\) define
\[
 b^0=(E_{k'}+E_k)/2,\qquad
 b^i=\sin[(k_i'+k_i)h/2]/h,\qquad
 T^{\mu\nu}={b^\mu b^\nu\over\sqrt{E_k E_{k'}}}.
\]
The trigonometric difference of the two squared energies gives
\(\omega b^0=\hat q_i b^i\) exactly with \(\hat q_i=2\sin(K_i h/2)/h\).
This is a symmetric conserved vertex with a generally nonzero trace;
it agrees with the energy and central momentum charges at zero transfer.
It is a local choice of composite stress. To see this, take twice
the normal-ordered relative-coordinate bilinear
\(:\phi^\dagger(X-r/2,t-s/2)\phi(X+r/2,t+s/2):\).
Each factor \(b^0\) is obtained by \(i\partial_s\) in its one-particle
matrix element, and \(b^i\) by the centered difference in \(r\)
at offsets \(\pm h e_i\) divided by \(2ih\). Apply two such operations
at zero relative coordinates, choosing \(X\) on the appropriate site,
link or plaquette. Second time derivatives reduce by the local matter
equation. Thus no transfer-dependent projector or supplied pressure
expectation is required to construct this vertex.

For mass .71, spacing .43 and two distinct massive matter transitions
with the same transfer \(\omega=.4732055\), the measured source trace
is \(-.5177412\). Direct inversion of the full ten-dimensional tensor
phase-space block and the two scalar responses gives exchanges
\(-2.016043,-1.905685,-1.872504,-1.860702,-1.857312,-1.856124\)
as \(\Lambda=K=C^2=\Omega^2\) goes from 30 to 10,000. The target
is \(-1.855614\). A second discriminant is static isotropic pressure
on the two-dimensional screen, \(T^{AB}=\delta^{AB}\), all remaining
components zero. The Einstein exchange vanishes, while the
Lorentz-invariant massive-polarization limit is \(-1.296330\) at
the tested momentum. The finite-stiffness response goes from
\(-.298457\) to \(-.000317\) as stiffness increases from 30 to 30,000.
Static dust already gives its target \(-.972247\) at stiffness 30.
Sixty additional complex conserved-source pairs give a maximum error
of \(4.6\times10^{-13}\) in (1).
[Finite Hamiltonian checks](scripts/tensor_traceful_stiffness.py).

## A spin-two chain with the measured shear spectrum

The positive shear bath in the [four-spin note](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md)
fixes a quadratic response per polarization. Its finite spectral data can
also be realized by local four-dimensional spin-two fields with matter on
one site. This construction determines the trace exchanged by the massive
modes and exposes a cutoff dependence in the endpoint coupling.

Take distinct positive nodes \(s_i\) and weights \(w_i>0\). Write
\(F_n(z)=\sum_i w_i/(z+s_i)\), \(G_n(z)=1/[zF_n(z)]\), \(W=\sum_iw_i\).
For \(n\) nodes, \(G_n(z)=c+\sum_{\alpha=0}^{n-1}r_\alpha/(z+\lambda_\alpha)\).
Here \(c=1/W\), \(\lambda_0=0\), \(r_0=1/F_n(0)\), and each interval between
successive nodes contains exactly one \(\lambda_\alpha>0\). Indeed
\(F_n(-\lambda)\) increases between its simple poles. Each massive residue is
\(r_\alpha=[\lambda_\alpha\sum_iw_i/(s_i-\lambda_\alpha)^2]^{-1}>0\).
The coefficient at large \(z\) gives \(R=\sum r_\alpha=\sum w_i s_i/W^2\).

Tridiagonalize \(\operatorname{diag}(\lambda_\alpha)\) starting at the
unit vector \((\sqrt{r_\alpha/R})_\alpha\), with the successive signs
chosen to give negative off-diagonals in the resulting Jacobi matrix
\(J\). The starting vector is cyclic by distinctness and positive weights,
so every adjacent coupling is nonzero. The lowest eigenvector \(u\) of
\(J\) can be chosen strictly positive by Perron–Frobenius applied to a
large scalar minus \(J\). Set
\[
 M_j=\frac{u_j}{u_0\sqrt R},\qquad
 k_j=-M_jM_{j+1}J_{j,j+1}>0 .
\]
With \(M=\operatorname{diag}(M_j)\), \(MJM\) annihilates the constant
vector and is the path Laplacian with edge weights \(k_j\). Thus an
ordinary linearized Einstein kinetic term of weight \(M_j^2\) at each
site and Fierz–Pauli mass terms on adjacent differences yield precisely
this mass matrix in canonical variables. The quadratic mass form on a
difference \(d_{\mu\nu}\) is proportional to
\(d_{\mu\nu}d^{\mu\nu}-(d^\mu{}_\mu)^2\), with the usual positive-mass
Lorentzian action sign. The constrained free system has one massless
helicity-two field and \(n-1\) massive spin-two fields, each with five
physical polarizations. Its physical linear modes have positive energy.
A conserved source coupled to the first metric reads
\[
 \big[(zM^2+MJM)^{-1}\big]_{00}=G_n(z)-c,\qquad
 \sum_j M_j^2=F_n(0),\quad M_0^2=\frac{W^2}{\sum w_i s_i}.
\]
The remaining constant in \(G_n\) is a source contact at finite
quadrature; matching the whole shear response requires including that
contact explicitly. For the continuum bath below it vanishes.

The massive and massless numerators for conserved sources are different.
With \(G_m(z)=\sum_{\alpha>0}r_\alpha/(z+\lambda_\alpha)\), the chain
exchange is
\[
 \frac{r_0}{z}\big(T:T'-TT'/2\big)
   +G_m(z)\big(T:T'-TT'/3\big).
\]
Relative to assigning the Einstein numerator to the entire dynamical
shear propagator this adds \(G_m(z)TT'/6\). It is analytic near the
origin for the gapped massive spectrum, and changes the trace residue
at every massive pole. A scalar contact cannot change those residues.

One nonlinear completion on the regular Minkowski branch uses positive
Einstein kinetic actions and the Hassan–Rosen pair potential on each
edge of the tree, with matter minimally coupled to its endpoint metric.
For example use terms proportional to
\(\sqrt{-g_j}[e_2(K_j)+\alpha_j e_3(K_j)]\),
\(K_j=I-\sqrt{g_j^{-1}g_{j+1}}\), where \(e_i\) are elementary symmetric
polynomials. At coincident metrics both terms and their first variations
vanish; the \(e_2\) normalization fixes \(k_j\). The tree interaction is
chosen to retain the constraints removing the extra Boulware–Deser
degree of freedom. A claim of nonperturbative stability on all
backgrounds would require additional analysis. [Hassan and Rosen](https://arxiv.org/abs/1109.3515)
· [Tree and cycle constraint analysis](https://arxiv.org/abs/1410.7774).

Let \(O_{j\alpha}\) be the canonical normal modes and
\(M_{\rm eff}^2=\sum_j M_j^2\). Since \(O_{j0}=M_j/M_{\rm eff}\),
the common Einstein derivative cubic has spectral coefficients
\[
 g_{\alpha\beta\gamma}=
 \sum_j O_{j\alpha}O_{j\beta}O_{j\gamma}/M_j,\qquad
 g_{0\alpha\beta}=\delta_{\alpha\beta}/M_{\rm eff}.
\]
This fixes the diagonal massless self-coupling and the kinetic coupling
of one massless mode to each massive pair. All mass terms vanish for
common metrics. The measured shear spectrum still leaves independent
massive cubic couplings. For example on an edge set
\(g_j^{-1}g_{j+1}=I+t\,\mathrm{diag}(0,1,1,-2)\); then
\(e_3(K_j)=t^3/4+O(t^4)\). Varying \(\alpha_j\) changes this local
cubic while preserving the entire linear spectrum and source response.
The Einstein kinetic actions and choice of nonlinear mass potential are
inputs. The vacuum shear measurement alone does not derive them.

For the reported continuum bath,
\(d\mu(s)=\delta\rho_2(\sqrt{s})ds/(2s)\sim A\,ds/s\),
\(A=d^2/(64\pi^2)>0\), where \(d\) is its mass-squared splitting.
After truncation at \(S\gg s_0\), take the quadrature fine enough to
resolve the zeroth and first moments. Then
\[
 M_0^2\sim A\frac{\log^2(S/s_0)}{S}\ \longrightarrow 0,\qquad
 M_{\rm eff}^2\longrightarrow F_2(0)>0 .
\]
For an endpoint source the fraction of the total canonical residue
carried by the massless field is \(M_0^2/M_{\rm eff}^2\). The kinetic
cubic also obeys
\(\sum_{\alpha\beta\gamma}g_{\alpha\beta\gamma}^2=\sum_j M_j^{-2}
\ge M_0^{-2}\). Consequently this canonical chain loses a uniform
bound on its endpoint coupling as the cutoff is removed, even though its
fixed-momentum infrared response can converge. This calculation does
not determine the scattering cutoff of the surviving low-energy
massless field.

A six-site chain reconstructed from the actual positive shear density
reproduced the endpoint kernel to \(1.9\times10^{-14}\) relative error
over twenty Euclidean momenta. The cubic check gave the independent
edge coefficient \(0.250000001\) and a largest two-massless,
one-massive kinetic coefficient below \(8\times10^{-13}\).
[Spectral, trace and cubic checks](scripts/tensor_shear_multimetric_chain.py)
