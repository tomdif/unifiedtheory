# An interior matter test for a short-bond area measurement

Ultrametrica's finite-graph observable minimizes a weighted edge cut over
assignments of interior vertices consistent with boundary labels. Its
strong-subadditivity result constrains those cut values. The calculation
specifies no ball density matrix and no Hamiltonian whose conserved energy
could be compared with its modular generator. The authors describe this
scope explicitly. [Pinned cut implementation](https://github.com/0thernes/ultrametrica/blob/77f03245d4a4f59f15504b96b4af9c47cb35546a/src/engine/holography.js#L1062-L1112) · [Model limitations](https://github.com/0thernes/ultrametrica/blob/77f03245d4a4f59f15504b96b4af9c47cb35546a/LIMITATIONS.md)

A product of independent short singlets gives a particular microscopic
area measurement. For a prescribed region its entropy is the number of
cut singlets times \(\log 2\). This prescribed-region observable differs
from optimizing a boundary cut over interior vertex assignments. The
following tests keep every local Hilbert space and the region fixed.

## 1. A stationary defect of finite energy

Use a separate spin half for each end of each bond, the singlet product
vacuum \(\Omega\), and the local commuting parent
\(H=\Delta\sum_e(I-P_{s,e})\), \(\Delta>0\). In a ball \(B\) containing
both ends of bond \(e\), the bond factor in the reduced state is the pure
singlet \(P_s\). Prepare the stationary mixture
\((1-p)P_s+pP_t\) on this bond, where \(P_t\) is a fixed orthogonal Bell
triplet projector. One endpoint can realize this mixture by a random
Pauli phase flip. All other bond factors are unchanged. Thus
\[
 \Delta\langle H\rangle=p\Delta,\qquad
 S(\rho_B(p))-S(\rho_B(0))=-(1-p)\log(1-p)-p\log p.
\]
The entropy derivative diverges at zero and
\(D(\rho_B(p)\|\rho_B(0))=+\infty\) for every \(p>0\). A finite weighted
physical-energy derivative cannot account for this variation. This is a
singular tangent at a nonfaithful reference. The finite-dimensional first
law for tangents supported in the reference support continues to hold.

## 2. A faithful reference and two nested balls

Replace each bond by the full-rank SU(2)-invariant stationary state
\(\sigma_r=(1-3r)P_s+rP_{\rm triplets}\), \(0<r<1/4\). Transfer a small
population \(dp\) from its singlet to one triplet on a bond contained in
the ball. Direct evaluation of the ball modular generator gives
\[
 dS_B=\log[(1-3r)/r]dp,\qquad d\langle H\rangle=\Delta dp.
\]
This ratio is exactly the same in all balls containing the bond. The
one-ended marginal on a cut edge is always \(I/2\), for the chosen Bell
triplet even during the perturbation. An isotropic redistribution across
all three triplets also gives the same ratio.

In relativistic units a conformal vacuum ball of radius \(\ell\) has the
physical energy weight \(2\pi(\ell^2-|x|^2)/(2\ell)\). At a central
bond this is \(\pi\ell\); two balls about the same center require two
different answers with the same conserved microscopic energy calibration.
The discrepancy persists for a homogeneous slowly varying perturbation of
all dimers. At finite bond range \(a\ll\ell\), only the internal bonds
contribute entropy variation. Their number at fixed isotropic density is
proportional to volume up to relative boundary error \(O(a/\ell)\).
Thus the ratio to the energy added in the ball tends to the same constant
as before. For a homogeneous conformal source of energy density \(d e\),
the ball instead gives \(8\pi^2\ell^4 d e/15\), or mean weight
\(2\pi\ell/5\) after division by the total added energy. No choice of
fixed \(r,\Delta\) matches two radii. This example tests the faithful
product regularization of the singlet state. A separate gapless matter
vacuum could have a different modular generator. [Conformal ball equilibrium and its hypotheses](https://arxiv.org/abs/1505.04753)

## 3. A support theorem for finite bond dimension

For any finite-dimensional pure tensor-network state admitting a cut
of \(b\) virtual indices of dimension at most \(\chi\) across the region,
\(\operatorname{rank}\rho_B\le\chi^b\) by direct expansion across the
cut. Suppose an interior subset \(I\subset B\) has Hilbert dimension
strictly larger than this bound. For fixed finite bond dimension on a
three-dimensional lattice this holds on large balls with \(I\) the
concentric half-radius ball, since \(b=O(\ell^2)\) versus
\(\log\dim\mathcal H_I=\Theta(\ell^3)\) in lattice units.

Let \(P\) project onto the support of \(\rho_B\). Some single-site unitary
\(U\) supported inside \(I\) must have
\(c=\operatorname{Tr}[(I-P)U\rho_BU^*]>0\). Otherwise every single-site
unitary there would preserve the range of \(P\), hence commute with \(P\).
Since the one-site matrix algebras generate the full interior matrix
algebra this would force \(P=I_{\mathcal H_I}\otimes P'\), of rank at
least \(\dim\mathcal H_I\), a contradiction. For the locally prepared
mixture \(\rho_B(p)=(1-p)\rho_B+pU\rho_B U^*\), finite-dimensional
eigenvalue perturbation gives
\[
 S(\rho_B(p))-S(\rho_B)=-c\,p\log p+O(p).
\]
Indeed the first-order eigenvalues emerging from zero are the eigenvalues
of \((I-P)U\rho_B U^*(I-P)\) restricted to the zero eigenspace, with
sum \(c\). On the positive support the entropy change is \(O(p)\).
A local finite-range parent with bounded interaction terms at that
cutoff has total-energy change at most
\(2p\sum_{Y\ni\mathrm{site}(U)}\|h_Y\|\), which is finite and linear
in \(p\). This theorem concerns unrestricted microscopic perturbations.
It leaves open a uniform infrared limit in which such perturbations are
excluded or their leakage and energy scales are separately controlled.

The dimer examples can serve as a UV area meter. To test an independent
entanglement-equilibrium derivation one must compute, for the actual matter
state and the same physical evolution, its modular response on a specified
class of low-energy preparations for nested balls and for boosted frames.
[Density-matrix and finite-difference checks](scripts/tensor_short_bond_modular_test.py)

## 4. A gapless microscopic matter benchmark

A different local Hamiltonian permits a positive test in the same dimension.
On a cubic torus take the two-band nearest-neighbour hopping model
\(h(k)=\sum_{j=1}^3\sigma_j\sin k_j\), with negative band filled at every
momentum. It has massless Weyl cones, including the lattice doublers. An
antiperiodic boundary in \(x\) and periodic boundaries in \(y,z\) remove
the zero modes. In lattice units the speed at a cone is one. Compute
the vacuum projector \(P_-(k)=(I-h(k)/|\sin k|)/2\), where the denominator
is the Euclidean norm of the three sines. Fourier transform it and restrict
both position indices to the ball \(B\). The vacuum is Gaussian, so its
one-body modular generator is determined entirely by this restriction,
\(k_B=\log(I-C_B)-\log C_B\). [Reduced density matrices from correlations](https://arxiv.org/abs/cond-mat/0212631)

Use the actual normal mode \(p=(\pi/L,0,0)\). Increase its positive-band
occupation and reduce its negative-band occupation at the same infinitesimal
rate. This stationary preparation adds homogeneous energy density
\(2\sin(\pi/L)/L^3\) using the original hopping Hamiltonian. The predicted
entropy derivative from the measured modular spectrum is
\(\operatorname{Tr}(k_B\,d C_B)\), with no radial weight in the input. An
independent entropy finite difference checks this derivative at radius four.
For comparison use the volume-matched radius
\(R_V=(3|B|/(4\pi))^{1/3}\) and the continuum homogeneous-source average
weight \(2\pi R_V/5\). On a \(64^3\) lattice the readings are

| Digital radius | Ball sites | Measured \(dS_B/dE_B\) | Fraction of continuum weight |
| ---: | ---: | ---: | ---: |
| 2 | 33 | 2.0863 | 0.8344 |
| 4 | 257 | 4.7689 | 0.9622 |
| 5 | 515 | 6.0984 | 0.9760 |
| 5.5 | 739 | 6.9649 | 0.9882 |
| 6 | 925 | 7.4580 | 0.9819 |

The computation uses the vacuum correlation eigenvalues directly without
clipping. Digital spheres give nonmonotone shape effects. This evidence
concerns one uniform matter preparation and one inertial slicing of the
specified free model. Deriving a uniform continuum estimate for general
stress perturbations, and inducing actual geometry evolution from this
same state, are further requirements. [Microscopic calculation](scripts/tensor_weyl_ball_modular.py)

Two superpositions of particle modes of momenta \(p,q>0\) on the \(x\)-axis
with opposite relative signs, and corresponding hole modes, isolate a
nonuniform test. The difference of the preparations' native site energies
is proportional to \((\sin p+\sin q)\cos((p-q)x)\). This follows by assigning
half the hopping energy of each link to each endpoint. Dividing the cosine
response by the preceding uniform response removes the common normalization.
For \(z=|q-p|R_V\) the conformal weight gives \(15j_2(z)/z^2\), while a
constant weight on the ball gives \(3j_1(z)/z\). At radius six and
\(q-p=2\pi n/64\), the measured responses at \(n=1,3,5\) are respectively
0.97732, 0.80855, 0.53353 against the conformal 0.97509, 0.79263, 0.50609.

## 5. A scaling theorem for local matter preparations

Consider the same nearest-neighbour Weyl Hamiltonian on the infinite cubic
lattice of spacing \(a\), with the factor \(1/a\) restoring physical speed.
Fix a physical ball \(B\). A fixed smooth spatial probe selects the cone at
zero momentum. Write \(P_a\) for the filled-band projector, \(P_-\) for the
continuum negative Weyl projector and \(C_a,C\) for their compressions to
the digital and continuum ball, respectively. Interpret lattice vectors
as normalized constant functions on their voxels. On \(L^2(\mathbb R^3,
\mathbb C^2)\), extending the embedded operators by zero, one has
\[
 P_a\longrightarrow P_-,\qquad C_a\longrightarrow C=1_BP_-1_B
 \quad\text{strongly}.
\]
Indeed in the isometric Shannon embedding the first operator is the
multiplier \(1_{\rm BZ}(I-\sigma\cdot\sin(ak)/|\sin(ak)|)/2\).
Pointwise almost-everywhere convergence and uniform boundedness give the
first claim there. On smooth functions of compact Fourier support the map
from Shannon to voxel embedding gives the piecewise constant samples of
the function and converges in norm to it. These functions are dense and
the maps are contractions. Their adjoints converge strongly as well,
since the limiting isometry is the identity. This proves the voxel claim.
The indicator of the union of ball voxels converges strongly to \(1_B\) by
the zero volume of the boundary. Multiplying the three bounded factors
proves the compression claim.

On \(L^2(B)\), the limiting compression has no eigenvector at zero or one.
For instance, \(Cf=0\) requires the zero extension of \(f\) to have purely
positive helicity on momentum space. Its Fourier transform is entire
along every straight line because of its bounded spatial support. The
helicity condition holds pointwise away from zero by continuity. On each
ray \(k=tn\), its positive and negative halves demand opposite eigenspaces
of \(\sigma\cdot n\), so both spinor projections vanish identically by
analytic continuation. The other endpoint follows by interchanging the
helicities. For any fixed vector supported in \(B\) cut off the spectrum
of \(C\) near zero and one. The discarded vector norm tends to zero and
the corresponding norms at finite \(a\) are controlled by strong convergence
with continuous cutoff functions. On the middle interval the functions
\(x\mapsto\exp[it\log((1-x)/x)]\) are continuous, uniformly in bounded
modular-time intervals. This proves strong convergence of the *bounded
one-body modular flow* on these probes. Endpoint phases in the extended
finite operators can be assigned arbitrarily.

There is also convergence of the actual entropy first variation for a
class of local physical preparations. Take normalized \(f\in C_c^\infty(B,
\mathbb C^2)\), and let \(f_a\) be its normalized voxel averages. Filter the
global Fermi sea by the bounded positive operator \(\exp(\lambda n_{f_a}/2)\)
and normalize. Here \(n_f=c^\dagger(f)c(f)\) is a local occupation projector.
For sufficiently small \(a\) the mode lies entirely in the ball. With
\(A=|f_a\rangle\langle f_a|\), differentiating the normalized two-point
function and using Wick's rule gives
\[
 C'_a=\tfrac12[(I-C_a)AC_a+C_aA(I-C_a)],\qquad
 \left.\frac{d S_{B,a}}{d\lambda}\right|_0=\langle f_a,g(C_a) f_a\rangle,
 \quad g(x)=x(1-x)\log\frac{1-x}{x}.
\]
The filtered state remains Gaussian. Equivalently its ball density matrix
is the original one acted on from both sides by the invertible local filter
and normalized, so its rank stays fixed. Endpoints in the derivative formula
have value zero. The function \(g\) is bounded and continuous on the entire
closed interval. Consequently the actual derivatives converge to
\(\langle f,g(C)f\rangle\) by continuous functional calculus. Linearity
extends the result to infinitesimal filters generated by finite Hermitian
combinations of such occupation matrices. This argument avoids any
assumption of uniform integrability of the unbounded bare modular logarithm.

Independently measure the lattice hopping energy with the conformal test
weight \(\beta(x)=\pi(R^2-|x|^2)_+/R\). Assigning half the energy of a bond to
each endpoint gives the one-body observable
\(W_a=(M_{\beta,a}h_a+h_a M_{\beta,a})/2\). Its first variation under
the same local filter is
\[
 (\langle d\Gamma(W_a)\rangle)'=
 \operatorname{Re}\langle P_a f_a,W_a(I-P_a)f_a\rangle.
\]
For smooth \(f\), the symmetric finite differences in \(h_a\) on voxel
averages converge in norm to \(hf=-i\sigma\cdot\nabla f\). The spectral
projector commutes with \(h_a\), so both \(h_aP_a f_a\) and
\(h_a(I-P_a)f_a\) converge to the corresponding continuum vectors.
The multiplication operators \(M_{\beta,a}\) are uniformly bounded and
strongly convergent. Splitting the two terms of the symmetrized expression
therefore proves convergence of the native energy response independently.

For the massless Weyl vacuum the continuum ball modular group acts by the
conformal flow. On the time-zero ball its one-body energy generator, with
the above sign convention for the filled band, is
\(k_B=(M_\beta h+hM_\beta)/2\). This last identification uses the continuum
free-field theorem. Its spin term is precisely the derivative of \(\beta\)
in the symmetric ordering. Since \(\beta\) vanishes at the boundary, this
weighted energy form restricts to \(B\) without a surface term.
Thus the two microscopic measurements have equal limits,
\[
 \lim_{a\to0}\left[
     \left.\frac{d S_{B,a}}{d\lambda}\right|_0-
     \left.\frac{d\langle d\Gamma(W_a)\rangle}{d\lambda}\right|_0
                 \right]=0.
\]
Indeed the continuum expression for the second term is
\(\operatorname{Re}\langle Cf,k_B(I-C)f\rangle=\langle f,g(C)f\rangle\).
The total energy of a differentiable pure preparation about its ground state
has zero linear variation. The weighted energy in a subregion need not.
This proves the matter-side first variation for these local filters in the
chosen free vacuum. The positive-energy occupation preparations of §4 probe
a different class. Equality for arbitrary interacting matter, coupled changes
of the geometry and vacuum, and entropy stationarity require their own input.
[Continuum Weyl double-cone modular theorem](https://arxiv.org/abs/2405.07888)

For a fixed-shape smooth packet with compact support at \(r<0.85R\), compute
the entropy derivative by applying a polynomial in the restricted covariance
and the energy derivative by weighting the independent hopping currents. If
\(T_j\) is the Chebyshev polynomial, the expansion of \(g((1-x)/2)\) on
\([-1,1]\) has coefficient \(1/6\) at \(T_1\) and \(-2/[j(j^2-4)]\)
at every odd \(j\ge3\). These follow by multiplying the Fourier series of
\(\log[(1+x)/(1-x)]\) by \((1-x^2)/4\). The error in the normalized mode
expectation after odd degree \(n\) is at most \(1/[2n(n+2)]\) by summing the
absolute tail. At \(n=101\) this is less than \(4.81\times10^{-5}\). The
readings at radii 8 and 20 give respectively (0.0031433, 0.0025075) and
(0.0030083, 0.0028456) for (entropy, weighted energy). Increasing the radius
from 20 to 24 in the same 192-site box slightly increases the discrepancy.
The scaling theorem is for infinite volume and fixed smooth physical modes.
[Local-filter response check](scripts/tensor_weyl_local_filter.py)

## 6. The missing mixed response

A tensor product of the short-bond geometric meter and the free Weyl
Hamiltonian realizes both the curvature calibration of the prescribed
meter and the local matter test, with independent registers and a product
vacuum. Their mixed retarded commutator vanishes at all times. A matter
filter changes every geometric expectation by exactly zero, even after
autonomous evolution, while some smooth filters have nonzero continuum
modular response. Indeed \(g(C)=0\) together with the absence of endpoint
eigenvectors would force \(C=I/2\) on the ball. The off-diagonal part of
the Weyl projector kernel, proportional away from zero to
\(i\sigma\cdot(x-y)/|x-y|^4\), excludes this possibility. Density of
smooth compact modes then gives some \(\langle f,g(C)f\rangle\ne0\).
Independence of the two successful measurements is therefore an explicit
countermodel to deriving entropy stationarity by combining their results.
A candidate interacting parent must predict a mixed matter–geometry
response in the same preparations.
