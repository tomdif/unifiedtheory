# Signed curvature from native spin exchange

The hopping seed admits a preparation whose Schrödinger Hamiltonian gives
the negative conformal-gradient energy. It uses the fully occupied
one-polarization sector and an anisotropic scaling of its two coherent
quadratures. The unsqueezed preparation fails a second-time-derivative test
on the flat Einstein vacuum. A separate construction gives the curvature
Hamiltonian on an independent slow clock register when local amplitude
comparisons are included.
[Microscopic seed, Eq. (7)](MICROSCOPIC_SPIN_TWO_SEED.md) ·
[Volume force and canonical variables, §190](TENSOR_PACKET_SELF_GRAVITY.md)

## Exact sign of the one-hole Hamiltonian

Fix a normalized quintet direction \(E\). The two states
\(|0\rangle=|\Omega\rangle,\ |1\rangle=|\chi_E\rangle\) at each site
give an exact invariant Hilbert space of the spin seed, since hopping
preserves flavor. Write \(b=|0\rangle\langle1|\). For a real symmetric
hopping matrix \(K\), the restriction is
\[
 {\cal B}(K)=\sum_{xy}K_{xy}b_x^\dagger b_y .
\]
The original kernel is \(K=\mu I+gL\) with positive nearest-neighbor
Laplacian \(L\). The following identity also allows site detunings and
arbitrary real edge strengths on a bipartite graph.

Let \(s_x=\pm1\) alternate across the edges. The spin flip with staggered
phase sends \(b_x\) to \(s_x b_x^\dagger\).
Each diagonal \(n_x\) becomes \(1-n_x\); each off-diagonal hopping pair
changes sign because different-site spins commute. Thus on **all**
occupations of the chosen flavor,
\[
 U^\dagger {\cal B}(K)U=(\operatorname{tr}K)I-{\cal B}(K).        \tag{1}
\]
The completely filled state \(F\) is an exact eigenstate with energy
\(\operatorname{tr}K\). In the basis
\(|x\rangle_h=s_x b_x|F\rangle\), the one-hole block relative to this
energy is exactly \(-K\). A coherent comparison with \(F\) removes
the same scalar for every component, including for varying pulse times.
Thus the sign is a property of an invariant microscopic band. Its
reference is an occupied eigenstate of the seed. The whole filled
quintet sector has degeneracy \(5^{|X|}\) because motion into another
occupied site is blocked. Isolation against arbitrary flavor-changing
perturbations would require another mechanism.

For an arbitrary real lapse \(N\), take the local Hermitian density
whose smearing gives \(K_N=(N K+K N)/2\), with diagonal \(N\).
This amounts to weighting an onsite frequency by \(N_x\) and an
off-diagonal hopping by the average of its endpoint readings. Equation
(1) holds at each instant, including through any finite sequence of
noncommuting lapse pulses. With one flavor ground energy subtracted
the native signed matrix yields
\(-\langle r,K_N r\rangle/\alpha=-\sum_xN_x r_x(Kr)_x/\alpha\)
on a real envelope \(r\), using the chosen energy unit \(\alpha>0\).
The pure Laplacian is obtained at \(\mu=0\), or by coherently removing
the onsite gap with the same local timing. A fixed positive gap that
is left in the generator contributes a local potential.

The local timing prescription matters. If positive bond energies
\(J_{xy}(b_x-b_y)^\dagger(b_x-b_y)\) are instead multiplied whole by
the endpoint average, the particle Laplacian becomes
\(L_{\rm bond}[N]=\{N,L\}/2-\operatorname{diag}(LN)/2\).
This follows by taking the row sums. The hole generator therefore
contains an extra \(+\operatorname{diag}(LN)/2\) in exchange units.
For smooth nonconstant \(N\) this contributes at the same derivative
order as curvature. At constant lapse the two experiments coincide.
A scalar staggering on an odd cycle is impossible because the product
of the required bond signs on the loop is minus one. The bipartite
double cover preserves the positive hopping, and restricting its
ordinary one-particle block to equal amplitudes on the two sheets
recovers \(K\). Applying (1) there realizes the signed branch at the
cost of a second sheet. General curved sampling still needs a kernel
with continuum limit \(-\bar\Delta+\bar R/8\), as in §149 or §181.

## A joint time and spatial limit for the curvature flow

Let \(h=1/L\) be the order of the macroscopic spatial mesh, use its
normalized volume inner product, and write \(D_{N,h}=h^{-2}K_N\) for a
dimensionless Laplace stencil. The argument applies to smooth real
spatial volume weights using their natural inner product. Prepare the
filled-reference and one-hole superposition
\[
  \frac{|F\rangle+\epsilon h^{d/2}\sum_x z_x|x\rangle_h}
       {(1+\epsilon^2\|z\|_h^2)^{1/2}},\qquad z=r+i\delta p,\quad r>0 .
\]
Here \(d\) is spatial dimension. Each component coherence with \(F\)
is accessible from a local spin flip and the common filled probability.
Its phase relative to \(F\) fixes the origin of the two quadratures.
On bounded smooth envelopes the Berry one-form divided by
\(2\epsilon^2\delta\) tends to \(\int p\,dr\) up to an exact differential.
This follows by evaluating \(i\langle\Psi,d\Psi\rangle\); its
normalization multiplies the result by
\((1+\epsilon^2\|z\|_h^2)^{-1}\). Independent copies can resolve
the small imaginary reading, for instance with copy number \(M\)
satisfying \(M\epsilon^2h^d\delta^2\to\infty\) for mean-square accuracy
at each site.

Set microscopic duration \(\tau=(2/\alpha)\delta h^{-2}t\), with the
basic hopping included in \(K\). The exact relative Schrödinger equation
in the macroscopic clock is \(\dot z=i(2/\alpha)\delta D_{N,h}z\).
Consequently the real coordinates have canonical Hamiltonian
\[
 H_{\delta,h}[N]=-\alpha^{-1}
 \big(\langle r,D_{N,h}r\rangle_h+
              \delta^2\langle p,D_{N,h}p\rangle_h\big).
                                                                  \tag{2}
\]
This also follows by multiplying the native relative energy by the
time-rescaling factor and dividing by the Berry normalization. The
equations for the component ratios are exact even at finite \(\epsilon\).
Their limiting symplectic normalization uses the dilute coherence.
Three independently prepared copies give mean triple vacancy density
proportional to \(|z|^6\). After dividing by the known preparation
factor it tends to \(V=r^6\). With \(T=-p/(6r^5)\), \(p\,dr=-T\,dV\)
and hence \(p\,dr\) agrees with \(V\,dT\) up to an exact differential.

For smooth \(r_0,p_0,N\), let \(D_N=\{N,L_{\bar q}\}/2\) be the
continuum operator, assume the stencil has second-order truncation
error on the smooth functions below, and use periodic boundary
conditions. The solution of the proposed curvature flow is
\[
 r(t)=r_0,\qquad p(t)=p_0+(2/\alpha)\int_0^t D_{N(s)} r_0\,ds .
\]
Insert the sampled \(r_0+i\delta p(t)\) in the exact lattice equation.
The residual has norm at most
\[
 (2/\alpha)\big(\delta\|(D_Nr_0)_h-D_{N,h}(r_0)_h\|_h
                      +\delta^2\|D_{N,h}p_h(t)\|_h\big)
       \le C(\delta h^2+\delta^2)
\]
on each closed bounded time interval with bounded needed derivatives.
Unitarity and Duhamel's formula imply a position error
\(O(\delta h^2+\delta^2)\) and canonical momentum error \(O(h^2+\delta)\)
through the whole interval. The argument permits smooth time dependence
and finitely many jumps in the lapse. It requires no truncation of
the spectrum in the exact evolution. Taking \(\delta=h\) gives a
microscopic observation time of order one box crossing.
For two noncommuting lapse pulses, including one changing sign, the
32- to 256-site test gave rms position error \(0.0455\) to \(0.000962\)
and momentum error \(0.148\) to \(0.00327\).

This is the signed curvature part as a time-evolution generator on
the measured pair. A vacuum in the low-occupation singlet sector,
a spatially varying reference metric, the trace and shear kinetic
terms, and their clock normalizations impose additional requirements.

## Failure of the unsqueezed Einstein time evolution

Using the full unsqueezed complex envelope gives a concrete check on
the flat constraint surface. For this check normalize the envelope
Hamiltonian as \(-z^\dagger K_N z/\alpha\), with the usual complex
canonical form \(i(z^\dagger dz-dz^\dagger z)/2\). Put
\(\rho=|z|^2\), \(V=\rho^3\), \(T=-\arg z/(3\rho^2)\).
The one-form is \(-\rho\,d\arg z\) up to normalization conventions and
is equivalent to \(V\,dT\). Start at \(z=1\), flat reference metric,
zero shape momentum and \(T=0\). On a periodic graph with \(K=L\)
these are Minkowski initial data. Exact differentiation for a fixed
but spatially varying \(N\) gives
\[
 \dot V=0,\quad \dot T=-(LN)/(6\alpha),\quad
 \ddot V_{\rm hole}=6\big[(K_N1)^2-K_N^2 1\big]/\alpha^2 .
\]
The first two rates agree with §190. Its full ADM trace term also
implies \(\dot V=6\alpha N V T\), so
\(\ddot V_{\rm ADM}=-N L N\) at this initial state (zero shift).
For \(N=1+\eta \cos kx\) with Laplace symbol \(\lambda(k)\), the
linear response of the native acceleration is
\(-3\eta\lambda(k)^2\cos kx/\alpha^2\), while ADM gives
\(-\eta\lambda(k)\cos kx\). This discrepancy survives changes of
the overall time unit at two wavelengths. It is present with flat
on-shell initial data and a prescribed lapse, before questions
of large curvature or excited matter arise.

More generally the one-hole Hamiltonian is invariant under a common
complex phase rotation. If the volume is any monotone \(V=f(\rho)\),
the conjugate \(T\) is \(-\arg z/f'(\rho)\) plus a function of \(\rho\).
At uniform density the symmetry translates \(T\) uniformly; the
homogeneous \(-3\alpha VT^2\) term fails this test. Squeezing in
(2) yields the desired curvature flow while leaving the independent
trace kinetic energy to be generated elsewhere.

## Conditional transfer to an independent slow register

There is another exact finite-graph experiment when a separate slow
register is available. Let \(r_x\) be commuting bounded real local
amplitude observables and include a bounded slow Hamiltonian \(H_s\)
that can fail to commute with them. Penalize
\[
 d_x^\dagger d_x,\qquad
 d_x=\langle0|_x-\epsilon s_x r_x\langle1|_x .
\]
The local kernel has spin \((|1\rangle+\epsilon s_xr_x|0\rangle)/
\sqrt{1+\epsilon^2r_x^2}\) at each spectral value of \(r_x\).
Write \(J_\epsilon\) for the isometry attaching all these states.
The common tensor-product kernel is separated by a gap at least one.
With these additional positive comparisons set
\[
 H=\Delta\sum_xd_x^\dagger d_x+
 \frac{{\cal B}(K_N)-\operatorname{tr}(K_N)}{\alpha\epsilon^2}
 +H_s .
\]
The comparison is independent of the lapse. Compression of the
exchange gives diagonal amplitudes \(r_x^2/(1+\epsilon^2r_x^2)\)
and off-diagonal products of \(r_x/(1+\epsilon^2r_x^2)\), with the
sign (1). The compressed \(H_s\) converges in norm to \(H_s\) at fixed
cutoffs since \(J_\epsilon=J_0+O(\epsilon)\). The coupling from this
kernel to its complement is \(O(1/\epsilon)\); the unscaled relative
native exchange annihilates the filled product. The complementary
block is bounded below by \(\Delta-O(\epsilon^{-2})\).
For \(\Delta\epsilon^2\to\infty\) the Schur complement therefore differs
from the compression by \(O(1/(\Delta\epsilon^2))\) at bounded energy.
Graph rotation or the normal block equation gives an isometry correction
\(O(1/(\Delta\epsilon))\). The low-band eigenvalues and its evolution on
bounded time intervals converge to those of
\(H_s-\alpha^{-1}\sum r_x(K_N)_{xy}r_y\). Finite sequences of
lapse pulses share the same limiting identification of the register.

There is a distinct prediction at finite gain ratio. Set
\(\Delta=c/\epsilon^2\) with \(c>\|D\|\), \(D=K_N/\alpha\).
At \(\epsilon=0\) the scaled complementary block on \(m\) holes is
bounded below by \(m(c-\|D\|)\), by compression of the tensor sum of
one-hole Hamiltonians. The scaled order-\(\epsilon\) term maps the
filled state exclusively into one hole with column \(-c r\). The
scaled direct order-\(\epsilon^2\) term is \(H_s+c\sum r_x^2\).
The second-order Schur complement thus gives
\[
 H_{\rm eff}=H_s-\sum_{xy}r_x[D(I-D/c)^{-1}]_{xy}r_y.
\]
This retains the full dependence on the applied lapse and isolates
the effect of finite clamp strength. The three-site experiment with
a noncommuting slow qubit checks eigenvalues and coherent evolution in
the complete 16-dimensional slow-plus-active-spin space. At
\(\epsilon=0.025\) the state error was \(0.00141\) for
\(\Delta=\epsilon^{-4}\) and \(0.0202\) for the finite ratio \(c=3.2\).
The meridian comparison is an added interaction. Equation (2)
instead obtains its curvature flow from an occupied native band
and a resolved pair of quadratures.
[Executable experiments](scripts/tensor_native_exchange_generator.py)


## Coupling holes to a Regge hinge measurement

There is a direct obstruction for arbitrary geometry-dependent changes
of the positive ungauged exchange bonds of the original seed. Their
one-particle matrix is a graph Laplacian \(L(\ell)\), with
\(L(\ell)1=0\) for every assignment of the lengths \(\ell\). Consequently
the whole signed potential at \(r=1\) vanishes for every geometry and
every lapse, and so do all its derivatives in the lengths. The same
row identity survives eliminating interior vertices by harmonic
extension, since the constant function is its own harmonic extension.
An intrinsic Regge spatial potential at \(r=1\) can have either sign.
Giving the kernel an independently measured diagonal row defect is
necessary for this encoding.

One can obtain such a defect with directional spin comparisons on a
general nondegenerate tetrahedral mesh. The underlying convex-geometric
quantity is the width of the tetrahedron projected on a direction.
The connection below to an onsite quantum energy is an additional
construction. [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)

Use a reference Euclidean tetrahedron with vertices \(v_i\) and a
unit direction \(u\). In each of two independent tetrahedra of native
cells choose the one-quintet sector of a common flavor. Let \(a_i=u\cdot v_i\)
and \(p_i^\pm=e^{\pm s a_i}/\sum_j e^{\pm s a_j}\). For either sign
include one positive hopping comparison for each of the six pairs,
annihilating \(\sqrt{p_i}|i\rangle+\sqrt{p_j}|j\rangle\) on that pair.
Explicitly the pair form is
\[
        \frac{|\sqrt{p_i}\,w_j-\sqrt{p_j}\,w_i|^2}{p_i+p_j}.
\]
Its microscopic coefficients depend only on the projected difference
\(a_j-a_i\). No normalization sum or extremum is needed in a bond.
The common unit ground vector is \(\sqrt p\). The first gap is at least
one for all nondegenerate or degenerate projections and all \(s\):
\[
 \sum_{i<j}\frac{|\sqrt{p_i}\,w_j-\sqrt{p_j}\,w_i|^2}{p_i+p_j}
       \ \geq\ \sum_{i<j}|\sqrt{p_i}\,w_j-\sqrt{p_j}\,w_i|^2
       =\|w\|^2-|\langle\sqrt p,w\rangle|^2.
\]
Thus the fast ground energy is exactly zero for every shape.
Unweighted difference bonds and unitary phase redefinitions
of those bonds preserve uniform probabilities in the corresponding
ground state. The real directional amplitude biases above are an
added interaction with a different measured response.

For local descriptor \(m_{ij}\), fix the real symmetric infinitesimal
strain \(E\) by
\((v_j-v_i)^T E(v_j-v_i)=m_{ij}\ell_{ij}^2\) on the six edges.
This is a nonsingular six-dimensional linear system on a nondegenerate
tetrahedron, as seen by using its three edges from vertex zero as a
basis and polarization for the other three. Drive the onsite
occupation frequencies by
\[
 O_u[m]=2\sum_i (u\cdot E v_i)(n_i^+-n_i^-).
\]
The difference cancels translations of the vertex origin. Its exact
compression in the separated ground line is the directional derivative
of \((2/s)\log[(\sum_i e^{s a_i})(\sum_i e^{-s a_i})]\) under the strain.
As \(s\to\infty\), the uniform angular average tends to the derivative
of \(W=2\mathbb E_u(\max_i a_i-\min_i a_i)\).
There is a quantitative error bound at finite \(s\). For the maximum
at \(i\), the weight of a competitor \(j\) is bounded by
\(e^{-s|u\cdot(v_i-v_j)|}\), and the derivative difference by
\(\|E\|\ell_{ij}\). Averaging the exponential gives
\((1-e^{-s\ell_{ij}})/(s\ell_{ij})\) because the axial direction cosine
is uniform on \([-1,1]\). Summing over six unordered pairs for each
of the two extrema and including the factor two gives error at most
\(24\|E\|/s\). Angular quadrature converges at fixed \(s\).

For the tetrahedral width formula \(W=(2\pi)^{-1}\sum_e
\ell_e(\pi-\theta_e)\), the Euclidean Schläfli identity
\(\sum_e\ell_e\,d\theta_e=0\) leaves
\(D W[m]=(2\pi)^{-1}\sum_e m_e\ell_e(\pi-\theta_e)\).
Let \(\nu_e\) be the valence of an interior edge on a closed spatial
mesh. Combining tetrahedron readings with the reference
\((\nu_e/2-1)m_e\ell_e\) gives
\[
 2\pi\left(\sum_{\rm tet}D W_{\rm tet}[m]-
   \sum_e(\nu_e/2-1)m_e\ell_e\right)=\sum_e m_e\ell_e\delta_e .
\]
Here \(\delta_e=2\pi-\sum_{\rm tet\supset e}\theta_e\).
The reference length can itself be measured by two-cell directional
comparisons along the edge, giving \(\ell_e\tanh(s\ell_e/2)\).
The valence reference, the strain-to-frequency conversion and the
directional hopping law are all specified explicitly.

In particular \(m_e\) can be a slow operator. Take
\(m_{ij}=[N_i(1-n_i)+N_j(1-n_j)]/2\) from the native hole register.
Multiply the preceding hinge energy by \(-1/(4\alpha)\) and add the
ordinary signed hopping term. All shape comparators are independent
of the lapse and the hole. In their fast-limit band the signed
one-hole operator has kernel \(-\{N,L+U\}/(2\alpha)\), where in the
unit-count convention
\[
                U_x=\tfrac18\sum_{e\ni x}\ell_e\delta_e .
\]
This factor uses the spatial integral of scalar curvature
\(2\sum_e\ell_e\delta_e\) and the conformal potential \(R/8\).
With a nonuniform vertex quadrature \(v_x\), the multiplication
operator is \(U_x/v_x\) in the \(v\)-weighted Hilbert space.
At finite spatial and angular cutoffs all added operators are bounded.
Scaling the positive comparisons by \(\Delta\) gives the compression on
fixed bounded times with error tending to zero, by the uniform gap
and finite-dimensional block perturbation theory. This statement
uses clamped tetrahedral shapes. Quantizing general moving lengths
and controlling a joint refinement is a separate requirement.

On the closed boundary mesh of a nonregular four-simplex, the
unmodified Laplacian misses a nonzero weighted term of magnitude
\(4.489519\) at \(r=1\). At nonconstant positive \(r\) and signed
vertex lapse the coherent tetrahedral reading gives \(-2.7434047\)
versus the geometric value \(-2.7439741\) in the same units.
The largest individual hinge error decreases from \(0.165\) to
\(0.000858\) across the angular and resolution checks.
[Hinge and native spin computations](scripts/tensor_native_exchange_generator.py) ·
[Direct spectral price computation](scripts/tensor_spectral_price_curvature.py)


## Three-dimensional spatial limit and smooth variations of the reference metric

Fix a smooth compact closed three-manifold, a smooth finite-dimensional
family of reference metrics \(g(b)\) and a compact parameter patch.
Use admissible geodesic secant triangulations for this family with a
common abstract connectivity at each refinement, quasiuniform mesh
size \(h_R\), and fatness bounded below. Require the tangent-space
piecewise affine realizations of vertex stars to be embedded stars
of the same topology. These are geometric refinement assumptions.
For a smooth material triangulation independent of \(b\), nondegenerate
element shapes have this local property in sufficiently fine smooth
charts. All statements below about varying geometry use fixed smooth
material data or their smooth parameter dependence.

Write \(\mu_{h_R}=2\sum_e\ell_e\delta_e\,\delta_{x_e}\), with \(x_e\)
any smooth material representative on the edge (also allowed is an
equal split between endpoints). This measure converges weakly to
\(R(g)dV_g\) by the secant curvature-measure theorem. Replacing
integration along an edge by evaluation at its representative gives
a vanishing error on smooth tests. [Cheeger, Müller and Schrader,
Theorem 5.1](https://www.cs.jhu.edu/~misha/Fall09/Cheeger84.pdf)

Here the weak limit can also be differentiated along the specified
smooth metric families. On a single edge star take normal coordinates
of \(g(b)\) at a vertex. All vertex vectors and their fixed-order
parameter derivatives are \(O(h_R)\). Smoothness of the exponential
map at the zero section gives this bound also for its local inverse.
The difference between the squared intrinsic distance of two such
vertices and their squared Euclidean distance in the tangent space
is \(O(h_R^4)\), with the same estimate after any fixed number of
parameter derivatives. Indeed in normal coordinates the squared
distance function has Euclidean quadratic part and zero cubic part;
its higher Taylor coefficients and remainders have uniform bounds
on the compact family. Rescaling lengths by \(h_R^{-1}\) gives
\(O(h_R^2)\) error for normalized squared lengths in \(C^k(b)\).
The dihedral-angle maps on the fat normalized shape set are smooth
with bounded derivatives. The Euclidean star has exactly zero deficit
throughout the parameter family. Bounded edge valence then gives
\(\delta_e=O_{C^k(b)}(h_R^2)\) and
\(\ell_e\delta_e=O_{C^k(b)}(h_R^3)\). In particular total variation
is uniformly bounded, justifying the edge-point convention.

For a smooth test \(f(b,x)\), all fixed-order derivatives of
\(\mu_{h_R}(f)\) are consequently bounded uniformly in the mesh:
there are \(O(h_R^{-3})\) edges. Pointwise convergence from the measure
theorem identifies the only possible limit. Equicontinuity of one
higher derivative and the fundamental theorem of calculus then give
\(C^k\) convergence on compact parameter subpatches for every fixed
\(k\). This argument does not infer convergence of the pointwise
curvature of an individual tetrahedron.

The angular measurement permits the same parameter differentiation
without differentiating a sharp selector across a tie. Use independent
standard three-dimensional Gaussian directions \(G\) instead of unit
vectors, dividing the readout by \(\mathbb E|G|\). The limiting width
is the same by homogeneity and independence of the radius. For a
tetrahedron, \(v_i(b)=A(b)v_i^0+c(b)\) with \(A(b)\) nonsingular.
In the averaged log-sum-exp width the translation cancels. The change
of variables \(w=A(b)^T G\) places every parameter derivative onto
the Gaussian density with covariance \(A(b)^TA(b)\). The difference
of the unnormalized soft and sharp widths is uniformly bounded by
\(2\log(4)/s\) before applying the factor \(2/\mathbb E|G|\).
Every fixed derivative of the Gaussian density is uniformly integrable
on compact nonsingular shape families. Hence the averaged widths and
all fixed-order derivatives converge on that family. This applies
also to the finite-tetrahedron strain readings \(DW[m]\).
Take the finite angular quadrature and radius truncation limits at
fixed mesh and \(s\), where dominated convergence follows from the
Gaussian tails and smooth, polynomially bounded integrands.

One way to obtain strong enough curvature multiplication for the
Hamilton equations is to distribute each hinge reading over a ball
of radius \(a\) shrinking in macroscopic units. Use a nonnegative smooth
radial kernel supported below the injectivity radius and normalized in
the observation variable's local averaging formula:
\[
 U_{h_R,a}(x)=\frac18\,
 \frac{\int k(d_g(x,y)^2/a^2)\,d\mu_{h_R}(y)}
      {\int k(d_g(x,y)^2/a^2)\,dV_g(y)} .
\]
The corresponding local descriptor \(m_e\) is the same weighted sum
of nearby lapse times vacancy. At fixed \(a>0\) the numerator and
all required \(x,b\) derivatives converge uniformly. This follows by
taking \(x\) as an additional compact test-function parameter in the
preceding argument. Sending \(a\) to zero gives \(R(g)/8\), with
error \(O(a^2)\) on smooth data by even radial moments. Choosing the
hinge and detector discretizations sufficiently fine for each \(a\)
gives that accuracy for finitely many \(x\) and \(b\) derivatives on
the target family.

For the remaining Laplace term use symmetric positive spatial
comparisons with weights proportional to \(k(d_g(x,y)^2/a^2)\) and
proper quadrature volumes for the vertices; set the diagonal by row
sums. In its weighted inner product the operation integrates
\(f(x)-f(y)\). Normalize by the Euclidean second radial moment. After
dividing by \(a^2\) the normal-coordinate expansion gives
\(-\Delta_g f+O(a^2)\), since the constant term cancels. The smooth
cutoff permits the same expansion under fixed smooth parameter
variations. Take the carrier quadrature dense at fixed \(a\) before
shrinking \(a\). A bipartite double cover realizes this kernel if the
neighbor graph contains odd cycles. These measured shape-dependent
couplings and the spatial averaging extend the clamped apparatus.

Apply the time-evolution proof above with native step range \(a\),
\(\delta=a\), and the smoothed \(L+U\). On any prescribed smooth
three-geometry satisfying the refinement assumptions this yields
strong \(L^2\) convergence on closed bounded macroscopic time
intervals for both curvature coordinates, at arbitrary smooth lapse.
The finite-direction reference-metric force converges too. To see
this in a fixed-volume reference chart, the sampled operators satisfy
\(\|\partial_b D_{N,a}\|\le C/a^2\) by the bounded kernel rows, and
\(\|\partial_bD_{N,a} f_h\|\le C_f\) on each needed smooth datum
by the differentiated consistency estimate. Write \(r_h=r_0+O(a^2)\)
and \(p_h=p_{\rm smooth}+O(a)\) in \(L^2\), as established by the
unitary residual estimate. In the \(r\) quadratic form for the metric
force, the cross error pairs \(O(a^2)\) against a bounded smooth
output, and the squared error is at most \(C a^{-2}O(a^4)\).
The \(p\) form carries \(a^2\); its smooth contribution stays bounded
before this multiplication and its nonsmooth squared term is at most
\(Ca^{-2}O(a^2)\). The estimates thus control the force and its
time integral in every fixed smooth reference-shape direction.
For a varying measure one can first conjugate by its square root
to a fixed coordinate Hilbert space and differentiate the resulting
smooth coefficients.

As a check of the metric variation, triangulate \(S^3\) by radial
projection of a consistent subdivision of the four-cube boundary.
Use the exact secant lengths of the pullback of the unit round metric
by \(x\mapsto (e^b x_0,x_1,x_2,x_3)/|(e^b x_0,x_1,x_2,x_3)|\).
For the material lapse \(x_0^2\) the exact integral and its first
two \(b\)-derivatives at zero are \((3\pi^2,-3\pi^2,3\pi^2/2)\);
this follows by integrating \(e^{-2b}z/(1-z+e^{-2b}z)\) with
\(z=x_0^2\) distributed as \(\operatorname{Beta}(1/2,3/2)\) on the
unit sphere and multiplying by \(12\pi^2\).
On 196,608 tetrahedra the three measured values are
\((29.58761,-29.25868,14.29334)\). The proof concerns the curvature
operator at fixed smooth geometry and its tested variations.
Independent dynamics for the shear and trace momenta, and a
microscopic origin for the directional biases, are still required.


## Can a hidden composite of the native hopping particles carry a light cone?

On the translation-invariant seed keep all quintet polarizations in
the active sector and fix their total number \(n\ge1\). Subtract the
constant onsite energy \(\mu n\). Give hoppings in direction \(j\) a
uniform Peierls phase \(u_j\) and denote the resulting nonnegative
kinetic energy by \(A(u)\). At unit lattice spacing its expectation
is the squared norm of the vector of all bond differences
\(\sqrt{g_j}(b_{x,\gamma}-e^{iu_j}b_{x+e_j,\gamma})\Psi\).
The triangle inequality therefore gives for every normalized state
\[
 |\sqrt{\langle A(u)\rangle}-\sqrt{\langle A(0)\rangle}|
   \le \sqrt{n\sum_j g_j |1-e^{iu_j}|^2}.
\]
This uses the exact number identity
\(\sum_{x,\gamma}\|b_{x,\gamma}\Psi\|^2=n\), including the hard-core
exclusion. On a periodic box, an allowed center-of-mass twist
\(e^{i\sum_x(u\cdot x)n_x}\) changes total lattice momentum by \(nu\)
and removes the Peierls phase. Min-max in the momentum sectors gives
the same bound for the square roots of their ordered kinetic
eigenvalues, whenever this twist connects the two sectors.
For a differentiable isolated branch in the continuous total-momentum
fibers, the corresponding bound is
\[
       |\partial_{k_j}E|\le2\sqrt{g_j(E-\mu n)/n}.
\]
It follows as well by differentiating the relative-coordinate
Hamiltonian with the total momentum distributed equally among the
particles, using the bond bound at an eigenvector. A branch approaching
zero kinetic energy cannot have a nonzero limiting light speed in
the original microscopic time. The seven-site test checks all ordered
bands at one, two and three particles for two flux steps, with maximal
squared-root spectral difference saturating the bound at one particle.

There is a transport version independent of differentiable bands.
For real \(f\) with \(|f(x+e_j)-f(x)|\le1\), let
\(Q_f=\sum_x f(x)n_x/n\). Its derivative is a sum of bond currents
proportional to \(\operatorname{Im}\langle b_{x,\gamma}\Psi,
b_{y,\gamma}\Psi\rangle\). Replace the first vector by its difference
from the second; the subtracted equal-vector inner product is real.
Cauchy–Schwarz and the number identity give
\[
           |\partial_t\langle Q_f\rangle|
         \le 2\sqrt{(\textstyle\sum_j g_j)(E-\mu n)/n}.
\]
The bound holds at all times by energy conservation. In particular
it bounds the probability-weighted displacement of the normalized
excitation density tested against any graph-distance function.
This limits the direct vacuum-particle interpretation of the hopping
seed. The independently constructed tensor-wave parent contains
pair-creating terms, so its spectrum does not satisfy the fixed-number
hypothesis of this result.
