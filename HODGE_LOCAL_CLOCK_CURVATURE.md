# A local clock measures the nonlinear spatial Einstein constraint term

Consider a three-dimensional periodic cochain lattice with one physical external time. There is a finite positive-Hilbert-space matter Hamiltonian and an explicit way to vary each local clock for which the derivative of the *complete* vacuum energy measures the nonlinear spatial curvature density on a prescribed metric. For a smooth spatial metric \(q\) on \(T^3\) and a smooth real clock profile \(f\), the result is
\[
 \lim_{M\to\infty}\lim_{a\to0}
 {-1\over C_3M^2}\left.\partial_\tau E_{a,M}[q,1+\tau f]\right|_{\tau=0}
 =\int_{T^3}f\,R(q)\,dV_q,\qquad
 C_3={9\log3-14\log2\over16\pi^2}>0.
\]
Spatial metric variations through second order converge on smooth compact parameter families in the same order of limits. The measurement is linear in the external clock change and fully nonlinear in spatial geometry. It supplies the standard curvature part of the ADM normal generator with a definite sign. It does not construct its conjugate metric momentum or the local constraint on states.

## Physical microscopic time variation

Use forward cochains with the local positive metric densities \(G_p=\sqrt{\det q}\,\Lambda^p q^{-1}\) in the oriented coordinate basis. In orthonormal site variables let \(D=d+d^\dagger,\ \Gamma=(-1)^{\deg}\), with \(D^2=\bigoplus_p\Delta_p\), for degrees \(0,\dots,3\). \(D\) here denotes the densitized incidence plus its adjoint. Distance is measured by the prescribed \(q\). For each mass \(m_j^2=jM^2\), choose \(c_j=(-1,3,-3,1)_j\), grade weights \(b=(-3,1,0,0)\), and \(r_j=\max(0,3c_j,-c_j)\). Introduce \(r_j\) pairs of independent fermion systems with single-particle Hamiltonians \(h_j=D+m_j\Gamma\) and \(-h_j\). Fill every negative level of each one. Also introduce \(r_j+c_jb_p\) pairs of real oscillators of squared frequency \(Q_{jp}=\Delta_p+m_j^2\) on each degree \(p\). All multiplicities are nonnegative. At every finite mesh the canonical Hilbert spaces are positive and the total Hamiltonian has a ground state.

Let \(N_x>0\) independently weight the clock at each site; it multiplies each form component at its base. In the canonical Hamiltonian replace both \(X,P\) of each oscillator by \(N^{1/2}X,N^{1/2}P\) in its energy quadratic form. Make the identical replacement on the creation/annihilation amplitudes of the fermion one-body quadratic forms. This defines new Hamiltonians on the same fixed canonical space. They are finite-range for arbitrary positive \(N\), and a spatially uniform \(N\) multiplies the full Hamiltonian by \(N\). This choice fixes how the local clocks act on hopping and spring terms.

At \(N=1\) a real oscillator has covariances \(Q^{-1/2}/2, Q^{1/2}/2\) in \(X,P\). Differentiating its kinetic and spring energies gives \(\operatorname{Tr}(f\sqrt Q)\) per pair of real oscillators. For a pair of filled opposite fermion matrices, the full negative energy at any \(N\) is \(-\operatorname{Tr}|N^{1/2}h_jN^{1/2}|\). Its derivative at identity is \(-\operatorname{Tr}(f|h_j|)\), since \(h_j\) is invertible. The anticommutation \(\{D,\Gamma\}=0\) gives \(|h_j|=\bigoplus_p\sqrt{Q_{jp}}\). Summation therefore cancels every auxiliary degree **locally**:
\[
 V_{a,M}(f;q)=\left.\partial_\tau E_{a,M}[q,1+\tau f]\right|_0
  =\operatorname{Tr}_1 f F_M(\Delta_1)-3\operatorname{Tr}_0 f F_M(\Delta_0),
 \qquad F_M(\lambda)=\sum_j c_j\sqrt{\lambda+jM^2}.
\]
The occupations and their signs are specified microscopic field content. Grassmann-valued differential forms in this regulator do not supply a continuum spin-statistics or Lorentz-covariance proof.

## Why the local observable survives refinement

On the smooth torus \(F_M\) is trace class. Here are details controlling a *position-dependent insertion* and metric derivatives in the lattice limit. Identify the grid with the centered trigonometric subspace. The unweighted Hodge operator uses \(\zeta_j=(e^{ia k_j}-1)/a\) and its adjoint. For frozen metric density \(G\) the orthonormalized symbol squares to \(|\zeta|_{q^{-1}}^2 I\) by the exterior/interior multiplication identity. With uniform eigenvalue bounds on \(q\) this dominates \(c|k|^2\) throughout the Brillouin zone. At variable smooth \(q\) one has, uniformly for fine meshes,
\[
 \|u\|_{H^1_{\mathrm{grid}}}\le C(\|D_a u\|+\|u\|).
\]
For clarity, cover the torus by finitely many fixed small patches with smooth cutoffs. On each, freeze the leading matrices of all forward and backward differences at the center. The difference from the frozen operator on supported vectors is at most \(C\operatorname{osc}(q)\|\nabla_a u\|+C\|u\|\); derivatives of the multiplying densities enter only in the second term. Take the patches small enough to absorb the first term and sum the estimates. Commutators with the cutoffs are uniformly bounded because the stencil has first order and finite range. The Fourier norm of the forward gradient is equivalent to the trigonometric \(H^1\) norm. These estimates and upper first-order bounds on parameter derivatives hold uniformly on compact smooth positive metric families.

Extend \(R_{a,\pm}=(D_a\pm i\sqrt u)^{-1}\) by zero outside the grid subspace. At fixed \(u>0\) consistency on a smooth core gives strong convergence to the continuum resolvents. Their unit-ball images are collectively compact by the \(H^1\) bound, and the adjoints have the same property and strong limit. Thus convergence is in operator norm. The same estimate and the three-dimensional Fourier counting bound give \(s_k(R_{a,\pm})\le C_u(1+k)^{-1/3}\). Hence convergence is also in Schatten class \(S_6\) by truncating the singular-value tails of the difference. For \(u\ge M^2\) the counting estimate for \(\Delta=D_a^2\) gives
\(\|R_{a,\pm}\|_{S_6}^6\le C_M(1+u)^{-3/2}\), including the finite number of low levels. All assertions apply to the continuum operator as well.

Use the positive resolvent integral for the third forward mass difference,
\[
 F_M(\lambda)={M^6\over\pi}\int_{[0,1]^3}\int_0^\infty
 {s^{-1/2}\,ds\,d^3t\over(\lambda+u)^3},
 \qquad u=s+M^2(1+t_1+t_2+t_3).
\]
In the full space \((D_a^2+u)^{-3}=R_{a,+}^3 R_{a,-}^3\). Multiplication by the sampled \(f\) converges strongly with its adjoint and is uniformly bounded. In each trace the fixed degree projection is a bounded matrix. Products of the six resolvents therefore converge in trace norm. For smooth parameter derivatives use \(\partial R=-R(\partial D)R\). The new factors \((\partial D_a)R_{a,\pm}\) are uniformly bounded for \(u\ge M^2\) by the first-order and graph estimates. They converge strongly for fixed \(u\): test first on the grid approximations of \((D\pm i\sqrt u)\varphi\) for smooth \(\varphi\), and then use density. Their adjoints converge strongly by consistency on smooth vectors and the same uniform bound. The same argument covers \(\partial^2D_a\). Six Schatten factors remain in each term after differentiation. The uniform integrable bound is \(C_Ms^{-1/2}(1+u)^{-3/2}\). This proves convergence through two metric derivatives. All consistency and compactness steps also hold along a sequence of parameters converging inside a compact smooth family, giving uniform convergence there. [Earlier unsmeared cochain limit and mass representation](HODGE_PERIODIC_COCHAIN_LIMIT.md)

## Curvature at arbitrary smooth spatial geometry

The heat integral uses the positive factor \(w_M(t)=e^{-tM^2}(1-e^{-tM^2})^3\) times \(t^{-3/2}/(2\sqrt\pi)\). In orthonormal fibers the first two local heat coefficients of a Hodge Laplacian are rank and \(\operatorname{rank}\,R/6-\operatorname{tr}U\), with \(U=0\) for scalars and \(U=\mathrm{Ric}\) for one-forms. Thus the rank cancels everywhere and the smeared heat difference at small \(t\) is \((4\pi t)^{-3/2}[-t\int fR\,dV+O(t^2)]\). Integrating the linear term gives precisely \(-C_3M^2\int fR\,dV\). The next term stays \(O(1)\) because \(w_M\) suppresses both ends of its \(dt/t\) integral after rescaling. The differentiated smooth heat parametrix gives the same control on bounded-geometry parameter families. No simultaneous scaling of grid and mass, or of clock frequencies and mass, is required by this iterated result. [Laplace-type local heat coefficients](https://arxiv.org/abs/hep-th/0306138)

There is an all-wavelength check of the local linear response on flat space. At first order the common scalar metric variation cancels from the trace. In an orthonormal frame the one-form connection variation is traceless, leaving only the inserted Ricci endomorphism. A single Duhamel insertion then yields
\[
 \delta V_M(f)=-\int f\, Z_M(-\partial^2)\,R^{(1)}\,d^3x,\qquad
 Z_M(k^2)={1\over16\pi^2}\int_0^1dv
 \sum_{j=1}^4(-c_j)\,A_j\log(A_j/\mu^2),
 \quad A_j=jM^2+v(1-v)k^2 .
\]
This displayed form uses infinite spatial volume; on a finite torus the heat bridge is the discrete Gaussian momentum sum. The arbitrary reference \(\mu>0\) cancels. The proper-time representation makes \(Z_M\) positive, with \(Z_M(0)=C_3M^2\). In particular a pure spatial coordinate strain gives zero at any wave number. The test on a \(2\pi\) torus used a transverse log-length perturbation \(\eta\cos x\), \(f=\cos x\) and \(M=1.3\). The exact smooth prediction per coordinate volume was \(-0.0018001464\); grids of \(12^3,24^3,48^3,72^3\) gave \(-0.00218336,-0.00190392,-0.00182412,-0.00181044\). The corresponding longitudinal response was below \(2\times10^{-19}\) on all four grids. A separate finite calculation at nonconstant metric and lapse insertion varied the full ground energy directly and agreed with the trace identity within \(3\times10^{-10}\). [Executable checks](scripts/tensor_hodge_local_clock.py)

The density is supplied by an actual local clock operation, which resolves a measurement ambiguity in this model. This does not establish that the clock acts as a gravitational Lagrange multiplier when varied twice, or that the geometry has the signed kinetic response required by relativity. [Commutator and signed-trace criterion](CHIRAL_VACUUM_LAPSE_COMMUTATOR.md) · [Uniform-scale kinetic test](HODGE_LORENTZIAN_KINETIC.md)

The original finite change of lapse incurs an additional positive energy on a flat spatial slice. Extra gapped carriers can cancel that cost without changing the first insertion. The resulting full static energy follows from a four-dimensional Fourier lift. [Static-lapse check and modification](HODGE_STATIC_LAPSE_ENERGY.md) · [Full static energy and two-clock test](HODGE_STATIC_CLOCK_LIFT.md)
