# Spatial curvature from a filled probe band on the same screen as the clock inertia

A real oscillator displacement can encode a positive three-metric in two independent local measurements, its intensity and its second moment. A signed collective spin mode supplies its negative volume inertia. A separate, filled, gapped fermion band using those same moments has a ground energy whose leading geometry-dependent term is the Einstein spatial curvature for arbitrary smooth metrics. This gives an explicit microscopic realization of the two terms of the classical ADM normal generator in ordered limits. The action of a proper lapse as a constraint on a physical quantum vacuum is a further requirement.

## One screen for volume, diffusion and inertia

At each spatial point let \(f(y)\) be a real displacement with three internal coordinates, \(V=\int f^2\). Work on smooth rapidly decreasing profiles and the branch \(V>0\). As in the planar model use the nonnegative local square \(\|L(f\otimes f)\|^2\), with \(L=y\cdot\partial_{y'}-y'\cdot\partial_y\). Vanishing makes \(\nabla f(y)=f(y) B y\): use three independent sample vectors in the open set \(f\ne0\) in the defining equation. Integrability makes \(B\) symmetric, and normalizability gives a centered positive-precision Gaussian up to its overall signed amplitude. Add the two local squares of
\[
 (2\pi)^{3/2}\int f^4-V^3,\qquad z^2-kV ,
\]
where \(z\) is the trace coordinate of the axial exchange, normalized so its velocity metric is \(-2dz^2\). Keep one sign of \(z\). These are local oscillator interactions with no derivatives of a metric. Write \(f=\sqrt V\,\psi_q\), where \(\psi_q=\pi^{-3/4}(\det q)^{1/4}\exp(-y^t q y/2)\) has unit norm. The fourth moment of the normalized Gaussian is \(\sqrt{\det q}/(2\pi)^{3/2}\). The physical readings therefore satisfy
\[
 V=\sqrt{\det q},\qquad 2\int y^iy^j f^2=V q^{ij},\qquad z^2=kV .
\]
The internal labels transform as vectors when one changes spatial coordinates. No metric derivatives enter the selection of these fields. [Planar screen mechanics](AREA_WEIGHTED_SHEAR_WAVE.md) · [Signed exchange in the reference frame](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md)

Use the kinetic form \(2\|df\|^2-2dz^2\); a single positive gain \(a\) sets its units in the slow Lagrangian. Put \(B=q^{-1}dq\). Gaussian integration gives \(\langle d\psi_q,d\psi_q\rangle=\operatorname{tr}(B^2)/8\), with \(d\ln\psi_q=\operatorname{tr}(B)/4-y^tdq\,y/2\). The full pullback is
\[
 \frac V4\left[\operatorname{tr}(B^2)+\frac{1-k}{2}(\operatorname{tr}B)^2\right].
\]
A rank-one extrinsic velocity on a bent slice of flat spacetime has zero intrinsic curvature at the point and must have zero local normal kinetic response if flat space is a stationary vacuum. Since \(\operatorname{tr}(B^2)=(\operatorname{tr}B)^2\) there, this **additional operational calibration fixes \(k=3\)**. All six metric velocities, including the off-diagonal ones at strained backgrounds, now have the full nonlinear DeWitt inertia. The Gaussian moments verified all 21 independent bilinear entries on seven non-diagonal metrics to \(3.7\times10^{-15}\). An alternate unimodular precision preparation yields the same inertia with a different calibrated ratio and needs a volume rescaling to read its diffusion tensor. [Full-precision checks](scripts/tensor_induced_spatial_curvature.py) · [Unimodular comparison and flat-shear failure of a simple spring](scripts/tensor_volume_screen_inertia.py)

The formal holonomic reduction is regular on a compact interval of positive volumes. For example set \(r=\sqrt V\), \(x=\ln\sqrt{\det q}\) before the moment pin. In the Gaussian radial sector the ambient metric is \(2dr^2+(r^2/3)dx^2-2dz^2\). The inverse-metric Gram of the two constraint differentials \(d(x-2\ln r),d(z-\sqrt k r)\) is
\[
 \begin{pmatrix}5/r^2&\sqrt k/r\\ \sqrt k/r&(k-1)/2\end{pmatrix}.
\]
It is positive at \(k=3\). More generally the locked six-dimensional tangent contains the only timelike direction, so its ambient orthogonal complement is spacelike. The exchange current penalizes the non-Gaussian Hermite modes, and the two scalar locks remove the remaining excess directions. This is a stability test of the classical normal oscillations. The finite internal cutoff represents arbitrary strained Gaussians only in the internal-cutoff limit. The finite-spin trace has the stated kinetic form in its collective signed-clock limit.

## The actual fast ground and a linear lapse

Use the positive mass form \(\int V|\chi|^2d^3x\) and local energy \(2\int d^3x\,d^3y\, f^2 |y\cdot\nabla\chi|^2\). Their positive operator on scalar fields is
\[
 D=-V^{-1}\partial_i(Vq^{ij}\partial_j)=-\Delta_q .
\]
A massless test wave made from this mass and spring reads the same metric cone in proper time. For a fixed site inner product use its unitary half-density version \(V^{1/2}D V^{-1/2}\). A positive lattice representative on the torus uses covariantly sampled moment matrices and the Gram of forward differences at each cell with the indicated diagonal mass on both sides. Squaring its shifted matrix preserves finite interaction range. The passive probe supplies the spatial derivative energy here. Adding an unrelated ordinary spring on the full metric coordinates costs energy even on coordinate shears of Euclidean space.

On a finite mesh take two fermionic orbitals per vertex, at total fermion number equal to the number of vertices. Let \(A=M^2+D,\ M>0\), and introduce the rows \(b=A c_1+\epsilon c_2\), with fixed \(\epsilon>0\). Use **one affine microscopic family** of energies
\[
 H[N]=\Lambda\sum_x N_x b_x^\dagger b_x-\eta\sum_x N_x c_{1x}^\dagger c_{1x} .
\]
A finite constant reference per vertex makes the slow onsite term positive if desired; all quoted energies use the displayed reference. For \(N\) bounded strictly above zero, the fast operator has a common one-particle kernel. At the specified filling the fast many-body ground is the unique Slater determinant occupying that whole band. A kernel isometry and upper-orbital occupation are
\[
 X=\binom{-\epsilon I}{A}(A^2+\epsilon^2)^{-1/2},
 \qquad P_{11}=\epsilon^2(A^2+\epsilon^2)^{-1}.
\]
The nonzero one-particle gap is at least \(\Lambda(\min N)(M^4+\epsilon^2)\). At fixed mesh and other parameters, the true lowest energy tends, as \(\Lambda\to\infty\), to
\[
 E[N]=-\eta\epsilon^2\operatorname{Tr}\,N[(M^2+D)^2+\epsilon^2]^{-1}.
\]
This follows either by gapped compression or the finite-dimensional min–max principle. The first derivative in \(\eta\) at zero is already exact. Arbitrary signed lapse observables have this linear compression relative to the reference band; negative lapse is not a positive preparation Hamiltonian. Lapse linearity at nonuniform profiles matters for a constraint bracket. Replacing the common occupied band by another pair of levels with the same unit-lapse energy need not preserve that property. [Finite-mesh nonuniform lapse and occupied-band tests](scripts/tensor_induced_spatial_curvature.py)

## Local curvature from the occupied ground

Take the spatial mesh limit at fixed \(M,\epsilon\) on a closed smooth background. For example on a periodic box with a uniformly positive smooth metric, the discrete mass and Dirichlet forms are bounded above and below by constant multiples of their flat counterparts. The ordered positive eigenvalues are bounded below by a constant times \(j^{2/3}\) beyond the constant mode, uniformly up to the mesh cutoff. Consistency on smooth fields and discrete Dirichlet compactness give convergence of each fixed finite spectral subspace (use eigenvalue gaps as endpoints). The uniform trace-tail estimate \(\sum_{j>J}O(j^{-4/3})\) extends convergence to this trace, including a bounded smooth lapse multiplier. Boundary terms would require a separate treatment.

For clarity first use \((M^2+D)^{-2}=\int_0^\infty t e^{-M^2t}e^{-tD}dt\). The scalar heat kernel on a smooth closed three-manifold, normalized in physical volume, has diagonal \((4\pi t)^{-3/2}[1+t R^{(3)}/6+O(t^2)]\). Substituting gives
\[
 E[N]=-\eta\epsilon^2\int N V\left[
 \frac1{8\pi M}+\frac{R^{(3)}}{96\pi M^3}+O_q(M^{-5})\right]d^3x .
\]
The difference from keeping \(\epsilon^2\) in the resolvent is bounded in the trace by \(\epsilon^2\|N\|\operatorname{Tr}(M^2+D)^{-4}=O_q(\epsilon^2 M^{-5})\) before multiplying by \(\eta\epsilon^2\). This is an induced-curvature calculation for the stated fast band. Using a field's vacuum response to induce a curvature action has a history going back to Sakharov. [Fegan and Gilkey on local heat invariants](https://msp.org/pjm/1985/117-2/pjm-v117-n2-p03-s.pdf) · [Sakharov on induced gravitation](https://ufn.ru/en/articles/1991/5/i/)

Set \(\eta\epsilon^2=96\pi a M^3\), and add the *local intensity* counterterm \(+12aM^2\int NV\) to remove the volume divergence. A finite remainder proportional to \(NV\) is free. Then \(E_{\rm ren}[N]\to-a\int N V R^{(3)}\) for every fixed smooth metric, uniformly for bounded lapse on smooth bounded-geometry families with uniform heat remainder. This order takes the fast gap to infinity before removing the mesh, and then takes \(M\) large with fixed \(\epsilon\). At finite \(M\) the result includes higher derivatives. The sign of the curvature is determined by which orbital is energetically favored. The equality of the curvature gain to the kinetic gain is a calibration. Local stationarity on a rank-two bent slice of Minkowski space, for which \(R^{(3)}=K_{ij}K^{ij}-K^2\ne0\), requires this equality in the chosen matter clock units. [Flat-slice calibration](EXCHANGE_CLOCK_SPATIAL_SHIFT.md)

Two independent tests distinguish curvature from a shift of the vacuum energy. On the round three-sphere of radius \(b\), the eigenvalues are \(l(l+2)/b^2\) with multiplicity \((l+1)^2\). For \(s^2=(Mb)^2-1>0\), the trace of the squared resolvent per physical volume equals \(b\coth(\pi s)/(8\pi s)-b\operatorname{csch}^2(\pi s)/8\). The curvature coefficient recovered from it approaches the prediction, reaching a ratio 1.00006336 at \(Mb=108.8\). For a truly local test deform flat space by \(q_{ij}=e^{2\sigma(x)}\delta_{ij}\). The one-body half-density Laplacian varies from \(p\) to \(p+k\) by \(-[p^2+(p+k)^2+k^2/2]\sigma_k\). Differentiating the resolvent, with \(k=|\boldsymbol k|\), gives this Fourier response of its local trace density:
\[
 I(k)=\frac1{4\pi M}+\frac{1}{2\pi k}\arctan\frac{k}{2M}
       +\frac{k^2/2-2M^2}{4\pi M(4M^2+k^2)} .
\]
Indeed the scalar bubble \(\int [ (p^2+M^2)((p+k)^2+M^2)]^{-1}d^3p/(2\pi)^3=\arctan(k/(2M))/(4\pi k)\) follows by a single Feynman parameter. The constant is \(3/(8\pi M)\) and the \(k^2\) coefficient is \(1/(24\pi M^3)\), exactly the response to \(\delta R=4k^2\sigma_k\). Direct momentum quadrature reproduces the finite-wavevector expression. [Sphere, local lapse and metric checks](scripts/tensor_induced_spatial_curvature.py)

## What this derives and what the quantum vacuum still has to supply

In the physical proper-lapse normalization, the Legendre transform of the calibrated slow kinetic form and the induced ground term give the classical normal generator
\[
 H[N]=\int N\left[\frac{\pi_{ij}\pi^{ij}-\pi^2/2}{aV}
             -aVR^{(3)}+2a\Lambda_{\rm cos}V\right]d^3x.
\]
Here \(a>0\), and the finite cosmological term is independent input. This is the complete nonlinear local ADM Hamiltonian function in three spatial dimensions. Its classical Poisson bracket supplies \(D[q^{ij}(N\partial_j M-M\partial_j N)]\) with momentum density \(-2q_{ik}\nabla_j\pi^{jk}\). Taking these local generators as constraints gives the vacuum Einstein equations. The microscopic inputs included the signed collective time, lapse sampling, oscillator interactions, band filling, scale matching and volume subtraction. This derivation of a Hamiltonian *function* leaves the selection of its zero constraint surface by one physical vacuum open. Static covariance alone gives only the Ward identity \(\nabla_i S^{ij}=\varepsilon\nabla^jN\), where \(S^{ij}=2\delta E/(V\delta q_{ij})\), \(\varepsilon=\delta E/(V\delta N)\).

There is a direct obstruction to treating this signed generator as the passive microscopic energy. Let \(W=\int V\) on a closed slice. For a smooth bounded function \(F(W)\), canonical quantization of the displayed kinetic principal part gives
\[
 [F,[H[N],F]]=-\frac{3\hbar^2}{4a} F'(W)^2\int N V .
\]
This follows by differentiating \(W\) with respect to \(q_{ij}\). Scalar potentials and first-order ordering terms commute out of the double commutator. A genuine ground of the same Hamiltonian instead gives \(2\langle F\Omega,(H-E_0)F\Omega\rangle\ge0\) when the operators share the requisite form domain. Total volume is invariant under spatial coordinate changes on the closed slice. The conflict applies when the volume operator acts within that same physical sector and has nonvanishing indicated response. A gravitational Hamiltonian constraint and a relational clock can evade it if the bare volume does not preserve the physical subspace. Such a clock and physical inner product still need to be constructed here.

Quantizing the slow profile also costs energy. For the fast band put \(S=(A^2+\epsilon^2)^{-1/2}\). On a smooth real patch the determinant state has zero local Berry curvature, but its quantum metric in a direction \(\delta A\) is \(\epsilon^2\|S\delta A S\|_{\rm HS}^2\). Projection of an unmodified slow kinetic operator can produce a Born–Huang scalar even at infinite fast gap. The positive screen normal modes have additional volume-dependent zero-point energies. None has been included in the frozen-background, classical-clock limit. The construction establishes neither a joint passive quantum vacuum nor a continuum quantum theory of gravity.

The induced potential also permits a direct nonuniform normal-bracket check before the range \(M^{-1}\) goes to zero. On the flat \(2\pi\)-torus choose lapse profiles \(\cos x,\cos 2x\), and \(\pi^{ij}=\delta^{ij}\cos 3x\). The trace kinetic derivative is \(-N\pi^{xx}\delta_{ij}/a\). Using the conformal derivative of the actual band energy gives the bracket per coordinate volume \(-12\pi M^3[I(2)-I(1)]\) in the infinite-box momentum integral, with exponentially small image errors when \(2\pi M\) is large. It approaches the Einstein bracket \(-3/2\). The script independently sums the variations of the three-dimensional lattice mass and gradient matrices through \(128^3\) sites. This probes a nontrivial matrix element of the classical bracket. The limiting Poisson identity for general fields follows from the ADM functional, assuming smooth variations of the limiting response. [Finite mesh bracket](scripts/tensor_induced_spatial_curvature.py)

At a fixed mesh and fixed \(M\), a further order of limits can suppress the occupied band's quantum metric. First take \(\Lambda\to\infty\), then let \(\epsilon\to0\) at fixed \(\eta\epsilon^2\). The occupied projector approaches a constant projector with derivatives of order \(\epsilon\), while the limiting projected potential stays proportional to \(-\operatorname{Tr}N(M^2+D)^{-2}\). The required gain \(\eta\) diverges. This removes that particular band correction at fixed regulator; it leaves the slow signed clock and the quantized profile locks to be analyzed. The trace need only use the two singlets of the native four-spin cell when the coupling and initial subspace are restricted to them. The five shape coordinates are carried by the independent oscillator screen.

Finite probe range can be tested without a derivative expansion on a helical wave. The result fixes a putative covariant quantum spectrum and the response that a modified lapse detector would have to exhibit. Separately, direct local charge tests on the original fast ground and a repair using fermionic exclusion distinguish mean energy from constraint annihilation. [Helical vacuum energy](HELICAL_WAVE_BAND_RESPONSE.md) · [Covariant spectrum](COVARIANT_BAND_CLOCK_SPECTRUM.md) · [Local charge fluctuations](SHARED_DARK_LAPSE_CONSTRAINTS.md)
