# Initial tidal recoil without a spatial symmetry

The static curvature force of a local fermion band drives the initial shear of a positive metric rotor. It gives the general-relativistic acceleration on a scalar-flat, time-symmetric slice with no local Killing field, once its shape inertia is matched. A positive independent volume rotor expands at fourth order in proper time on these same data. Vacuum GR contracts. A separate triad of weakly displaced matter markers can register that contraction using the same curvature force. [Exact symmetry-free data](scripts/tensor_vacuum_three_invariant_test.py) · [Force, volume and marker tests](scripts/tensor_vacuum_initial_shear_recoil.py)

## An autonomous positive rotor and its release

Use the [local volume-screen band](VOLUME_SCREEN_INDUCED_CURVATURE.md). At unit lapse it has two fermion orbitals per cell, one occupied band, \(A=M^2-\Delta_{q,a}\) in spatial half-density variables, and one-particle Hamiltonian
\[
 h=\Lambda\binom{A}{\epsilon I}(A,\epsilon I)-bP_1 .
\]
The finite-grid Laplacian is obtained from the measured local coframe by its mass and nearest-neighbor gradient matrices. Its square has finite range. Adding a constant lower-bound offset makes the filled Hamiltonian positive. Give the independent slow coordinates an ordinary positive Laplace–Beltrami kinetic energy. Use a compact positive-metric chart and smooth confinement outside the test region. Write \(V=\sqrt{\det q}\), \(\alpha=\log V\), \(B=q^{-1}\dot q\). In unit lapse the classical kinetic energy density is \(V[\mu\operatorname{tr}(B_{\rm TF}^2)/2+\eta\dot\alpha^2/2]\), with \(\mu,\eta>0\); the locked-volume version retains only the first term. The two gains are specified. We use a prepared geometry at rest, with the carriers in their actual clamped ground.

At any finite regulator the release force on the central classical trajectory is minus the ground-energy derivative. This follows from Hamilton's equation and Hellmann–Feynman at the initial instant. A quantized rotor gives the same classical release in its localized semiclassical limit. The argument does not equate the full finite-frequency dynamical inertia of the [signed scalar–Proca model](STATIONARY_TT_WAVE_TEST.md) to its static coefficient.

For the present band there is a stronger fixed-regulator limit. Keep \(\kappa=b\epsilon^2\) fixed and take, for example, \(\Lambda\propto\epsilon^{-6}\) in fixed reference units. At fixed finite mesh and \(M\), the occupied one-particle space is a graph over the second orbital with graph map \(O(\epsilon)\) in \(C^2\) on the metric chart. This follows by diagonalizing the two-by-two matrix for each positive eigenvalue \(s\) of \(A\). Its negative energy is
\[
 f(s)=\frac{-2\Lambda b\epsilon^2}{T+\sqrt{T^2+4\Lambda b\epsilon^2}},
 \qquad T=\Lambda(s^2+\epsilon^2)-b .
\]
Uniformly on the regulated spectral interval, \(f(s)\to-\kappa/s^2\) with its first two derivatives. Matrix functional calculus gives the same smooth dependence across degeneracies. A near-identity unitary, made from the graph map, identifies the true filled state with a constant filled vector. In this frame the fast potential is block diagonal. Conjugating the smooth rotor kinetic introduces first- and zeroth-order terms bounded by \(O(\epsilon)\) from \(H^1\) to \(L^2\) on the finite chart. Duhamel's formula, applied to a smooth state evolving in the constant low block, gives convergence on fixed time intervals at that regulator. The bound can depend on the mesh, \(M\), kinetic normalization and observation time. This construction uses a diverging gap and bias. It permits the low rotor to follow an autonomous potential; its argument cannot be transferred to arbitrary passive field contents.

With \(\kappa=96\pi C M^3\), the volume counterterm \(+12 C M^2\int V\), and zero finite volume remainder, the resulting potential tends to \(-C\int V R\). Take the spatial continuum before the large-\(M\) heat-kernel limit, using smooth local variations on a closed extension of the initial patch. Variation of the heat expansion gives the distributional force against smooth supported strains. A numerical check with the conformal polynomial of the symmetry-free data, its nonconstant part multiplied by .24 and smoothly cut off outside the patch, probes one individual lattice cell. At \(M=9\) the density in the direction \(\operatorname{diag}(1,0,-1)\) was \(-1.25122,-1.09542,-1.05019\) on \(64^3,96^3,120^3\) cells, with \(C=1\). The local Einstein value is \(-0.96\). This calculation uses inverse powers of the native gradient matrix. The remaining error includes the finite mesh and finite screening range.

## Which acceleration agrees

Let the extrinsic curvature vanish initially, with \(R=0\) throughout the initial open patch. At zero shift and unit lapse the metric release is
\[
 \dot q=0,\qquad (\ddot q)_{\rm TF}=-(C/\mu)\operatorname{Ric},\qquad \ddot\alpha=0 .
\]
Choosing \(\mu=C/2\) gives the Einstein normal acceleration \(-2\operatorname{Ric}\). At the unscaled polynomial's origin the orthonormal electric tidal tensor is \(E=\operatorname{diag}(-2,0,2)\); the metric acceleration has eigenvalues \(4,0,-4\). Two freely falling, initially parallel worldlines have relative proper acceleration \(-E\xi\), with half the metric gain. An arbitrary positive kinetic gain alone does not select this normalization.

The chart test is distinct. Use the nonuniform lapse port in the ordered static limit, the rotor kinetic divided by the prescribed lapse \(N\), and zero shift. Variation of \(-C\int NV R\) gives
\[
 (\ddot q)_{\rm TF}=-(C/\mu)N(N\operatorname{Ric}-D^2N)_{\rm TF},
 \qquad \eta\ddot\alpha=-(4C/3)N\Delta N .
\]
The first equation agrees with GR at matched \(\mu\). The GR chart volume acceleration is \(N\Delta N\) on these initial data. Prescribing a positive-volume inertia therefore already fails the trace test at second order in a nonuniform chart. The comparison treats \(N\) as a clock setting.

## Proper volume at fourth order

In proper time the reduced positive rotor's local volume equation is
\[
 \eta(\ddot\alpha+\dot\alpha^2/2)
 =\mu\operatorname{tr}(B_{\rm TF}^2)/2+C R/3 .
\]
Here the factor \(R/3\) follows from conformal variation of the integrated spatial curvature at constant lapse and compactly supported variation. At the matched shape gain the initial metric is \(q(t)=q_0-t^2\operatorname{Ric}(q_0)+O(t^4)\). The contracted Bianchi identity, \(R(q_0)=0\), and the linear variation of scalar curvature give \(R(t)=I t^2+O(t^4)\), \(I=\operatorname{tr}(E^2)\). Consequently
\[
 \log(V(t)/V(0))=
 \begin{cases}
 C I t^4/(9\eta)+O(t^6), &\text{positive independent volume rotor},\\
 0,&\text{volume locked},\\
 -I t^4/12+O(t^6),&\text{proper geodesic vacuum GR}.
 \end{cases}
\]
The last result follows from \(\dot\theta=-K^i{}_jK^j{}_i\), \(\theta=\dot\alpha\), \(K^i{}_j=-tE^i{}_j+O(t^3)\). Within this covariant two-derivative kinetic family, agreement requires the negative trace inertia \(\eta=-4C/3\). At the origin \(I=8\); taking \(\eta=4C/3\) gives opposite coefficients \(+2/3\) and \(-2/3\). Raw numerical curvature of the deformed three-dimensional metric gave \(dR/d(t^2)=8.0000102\).

The fourth-order rotor result uses the limiting low potential before the proper-time expansion. At finite gap a fast state started in a stationary vacuum with \(\dot q=0\) obeys \(\dot\rho_{\rm fast}(0)=\ddot\rho_{\rm fast}(0)=0\). Its fourth-order release can therefore depend on the clamped Hessian \(\langle\partial^2 h\rangle\). The relaxed ground-energy Hessian has an additional spectral term. A finite physical port in the test gives \(7.27019\) and \(-0.105480\), respectively, while its release force uses the same first derivative. These are local initial-jet comparisons; no fixed-time continuum existence assertion for the unconstrained positive-trace model is needed.

## A positive local marker for the contracting triad

Hold the reference slice fixed during a test. At one cell of proper volume \(v\), let a three-component canonical marker \(x\) change its input to the **same** fermion Hamiltonian by
\[
 q(x)=q_0^{1/2}\exp[g(xx^T-|x|^2 I_3/3)]q_0^{1/2}.
\]
A smooth compact sampling patch gives a spatially averaged test before the point limit. Include a trap \(m_{\rm p}\omega_0^2|x|^2/2\) and positive marker mass \(m_{\rm p}\). The map and trap are explicit apparatus choices. Since \(D_x q(0)=0\), the quadratic marker Hessian is exactly the clamped ground's *first* metric variation contracted with \(D_x^2q\). Ground relaxation, derivatives of the carrier state and the scalar volume counterterm do not enter the linear marker motion. This also follows directly by linearizing the coupled fast state and classical marker about rest. A quantum marker requires localized semiclassical packets to identify this with the motion of its centers.

In an orthonormal frame the induced tidal spring is \(2g C v E_{\rm TF}/m_{\rm p}\) in the local curvature limit. Set this measured gain to one and choose \(\omega_0^2>\|E\|\). Launch three independent infinitesimal displacements from rest. With the same trap but zero tidal spring as reference, the measured transfer and volume are
\[
 J(t)=\cos(t\sqrt{\omega_0^2 I_3+E}),\qquad
 \log\frac{\det J(t)}{\cos^3(\omega_0t)}
   =-\frac{\operatorname{tr}E}{2}t^2
    -\frac{2\omega_0^2\operatorname{tr}E+\operatorname{tr}(E^2)}{12}t^4
    +O(t^6).
\]
On the time-symmetric vacuum data the trace vanishes, giving precisely the required \(-I/12\). The tidal tensor was obtained from a material ground force. The determinant kinematics supplies its quadratic contraction. On a \(5^3\) lattice, finite differences of the actual filled-band energy reproduced the entire three-by-three marker Hessian to relative error \(4.6\times10^{-6}\). In time units normalized by that matrix's largest absolute eigenvalue the measured quartic coefficient was \(-0.125940\), with spectral prediction \(-0.125942\).

This triad provides a separate, operational trace measurement at the first nonzero order. The positive rotor's own proper volume still has the other sign. The test holds the reference metric fixed, specifies a quadrupolar marker coupling and calibrates its gain. Identifying this triad with the metric seen by all matter at later times would require dynamics for that identification and for the evolving tidal tensor.
