# A quantum ground energy with an Einstein curvature limit

There is a local oscillator and filled-band Hamiltonian whose **complete ground energy**, after a specified common regularization, tends to the Einstein curvature functional on a prescribed smooth, closed Riemannian four-manifold. In the convention used here the energy has the sign of the Euclidean gravitational action, \(-\int R\,dV\). An independent finite-lattice calculation selects the compatible constitutive tensor of its carriers under a fixed stiffness budget. The construction has an external time. Treating four-dimensional lengths as Lorentzian dynamical variables would require further physics.

## The finite Hamiltonian and its vacuum

Take a finite Hilbert cochain complex with positive inner products and incidence maps \(d_p\) satisfying \(d_{p+1}d_p=0\). Define \(B_p=(d_p,d_{p-1}^\dagger)^T\), omitting absent entries, and \(\Delta_p=B_p^\dagger B_p\). For a mass \(m>0\) two real canonical oscillator copies with squared frequency \(m^2+\Delta_p\) contribute \(+\operatorname{Tr}\sqrt{m^2+\Delta_p}\) to the vacuum energy, in units with \(\hbar=1\). For the opposite contribution take complex fermion orbitals with one-particle Hamiltonian
\[
 h_p(m)=\begin{pmatrix}-mI&B_p^\dagger\\B_p&mI\end{pmatrix}.
\]
In its second quantization \(c^\dagger h_p c\), fill every negative-energy orbital and leave every positive-energy orbital empty. The singular-value decomposition of \(B_p\) gives \(-\operatorname{Tr}\sqrt{m^2+\Delta_p}\) exactly. Every surplus companion orbital has energy \(+m\) and remains empty. Null vectors in the original \(p\)-sector have energy \(-m\) and are filled. This is a positive Hilbert space with a lower-bounded finite-regulator Hamiltonian. The kinetic operators are local on complexes with local \(d,d^\dagger\), and are differential operators in the smooth realization. A common spectral truncation can also be used for analysis but is nonlocal at finite rank.

Let \(m_j^2=jM^2,\ j=1,\ldots,4\). For the vector sector \(p=1\) use signed multiplicities \((-1,3,-3,1)\); use minus four times these for the scalar \(p=0\). A positive multiplicity denotes the oscillator pair and a negative one denotes the filled fermion sector. These field contents and the absence of any added geometry-only energy are choices in defining the model. The full energy is
\[
 E_M=\operatorname{Tr} f_M(\Delta_1)-4\operatorname{Tr} f_M(\Delta_0),\qquad
 f_M(z)=\sqrt{z+4M^2}-3\sqrt{z+3M^2}+3\sqrt{z+2M^2}-\sqrt{z+M^2}.
\]
No levels of the finite Hamiltonian have been dropped. For fixed \(M\), \(f_M\) is positive, decreasing and strictly convex on \([0,\infty)\). Its positive integral formula is
\[
 f_M(z)=\frac{1}{2\sqrt\pi}\int_0^\infty
 e^{-t(z+M^2)}(1-e^{-M^2t})^3\,\frac{dt}{t^{3/2}} .
\]
It is \(O_M(z^{-5/2})\) at large \(z\), hence trace class on a compact smooth four-manifold. Absolute convergence applies after grouping species with a common regulator. Individual unregularized infinite seas and oscillator zero-point sums diverge. Locality and the positivity of each constituent alone do not prescribe the signed field content or the common energy convention.

## Curved response after the continuum limit

Supply a smooth metric \(g\) and use its scalar and Hodge one-form Laplacians on a closed four-manifold. At short heat time their rank terms cancel in \(4K_0-K_1\), where \(K_p(t)=\operatorname{Tr}\exp(-t\Delta_p)\). The one-form operator has the Weitzenböck endomorphism \({\rm Ric}\), giving the next coefficient \(+\int R\,dV\) in this difference. Substituting the heat expansion and scaling time by \(M^{-2}\) gives
\[
 -E_M=c_R M^3\int R\,dV+c_2 M\int
 \left(\frac{R^2}{6}-\frac{|{\rm Ric}|^2}{2}+\frac{|{\rm Rm}|^2}{12}\right)dV+O_g(M^{-1}),
\]
\[
 c_R=\frac{9\sqrt3-6\sqrt2-7}{24\pi^2}>0,\qquad
 c_2=\frac{1+3\sqrt2-3\sqrt3}{16\pi^2}>0 .
\]
For example, the integral fixing \(32\pi^{5/2}c_R\) is \(\int_0^\infty y^{-5/2}e^{-y}(1-e^{-y})^3dy\). Its three cancellations at zero justify evaluation by integration by parts. In the next coefficient the rank-dependent terms cancel, \(\operatorname{tr}{\rm Ric}^2=|{\rm Ric}|^2\), and the one-form connection has \(\operatorname{tr}\Omega_{\mu\nu}\Omega^{\mu\nu}=-|{\rm Rm}|^2\). Total divergences integrate to zero here. On a compact smooth parameter family of uniformly elliptic metrics, a differentiated heat parametrix gives the same expansion for any fixed finite number of parameter derivatives. The constants depend on bounded smooth geometry. Thus the limit yields the full variational Einstein tensor in Riemannian signature, with the normalization above, and zero cosmological term. The vanishing volume term is engineered by the chosen ranks. [Hodge heat coefficients and cone conventions](https://arxiv.org/abs/hep-th/9605153)

On \(S^2(r_1)\times S^2(r_2)\) the test can be performed without using a four-dimensional short-time approximation. On each sphere the positive one-form spectrum is two copies of the nonzero scalar spectrum, by the exact and coexact decomposition. The heat difference on the product is therefore \(2K_{0,S_1}+2K_{0,S_2}\) at **every** heat time. The executable sums the full mass filter using spherical harmonics and bounds the omitted tail. With \(r_1=e^{0.28}, r_2=e^{-0.28},M=32\), the normalized energy \(-E_M/(c_RM^3)\) was \(733.45269\), compared with \(\int R=733.31368\). Its fixed-four-volume derivative with respect to \(q=\log r_1=-\log r_2\) was \(745.01364\), compared with \(745.01360\). The numerical tail bounds were below \(9\times10^{-7}\) for the value and \(4.4\times10^{-6}\) for the derivative. The finite-mass correction to the value also agrees with the independently calculated curvature-squared coefficient. At fixed finite rank \(M\to\infty\) instead gives \(E_M/M^3\to0\). Continuum resolution must precede the large-mass limit or satisfy an independently justified joint bound. [Full spectrum and finite cochain checks](scripts/tensor_hodge_vacuum_curvature.py)

The limiting Einstein functional has a saddle at a flat four-torus. For instance, for \(g=e^{2\phi}\delta\) the integrated scalar curvature is \(6\int e^{2\phi}|\nabla\phi|^2\). On \(dt^2+e^{2\phi(t)}dx^2+e^{-2\phi(t)}dy^2+dz^2\) it is \(-2\int(\phi')^2\) in unit transverse coordinate volume. Thus deriving the energy as a function of background geometry does not stabilize every metric direction as an unconstrained passive degree of freedom. The external-time model does not furnish the lapse constraints, unitary graviton dynamics, or a Lorentzian continuum theory.

## Transfer to an entire curved Regge cell

Fix a finite nondegenerate family of boundary and radial squared lengths for the nine-simplex star. Double it across the boundary and use the controlled rounding of width \(\epsilon\). In the \(R=2K\) convention, the integral of \(R\) on this smooth double tends in \(C^2\) on compact length charts to four times the open Regge action, including its exterior-angle boundary term. The factor four counts the scalar-curvature convention and the doubling. Taking \(M\to\infty\) **at fixed rounding**, then removing the rounding, gives
\[
 \lim_{\epsilon\to0}\lim_{M\to\infty}
 \frac{-E_M(g_\epsilon)}{4c_R M^3}
 =
 \sum_{\rm int} A_h\delta_h+\sum_{\partial}A_h\psi_h .
\]
The convergence of the values and first two edge derivatives is in the stated iterated sense. One may choose a diagonal sequence separately on any such compact chart by imposing the fixed-rounding \(C^2\) error tolerance before decreasing \(\epsilon\). No universal relation between mesh, mass and rounding scales has been established. This gives the full nonlinear *limiting functional* on the cell without prescribing deficit rotations to the carriers. The background simplicial lengths and their rounded Hodge geometry are supplied. [Parametric rounding and assumptions](REGGE_PARAMETRIC_ROUNDING.md) · [Christiansen's curvature convergence theorem](https://academic.oup.com/imajna/article/44/5/2698/7502804)

At fixed curved boundary data with invertible interior Hessian the result also yields stationary solutions of the approximating spectral energies. Choose a ball in the six interior variables centered on the isolated Regge solution. Uniform \(C^2\) closeness makes the fixed-point map \(s\mapsto s-H_*^{-1}\nabla_s[-E_M/(4c_RM^3)]\) a contraction on a sufficiently small ball, where \(H_*\) is the limiting Hessian there at the stationary center. Its stationary root tends to the Regge root. At any fixed nonzero curvature on the branch the same argument applies on a neighborhood of boundary data, and the stationary boundary Hessian converges by the Schur-complement formula. The size of this neighborhood is not uniform at the flat vertex-displacement degeneracy. In particular the exact negative boundary momentum responses can be recovered by approaching the flat reference **after** the spectral and rounding limits on the stationary branch. [Independent boundary observable](REGGE_BOUNDARY_MOMENTUM_RESPONSE.md)

For an isolated interior hinge the same linear dependence on the deficit is visible in the Hodge heat coefficient on the normal cone times a flat tangent plane. The Hodge vector term minus four scalar terms has the cone contact coefficient \(-2A_h\delta_h\) in the heat expansion. This is a signed one-form contact term, and replacing the Hodge operator by a scalar Laplacian applied to each vector component misses it. This local cone fact is independent of the parametric rounding argument. [Fursaev and Miele, Eq. 2.11](https://arxiv.org/abs/hep-th/9605153)

The local periodic cochain construction supplies the first limit in this calculation. On a compact smooth parameter family its full vacuum trace and two derivatives converge at fixed mass. A connected-sum construction places the rounded star on that periodic lattice and adds a parameter-independent neck term to the limiting curvature. A separate finite-mass shear calculation determines the timelike cut of the Gaussian metric proposal. Its sign changes, even though the low-energy Einstein coefficient has the required sign. [Periodic regulator and order of limits](HODGE_PERIODIC_COCHAIN_LIMIT.md) · [Finite-mass shear and positivity test](HODGE_SHEAR_SPECTRAL_TEST.md)

The selected Euclidean stiffness and the physical-time propagation experiments use different Hamiltonians. The first selects a two-form stiffness with the scalar and one-form data fixed. The second couples two independent Weyl propagation frames and clock rates to test the origin of a common characteristic cone. [Euclidean stiffness selection](HODGE_VACUUM_METRIC_SELECTION.md) · [Physical-time cone selection](HODGE_CHIRAL_CONE_SELECTION.md)
