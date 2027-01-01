# A boundary momentum test for the stationary Regge cell

The Euclidean nine-simplex cell and the positive chiral oscillator predict opposite signs for two derivatives of the action involving only measured boundary lengths. Both derivatives retain the oscillator's full zero-point energy. They are independent of the interior insertion coordinates, local frame choices, and any additive boundary action formed by summing functions of the lengths in individual boundary tetrahedra. [Stationary Regge branch](REGGE_STATIONARY_INSERTION.md) · [Oscillator Hamiltonian and phase convention](DUAL_HINGE_VACUUM_RESPONSE.md)

Let \(A=(0,1,2)\), \(B=(3,4,5)\), \(s_{ij}\) denote squared boundary edge lengths, and \(a,b>0\) the squared circumradii of the orthogonal equilateral triangles. Hold the other fourteen edges fixed in each partial derivative. With the sign \(S=\sum_t A_t\delta_t\), define the two responses of the boundary momentum of edge \(25\) on the centered stationary branch by
\[
 M_A=\partial_{s_{01}}\partial_{s_{25}}S_*,
 \qquad M_B=\partial_{s_{34}}\partial_{s_{25}}S_* .
\]
Each boundary tetrahedron contains two vertices from each triangle. Edge \(25\) shares no boundary tetrahedron with either \(01\) or \(34\). This is what removes every tetrahedron-local boundary energy from both mixed derivatives. All six interior lengths are free in \(S_*\).

## The stationary response

Put \(D=a^2+ab+b^2\). The exact answers at the flat boundary are
\[
 M_A=-\frac{b^2}{6aD},\qquad M_B=-\frac{a^2}{6bD},
 \qquad M_A-M_B=\frac16\left(\frac1b-\frac1a\right).
\]
For example the bare coarse filling containing triangle \(A\) has no simplex containing \(34\) and \(25\), so its \(M_B\) is zero. Subdivision on that triangle gives the same coarse action. Releasing the two heights changes its boundary Hessian by \(-g_A^2(K^{-1})_{AA}\,d\delta_A\otimes d\delta_A\), with the four flat translations dropping out. Here \(g_A=3\sqrt3/2\) and \((K^{-1})_{AA}=-2a^2b/(27D)\). The coarse deficit vanishes on the codimension-one family of flat boundaries. Its differential is proportional to the affine-dependence normal, with equal magnitudes and opposite signs on within-triangle and cross edges. Since raising the nine cross edges together gives \(\delta_A'=3\sqrt3/b\), its derivative on edge \(25\) is \(+\sqrt3/(3b)\), and on \(34\) it is \(-\sqrt3/(3b)\). This gives \(M_B\). Exchanging triangles gives \(M_A\). The stationary branch is smooth across the chosen flat boundary, so these boundary derivatives also follow by approaching it through fully curved saddles. [Schur response of the two subdivisions](REGGE_RADON_STAR.md)

## The oscillator's zero-point energy

Take the two positive oscillator loops and the auxiliary triangle doublet, with both pin coordinates set to the stationary value \(x=0\). Use the ordinary coarse deficits to generate the prescribed dual face rotations and take all masses, both spring constants and \(\hbar\) equal to one in the reference units for the numerical test. The previously fixed exposure is \(T=9/2\). For nonsymmetric boundary lengths define \(a,b\) by the actual within-triangle circumradii. A smooth choice of the two rotation planes agreeing with the nominal orthogonal planes gives the same second variation. At trivial transport the ground energy has zero first derivative in every infinitesimal rotation. Changes of axes enter at higher order.

For a direct calculation retain common spring \(k>0\), auxiliary stiffness \(\kappa>0\) and unit masses. In an individual rotation plane the two mobile sites of each loop have block diagonal entries \(t+2k\) and off-diagonal entries \(-k\) in the imaginary-frequency matrix, with \(t=\omega^2\). Only one auxiliary arm couples to the two loops, with readout \(y=z_\perp/\sqrt3\). Eliminating the four mobile arms leaves the following scalar quantities,
\[
 F_0(t)=t+\kappa D+\frac{4kt}{3(t+k)},\qquad
 c(t)=\frac{2k^3}{3(t+k)(t+3k)F_0(t)}.
\]
On the two real components of the plane the resulting determinant ratio is \([1+c(t)(1-\cos\delta)]^2\). Integrating its logarithm gives the exact holonomy-dependent change of ground energy,
\[
 E_0(U_A,U_B)-E_0(I,I)
 =\frac{\hbar}{\pi}\sum_{j=A,B}
     \int_0^\infty\log\!\left[1+c(\omega^2)(1-\cos\delta_j)\right]d\omega ,
\]
for orthogonal planes. The identity follows by applying
\(\int_0^\infty\log[(\omega^2+p)/(\omega^2+q)]d\omega
=\pi(\sqrt p-\sqrt q)\) to each positive normal mode. In particular \(Z=\partial_\delta^2 E_0=(\hbar/\pi)\int_0^\infty c(\omega^2)d\omega>0\). The flat energy \(E_0(I,I)\) depends on the two triangle shapes alone and contributes zero to both mixed derivatives. The full dynamical phase \(S_{\rm osc}=-TE_0\) therefore gives
\[
              M_A^{\rm osc}=M_B^{\rm osc}
              =\frac{TZ}{3}(a^{-2}+b^{-2})>0 .
\]
At \(a=1,b=2\) both oscillator entries are \(+0.0161503518\); the stationary Regge entries are \(-2/21\) and \(-1/84\). Even when the oscillator is added to either pre-existing bare coarse action, the previously zero entry acquires the positive sign. The required refinement correction on that entry is negative.

Positive masses and spring constants can be rescaled smoothly with the within-triangle shapes. With a positive exposure of the same dependence, the sign persists. At \(x=0\) the mass-normalized oscillator matrix is a scalar-pinned connection graph Laplacian up to the positive diagonal weights of the readout. The auxiliary arm parallel to the source decouples. Expanding the heat trace in closed walks about a sufficiently large scalar diagonal shift bounds each walk's trace by its value at trivial orthogonal holonomy. The two orientations of a triangular walk contribute a strict positive loss at quadratic order for a changing simple rotation. The positive integral representation of the matrix square root reverses the heat-trace inequality and gives a strict minimum of the zero-point energy at flat transport. This explains the sign without fixing the mode frequencies numerically.

The test fixes a convention for proper exposure and for the boundary momenta conjugate to squared edge lengths. A scalar added on the entire boundary can shift either answer. A term coupling two boundary tetrahedra can already affect these mixed derivatives. A clock or a bare frequency that independently depends on the cross lengths can also give the flat energy a separate contribution. The location of those extra dependencies is physically distinguishable in this model. None is measured by the two hinge transports alone. The comparison concerns a Euclidean cell phase with a prescribed ground-state exposure.

The verifier computes the full 15-edge Regge Hessian, checks both entries by approaching through fully curved stationary stars, and evaluates all twenty-four oscillator frequencies at independently perturbed boundary edges. At four shapes the extrapolated finite differences agree with the frequency integral within \(4\times10^{-9}\). [Executable boundary test](scripts/tensor_regge_boundary_momentum.py)
