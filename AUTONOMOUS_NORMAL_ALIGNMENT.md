# An autonomous positive alignment energy and its extra vacua

A local, bounded Hamiltonian can align the oscillator normals on a connected three-dimensional lattice without putting any normals into the Hamiltonian. Its product ground states have one common symmetric Gaussian parameter. That parameter has six real components. Future timelike normals account for three of them. A finite-volume linear Hamiltonian preserving every exact product vacuum of this boost family necessarily preserves the larger analytic family. [Onsite clock, three-spin experiment and geometric transport](FLAT_SLICE_SPIN_HOLONOMY.md)

## Certifying a normal from the local state

Use the two onsite oscillators, boost generators \(K_i\), rest clock \(E=(N+1)/2\) and spatial clock components \(V_i\) of the linked calculation. Work on the odd-occupation sector. The eigenvalues of \(n^0 E+\mathbf p\cdot V\) are \(1,2,\ldots\) for each unit future normal \(n=(n^0,\mathbf p)\). In any reduced state with finite clock first moments let \(e=\langle E\rangle,\;\mathbf v=\langle V\rangle\). The expectation inequality \(n^0 e+\mathbf p\cdot\mathbf v\ge1\) holds at every future normal. Minimizing over normals gives
\[
 \mu=\sqrt{e^2-|\mathbf v|^2}\ge1,\qquad
 n_*=(e,-\mathbf v)/\mu,\qquad
 1-\mathrm{tr}(P(n_*)\varrho)\le\mu-1 .
\]
Here \(P(n_*)\) is the corresponding doublet projection. The lower bound on the functional for all normals first excludes spacelike and null expectation vectors. Its unique minimizer then gives the displayed result by the unit excitation gap. Equality \(\mu=1\) certifies exact support in a physical normal doublet. This measurement uses three spatial expectations and one clock expectation, and works for mixed and entangled reduced states.

Using the corresponding Lorentz scalar as a two-copy operator does not itself select the desired vacua. On two rest doublets \(E_xE_y-\sum_i V_{xi}V_{yi}\) has expectation one. Its off-doublet squared norm operator is \(3I/4-(\sigma_x\cdot\sigma_y)/8\), where the subscripts label the two sites. This follows by contracting the two identical local Gram matrices \(\delta_{ij}I/2-i\epsilon_{ijk}\sigma_k/4\). It is strictly positive in both the doublet-pair triplet and singlet sectors.

## A local beam-splitter interaction

Write \(c_{x\alpha}\) for the modes, with \(\alpha=\uparrow,\downarrow\). On each nearest-neighbor edge define
\[
 L_{xy}=-i\sum_\alpha(c_{x\alpha}^\dagger c_{y\alpha}-c_{y\alpha}^\dagger c_{x\alpha}),
 \qquad B_{xy}=\mathbf1_{\{|L_{xy}|\ge4\}} .
\]
The Hamiltonian is the sum of these positive projections and onsite projections penalizing even particle number. All terms are bounded. The bond generator can be measured by a fixed beam splitter and an occupation-number difference. Reversing the parity at one site changes the sign of \(L\), so the bond projection preserves both onsite parities. The orbital rotation mixing the two sites is real. It commutes with identical onsite spin rotations and identical squeezes, since these squeezes create a quadratic pair summed over the two site labels. In the initial sector with one boson per site the total degree is two and \(|L|\le2\). Every globally boosted product of one-spinor states is therefore an exact zero-energy ground, with arbitrary local spinor directions.

Among products from the physical normal family, vanishing bond energy requires the normals to agree. Use a common boost and rotation so one site is at rest and the other has rapidity \(\chi\) along \(z\). Write \(z=\tanh^2(\chi/2)\). At total occupation four only the state with three bosons at the boosted site contributes. From the explicit squeezed-state coefficients, this component is \(-2i(1-z)\sqrt z K_{xz}\psi\), up to a common phase for the chosen spin frames. Here \(\psi\) is the unsqueezed pair of spinors. With \(P\) the two-rest-site projection, in the usual ordered spinor basis,
\[
 P K_{xz} B_{xy} K_{xz} P
 =\frac1{192}\begin{pmatrix}
 36&0&0&0\\
 0&24&24&0\\
 0&24&24&0\\
 0&0&0&36
 \end{pmatrix}.
\]
At total degree four this follows directly by replacing \(B\) with \(L^2(L^2-4)/192\). Its triplet eigenvalues are \(3/16,1/4,3/16\), and its singlet eigenvalue vanishes. A product spinor has triplet probability at least \(1/2\). Orthogonality of different total occupations yields the rigorous lower bound
\[
 \langle B_{xy}\rangle\ \ge\ \tfrac38 z(1-z)^2 .
\]
It is strictly positive for every nonzero finite relative rapidity. For small relative rapidity the lower bound starts at \(3\chi^2/32\). It gives no uniform lower bound as the relative rapidity tends to infinity. On a connected lattice a product of physical normal spinors has zero energy precisely when all normals agree.

## Exact product ground classification

Represent each pure odd onsite state by its holomorphic Bargmann function on two complex variables. Monomials divided by square roots of factorials form the occupation basis. Suppose a bond product \(F(z)G(w)\) belongs to the kernel of \(B\). Diagonalizing the site rotation uses the variables \((z\pm i w)/\sqrt2\). In degree \(n>2\), putting all particles in one of the two rotation eigenmodes gives charge magnitude \(n\), so that component vanishes. Setting the other eigenmode to zero shows \(F(z)G(iz)\) is of total degree at most two. Both factors are odd and nonzero. Their product is therefore a nonzero homogeneous quadratic equal to the product of their linear parts. In particular each of those linear parts is nonzero.

For clarity, write \(l=F_1\), and fix a generic complex vector \(v\) on which both linear parts are nonzero. On this line \(F(tv)/(t l(v))\) is zero-free and has an entire logarithm with value zero at \(t=0\). The Bargmann bound \(|F(z)|\le\|F\|\exp(|z|^2/2)\), and the same bound on the reciprocal using the other factor, bound the absolute value of the real part of that logarithm by \(C_v(1+|t|^2)\). Fourier coefficients on increasingly large circles show its degree is at most two. Oddness of \(F\) makes the logarithm even. Hence \(F(tv)=t l(v)\exp[c(v)t^2]\). Comparing degrees three and five gives the polynomial identity \(F_3^2=2 l F_5\). Since the linear polynomial \(l\) divides \(F_3^2\), it divides \(F_3\), and \(c=F_3/l\) is a quadratic polynomial. The resulting form for \(F\) extends from generic lines to every \(z\).

Writing the same form for \(G\) in the original variables, the degree-two product condition forces their symmetric Gaussian matrices to agree. Conversely a common Gaussian factor on the two sites is invariant under the real site rotation. Its residual linear factor on each site produces only charges \(0,\pm2\). Thus the pure product grounds on every connected graph containing an edge are exactly
\[
 F_x(z)=l_x(z)\exp(z^t A z/2),\qquad A=A^t,\quad\|A\|_{\rm op}<1 ,
\]
with *one common complex matrix* and arbitrary nonzero linear spinor functions. The norm criterion follows by Takagi diagonalization of the symmetric matrix and the Bargmann Gaussian integral. Equality of a singular value to one leaves an undamped real line and gives no normalizable state. This classifies product states. The ground space also contains their linear spans and may contain further entangled states.

## A measurable extra ground and a general obstruction

The physical boost family is \(A=-i\tanh(\chi/2)(\hat n\cdot\sigma)i\sigma_y\). Every nonzero such matrix has two equal singular values. A uniform product with orbital \(z_\uparrow\exp(\lambda z_\uparrow^2/2)\), \(0<\lambda<1\), has only one nonzero singular value. It is nevertheless an exact ground on every bond. For \(\lambda=\tanh r\) the occupied mode has mean number \(1+3\sinh^2r\) and real pair mean \(3\sinh r\cosh r\). This gives \(\mu^2=1+3\sinh^2r/4\). At \(\lambda=1/2\) the measured squared invariant is \(5/4\), distinguishing this vacuum from every physical normal.

This degeneracy extends to other linear Hamiltonians with the same proposed finite-volume ground states. Fix the local linear orbitals and form their product times \(\exp(\sum_x z_x^t A z_x/2)\). It is a Hilbert-valued holomorphic function of the three independent complex entries of \(A\) on the connected domain \(\|A\|<1\), by uniform Gaussian integrability on compact subsets. Physical boosts sweep an open real ball in a maximally totally real linear subspace. The three matrices \(-i\sigma_j i\sigma_y\) are a complex basis of the symmetric matrices. If a closed ground eigenspace contains the products for every physical normal and these spinors, apply its bounded complementary projection. The resulting holomorphic vector vanishes on that real ball. All Taylor coefficients vanish by differentiation along its three independent real axes, and analytic continuation gives zero throughout the domain. Constants needed for normalizing the states do not affect ground membership. The argument permits unbounded Hamiltonians with a closed ground eigenspace.

Accordingly no finite-volume Hamiltonian can keep all of these physical normals and spinor products as exact ground states while lifting just the extra common complex squeezes. This proof permits interactions between any sites. It does not treat approximate vacua, a different microscopic encoding, or selecting a sector by infinite-volume boundary conditions. The aligned model supplies neither an independent curved spacetime nor a propagating helicity-two sector. [Four-mode bond and frame-invariant checks](scripts/tensor_flat_slice_spin_holonomy.py)
