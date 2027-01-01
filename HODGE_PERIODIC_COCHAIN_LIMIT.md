# Fixed-mass vacuum energy of the local periodic cochain lattice

On a smooth four-torus, the complete mass-filtered vacuum trace of the local forward-difference cochain model converges at every fixed \(M>0\), also after two derivatives of the geometry. The coefficient matrices \(G_0,G_1,G_2\) may vary with position, mix components, and need not be metric-induced. The convergence is uniform on compact families of smooth uniformly positive densities with continuous parameter derivatives through the measured order. This uses all lattice modes, including harmonic modes, with the same regulator for all the physical species. [Mass filter and finite Hamiltonian](HODGE_VACUUM_CURVATURE.md) · [Dodziuk on discrete Hodge approximation](https://www.maths.ed.ac.uk/~v1ranick/papers/dodziuk.pdf)

## Quotient and Fourier bounds

Use a coordinate torus of period \(2\pi\), a uniform mesh \(h=2\pi/N\), and identify a \(p\)-cochain with its coordinate form components at the starting vertex, scaled as a component density rather than an integrated face value. The inner products are \(h^4\sum_x u(x)^*G_{p,h}(x)v(x)\), with the matrices sampled from the given continuous densities. For each orientation choice \(\eta_j=\pm1\), the exterior derivative in direction \(j\) wedges with \(dx^j\) and applies the Fourier multiplier

\[
 s_{h,j}(\xi)=\eta_j(e^{i\eta_j h\xi_j}-1)/h .
\]

These differences commute, so \(d_{p+1,h}d_{p,h}=0\). On a centered Brillouin zone there is one joint zero, and \(2|\xi|/\pi\le |s_h(\xi)|\le|\xi|\). Identify grid forms isometrically with their trigonometric polynomials. Nyquist choices for even \(N\) can use either centered half-open convention.

For either \(d=d_0\) or \(d_1\), use the **unweighted** domain splitting into \(K=\ker d\) and \(E=K^\perp\). The same letters denote the projections. The continuous image is closed by the Fourier gap at \(\xi\ne0\). The positive squared singular values in the density inner products are the generalized eigenvalues of the pencil on \(E\)

\[
 A=d^*G_{p+1}d,\qquad
 B=EG_pE-EG_pK(KG_pK|_K)^{-1}KG_pE .
\]

Indeed the numerator is unchanged by adding a kernel vector, and minimizing the denominator norm over that vector gives the quotient metric \(B\). Equivalently, this minimizer supplies the unique representative weighted-orthogonal to the kernel. \(B\) is bounded above and below by the same uniform upper and lower density constants. Stars in this pencil are ordinary unweighted adjoints. Positive \(A\) in the continuum is understood as a closed form on \(\operatorname{dom}d\cap E\). These statements also hold on each finite grid. By the Hodge splitting, positive spectra of \(\Delta_1\) are the union of the two pencils for \(d_0,d_1\), with multiplicity. \(\Delta_0\) only uses the first. The zero-mode multiplicities are the Betti numbers \(4,1\), respectively, on every grid and in the continuum.

On \(E\), the unweighted operator \(d^*d\) is the scalar Fourier multiplier \(|s_h|^2\), or \(|\xi|^2\) in the continuum. This follows from the wedge–contraction anticommutator. Min–max comparison through the pencil already gives a uniform bound \(C(1+\Lambda)^2\) on the number of positive levels up to \(\Lambda\), independent of the mesh. To control derivatives of spectral traces without assigning differentiable labels to crossing levels, use the resolvents below.

## A trace-class integrand with two dominated derivatives

The four-mass filter has the exact representation

\[
 f_M(\lambda)=\frac{M^6}{\pi}\int_{[0,1]^3}\int_0^\infty
 \frac{s^{-1/2}}{[\lambda+u]^3}\,ds\,dt,\quad
 u=M^2(1+t_1+t_2+t_3)+s .
\]

This follows by integrating the third derivative of the square root, and then using \(\mathrm B(1/2,5/2)=3\pi/8\). For either pencil define \(R=(A+u B)^{-1}B\) on \(E\), extended by zero on its complement. Its trace cube is precisely the sum of \((\lambda+u)^{-3}\) over positive squared singular values. In particular the harmonic contributions can be handled separately even when changing densities moves the harmonic representatives.

Put \(J=(u+d^*d)^{-1/2}E\) and consider the bounded operator on the whole unweighted space

\[
 D=(dJ)^*G_{p+1}(dJ)+u J B J+(1-E),\quad
 R=J D^{-1}J B .
\]

The positive form comparison gives \(D\ge\min(1,c)I\) with uniform \(c>0\). Both \(dJ\) and \(\sqrt uJ\) have norm at most one. In the trigonometric embedding, the following steps apply to each fixed \(u>0\).

1. \(E_h,K_h\) converge strongly to \(E,K\): their bounded matrix symbols converge at each fixed frequency. Here \(K_h\) is taken inside the finite grid space, and both projections are zero off that space. \(d_h J_h\) and its adjoint converge strongly for the same reason. The sampled multiplication matrices and their parameter derivatives converge strongly, as do their adjoints. On each finite Fourier input this is convergence of the trigonometric interpolants of a smooth function, extended to general inputs by the uniform operator norm. One may extend a grid multiplication by the identity on its unused complement.
2. In the Schur expression for \(B_h\) use the inverse of \(K_hG_{p,h}K_h+I-K_h\), then compress back to \(K_h\). Uniform coercivity and the resolvent identity give strong convergence of this inverse, hence of \(B_h,D_h^{-1}\). For each of their first and second derivatives the differentiated inverse formula gives the same result, with uniform operator bounds independent of \(h,u\). The adjoints satisfy the same estimates. There are no derivatives of the unweighted Fourier subspaces.
3. \(J_h\to J\) in the Schatten class \(S_6\). This follows from finite-frequency convergence and the summable tail \(\sum_{\xi\ne0}(u+c|\xi|^2)^{-3}\). By Schatten Hölder the products \(R_h\) and their first two derivatives converge in \(S_3\). Bounded strong convergence of intervening factors suffices by approximating the compact \(J\)'s in \(S_6\) with finite rank; the adjoint convergence also controls right factors. Consequently all derivatives through order two of \(\operatorname{Tr}R_h^3\) converge.

For dominance each derivative through order two satisfies

\[
 \|\partial^\ell R_h\|_{S_3}^3
 \le C\|J_h\|_{S_6}^6
 \le C\sum_{\xi\in\mathbb Z^4\setminus\{0\}}(u+c|\xi|^2)^{-3}
 \le C_M/(1+u).
\]

The final inequality follows by summing four-dimensional shells, using \(u\ge M^2\). Differentiating a product of three resolvents distributes derivatives among three \(S_3\) factors, giving the same bound for the differentiated trace. The resulting \(s^{-1/2}/(1+u)\) is integrable. Dominated convergence now proves convergence of the trace and its first two derivatives. The preceding strong and Schatten convergence is uniform on compact parameter sets: the finite-frequency tests converge uniformly there and the common norm and tail bounds extend them to the required spaces. Alternatively apply the argument along any converging parameter sequence in a compact chart. No analyticity of the shape parameters is needed.

The proof applies unchanged to every one of the sixteen orientation choices. Their average has the same limit; a direct sum of sixteen carrier copies gives sixteen times the energy. A periodic centered-difference stencil has additional polarization cones and would require a different counting argument.

## A variable-density check with a known continuum response

Pull the flat torus metric back by \(y^1=x^1+B\sin x^1\), keeping the other coordinates fixed, and multiply its two-form density by \(t=1.45\). The continuum signed trace then has a nonzero value independent of \(B\). The lattice product splitting gives the full vector-minus-four-scalars trace as \(3\sum_\lambda[f_M(t\lambda)-f_M(\lambda)]\), where \(\lambda\) ranges over the scalar lattice spectrum with multiplicity. Indeed, in the warped coordinate the weighted derivative has equal scalar and one-form squared singular spectra including their one zero each. The product with the three ordinary circles gives four copies of the scalar spectrum on one-forms before the scaling by \(t\). After that scaling the exact modes keep their old energies and the coexact squared singular values acquire the factor \(t\).

At \(M=0.65\), \(B=0.4\), an independent direct assembly of both cochain matrices on a \(5\times2\times2\times2\) grid reproduces the reduced trace within \(1.6\times10^{-15}\). On four-dimensional hypercubes increasing from \(8^4\) to \(64^4\), the absolute trace change caused by the warp drops from \(0.0122\) to \(0.000506\). Centered first and second parameter differences drop from \(0.0578\) and \(0.1133\) to \(0.00216\) and \(0.00189\), respectively. The continuum values of both derivatives are zero by the coordinate pullback. The script also bounds the nonzero continuum trace independently with Jacobi's four-square count. [Executable spectral and cochain check](scripts/tensor_hodge_periodic_limit.py)

## Transferring the periodic construction to the finite Regge star

The rounded double \(D\) of the nine-simplex four-ball has the standard PL type of \(S^4\): combinatorially it is the boundary of a convex five-dimensional bipyramid over the flat boundary polytope. Use the standard compatible smooth structure on this sphere for the rounding. Select a regular point inside a top-dimensional simplex well away from its faces. On a compact nondegenerate parameter chart, a small fixed physical Euclidean ball about this point fits entirely inside the region where the rounded metric is flat. Its isometric identification with the standard ball can be chosen smoothly in the lengths by choosing a smooth orthonormal frame there.

Excise a ball in this flat patch and an equal ball from the interior of a flat four-torus. Join the two Euclidean collars by a fixed smooth neck of scale \(\rho\), matching the Euclidean collars on open subannuli. For example use a warped product with round \(S^3\) cross sections and a smooth strictly positive radius function agreeing with the two outward Euclidean radial coordinates at the ends. The resulting standard connected sum \(S^4\# T^4\) is diffeomorphic to \(T^4\). Use the smooth ball identifications and fix a torus coordinate identification locally in the edge parameters; these choices provide smooth periodic density matrices. The original flat pieces removed or appended have zero scalar curvature, and the neck contributes a known \(p\)-independent constant \(C_{\rm neck}\rho^2\) because volume scales as \(\rho^4\) and scalar curvature as \(\rho^{-2}\).

This torus has a different fixed-mass spectrum from the rounded sphere. After the **smooth large-\(M\) limit**, its scalar curvature functional equals that of the rounded sphere up to the constant neck term. Apply the local cochain result first as \(h\downarrow0\) at fixed \(M,\epsilon,\rho\). Next take \(M\to\infty\), then remove the Regge rounding \(\epsilon\) and shrink the neck \(\rho\) (or subtract its known scalar contribution). With the normalization \(-1/(4c_RM^3)\) of the smooth construction, the iterated result is the open Regge action, including its boundary term and first two edge derivatives. The edge derivatives of the scalar neck term vanish even at fixed \(\rho\). All bounded-geometry estimates in the first two limits are at fixed rounding and neck radii. This construction supplies no common convergence rate when all scales vary together. [Parametric rounding and boundary normalization](REGGE_PARAMETRIC_ROUNDING.md) · [Smooth four-mass coefficient](HODGE_VACUUM_CURVATURE.md)
