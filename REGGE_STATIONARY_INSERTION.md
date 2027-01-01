# An interior stationary insertion for an open family of four-dimensional Regge cells

Consider six boundary vertices arranged in two triangles \(A,B\) in \(\mathbb R^4\), with transverse affine planes meeting inside both triangles. Introduce one interior vertex \(O\) and use the nine four-simplices \(O\,i\,j\,k\,l\) with \(i,j\in A,\ k,l\in B\). Use the Euclidean flat-simplex action \(S=\sum A_t\delta_t\) including its exterior-angle boundary term, with no cosmological constant. There are six independent interior squared edge lengths. The reference triangles are orthogonal and equilateral, centered at zero, with circumradii \(R_A=1,\ R_B=\sqrt2\).

**Local existence.** For every boundary assignment of the fifteen squared lengths in a sufficiently small open neighborhood of this example, there is an interior stationary solution of all six radial equations near the centered refinement. On the flat-embeddable boundary hypersurface the four-dimensional freedom to move \(O\) remains. Off that hypersurface the constructed solution is locally unique near the selected insertion, and four curvatures of the reduced action are nonzero of quadratic order in the transverse boundary displacement. The result includes nonsymmetric nearby shapes. Global existence for arbitrary boundary data, an exact displacement symmetry, and equality with either coarse on-shell action are separate questions. [Common 3-to-3 refinement](scripts/tensor_regge_radon_star.py) · [Broken Regge displacement symmetries](https://arxiv.org/abs/0905.1670)

## Unfolding the exact equations

Locally the squared distances of six affine-spanning points in four dimensions have rank fourteen. To see this, fix five affinely independent Euclidean vertices up to isometry by their ten squared distances, then locate the sixth by four independent distance differences. Its remaining distance supplies one scalar compatibility condition. Equivalently, if \(\sum\lambda_i=\sum\lambda_iX_i=0\) is the affine dependence with \(\sum_A\lambda_i=1,\ \sum_B\lambda_i=-1\), a nonzero normal covector to the distance map is \((\lambda_i\lambda_j)_{i<j}\). Its pairing with the variation \(h\) that adds one to each squared cross-edge length and zero to within-triangle lengths is \(-1\). Therefore all nearby boundary lengths can be written uniquely in a local chart as \(s=\sigma(b)+u h\), where \(b\) are fourteen flat data and \(u=0\) is the flat locus. Use a smooth choice of Euclidean realization \(X_i(b)\).

Write each squared radial length as \(r_i=|X_i(b)-x|^2+t_A\) for \(i\in A\), and similarly with \(t_B\) on \(B\). These are local coordinates on all six radial lengths. A vanishing variation in the differences within each group forces \(dx\) perpendicular to both triangle planes, hence zero; then both height variations vanish. The nine simplex volumes and the hinge areas stay positive in a neighborhood of the reference point, so the action is analytic in these coordinates.

At \(u=0,\ t_A=t_B=0\), every nearby \(x\) gives a flat stationary subdivision. At the reference insertion the two-height Hessian has

\[
 K=\begin{pmatrix}27/2&81/4\\81/4&27/4\end{pmatrix},
 \qquad \det K=-5103/16 .
\]

Solve \(\partial_{t_A,t_B}S=0\) analytically by the implicit function theorem and denote the reduced action by \(S_{\rm red}(b,u,x)\). Its value at \(u=0\) is independent of \(x\). Its first \(u\)-derivative there is also independent of \(x\): all internal deficits vanish, and the boundary triangle areas and exterior angles are those of the fixed ambient boundary. The Euclidean Schläfli identity gives the first variation using only these angles times the area variations. Taylor's formula consequently gives an **exact** local factorization

\[
 S_{\rm red}(b,u,x)=C_0(b)+uC_1(b)+u^2 G(b,u,x),\qquad
 G(b,0,x)=\tfrac12\partial_u^2 S_{\rm red}(b,0,x).
\]

The reference \(D_3\times D_3\) symmetry fixes \(x=0\), preserves \(h\), and has no invariant spatial covector. Thus \(G_x(b_*,0,0)=0\). The exact certificate below gives

\[
 \nabla_x^2\,\partial_u^2 S_{\rm red}(b_*,0,0)
  =-\tfrac{81}{49}\,I_{A}\ \oplus\ -\tfrac{324}{49}\,I_{B}
\]

in orthonormal Cartesian coordinates on the two planes. Applying the implicit function theorem to \(G_x=0\) now gives the smooth insertion \(x=x(b,u)\). At \(u\ne0\) it solves the original reduced stationarity equations, since \(\partial_x S_{\rm red}=u^2G_x\). Together with the two height equations this solves all six radial equations without dropping higher powers of \(u\). The Schur complement in these coordinates is \(u^2G_{xx}\), which remains negative definite for sufficiently small \(u\). The full interior Hessian then has one positive and five negative eigenvalues in the stated action convention. This is stationary selection of the insertion, with broken translation modes on the nearby curved branch.

## Rational certificate for the four curvatures

Symmetry forces the position Hessian to be scalar on each of the two independent triangle planes and to have zero cross block. To determine the two scalars, move \(x\) along \(x=s X_{A0}\) or \(s X_{B0}\). On either axis \(O\) is inside the corresponding original coarse triangle. For example, on the \(A\) axis the nine cells are an exact subdivision of the three coarse simplices \(A\cup\{k,l\}\). This subdivision persists as \(u\) varies by keeping the three barycentric weights \(p_i\) of \(O\) in \(A\) fixed. The refined deficits are zero except on the three subtriangles of \(A\), where they equal the original \(\delta_A\). The coarse action is independent of \(s\). Differentiating the heights' residuals on this subdivision at \(u=0\) gives \((g_A\,\delta_A',0)\), where

\[
 g_A=\sum_{\{i,j,k\}=A,\ i<j}\frac{\ell_{ij}^2}{8p_k\,\mathrm{area}(A)}
     =\frac{1}{2\sqrt3}\sum_i p_i^{-1}.
\]

Each subtriangle's contribution follows by adding \(t_A\) to its squared altitude over edge \(ij\). The squared cross-edge shift leaves the coarse angle's two projected radii with squared norms \(R_B^2+u\) and inner product \(-R_B^2/2+u\). Therefore \(\delta_A'=3\sqrt3/R_B^2\). The Schur complement giving \(\partial_u^2 S_{\rm red}\) differs from the constant coarse Hessian along the axis by

\[
 -\frac{9}{4R_B^4}\left(\sum_i p_i^{-1}\right)^2(K(s)^{-1})_{AA}.
\]

Interchanging triangles gives the other axis. Along either line the weights are \(((1+2s)/3,(1-s)/3,(1-s)/3)\), and \(\sum p_i^{-1}=9+18s^2+O(s^3)\).

The independent executable computes \(K(s)\) through quadratic order with rational Taylor polynomials. In each triangle use basis vectors with Gram entries \(R^2(1,-1/2;-1/2,1)\) and vertices \((1,0),(0,1),(-1,-1)\). For a simplex based at \(O\) let \(g\) be the four-vector Gram matrix, \(q=g^{-1}\), and \(h_i^\alpha\) the indicator for a squared radial height variation in group \(\alpha\). Then \(g'_{ij}=(h_i^\alpha+h_j^\alpha)/2\), \(q'=-qg'q\). For the hinge through \(O,u,v\) opposite the pair \(i,j\), its contribution to \(K_{\alpha\beta}\) is

\[
 -\frac{\sqrt{\det g}}{4(g_{uu}g_{vv}-g_{uv}^2)}
 \big[g_{vv}h^\alpha_u+g_{uu}h^\alpha_v-g_{uv}(h^\alpha_u+h^\alpha_v)\big]
 \left[q'_{ij}-\frac{q_{ij}}2
       \left(\frac{q'_{ii}}{q_{ii}}+\frac{q'_{jj}}{q_{jj}}\right)\right]_{\beta}.
\]

This follows from the two-by-two complementary minor identity for \(q\), the triangle area derivative, and \(\cos\theta=-q_{ij}/\sqrt{q_{ii}q_{jj}}\). In the chosen basis \(\sqrt{\det g}\) is \(3/2\) times the absolute determinant of the four coordinate vectors, linear in the insertion on this chamber. Every Taylor evaluation therefore uses exact rational arithmetic. Summing the nine simplices, inverting the two-height matrix, and dividing the two axis derivatives by their squared Cartesian speeds gives the eigenvalues above. [Exact coefficient verifier](scripts/tensor_regge_stationary_insertion.py)

## Every positive radius ratio

The same local existence and inertia theorem holds around **each** centered pair of orthogonal equilateral triangles with positive radii. Write \(a=R_A^2,\ b=R_B^2\). The two-height Hessian and its determinant at the centered insertion are

\[
 K=\frac{27}{2}
 \begin{pmatrix}a^{-1}&a^{-1}+b^{-1}\\a^{-1}+b^{-1}&b^{-1}\end{pmatrix},
 \qquad
 \det K=-\frac{729(a^2+ab+b^2)}{4a^2b^2}.
\]

The two Cartesian eigenvalues of \(\nabla_x^2\partial_u^2 S_{\rm red}\), each of multiplicity two, are

\[
 \lambda_A=-\frac{81a^2}{(a^2+ab+b^2)^2},\qquad
 \lambda_B=-\frac{81b^2}{(a^2+ab+b^2)^2}.
\]

In particular, at equal radii all four are \(-9/a^2\). Thus co-sphericity of the six boundary vertices at this ratio preserves nondegeneracy. There is no change of signature or bifurcation from vanishing of these eigenvalues at any finite positive radius ratio. Existence neighborhoods can depend on the radii; these formulas give no uniform neighborhood into the degenerate shape limits.

For the verification set \(a=1,\ r=b/a\), compute all Taylor coefficients in the rational function field \(\mathbb Q(r)\), and use \(\sqrt{\det(\mathrm{metric})}=3r/4\) on the positive branch. On the \(A\) axis every first derivative of \(K\) vanishes and the quadratic Taylor coefficient is

\[
 [s^2]K(s)=\frac{1}{2r}\begin{pmatrix}
     243r+216&81r+189\\81r+189&54
 \end{pmatrix}.
\]

Substitution in the axis Schur formula gives \(-81/(1+r+r^2)^2\). A separate evaluation on the \(B\) axis gives \(-81r^2/(1+r+r^2)^2\) after dividing by the squared path speed \(r\). The angular minors have positive denominators for every \(r>0\), since each simplex remains nondegenerate at the center. Scaling every edge by \(R_A\) multiplies the Regge action by \(a\), while \(u\) scales as \(a\) and \(x\) as \(\sqrt a\); this restores the two general expressions. The code checks identities in \(\mathbb Q(r)\) before specializing a parameter. [Symbolic two-axis certificate](scripts/tensor_regge_stationary_insertion.py)

## Cubic change of the position Hessian

For \(a=1,\ b=2\), let \(H_A(u),H_B(u)\) be the Cartesian diagonal entries of the position Hessian of \(S_{\rm red}\) at the centered stationary insertion. Keep the flat Cartesian chart fixed as the nine squared cross-edges shift by \(u\). The expansions are

\[
 H_A(u)=-\frac{81}{98}u^2+\frac{891}{4802}u^3+O(u^4),\qquad
 H_B(u)=-\frac{162}{49}u^2+\frac{10854}{2401}u^3+O(u^4).
\]

An exact Taylor calculation uses the two nonlinear height equations and the corresponding angle and area derivatives. An independent 85-digit check solves the height equations at each signed \(u\), projects the two opposite rays onto the normal plane of every hinge for its opening angle, and differentiates the six radial residuals. Symmetry makes the mixed height-position derivatives vanish at the center. Stationarity removes terms involving the second derivative of squared edge lengths along a Cartesian translation. The test at \(|u|=10^{-11}\) agrees with both cubic coefficients to \(10^{-20}\). [Exact formal calculation](scripts/tensor_regge_cubic_insertion.py) · [Independent nonlinear saddle calculation](scripts/tensor_regge_cubic_position_response.py)

For nonlinear comparisons the definition of the measured position matters. A common transformation \(x=(1+c u)\tilde x\) shifts both ratios of cubic to quadratic coefficients by \(2c\), as does \(u=\tilde u+c\tilde u^2\). Their difference in the order \(A-B\) is \(8/7\) and is unchanged by either common adjustment. Position gains that vary independently in the two planes can alter this difference.

The plane coefficients also distinguish proposed microscopic dynamics. Positive length-dependent springs on the six vertices fail the response-ratio test. A positive oscillator coupled to dual face rotations reproduces both fourth derivatives across the equilateral family, then disagrees with the fifth derivatives in the same displacement coordinates. [Connected spin-vacuum comparison](SPIN_GRAPH_REGGE_RESPONSE.md) · [Oscillator construction and higher-order test](DUAL_HINGE_VACUUM_RESPONSE.md)
