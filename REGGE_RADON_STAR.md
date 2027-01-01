# A common Regge refinement gives the curvature correction and exposes a remaining force

Eliminating two squared lengths from an actual four-dimensional Regge refinement fixes the previously calibrated hinge correction. It makes the two linearized boundary responses agree on general flat circuit data whenever the two physical interior directions form a nonsingular block. An exact rational example leaves a force in one of the other four interior directions proportional to the **square** of the boundary perturbation. Thus the agreement of linearized boundary responses is insufficient to select an unrestricted stationary mesh. [Earlier 3↔3 boundary force and hinge calibration](REGGE_VERTEX_WARD.md) · [Dittrich and Steinhaus, four-dimensional move Hessians](https://arxiv.org/abs/1110.6866)

## The common refinement and its stationary reduction

Use \(\sum_{\rm int} A_t\delta_t+\sum_{\partial} A_t\psi_t\), with positive interior deficit in the action and zero cosmological constant. All boundary coordinates \(b_{ij}\) and radial coordinates \(s_i\) are squared Euclidean lengths. The two triangulations of a nondegenerate flat \(3\leftrightarrow3\) circuit have interior triangles \(A\) and \(B\), on disjoint triples of the same six boundary vertices. Their planes intersect at the Radon point \(O\) inside both triangles, with positive normalized barycentric coordinates \(\alpha_a,\beta_b\). Subdivide at \(O\). Each coarse triangulation becomes the same nine 4-simplices, one with vertices \(O\), an edge of \(A\), and an edge of \(B\) for each choice of edges. There are six new radial lengths.

A nearby, individually valid, possibly curved coarse filling \(A\) embeds into this fine action with
\[
 s^A_i=\sum_{a\in A}\alpha_a b_{ai}
          -\sum_{a<a'\in A}\alpha_a\alpha_{a'}b_{aa'} .
\]
This is the squared distance to the barycentric point computed in each coarse simplex containing vertex \(i\); use \(b_{ii}=0\). The same expression with \(\beta,B\) embeds the other filling. Each section retains its own complete coarse action exactly. Only the three subtriangles partitioning the original interior hinge carry a deficit, with that same deficit on all three. Every boundary triangle retains its original exterior angle. The fine radial gradient on the first section consequently equals
\[
 g_A=\kappa_A\delta_A\,(\alpha,0),\qquad
 \kappa_A=\sum_{e\subset A,\ |e|=2}\frac{\ell_e^2}{8\,{\rm area}(A)\,\alpha_{\rm opposite}} .
\]
In fact an in-plane displacement preserves the sum of the three subareas, fixing its gradient direction to \(\alpha\). Adding \(t\) to all three squared lengths adds \(t\) to the square of each subtriangle altitude. Differentiating their areas gives the stated normalization. The \(B\) row is obtained by exchanging the triples.

At their common flat point, the radial gradient vanishes. Moving \(O\) in the ambient \(\mathbb R^4\) gives four Hessian null columns \(ds_i=2(O-p_i)\cdot dO\), including vanishing of the mixed boundary action on these columns. Complete them to the six independent radial variations using \(W=(\mathbf1_A,\mathbf1_B)\). They are independent because \((\alpha,0),(0,\beta)\) annihilate the flat displacements and are dual to these two columns. Let \(H\) be the fine Hessian, \(K=W^TH_{ss}W\), and \(D_A=\partial_b s^A\). The coarse Hessian \(H_A\) is the fine Hessian pulled back through \((I,D_A)\), since the radial gradient vanishes and the section is affine. For invertible \(K\), eliminating its two rows gives
\[
 H_{\rm eff}
 =H_A-R_A^T K^{-1} R_A
 =H_B-R_B^T K^{-1} R_B,\qquad
 R_A=W^T(H_{sb}+H_{ss}D_A)
    =\binom{\kappa_A\,\partial_b\delta_A}{0}.
\]
The equality follows by completing the quadratic form; it holds along all fifteen boundary directions. Flat tangent displacements have \(\partial_b\delta_A=0\); off the flat hypersurface each section acquires its calculated second-order correction. In particular its contribution to the action is \(-\kappa_A^2(K^{-1})_{AA}\delta_A^2/2\) to this order. This correction uses the whole fine star. With squared lengths in length units \(L^2\), both \(H\) and \(K\) have units \(L^{-2}\), and \(\kappa_A\) is dimensionless.

## The coefficient on the symmetric family is fixed

Take triangles of squared sides \(a,b\) in orthogonal planes, with common center at \(O\). Coordinates in the two non-null columns above are \(x,y\). An apex Gram matrix for any of the nine simplices has \(2\times2\) diagonal blocks with diagonal \(a/3+x\), off-diagonal \(-a/6+x\), and analogously for \(b,y\). Its cross block has all entries \((x+y)/2\). At zero, the interior subtriangles \(OAA,OBB\) meet three simplices each, and \(OAB\) meets four. Differentiating the three deficits gives
\[
 d\delta_{OAA}=9\sqrt3\,dy/b,\qquad
 d\delta_{OBB}=9\sqrt3\,dx/a,\qquad
 d\delta_{OAB}=18(dx+dy)/\sqrt{ab}.
\]
The first two follow from the equilateral angles in the normal plane. For the cross hinge each flat angle is \(\pi/2\). The mixed inverse-Gram element changes by \(-18(dx+dy)/(ab)\); the two diagonal elements are \(4/a\) and \(4/b\). The derivative of its area is \(\tfrac14[\sqrt{b/a}\,dx+\sqrt{a/b}\,dy]\). Summing \(dA\,d\delta\) at the flat configuration yields
\[
 K=\frac{81}{2}\begin{pmatrix}
  1/a & 1/a+1/b\\ 1/a+1/b & 1/b
 \end{pmatrix},\qquad
 \kappa_A=\kappa_B=3\sqrt3/2 .
\]
The stationary correction on either coarse branch is
\[
 +\frac{ab}{3\sqrt3\,(a^2+ab+b^2)}\,
       {\rm area}(\text{interior triangle})\,\delta^2 .
\]
This recovers the calibrated value from the measured Regge action with no fit. The determinant of \(K\) is strictly negative for every \(a,b>0\); the eliminated point is a saddle. A real positive Gaussian integral over both variables needs different dynamics. The use here is a classical stationary reduction. On a skew pair of triangles the two normalized coefficients in the checker are \(0.086581\) and \(0.067367\). The corresponding common boundary Hessian is well defined, but the symmetric equal-coefficient rule does not extend to all shapes.

## Exact cubic obstruction on a rational boundary

In unit length coordinates choose
\[
\begin{split}
 A&=\{(1,0,0,0),(0,1,0,0),(-2,-1,0,0)\},\\
 B&=\{(1,0,1,0),(0,0,0,1),(-1,0,-1,-1)\}.
\end{split}
\]
Their positive Radon weights are \((1/2,1/4,1/4)\) and \((1/3,1/3,1/3)\), respectively, at \(O=0\). Perturb the boundary by \(\tau\) on every cross squared length, keeping all six within-triangle edges fixed. Parameterize the candidate gauge displacement by \(O=(t,0,0,0)\) on the flat orbit. At each \(t\) use the six squared lengths \(|p_i-O|^2+(\mathbf1_A x+\mathbf1_B y)_i\). At the origin \(ds_i/dt=-2p_i^1\) is a genuine flat null direction. The full boundary action and its first \(\tau\) derivative along the flat orbit are independent of \(t\).

Write the Hessian in variables \((\tau,x,y)\). Its physical radial block and its mixed column are
\[
 K=\begin{pmatrix}18&36\\36&18\end{pmatrix},\qquad
 r=\binom{-18}{-18}.
\]
The relaxed direction is \(z=(1,-K^{-1}r)=(1,1/3,1/3)\). Direct exact differentiation along the flat displacement gives
\[
 \partial_t H_{(\tau,x,y)}=
 \begin{pmatrix}9&-27&-9\\-27&45&36\\-9&36&9\end{pmatrix}.
\]
The derivative of the scalar Schur complement is \(z^T(\partial_t H)z=-1\). Indeed changes of the minimizing or stationary \(x,y\) drop out because the corresponding two linearized forces vanish. The implicit-function theorem solves those same two rows of the full analytic Regge action at each nearby \(t,\tau\). If \(S_{\rm rel}\) is evaluated on that saddle, its remaining force is
\[
 \partial_t S_{\rm rel}(0,\tau)=-\tau^2/2+O(\tau^3).
\]
With all displayed vertex coordinates multiplied by \(L\) and \(t\) a physical displacement, the leading coefficient is \(-\tau^2/(2L^3)\). Allowing all four flat position coordinates near the Radon point cannot restore a stationary branch tending to that point for this boundary perturbation: the coefficient in the displayed displacement is continuous and nonzero there, while the zeroth- and first-order actions are constant along the full flat orbit. Another flat insertion may be selected by stationarity, and this test does not exclude such a branch.

All entries in the derivative matrix admit rational arithmetic. For each 4-simplex form its edge-coordinate Gram \(G\), and let \(B\) be the Gram of the five barycentric gradients, computed from \(G^{-1}\). The interior angle opposite vertices \(i,j\) has cosine \(-B_{ij}/\sqrt{B_{ii}B_{jj}}\). For a squared-edge variation \(v\),
\[
 d_v(-\theta)=
 \frac{-d_v B_{ij}+\tfrac12 B_{ij}(d_v B_{ii}/B_{ii}+d_v B_{jj}/B_{jj})}
      {\sqrt{B_{ii}B_{jj}-B_{ij}^2}} .
\]
Here the denominator equals \(2A_{\rm hinge}/|\det(\text{simplex edge coordinates})|\). The area derivative also contains one inverse area, so their product involves only squared area and a rational coordinate determinant on this example. This identity follows by taking the norm of the wedge of the two barycentric gradients, or by complementary minors of the apex Gram. Adding all \(dA\,d(-\theta)\) terms over the nine simplices gives the specified matrix upon differentiation. The term from boundary \(d^2A\,\psi\) is independent of \(t\) and contributes zero to this derivative.

An independent evaluator differentiating full inverse-Gram angles on both sides of the displaced insertion gives \(-1.000000011\) for the Schur derivative. Solving the exact two nonlinear radial equations gives \(\partial_t S_{\rm rel}/\tau^2=-0.5020981,-0.5007145,-0.5002160\) at \(\tau=0.003,0.001,0.0003\), respectively. The result fixes a correlated correction on one four-dimensional cell and identifies the point at which imposing all interior equations is more restrictive. A continuum Ward identity, Lorentzian hypersurface algebra, and a microscopic vacuum measure require independent derivations. [Exact and numerical executable](scripts/tensor_regge_radon_star.py)
