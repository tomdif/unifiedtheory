# Small total curvature on an open four-dimensional Wilson cube

22 December 2026 · Research proof for review · [Application to polar blocking](WILSON_SYM27_PRESSURE.md) · [Earlier boundary estimate](WILSON_BOUNDARY_GAUGE.md) · [Earlier slab gauge](WILSON_DIVERGENCE_GAUGE.md)

## 1. An open cube with no prescribed boundary

Use all vertices, links, faces of $Q_m=\{0,\ldots,m\}^4$, $m\ge1$. Count each positive cell once. Use unit quaternions, counting norms, gradient $D h(e)=h_y-h_x$ for $e=xy$, additive curl $d$, and
$$
 \mathcal H=\ker D^*,\quad U_e=\exp A_e,\qquad
 S(U)=\tfrac12\sum_{p\subset Q_m}|U_p-1|^2 .
$$
Here $A$ is imaginary quaternion valued and the divergence uses only links in the cube, even at boundary vertices. A gauge acts by $U_{xy}\mapsto g_x^{-1}U_{xy}g_y$. There are absolute positive constants $\epsilon,r_0,c,C$ with the following properties.

* $S\le\epsilon$ implies the existence of a representative with
$$
          A\in\mathcal H,\qquad \|A\|_4+\|dA\|_2\le C\sqrt S.          \tag{1}
$$
Two representatives in $\mathcal H$ with sufficiently small $\ell^4$ norms differ by constant conjugation. For gauge transformations fixed to identity at one root, the small representative is unique.
* For $0<r\le r_0$ consider all gauge orbits meeting the ball $\mathcal D_r=\{A\in\mathcal H:\|dA\|_2\le r\}$. Under Wilson density $e^{-bS}$ times product Haar restricted to this invariant set, choose the rooted representative. Its negative log density on $\mathcal D_r$ has Hessian at least $c b\,d^*d$ for $b\ge C m^2$. In particular a scalar function with Lipschitz constant $K$ in the norm $\|dA\|_2$ satisfies
$$
 \log \mathbb E\exp[t(f-\mathbb Ef)]\le C K^2 t^2/b
                 \qquad (t\in\mathbb R).                               \tag{2}
$$

The constants do not depend on the size of the cube. These statements concern free sides and a small-action neighborhood of the trivial orbit. Neither statement gives a convexity bound on a torus or at arbitrary prescribed boundary.

## 2. Estimates for linear fields

The estimates needed below are
$$
 \begin{aligned}
  \|h-\bar h\|_4&\le C\|D h\|_2,&
  \|h-\bar h\|_\infty &\le C\log(2m)\|D h\|_4,\\
  \|A\|_4+m^{-1}\|A\|_2&\le C(\|dA\|_2+\|D^* A\|_2).
 \end{aligned}                                                        \tag{3}
$$
For the first, use the cube Sobolev estimate proved by reflection and cutoff in [§4 of the action calculation](WILSON_SYM27_ACTION.md#4-summing-the-nonlinear-error-without-a-loss-per-step). Remove the constant term by the ordinary path Poincaré inequality in each coordinate, which follows by telescoping and Cauchy. For the second, compare the value at a vertex with averages on nested cubes of doubling sizes containing it, ending with the whole cube. On a cube of side $s$ each successive difference is bounded by $C s^{-2}\|h-\bar h_{\rm cube}\|_2\le C s^{-1}\|Dh\|_2\le C\|Dh\|_4$ there. The first step to a unit cube uses a bounded path.

For one-forms,
$\|dA\|_2^2+\|D^*A\|_2^2$ is the sum, for each component $i$, of the squared transverse first differences and the squared first differences in direction $i$ with zeros just outside the two ends. Indeed the cross terms cancel because the incidence matrices and their transposes on distinct axes commute. In direction $i$ the matrix is the path incidence times its transpose on edges. Zero extension gives the two end squares. The resulting one-dimensional Poincaré inequality controls $m^{-1}\|A\|_2$. The same cube Sobolev argument applies on the component rectangles of $m$ by $(m+1)^3$ entries. This proves (3), with bounded sizes covered directly.

## 3. Existence and uniqueness of the representative

Whenever $\|A\|_4$ is small, Taylor's formula and bounded incidence give
$$
 \|(U_p-1)_p-dA\|_2\le C\|A\|_4^2.
$$
Consequently any such Coulomb representative satisfies
$\|A\|_4\le C_1(\sqrt S+\|A\|_4^2)$ by (3). Choose a fixed small radius $u$ so that this improves to $\|A\|_4\le2C_1\sqrt S$ up to and including radius $u$. This also bounds $\|dA\|_2$.

At a Coulomb point the infinitesimal log change under $g=\exp(th)$ is
$$
 L_A h(e)=\left.\partial_t\log(e^{-t h_x} e^{A_e}e^{t h_y})\right|_{0},
 \qquad |L_A h(e)-Dh(e)|\le C |A_e|(|h_x|+|h_y|).
$$
On mean-zero $h$, the perturbation has norm at most $C\|A\|_4\|Dh\|_2$ by (3). Hence $D^* L_A$ on mean-zero vertices is invertible if $u$ is sufficiently small. Constant $h$ is killed by $D^*L_A$ since constant conjugation preserves the slice. Thus the implicit function theorem also works with a root fixed.

Here is a continuation observation. If in *some* frame $U=\exp X$ has $\|X\|_4$ and $\sqrt S$ both sufficiently small, the path $\exp(tX)$ has uniformly small action, since $\|dX\|_2\le \sqrt{2S}+C\|X\|_4^2$. Require that $2C_1$ times the maximal square root of the path action be below $u/2$. The times admitting Coulomb representatives of norm below $u$ include zero, are open by invertibility and closed by compactness of the finite gauge group and the improvement to $u/2$. At the endpoint the bound depends only on its own $S$.

To supply the initial frame for this observation, induct on $m$. At size one a coordinate tree makes every link within $C\sqrt S$ of identity by square moves. From size $m-1$ to $m$, retain the smaller cube's Coulomb representative. Collapse the new outer layer by the vertex map $\pi(x)_i=\min(x_i,m-1)$. Extend the gauge so that the ordered unit-step path from $\pi(x)$ to $x$ has product identity for each new vertex. This prescription just fixes the frame at that vertex by the original transport. Each link now differs from the copied link between its projected endpoints (identity for a collapsed link) by at most the sum of face chords on a bounded patch. Indeed the two endpoint paths, that link and the reverse projected link make a bounded loop in a unit cell, reducible by swaps and backtracking. These patches have bounded multiplicity. The copied links have bounded replication as well. The resulting log field has $\ell^4$ norm at most $C(2C_1+1)\sqrt S$, using the $\ell^2$ bound on the face chords for the errors. Fix $\epsilon$ small enough for the continuation observation with this constant. At the endpoint the same $2C_1$ is recovered, closing induction without any growth of the constant.

For uniqueness suppose $g_x e^{A_e}=e^{B_e}g_y$ with both fields small and Coulomb. Write $T=g_x A_e g_x^{-1}$. Then $e^T-e^{B_e}=e^{B_e}(g_y-g_x)g_x^{-1}$. Uniform local bi-Lipschitz control of the exponential and its Taylor remainder imply
$$
 Dg(e)=g_x A_e-B_e g_x+O((|A_e|+|B_e|)|Dg(e)|).
$$
Pair with $Dg$ using the real quaternion inner product and sum. The terms with $g_x$ replaced by its constant average vanish by the two divergence conditions. The rest is bounded by $C(\|A\|_4+\|B\|_4)\|Dg\|_2^2$ using (3). Hence $g$ is constant, as asserted.

## 4. The volume factor and its second variation

Set $\Delta=D^*D$ on mean-zero vertices and $J=D\Delta^{-1/2}$, an isometry. The rooted-gauge parametrization of the ball times the rooted gauge group has density, up to an $A$-independent constant,
$$
       e^{-bS(e^A)} \prod_e
       \left(\frac{\sin |A_e|}{|A_e|}\right)^2\det M_A,
       \qquad M_A=J^* L_A\Delta^{-1/2}.                              \tag{4}
$$
Indeed use the log chart at the slice and split log variations into the slice and the range of $J$. The columns from the slice are the identity on the first part and zero on the second. The gauge columns on the second part are $J^*L_A$. Passing from rooted site variations to mean-zero ones modulo constants and using $\Delta^{-1/2}$ changes only the constant determinant, since $J^* L_A$ kills constants. Haar invariance computes the volume at any group point by translation to this calculation. The ordinary exponential density on a unit three-sphere gives the sinc factors. The map has multiplicity one by §3 and nonsingular differential. Small $r_0$ ensures $\|M_A-I\|\le1/2$ by (3) and the infinitesimal estimate, so its determinant is positive. All configurations with $S\le c r^2$ occur, by (1) and constant conjugation to fix the root.

For a slice variation $\eta$,
$$
   \|M'_A[\eta]\|_{\rm HS}\le C\|\eta\|_2,\qquad
   \|M''_A[\eta,\eta]\|_{\rm tr}\le C\|\eta\|_2^2 .                     \tag{5}
$$
Here the second norm is the sum of singular values. Each row of $\Delta^{-1/2}$ has bounded Euclidean norm by the first inequality of (3) and point evaluation. Each edge row of the differentiated $L_A\Delta^{-1/2}$ is a bounded finite combination of its endpoint rows multiplied by $O(|\eta_e|)$ or $O(|\eta_e|^2)$, respectively. Sum squared row norms in the first case and sum the trace norms of individual row matrices in the second. The isometry adjoint does not enlarge either norm. Differentiating $\log\det M_A$ twice and using (5) bounds its second variation in absolute value by $C\|\eta\|_2^2$. The same holds for the log sinc factors.

Put $F(A)=(U_p-1)_p$. By bounded second derivatives on the chart, Hölder and bounded incidence,
$$
   \|F'(A)\eta-d\eta\|_2\le C\|A\|_4\|\eta\|_4,\qquad
   \|F''(A)[\eta,\eta]\|_2\le C\|\eta\|_4^2.
$$
Thus $S''[\eta,\eta]=\|F'(A)\eta\|_2^2+\langle F,F''(A)[\eta,\eta]\rangle\ge(1-Cr_0)\|d\eta\|_2^2$. By (3) all log volume corrections cost at most $Cm^2\|d\eta\|_2^2$. This gives the claimed uniform convexity.

## 5. Concentration inside the ball

Here are details of the concentration step. In the Euclidean coordinates $dA$ on $d\mathcal H$ the domain is a ball. Write $V$ for the negative log density there and $\rho=c b$ for its convexity. With reflecting boundary, put $L=\Delta_{\rm Eucl}-\nabla V\cdot\nabla$ and let $u$ evolve by $\partial_s u=Lu$ from positive smooth data. For normalized invariant measure $\nu$ the entropy $\int u\log(u/\nu u)\,d\nu$ has derivative $-I$, where $I=\int u|\nabla\log u|^2d\nu$. Differentiating and integrating by parts gives, for $v=\log u$,
$$
 I'=-2\int u\big(\|\nabla^2v\|_{\rm HS}^2+
                    \nabla^2V(\nabla v,\nabla v)\big)d\nu
             +\int_{\partial}u\,\partial_n|\nabla v|^2\,d\nu_\partial .
$$
The boundary density uses surface measure with the same weight and normalization. The outward derivative is $-2|\nabla v|^2/r$ on this ball by differentiating the zero normal derivative tangentially. Thus $I'\le-2\rho I$. The Neumann evolution tends to its mean by the spectral decomposition on a connected compact ball (the Dirichlet form has only constants in its kernel). Integration gives entropy at most $I(0)/(2\rho)$. This calculation extends to smooth data without the boundary condition by continuity in the form norm at time zero. Positive data bounded away from zero stay so by the maximum principle. Lipschitz tests follow by Euclidean Lipschitz extension and smoothing.

Taking data $e^{tf}$ gives $t\psi'(t)-\psi(t)\le K^2t^2/(2\rho)$ for $\psi(t)=\log \nu(e^{tf})$. Integrating the derivative of $\psi(t)/t$ and also using $-f$ proves (2). Constant conjugation preserves (4), so each imaginary component of any fixed link log has mean zero. In particular
$$
                 \mathbb E|A_e|^2\le C/b                            \tag{6}
$$
uniformly up to the open boundary, by (3) and (2). The proof of (6) uses the common color symmetry of the free cube.
