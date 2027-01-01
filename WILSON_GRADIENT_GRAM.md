# Nondegeneracy of the gradients of finitely many Wilson statistics

[Nonlinear readings](WILSON_PLAQUETTE_NONLINEAR.md) · [Covariance limit](WILSON_PLAQUETTE_LIMIT.md) · [Local curvature law](WILSON_LOCAL_GAUSSIAN.md)

Use the ordinary Wilson cubes and hypotheses of [the covariance limit, §1](WILSON_PLAQUETTE_LIMIT.md#1-statement-and-inputs). For any fixed number of statistics, the proof combines the three colors at each edge with information from multiple edges.

## 1. Statement

Let $k$ be fixed and let $w^1,\ldots,w^k$ be arbitrary deterministic real orthonormal vectors on the faces. Use
$$
 X_f=b(1-W_f),\qquad
 Y_a=\sum_f w_f^a(X_f-\mathbb E X_f),\qquad
 M_{ab}=\langle D Y_a,D Y_b\rangle .
$$
Here $W_f$ is the half trace. In $D$ take all positive edges and an orthonormal basis of imaginary quaternions, with derivatives given by $U_e\mapsto\exp(t\xi/\sqrt b)U_e$. The inner product sums over edges and colors. We prove
$$
 \boxed{\displaystyle
 \lim_{\delta\downarrow0}\limsup_{n\to\infty}
    \sup_{(w^a)}\mathbb P\{\lambda_{\min}(M)\le\delta\}=0 .}        \tag{1}
$$
The weights, their supports and their relative positions can change with the mesh. This is an ordinary probability estimate. It asserts no inverse moment or worst-case conditional bound. Section 6 proves the same statement for the ordinary Gaussian gradient of $Z(P_n)$ in [Nonlinear readings](WILSON_PLAQUETTE_NONLINEAR.md#1-two-forms-of-decoupling).

Write $w(c)=\sum_{a=1}^k c_a w^a$ for $c\in\mathbb R^k$, so $\|w(c)\|_2=|c|$. We treat weights whose maximum entry goes to zero by concentration of the gradient norm. To handle the other directions we select finitely many translated windows and prove a rank statement there.

## 2. Edge variables and their limits

Orient a face in the order of its two increasing coordinate indices. Let $d$ be the forward curl, with incidence $\epsilon_{fe}=+1$ or $-1$ according to the traversal of $e$ around $f$, and zero off the boundary. For $e\subset f$ cyclically start the face product at the tail of the positive edge $e$, keeping the original orientation. Call the result $U_{e,f}$ and put $B_{e,f}=\sqrt b\,\operatorname{Im}U_{e,f}\in\mathbb R^3$. Direct differentiation gives
$$
      D_e X_f=\epsilon_{fe} B_{e,f},\qquad
      c^{\mathsf T}M c=\sum_e
          \left|\sum_{f\supset e}\epsilon_{fe} w(c)_f B_{e,f}\right|^2 .
                                                                    \tag{2}
$$
For forward traversal the inserted infinitesimal rotation is first in the product. For reverse traversal the derivative of $U_e^{-1}$ inserts the opposite rotation after that inverse, which is the end of the cyclic product. Cyclicity of the real part gives the indicated sign. The derivative uses the original field before any choice of frame.

Set $H_{e,f,g}=B_{e,f}\cdot B_{e,g}$ for two of the six incident faces. By $|B_{e,f}|^2\le 2X_f$ and [the marked moments](WILSON_MARKED_RECTANGLES.md), all fixed moments of these variables are uniformly bounded. In any fixed window transport the tail of each $e$ to the window root. This rotates all six vectors at the edge by the same orthogonal map, leaving $H_{e,f,g}$ unchanged. The path to the face base is the chosen path to the tail followed by the appropriate segment of the face boundary. Although these paths can differ for the same face viewed from different edges, [the local curvature law, §§1 and 3](WILSON_LOCAL_GAUSSIAN.md#1-hypotheses-and-conclusion) allows any fixed paths. Their differences contribute $o(1)$ in every fixed finite moment norm, by the small holonomy of a fixed loop. In particular
$$
                       H_{e,f,g}\ \Longrightarrow\ G_f\cdot G_g      \tag{3}
$$
jointly in law and polynomial moments over all fixed offsets in finitely many windows whose centers separate in the quotient. Within a window the three colors of $G$ are independent centered Gaussian fields with the same covariance $P$, the projection onto the closure of curls of finitely supported one-forms on $\mathbb Z^4$. Distinct windows have independent fields. The same $G_f$ serves for every incidence of a given face in that window.

Two consequences will be used. First, letting $\rho_n(R)$ be the supremum of the absolute covariances of pairs of $H$'s whose edge tails are at quotient distance at least $R$ in the sup metric, we have
$$
                        \lim_{R\to\infty}\limsup_n\rho_n(R)=0 .
                                                                    \tag{4}
$$
Otherwise select a sequence of pairs with distances tending to infinity and pass to fixed incidence types among the finitely many choices. This contradicts (3) for two independent windows.

Second, for one edge the limiting second moment matrix of its six vectors is positive definite. For real numbers $u_f$ supported on those six faces,
$$
          \mathbb E\left|\sum_{f\supset e}u_f G_f\right|^2
            =3\|Pu\|_2^2\ge \frac3{16}\|u\|_2^2.
$$
Indeed for each face choose the perpendicular edge at the tail of $e$ in that face. These six chosen links are distinct and each belongs to just one of the six faces, so $\|d^*u\|_2^2\ge\|u\|_2^2$. Now $d^*=d^*P$ and $\|d\|\le4$ by the [curl symbol](WILSON_DIRICHLET_VARIANCE.md#6-the-orientation-constant). Convergence of the six-by-six matrices, translation invariance and finiteness of the edge types give the same bound with $3/32$ for all sufficiently large $n$. The incidence signs preserve this bound. Summing over the four edges per face in (2) gives absolute constants $c_0,C_0>0$ with
$$
                       c_0 I\preceq\mathbb E M\preceq C_0 I .       \tag{5}
$$
For the upper bound use the uniform second moments and the six terms per edge. In particular the random positive matrices $M$ are tight for fixed $k$.

## 3. Directions with small individual weights

For a unit vector $c$ put $\gamma_e=\sum_{f\supset e} w(c)_f^2$. Then $\sum_e\gamma_e=4$ and $\max_e\gamma_e\le6\|w(c)\|_\infty^2$. In the expansion of the square at $e$ in (2), the sum of absolute coefficients of $H_{e,f,g}$ is at most $6\gamma_e$. For pairs of edges whose tails are closer than $R$ use the uniform covariance bound and count at most $C(1+R)^4$ neighbors of each edge. For the rest use (4). Thus
$$
        \operatorname{Var}(c^{\mathsf T}M c)
        \le C(1+R)^4\|w(c)\|_\infty^2+C\rho_n(R).                  \tag{6}
$$
Whenever $\|w(c)\|_\infty\to0$ the variance goes to zero, by taking $R$ large after the refinement limit.

Consider any sequence of weight systems. The seminorms $a_n(c)=\|w(c)\|_\infty$ are bounded by $|c|$ and $1$-Lipschitz. Pass to a subsequence on which they converge uniformly on the unit sphere to the restriction of a seminorm $a$. Let $K=\ker a$. On $K$, apply (6) to a fixed orthonormal basis and its normalized pairwise sums. Polarization and fixed dimension show that the compression of $M-\mathbb E M$ to $K$ tends to zero in probability in operator norm. By (5), every distributional limit $M_\infty$ of $M$ along this subsequence satisfies, almost surely,
$$
                 c^{\mathsf T}M_\infty c\ge c_0 |c|^2
                           \qquad(c\in K).                         \tag{7}
$$

## 4. Finitely many windows for the remaining directions

Write $v_n(f)=(w_f^1,\ldots,w_f^k)$ and $r=\dim K^\perp$. When $r>0$, after further extraction we can choose $r$ faces $f_{j,n}$ such that the limits of $v_n(f_{j,n})$ span $K^\perp$. Every such limit lies in $K^\perp$ by the definition of $K$. Given fewer than $r$ independent limits, choose a fixed unit $c\in K^\perp$ perpendicular to their span. Choose a face maximizing $|c\cdot v_n(f)|$. Its value tends to $a(c)>0$ and $|v_n(f)|\le1$, so a further subsequence gives a new independent limit. Repeat finitely often.

Pass to fixed face types and to subsequences where each pair of selected base points has either a fixed relative displacement modulo periods or quotient distance tending to infinity. Group the bounded-distance points into windows and choose one of them as center $o_j(n)$ of each window. By diagonal extraction take limits at every fixed offset and orientation,
$$
             v^j(x,\alpha)=\lim_n v_n(o_j(n)+x,\alpha).
$$
The collection is square summable with $\sum_{j,x,\alpha}|v^j(x,\alpha)|^2\le k$. This follows by first summing over finite windows, disjoint for large $n$, and using orthonormality. Put $u^j(c)_f=c\cdot v^j(f)$. These maps have joint kernel exactly $K$ since the selected spanning vectors occur among the limits. No assertion that these windows capture all the squared weight is needed.

We show that restricting (2) to a **finite** set of edges in these windows yields a limiting matrix with kernel exactly $K$ almost surely. In window $j$ the rows of the limiting linear map in $c$ are the three components at each edge of
$$
           \sum_{f\supset e}\epsilon_{fe}u^j(c)_f G^j_f
                         =d^*(u^j(c)G^j)_e .                     \tag{8}
$$
The Gram matrix of any finite selection of complete edges converges in law to that of (8) by (3). Only the Gram matrices are compared across gauges.

First replace $G^j$ deterministically by the same constant two-form $C$ in each window, with values in an orthonormal color basis $a_1,a_2,a_3$,
$$
       C_{12}=C_{34}=a_1,\qquad C_{13}=C_{24}=a_2,\qquad
       C_{14}=C_{23}=a_3 .
$$
At an edge in direction $\mu$ the three incident **types** $\mu\nu$ have linearly independent color vectors. The two faces of each type enter with opposite signs. Therefore vanishing of (8) for all edges forces
$$
                 u^j(c)_{\mu\nu}(x)=u^j(c)_{\mu\nu}(x-e_\nu)
                           \quad(\nu\ne\mu)
$$
using the unordered type index. Each sequence is square summable on $\mathbb Z^4$, so invariance along even one full coordinate forces it to be zero. Consequently the deterministic rows span the dual of $K^\perp$ on that subspace. Choose $r$ independent scalar rows and retain the finitely many complete edges containing them.

The constant values needed on the finitely many incident faces belong to the support of the joint Gaussian vector there. In one window the one-form
$$
                 A_\nu(x)=\sum_{\mu<\nu} x_\mu C_{\mu\nu}
$$
has curl $C$. Truncating it outside a sufficiently large finite box leaves its curl unchanged on the faces in use. For restriction $T$ to any finite set of faces the Gaussian covariance is $TPT^*=(TP)(TP)^*$. Its range equals the range of $TP$ since the target is finite dimensional. Thus every restriction of a finite curl belongs to the support. Independence provides this support simultaneously in the three colors and all selected windows.

In any fixed basis of $K^\perp$ the determinant of the $r$ selected rows in (8) is a polynomial in this finite Gaussian vector. Its value at the specified constant data is nonzero. Restricted to the linear support it is a nonzero polynomial, hence its zero set has measure zero for the Gaussian law, which has a density on that support. This proves the required rank. All rows annihilate $K$ deterministically.

## 5. Finishing the uniform assertion

For $r>0$ take a joint subsequential limit of $M$ and the Gram matrix from the selected complete edges. Tightness follows from (5) and positivity. By (2) the full matrix dominates the partial one in positive semidefinite order, a closed condition. The limiting partial matrix has kernel $K$ almost surely by §4. Thus $\ker M_\infty\subset K$ almost surely. Equation (7) now gives $\ker M_\infty=\{0\}$. For $r=0$, equation (7) already gives this conclusion.

If (1) failed, there would be a sequence of orthonormal systems and $\delta_n\downarrow0$ along a subsequence with probability of $\lambda_{\min}(M)\le\delta_n$ bounded below by some $\eta>0$. The preceding extractions yield a positive definite limit almost surely. For each fixed $t>0$, passing to the closed event $\lambda_{\min}\le t$ gives limiting probability at least $\eta$. Decreasing $t$ to zero contradicts positive definiteness. This proves (1) without requiring uniform lower bounds on the individual determinants in §4.

## 6. Gaussian comparison

For three independent standard real Gaussian face vectors $\xi_c$ on the cube write $G^c=P_n\xi_c$ and
$$
        Z_a(P_n)=\tfrac12\sum_{f,c} w_f^a
                     \big((G^c_f)^2-(P_n)_{ff}\big).
$$
Here the superscript $c$ on the fields denotes color. Let $M^Z$ be the Gram matrix of the gradients with respect to the $\xi_c$. For $v\in\mathbb R^k$,
$$
       v^{\mathsf T}M^Z v
       =\sum_c\|P_n(w(v)G^c)\|_2^2
       \ge \frac1{16}\sum_c\|d^*(w(v)G^c)\|_2^2 .                 \tag{9}
$$
The products inside are pointwise. The right side apart from the constant is exactly (2) with $B_{e,f}=G_f$ in a single frame. These fields satisfy (3) and the uniform moment bounds directly. Indeed the entries of $P_n$ converge at fixed offsets by Fourier Riemann sums. The squared norm of each projection row equals its diagonal entry, which also converges to the corresponding squared row norm for $P$. Hence the squared tails outside large fixed windows tend uniformly to zero in the limit, and covariances across separating windows tend to zero. Joint Gaussianity now gives independent limiting windows and polynomial moment convergence. Applying §§2–5 to this edge sum and using (9) proves (1) for $M^Z$ as well.
