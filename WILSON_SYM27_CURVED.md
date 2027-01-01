# A nonlinear pinned minimizer and a global energy comparison

23 December 2026 · Research proof for review · [Quadratic locality](WILSON_SYM27_LOCALITY.md) · [Pinned lower bound](WILSON_SYM27_PINNED.md) · [Wave 14, Route D](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE14_BALABAN_MAYER_INDUCTION_AND_SLAB_EXIT.md)

## 1. Which action is being controlled?

Let the fine lattice have even periods, with coarse sites $2x$ and coarse links $V$. Use unit quaternions with Euclidean chord $|U-W|$ and the inner product on the three imaginary coordinates. A link transforms by $U_{xy}\mapsto g_x^{-1}U_{xy}g_y$. Use the [27-path polar map](WILSON_SYM27_STIFFNESS.md#2-the-symbol-and-covariance-recursion) $B$, using the straight two-step path if the average vanishes. Put
$$
    \delta(U)=\max_p |U_p-1|,\quad
    S_W(U)=\tfrac12\sum_p|U_p-1|^2,\quad
    \Phi_0(U,V)=S_W(U)+\tfrac\alpha2\sum_e |B_e(U)-V_e|^2 .              \tag{1}
$$
Fix $4\le\alpha\le A<\infty$. Multiply the action by a common coefficient $b$ in the integral. The estimates below are independent of all periods. Small curvature means small $\delta$, with no bound on the holonomy of a cycle winding around a torus.

For the initial Wilson action there are $c,C,\rho,\delta_0>0$ with the following properties at $\delta(V)\le\delta_0$.

* There is a unique absolute minimizer $U_*(V)$ modulo fine gauge transformations equal to the identity at coarse sites. In the tree coordinates of §2 it is analytic with exponential decay of the first derivative. Both its plaquette curvature and its pin mismatch are bounded in supremum norm by $C\delta(V)$.
* In those coordinates, for **all** fine fields including rough ones,
$$
 \boxed{\displaystyle
      \Phi_0(U,V)-\Phi_0(U_*,V)\ \ge\ c\sum_e |U_e-U_{*,e}|^2 .}          \tag{2}
$$
There is also a weighted version for mixtures of the action and its quadratic Taylor polynomial (§6).
* The classical output $\mathcal T_0(V)=\Phi_0(U_*,V)$ has an exponentially local Hessian differing from the covariantly transported quadratic precision $Q_1$ by $O(\delta(V))$ in an exponential norm.

We also construct a family of **reference** actions with the depth-$j$ precision $Q_j$ for which the stationary branch, its local estimates and the Hessian conclusion hold with constants independent of $j$. The global assertion (2) below is for (1). An iterated interacting action is not identified with any of the reference actions.

## 2. A coordinate system which leaves the pins fixed

Partition the fine lattice into cells $2x+\{0,1\}^4$. Fix a spanning tree in each cell consisting of coordinate paths from $2x$ of length at most four, for example by removing the last nonzero bit successively. There are 15 tree edges and 49 other positive links per coarse site. Gauge the tree to identity using only the 15 nonroot vertices. This fixes exactly the gauge transformations that are identity on coarse sites. Each $B_e$ and every face price is unchanged. In the integral with probability Haar the tree gauge variables integrate to one and all other links carry independent probability Haar as base measure. This follows by successive Haar translation on the tree and then, conditional on its values, Haar translation of the remaining links.

Write $U^0(V)$ for the tree representative obtained by setting every internal link to one and every outgoing link of cell $x$ in direction $i$ to $V_{x,i}$. It is the pullback under the map taking each fine site to its cell. Each fine face is then trivial or a coarse face. A straight two-step coarse path has product $V_e$. All paths with the same endpoints and displacement and bounded length differ by $O(\delta(V))$. Indeed lift the paths to the cover, commute adjacent different directions and cancel backtracks. Each interchange costs at most one plaquette chord by unitary multiplication. For a pair of paths of total length $L$ the cost is at most $C L^2\delta$. This works also when the paths project to paths winding around the torus. Thus the polar averages have lengths bounded below near this field. Every pin mismatch is $O(\delta(V))$.

Use coordinates $U_e=\exp(X_e) U_e^0$ on the free links, and left exponential variations for derivatives at any other stated field. The tangent coordinates are based at initial vertices. A change of frame on the coarse sites extends to the same transformation on every vertex of each cell. It preserves the tree conditions.

## 3. Local operators in a curved field

For a matrix kernel on a lattice with finitely many labels per site, write $|H|_\rho$ for the maximum of its row and column sums of block norms with weights $e^{\rho d_1(x,y)}$. The metric on tori is periodic. The norm is submultiplicative by the triangle inequality. Rescaling between fine and cell distances by a fixed factor is absorbed by decreasing $\rho$.

For a real translation-invariant scalar kernel $H$ of exponential decay, define $[H]_U$ by multiplying each summand by adjoint transport from the input base vertex to the output frame. Use fixed shortest paths on the cover, with transposed entries using reversed paths. Periodize **after** this choice, summing all displacements on the cover. This convention preserves adjoints, and $[I]_U=I$. In a smaller exponential norm,
$$
                 |[H]_U[J]_U-[HJ]_U|_{\rho'}\le
                 C\delta(U)|H|_\rho |J|_\rho .                        \tag{3}
$$
For each intermediate point compare the composed path with the direct path of the same displacement. The adjoint transport error is at most twice the path chord bound of §2. The factor $C(1+|x-y|+|y-z|)^2$ is absorbed by decreasing the exponent. This also permits changing reference paths of length at most $C(1+|x-y|)$. For a coarse kernel the pullback via $U^0(V)$ differs from transport using $V$ by the same estimate with $\delta(V)$.

Two consequences used below follow directly. If $H$ and $H^{-1}$ are exponentially local uniformly, then $[H]_U$ is invertible for small $\delta(U)$, with inverse $[H^{-1}]_U+O(\delta(U))$ in a smaller exponential norm by the Neumann series. If $H\ge cI$ with uniform positive $c$, write $H=(c/2)I+T^* T$ with $T=(H-(c/2)I)^{1/2}$. The latter has a uniform exponential norm. Indeed the Fourier symbols in a small strip are close to the real ones by the exponential bound. After division by a common sufficiently large constant the series for the square root about $I$ converges in operator norm there since the real spectrum is in a compact subset of $(0,1]$. Contour shifting gives exponential decay. Thus $[H]_U\ge(c/2-C\delta(U))I$. The same argument permits any fixed threshold strictly below $c$ in place of $c/2$.

Let $K_j$ be the real face kernel of [the locality proof](WILSON_SYM27_LOCALITY.md#6-a-local-face-representation-with-two-vanishing-orders), $K_0=0$. Define
$$
 S_j(U)=S_W(U)+\tfrac12\langle F(U),[K_j]_U F(U)\rangle,
 \quad F_p(U)=\operatorname{Im}U_p,\qquad
 \Phi_j=S_j+\tfrac\alpha2\sum_e|B_e(U)-V_e|^2 .
$$
The actions are gauge invariant under simultaneous changes of frame, with $Q_j=d^*(I+K_j)d$ as their unpinned flat Hessians. They may be averaged over lattice symmetries. The results hold with or without that average.

At $U^0(V)$ the gradient of $\Phi_j$ has supremum norm at most $C\delta(V)$. The joint Hessian in independent fine and coarse variations differs in an exponential norm by $O(\delta(V))$ from the transport by $U^0$ of the flat joint Hessian
$$
 \begin{pmatrix}
      \mathfrak Q_j+\alpha P^*P & -\alpha P^*\\
      -\alpha P & \alpha I
 \end{pmatrix}.                                                       \tag{4}
$$
Here $P$ is the map on the fine cell and $V$ is varied in independent link coordinates. To justify these estimates, each derivative of a product inserts a tangent at one position, transported along part of its path. At order two, terms with undifferentiated $F$, $U_p-1$ or pin error have a factor $O(\delta(V))$. In the other terms the linearized face is the parallel-transported additive curl up to this error. For the polar derivative, transport all paths to the frame of the straight path. They differ by $O(\delta(V))$, and the derivative of normalization at a unit quaternion is the tangent projection. This gives the transported $P$ up to the same error. Compose the resulting derivatives using (3). At each fixed order $l$ there are at most $C_l(1+L)^l$ choices of insertion positions on paths of length $L$. Counting translated paths passing through a specified link adds at most another factor $C(1+L)$, and all these powers are absorbed by the exponential bound on $K_j$. These arguments give uniform bounds on differentiated row sums as well.

The same uniform estimates hold locally for analytic continuation of the derivatives. For small complex left exponential changes of supremum norm $\epsilon$, both products and their inverses grow at most as $e^{C\epsilon L}$. Use the bilinear continuation of the real quaternion expressions and the analytic square root for the polar factors near nonzero length. Taking $\epsilon$ and the final decay exponent small gives absolutely convergent expansions uniformly in the volume. In particular the Hessian changes by $O(\|X\|_\infty)$ in an exponential norm for small variations. This last estimate also follows by integrating the third derivative bound.

## 4. The stationary branch and its precision

The restriction of the upper-left block of (4) to the free tree coordinates is bounded below by $1/1922$. To see this on the flat lattice, write a tree-zero tangent $a=v+D_f\phi$ with $v\perp\operatorname{im}D_f$. On the tree the differences of $\phi$ equal the negatives of the components of $v$, with root value zero. Summing the squared path estimate over the 15 nonroot sites gives $\|\phi\|^2\le60\|v\|^2$. Also $\|D_f\|^2\le16$. Hence $\|a\|^2\le961\|v\|^2$. The [pinned lower bound](WILSON_SYM27_PINNED.md#1-a-sharp-constant-with-the-fine-gauge-term) gives the result since the block annihilates $\operatorname{im}D_f$. This estimate concerns a linear coordinate slice. It makes no assertion of convexity for all links.

By the uniform exponential decay and flat lower bound, the tree inverse has a uniform exponential norm by Fourier inversion in a small complex strip. By (3)–(4), the tree Hessian $H_0$ at $U^0$ retains a fixed positive lower bound and a uniformly bounded inverse in an exponential norm. These properties persist in a fixed small coordinate ball by the derivative bounds. For the gradient $G(X,V)$ of the action on the slice, iterate
$$
              X\ \longmapsto\ X-H_0^{-1}G(X,V).
$$
The derivative in supremum norm is at most $C\|X\|_\infty$ and the first displacement is at most $C\delta(V)$. On a fixed sufficiently small ball the map is a contraction into the ball for small $\delta(V)$. The fixed point $X_*$ is unique there with $\|X_*\|_\infty\le C\delta(V)$. The same construction around each real background with inverse fixed at that background works in complex neighborhoods of a common positive radius. Uniform convergence of analytic iterations proves analytic dependence. Differentiating the equation gives $D X_*=-G_X^{-1}G_V$, hence exponential locality. All constants can be chosen independently of depth. Since this is a complete gauge slice, the point is stationary in the full fine field as well.

Let $U_*=\exp(X_*)U^0$ and $\mathcal T_j(V)=\Phi_j(U_*,V)$. At the saddle use independent exponential coordinates centered at $U_*$ and $V$. With $H_{UU},H_{UV},H_{VU},H_{VV}$ the joint Hessian blocks restricted to the free fine coordinates, the ordinary differentiation of the stationary equation gives
$$
     \nabla^2\mathcal T_j=H_{VV}-H_{VU} H_{UU}^{-1}H_{UV}
                          =[Q_{j+1}]_V+O(\delta(V)).                    \tag{5}
$$
All errors are in a common exponential norm. Indeed (4) still holds at this point to the same accuracy, using $U^0$ for transports, and (3) applies to the inverse and products. The flat Schur complement is the precision of the next step with the stated penalty, since minimizing over the tree coordinates removes exactly the null directions of the flat fine gauge. The gradient of $\mathcal T_j$ is $O(\delta(V))$ in supremum norm by the pin mismatch. In particular the Hessian difference between $\mathcal T_j$ and $S_{j+1}$ is $O(\delta(V))$. This estimate at one step gives no contraction constant for repeated differences.

## 5. Comparing every field with the Wilson saddle

In this and the next section use **$j=0$**. Work in the tree coordinates, at the branch constructed above. For each elementary face and each pin let $f_i(U)$ denote respectively $U_p-1$ and $\sqrt{\alpha}(B_e(U)-V_e)$, so $\Phi_0=\frac12\sum_i |f_i|^2$. Write $a_e=|U_e-U_{*,e}|$, $u_i=|f_i(U)-f_i(U_*)|$, $\Delta=\delta(V)$. We first prove the local inverse comparison
$$
     a_e\ \le C\sum_{i\sim e}u_i+C\Delta\sum_{l\sim e}a_l,              \tag{6}
$$
where all neighborhoods have fixed finite radius and multiplicity. All path comparisons below take place on the cover.

For a bounded closed path with zero displacement, contract it by finitely many interchanges and cancellations. The path product is a product of conjugates of elementary face products or inverses. Compare these products on $U$ and $U_*$. Changing a face costs the corresponding $u_i$. Changing a conjugating path costs at most twice its change times $|U_{*,p}-1|\le C\Delta$, by subtracting the identity inside the conjugation. A path change itself is bounded by the sum of the $a_l$ along that path. This proves (6) for such loop differences. In particular, an internal link is represented by its loop with the two tree paths to the root. For an outgoing link, use tree paths at both ends and close with the inverse straight coarse path. Thus only the difference of straight coarse transports remains to be bounded.

Write $S$ for the straight transport of one coarse link and $A$ for the weighted average of its 27-path prescription. The quaternion $D=A S^{-1}$ is an average of bounded closed loops, so its change satisfies the same estimate. At the saddle $|D_*|\ge1/2$. For $D\ne0$, the unit polar factors satisfy
$$
        |D/|D|-D_*/|D_*||\le 2 |D-D_*|/|D_*|.
$$
At $D=0$ any unit choice obeys this inequality, including the prescribed one. Since $B=(D/|D|)S$ with that convention, the difference of the straight transports is bounded by the pin difference and the loop estimate. This proves (6) globally, without assuming that $U$ itself is regular.

Choose $X_e$ of length at most $\pi$ with $U_e=\exp(X_e)U_{*,e}$. The chord and $|X_e|$ are comparable. Squaring (6), summing and absorbing $C\Delta^2$ gives $\sum |X_e|^2\le C\sum u_i^2$. Define functions of these coordinates by
$$
 h_i(X)=\tfrac12\big(|f_i(X)|^2-|f_i(0)|^2\big)
                     -\langle f_i(0), f_i'(0)X\rangle .
$$
Their sum equals the action difference by stationarity. Taylor expansion on a fixed small neighborhood of each loop, and boundedness of the functions and the coefficients outside it, give
$$
 \left|h_i(X)-\tfrac12 u_i^2\right|
       \le C\Delta\sum_{e\sim i}|X_e|^2 .                              \tag{7}
$$
For the second case, at least one link in the neighborhood has $|X_e|$ bounded below by a fixed positive number, so the bound on the remainder by a constant plus $C\sum |X_e|$ suffices. This includes zero polar averages. Combining (6) and (7) for sufficiently small $\Delta$ proves (2), hence absolute minimality and uniqueness modulo the stated gauge. The argument uses the global sum of the Wilson and pin squares, which is why the analogous conclusion has not been asserted for the signed correction $K_j$.

## 6. Spatially varying mixtures with the quadratic approximation

The next estimate allows arbitrary distant large-field regions in the integral. Use $U_e=\exp(X_e)U_{*,e}$ also for $|X_e|>\pi$. Add one artificial summand $h_e(X)=(|X_e|-\pi)_+^2$ per free link and put $u_e=(|X_e|-\pi)_+$. In exponential coordinates the Haar integral is cut off at $\pi$, so these additions have no effect on it. Write $q_i(X)=\tfrac12 h_i''(0)[X,X]$, zero for an artificial summand. Let the real weights $0\le\theta_i\le1$ be given by a common function of the positions of their based cells, with nearest-neighbor differences at most $\eta$. Then for all $X$ and sufficiently small fixed $\eta,\Delta$,
$$
 \boxed{\displaystyle
 \sum_i\big(\theta_i h_i(X)+(1-\theta_i)q_i(X)\big)
                             \ge c\sum_e |X_e|^2.}                    \tag{8}
$$

Indeed $|X_e|\le C(a_e+u_e)$ also outside the principal ball. Multiply the square of (6) with this extra term by the weight at $e$ and sum. Moving a weight within one of the fixed neighborhoods changes it by at most $C\eta$. Use $u_i^2\le C\sum_{e\sim i}|X_e|^2$, valid also for large values as in (7). This yields
$$
 \sum_e\theta_e |X_e|^2\le C\sum_i\theta_i u_i^2
                              +C(\eta+\Delta^2)\|X\|^2 .
$$
The artificial summands dominate $u_e^2/2$. Equation (7) for the other terms holds for all $X$ by its two cases. Together these imply $\sum_i\theta_i h_i(X)\ge c_1\sum_e\theta_e |X_e|^2-C_1(\eta+\Delta)\|X\|^2$. Apply the same statement to weights $1-\theta_i$ and the argument $tX$, divide by $t^2$ and let $t$ decrease to zero. This gives the corresponding estimate for the quadratic part. Adding proves (8).

In particular one can use translates of a fixed large box averaging kernel on the coarse lattice as weights. The sum of **any subset** of the translates has values in $[0,1]$ and nearest-neighbor differences at most twice the reciprocal box width. This remains true on small tori by periodization. Inequality (8) is uniform in that subset. An estimate only for the two constant choices of weight would not give this fact.

**Scope.** Equations (2), (6) and (8) are statements about the Wilson integral with one finite penalty and a prescribed regular coarse background. The integration of fluctuations, control of successive actions and passage from the ultraviolet to fixed physical scales require additional arguments.
