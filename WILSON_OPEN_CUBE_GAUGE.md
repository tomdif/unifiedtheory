# A small total action gauge on open lattice cubes

28 December 2026 · Analytic argument for review · [Earlier open cube kernels](WILSON_COULOMB_BOX_LAW.md#2-open-cube-linear-estimates) · [Boundary application](WILSON_BOUNDARY_COOLING.md)

## 1. Uniform estimates in the counting norms

Use the open cube $Q_t=\{0,\ldots,t-1\}^4$, $t\ge2$, with internal positive links and plaquettes. Write $D$ for the vertex gradient (head minus tail), $d$ for link curl, $H=\ker D^*$, and $S(U)=\sum_p(1-\operatorname{Re} U_p)$ for the unscaled $SU(2)$ Wilson action with half-trace convention. All spatial norms are counting norms. There exist absolute $c,C>0$ such that
$$
       \sqrt{S(U)}\log^3(2t)\le c
       \quad\Longrightarrow\quad
       U^g=\exp(a),\quad a\in H\otimes\mathbb R^3,\quad
                     \|a\|_4+\|da\|_2\le C\sqrt{S(U)} .              \tag{1}
$$
We use site rotations $U^g_{yz}=g_y U_{yz}g_z^{-1}$. The root value of $g$ can be prescribed to be one. We will also control the integration Jacobian. The logarithmic smallness in (1) is harmless for cubes of side a power strictly below $\beta^{1/4}$ with $S(U)=O(t^4\log^2\beta/\beta)$.

Here are the needed linear estimates, all independent of the side:
$$
 \begin{aligned}
   \|u-\bar u\|_4&\le C\|Du\|_2,\qquad
   \|a\|_4\le C(\|da\|_2+\|D^*a\|_2),\\
   J=(D^*D)^\dagger D^*,\qquad
   \|Jv\|_\infty&\le C\log^{3/4}(2t)\|v\|_4,\qquad
   \|DJv\|_4\le C\log(2t)\|v\|_4 .                                 \tag{2}
 \end{aligned}
$$
The dagger removes the constants. To justify the first line reflect the vertex grid evenly and the edge grid on its own axis oddly with zero straddling edges, to periods $2t$. For a link component reflect evenly in its other three axes. The incidence matrices and their adjoints commute with these extensions, including at the ends by the zero edge rule. The squared norms acquire a common factor $16$. On the torus the one-form Laplacian $d^*d+DD^*$ acts by the scalar difference Laplacian on each component, by cancellation of mixed differences. Each extended link component has mean zero by oddness, and for vertices subtract the mean. Thus the Fourier spectral bound at nonzero frequency gives the $\ell^2$ Poincaré inequality with factor $Ct$ in norm. Extend periodically a bounded number of periods farther and cut off with first differences $O(1/t)$. Apply [the scalar lattice Sobolev inequality](WILSON_SMALL_ACTION_INTERIOR.md#3-absorption-in-four-dimensions), using Poincaré to pay for the cutoff. This gives the first line, including for vector components. In particular $d$ is injective on $H$.

For the second line the [reflected difference kernels](WILSON_COULOMB_BOX_LAW.md#2-open-cube-linear-estimates) are bounded by $C(1+\mathrm{dist})^{-3}$ for $J$ and $C(1+\mathrm{dist})^{-4}$ for $DJ$. The first has row $\ell^{4/3}$ norm $O(\log^{3/4}(2t))$ and the second has absolute row and column sums $O(\log(2t))$. Hölder gives (2). We also use $\|\zeta\|_\infty\le C\log^{3/4}(2t)\|D\zeta\|_4$ at zero mean, since $JD\zeta=\zeta$.

## 2. Extension by a single layer

For small link logs $x$ the parameter $\zeta$ of a restoring rotation gives
$$
    \log(e^{\zeta_y}e^{x_e}e^{-\zeta_z})
             =x_e-D\zeta_e+R_e(x,\zeta).
$$
For all arguments in a fixed sufficiently small neighborhood of zero, writing $L=\log(2t)$, on the mean-zero ball $\|D\zeta\|_4,\|D\xi\|_4\le h$ one has
$$
   \|R(x,\zeta)-R(x,\xi)\|_4
        \le C L^{3/4}(\|x\|_4+h)\|D(\zeta-\xi)\|_4.                 \tag{3}
$$
Indeed use independent variables $(x_e,\zeta_y,D\zeta_e)$ in the smooth product. The remainder has zero linear part and vanishes identically when $x_e=D\zeta_e=0$. Thus its derivative in the middle variable is bounded by $C(|x_e|+|D\zeta_e|)$, and in the last variable by $C(|x_e|+|\zeta_y|+|D\zeta_e|)$. Apply (2) to the mean-zero rotation parameters. Also $R(x,0)=0$.

If $\|x\|_4 L^3$ is sufficiently small, the equation
$\zeta=J(x+R(x,\zeta))$
is a contraction on the mean-zero ball of gradient radius $h=C_0 L\|x\|_4$ for large fixed $C_0$. Indeed the Lipschitz cost is at most $C L^{7/4}(\|x\|_4+h)$, and (2) puts the initial image within half the ball. All vertex arguments stay small by (2). The resulting logs $a$ are co-closed and $\|a\|_4\le C L\|x\|_4$. Whenever the latter bound is small enough, the **loss of $L$ disappears**. In fact by Taylor expansion of each quaternion product,
$$
        \left|\sqrt{2S(e^a)}-\|da\|_2\right|\le C\|a\|_4^2 .         \tag{4}
$$
This uses the full quaternion chord, identifying the linear part with a purely imaginary quaternion, and the bounded number of face appearances of a link. Thus $\|a\|_4\le C_1(\sqrt{S(U)}+\|a\|_4^2)$ by (2), giving $\|a\|_4\le2C_1\sqrt{S(U)}$ by absorption and then the bound on $da$.

Induct on the cube side starting at a single site. Put the old cube in the gauge already obtained. Add the outer layers in the four positive directions successively, extending the gauge to make every new normal link the identity. Each new tangential link differs from its old parallel neighbor by the chord of the intervening plaquette. The $\ell^4$ norm of these chords is at most their $\ell^2$ norm, hence at most $\sqrt{2S(U)}$. At each addition a previous link is copied at most once. Small chords to one and principal log lengths are comparable. After at most four additions the resulting $x$ has $\|x\|_4\le C_2\sqrt{S(U)}$ with $C_2$ fixed using the **absorbed** constant $2C_1$. Apply the contraction and absorption above on the new cube. By choosing $c$ small once, all induction hypotheses hold on smaller cubes by monotonicity of the action and of the log factor. A final constant conjugation fixes the root. This proves (1).

## 3. Rooted integration

Let $\Phi(a,g)$ be the link field $g_y^{-1}e^{a_e}g_z$, with the gauge at one chosen vertex fixed to one. For a sufficiently small absolute $c_0$, this chart is injective on $\|a\|_4<c_0$, $a\in H\otimes\mathbb R^3$. Indeed if two such representatives are related then $g_y e^{a_e}=e^{a'_e} g_z$ for a rooted rotation. In real quaternion coordinates
$$
          Dg_e=g_y a_e-a'_e g_y+
                         O((|a_e|+|a'_e|)|Dg_e|).
$$
To see the remainder, conjugate $a_e$ by $g_y$, subtract the two exponentials, and use the Lipschitz inverse of the exponential in the small log ball to bound the difference of arguments by $C|Dg_e|$. Multiplication by $e^{-a'_e}$ only adds the same order. Pair with $Dg$ and sum. The terms with $g_y$ replaced by its constant spatial mean vanish by co-closedness. The rest cost $C c_0\|Dg\|_2^2$ by (2) and Hölder. Hence $g$ is constant, thus the identity, and the logs agree.

Use Euclidean volume on the linear slice, probability Haar on free gauges and on all links. The integration Jacobian $J_t(a)$ satisfies
$$
              |\log(J_t(a)/J_t(0))|\le C t^3
                                \qquad(\|a\|_4<c_0).                \tag{5}
$$
For clarity, in link log coordinates the slice columns are the inclusion, so the other columns are projected to $\operatorname{im}D$. A constant infinitesimal rotation changes the log by a constant bracket with $a$, in the slice. Hence after projection one can replace rooted gauge directions by mean-zero gauge directions at cost of a **fixed** determinant. Normalize those columns by $(D^*D)^{-1/2}$ on mean-zero vertices to make their leading map an isometry. Gauge Haar invariance permits calculation at the identity. The error before normalization at a link has size at most $C|a_e|(|\zeta_y|+|\zeta_z|)$ by smooth differentiation of the chart, where $\zeta$ is the infinitesimal gauge. By (2) the normalized error has operator norm at most $C\|a\|_4<1/2$. Its squared Hilbert–Schmidt norm is at most $C\|a\|_2^2$ since evaluation of a normalized gauge at each site has operator norm bounded by (2) and target dimension three. Therefore the absolute log determinant change is at most $C t^2\|a\|_2\le C t^3$ by summing singular values of the error, or integrating the log determinant derivative along the line from the isometry. The link exponential Jacobians add $O(\|a\|_2^2)$ in log, using $\sin^2|a_e|/|a_e|^2$ on the unit sphere. This proves (5). The determinant is nonzero throughout this domain, so ordinary finite-dimensional change of variables applies with no multiplicity factor.

The value of $J_t(0)$ is unnecessary for [the block probability ratio](WILSON_BOUNDARY_COOLING.md). The scope of (1) is a small **total** action open cube. It gives no uniform gauge on a full macroscopic Wilson torus.
