# Retaining the macroscopic derivative above the adjoint energy floor

27 December 2026 · Proof for review · [Patch construction](WILSON_OVERLAPPING_COLOR_FRAMES.md) · [Form limit](WILSON_MESOSCOPIC_FORM_LIMIT.md)

## 1. Conventions and the tile selection

Let $m/\sqrt b\to L\in(0,\infty)$ and impose the other hypotheses of [the overlapping frames (1)](WILSON_OVERLAPPING_COLOR_FRAMES.md#1-the-construction-on-growing-cubes). Write $G=\sqrt b D_U$, taking all positive internal edges once, and use $m^{-d}$ times counting measure in **both** site and edge norms. For matrices sum squares over columns. Write $z_x\in(0,L)^d$ for the center of the cell of side $L/m$ at site $x$. In this note $a=8(d-1)G_4$.

Partition the sites by cubes of side $l=l_b$ with terminal strips of width less than $l$. There exist deterministic $l\to\infty$, $l=o(\sqrt b)$, $\delta_b\downarrow0$ so the following properties hold. A full tile is good when
$$
           b\lambda_{\rm Neu}(\text{tile})\ge a-\delta_b,
       \qquad
           \max_{e\text{ in tile}}\|R_e-I\|_{\rm op}
                                 \le\delta_b/l                       \tag{1}
$$
in its coordinate-tree gauge from a chosen corner. The expected fraction of sites outside good tiles goes to zero. Indeed the [small cube bound §2](WILSON_COVARIANT_ENERGY_DENSITY.md#2-probability-on-the-fixed-inner-cubes) for one cube gives arbitrarily small failure for the first condition at fixed tolerance by first choosing $l$ sufficiently large and then $b$. Alternatively the [local curl limit](WILSON_LOCAL_CURL_LIMIT.md) and [flat equality calculation](WILSON_PARALLEL_SUBSPACE.md#2-a-flat-background-and-a-gaussian-comparison) give the iterated limit with $C_l^\infty$ just as for $C_l$ in [the cycle calculation §5](WILSON_CYCLE_COVARIANCE_TRACE.md#5-sharpness-for-an-identity-boundary). For each fixed $l$ the second condition follows with probability tending to one by [fixed path estimates](WILSON_LOCAL_CURL_LIMIT.md#2-the-rooted-identities-in-the-limit). Use translation invariance and diagonals. Include the terminal strips in the exceptional set. Also the fraction of edges outside good tile interiors goes to zero in mean, since the fraction on seams is $O(1/l)$.

Let $\mathcal P_b$ be the orthogonal projection onto the following space of edge fields. They vanish off good tile interiors and on each such tile are constant in the indicated gauge for each of the $d$ positive directions separately. For matrix fields use the projection on each column. A site restriction to the good tiles is denoted by the subscript $+$.

## 2. A deterministic inequality with two costs

For every vector field $f$, with a deterministic $\eta_b\to0$,
$$
 \boxed{\displaystyle
        (1+\eta_b)\|Gf\|^2\ \ge\
              (a-\eta_b)\|f\|_+^2+\|\mathcal P_b Gf\|^2 .}            \tag{2}
$$
To see this, work inside a good tile in its gauge and use just its interior edges. Write $p=\mathcal P_b G f$ and $p_i$ for its value on edges in direction $i$. With $x_0$ a corner take
$$
        u_x=-b^{-1/2}\sum_i(x_i-x_{0i})p_i,\qquad
        \|u\|\le C l b^{-1/2}\|p\|,\qquad
        \|G u-p\|\le C\delta_b\|p\|.
$$
The counts of sites and edges per direction have ratio at most two. The ordinary difference gives exactly $p$ after scaling, and the extra rotation term is bounded by (1). Consequently
$$
 \begin{aligned}
    (a-\delta_b)\|f-u\|^2
       &\le\|G(f-u)\|^2\\
       &\le\|G f\|^2-\|p\|^2+C\delta_b\|G f\|^2 .
 \end{aligned}
$$
Use $\|f-u\|^2\ge(1-Cl/\sqrt b)\|f\|^2-Cl\|G f\|^2/\sqrt b$ and sum over tiles, allowing the remaining bonds on the left of (2).

Also in each such gauge, for $\bar f$ the tile mean,
$$
   \|f-\bar f\|_{\rm sites}+
       \|(R_e f_{x'}-\bar f)_{e=xx'}\|_{\rm edges}
                       \le C(l b^{-1/2}\|G f\|+\delta_b\|f\|).        \tag{3}
$$
Use the ordinary tile Poincaré inequality with constant $Cl$ in norm, bounding ordinary differences by $b^{-1/2}|G f|+(\delta_b/l)|f_{x'}|$ on each bond. The terminal estimate follows by bounded degree and (1). The same estimates apply to the collection of initial edge values.

## 3. Saturation of the trace gives the tensor law

Use $A=A_b$ of the overlapping construction. Then
$$
  \|G A\|^2\longrightarrow 3a,\qquad
                \|\mathcal P_b G A\|^2\longrightarrow0                 \tag{4}
$$
in $L^1$ of the randomness. In fact $\|A\|_+^2\to3$ in $L^1$ by the lost fraction, contraction and approximation to orthogonal matrices. The expectation of $\|G A\|^2$ has limsup at most $3a$ by (1) of that construction. Now (2) supplies a lower bound converging in $L^1$ to $3a$ even before the nonnegative last term. Taking expectations and differences proves (4).

As positive matrix-valued measures on the closed cube,
$$
     m^{-d}\sum_{e=(x,x')}(G A)_e^T (G A)_e\,\delta_{z_x}
                      \ \longrightarrow\ a I_3\,\frac{dz}{L^d}         \tag{5}
$$
weakly in probability. To verify this for a fixed unit vector $v$ and $0\le\phi\le1$ continuous, use the first part of (1) on $A v$ in each good tile, multiplied by the minimum of $\phi$ there. The Riemann sum of these lower bounds tends in $L^1$ to $a L^{-d}\int\phi$ by uniform continuity, the lost fraction and $\|I-A^TA\|$ going to zero in site average. This gives a bound on the negative part of the error. Complete $v$ to an orthonormal basis, apply the same lower bounds to $1-\phi$ for $v$ and to $1$ for the other two vectors, and subtract from the total (4). The positive part tends to zero in $L^1$ as well. Polarization and scaling give the result for each continuous test.

In particular from any subsequence one can extract a further one with the asserted limits, including the vanishing of exceptional fractions and of the averaged orthogonality defects, on almost every realization. Use summable failure probabilities for a countable dense set of tests and the trace bound for the extension to all continuous tests. The laws can be put on any common probability space for this assertion, for instance their product. All remaining compactness arguments can thus be deterministic on the selected sequences.
