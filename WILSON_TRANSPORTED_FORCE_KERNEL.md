# A transported free inverse for the lattice curvature

28 December 2026 · Analytic argument for review · [Form identities](WILSON_SMALL_ACTION_INTERIOR.md) · [Path counts](WILSON_SHELL_GAUGE_FRAMES.md) · [Use in the density estimate](WILSON_INTERIOR_ACTION_DENSITY.md)

## 1. Pointwise decomposition

Use $E_r(x)$ for the squared chord sum in $B_r(x)$, and $F,J,d_A$ as in [the curvature identities](WILSON_SMALL_ACTION_INTERIOR.md#2-the-discrete-differential-identities). Use counting norms. On the four-dimensional lattice fix a site $x$ and a dyadic integer $N\ge 8$, with room for $B_{64N}(x)$ on the cover. There is a vector $Y_x$ linear in the entries of the force $J$ with coefficients depending on the links such that
$$
       |F(x)|\le |Y_x|+C N^{-2} E_{64N}(x)^{1/2}
                +C\sum_{s=1,2,4,\ldots,N} s^{-2} E_{64s}(x).       \tag{1}
$$
In this display $F(x)$ contains all six orientations. In Wilson probability, for any scalar $u$ with square integrable derivatives on the links based in $B_{64N}(x)$,
$$
             \mathbb E u^2|Y_x|^2
                   \le C\left(\beta^{-1}\|u\|^2+
                           \beta^{-2}\|D_{B_{64N}(x)}u\|^2\right)    \tag{2}
$$
when $N\le\beta^{1/4}$, $\beta\ge2$. No cutoff on the action is needed for these two statements.

## 2. The spatial identity

For the free full form operator $\mathscr D_0=d+d^*$ on $\mathbb Z^4$ take the convolution kernel $K$ with multiplier
$$
     \widehat K(p)=\widehat{\mathscr D}_0(p)/\sum_\mu|e^{\mathrm i p_\mu}-1|^2 .
$$
Indeed $\mathscr D_0^2$ has the denominator as symbol. Then $K\mathscr D_0 G=G$ on compact support and $|K(y)|\le C(1+|y|)^{-3}$. To verify decay, off zero the multiplier is smooth, and on a smooth dyadic partition near zero at frequency scale $a$ its derivatives through order five are bounded by $C_j a^{-1-j}$ by rescaling. The integral on each piece is bounded by $C a^3(1+a|y|)^{-5}$ by integration by parts in a largest coordinate. Sum the two geometric series on either side of $a|y|=1$.

Use the overlapping frames of [the shell construction](WILSON_SHELL_GAUGE_FRAMES.md#2-paths-and-triangles) centered at $x$ with maximum dyadic scale $N$. Average the transposed interpolated maps over the path choices, including the common normalization at $x$. Call these maps $T_y$ from the site colors to the root. They are contractions, $T_x=1$. For the edges with $s\le 1+|y-x|<2s$ meeting the radius-$N$ ball, (2) of that argument gives
$$
    \sum_{k=(y,z)}\|T_y\operatorname{Ad}_{U_k}-T_z\|_{\rm op}^2
                                       \le C s^2 E_{64s}(x).         \tag{3}
$$
Indeed one uses only scales within a fixed factor of $s$ in the difference, the adjacent-scale comparison has coefficient at most the reciprocal of its scale, and the earlier paths cancel before taking norms. The counted faces for a scale $s'$ are within $B_{4s'+2}(x)$ by the path construction. Jensen's inequality gives (3) after averaging. The same bound holds for incoming edges after adjusting the shell by one step, with the displayed room in the radius.

Let $\eta$ be one through radius $N/4$, zero beyond $N/2$, with differences at most $C/N$. Apply the free formula to $G(y)=\eta(y)T_y F(y)$ extended by zero. In $\mathscr D_0 G$, the main terms are $\eta T d_A^*F=\eta T J$ in degree one and $\eta T d_A F$ in degree three. Define $Y_x$ as the degree-two output at $x$ of $K$ applied to the first term. The second contributes at most $C s^{-3} E_{64s}(x)$ per shell by the cube identity. The frame errors contribute at most $C s^{-3}(s\sqrt{E_{64s}(x)})\sqrt{E_{64s}(x)}$ by (3), the bounded incidence counts and Cauchy–Schwarz. Here the product rule for a forward edge compares $T_z F(z)$ with $T_y\operatorname{Ad}_{U_k}F(z)$, and a backward edge uses the same difference after transport. The cutoff differences occur only at distance comparable to $N$, costing at most $C N^{-3}N^{-1}N^2\sqrt{E_{64N}(x)}$. This proves (1).

## 3. Divergence in configuration space

For a single component of $Y_x$ write it as $B\cdot J$ in the link frames. Its coefficients at a link $k$ with tail in shell $s$ satisfy
$$
          |B_k|\le C s^{-3},\qquad
             \sum_j |D_j B_k|^2\le C s^{-6}\,s(1+\log(2s)).
$$
Indeed, before averaging, each path has length $O(s)$ by summing the dyadic lengths, with at most $C(1+\log(2s))$ occurrences of any single coordinate. The normalization at the root uses a bounded additional length. Differentiating an adjoint product at a single occurrence costs an absolute constant, and the sum of squared multiplicities is bounded by the maximum multiplicity times the length. The interpolation coefficients have no field dependence. Jensen gives the bound for the averaged fields. These estimates also hold for the covariant derivative in the link frames by the bounded connection on the unit sphere.

Summing the geometric series, and using the maximum multiplicity separately for the diagonal derivatives, gives pointwise
$$
       \|B\|_2+\|D B\|_{\rm HS}\le C,\qquad
         |\mathrm{div}_{\rm Haar} B|\le C N(1+\log N).
$$
Indeed there are $O(s^4)$ tails in each dyadic shell. The first two squared bounds sum $C s^{-2}$ and $C s^{-1}(1+\log(2s))$ respectively. The absolute divergence bound sums $C s(1+\log(2s))$.

Use the weighted adjoint $D^*$ on the product of unit spheres. The [divergence square identity](WILSON_LOCAL_COLOR_SMOOTHING.md#3-testing-with-a-cutoff-inside-the-divergence), now on the full product, gives
$$
 \|D^*(u B)\|^2\le
       \mathbb E|D(uB)|^2+C(1+\beta)\mathbb E|uB|^2
          \le C\left(\|D_{B_{64N}(x)}u\|^2+(1+\beta)\|u\|^2\right)
$$
where the divergence and derivative in this formula are taken **only on the indicated link set**. This is the conditional form of the identity, integrated over the other links. The upper Hessian bound follows from the diagonal and 18 neighboring blocks, without requiring positive curvature. Since
$$
       \beta u B\cdot J=D^*(uB)+Du\cdot B+u\,\mathrm{div}_{\rm Haar}B
$$
in this set and $N^2(1+\log N)^2=O(\beta)$, squaring and summing the fixed number of components proves (2). The estimates pass to form-domain inputs by approximation. The argument estimates a signed superposition of forces before squaring, which is important for the uniformity in $N$.
