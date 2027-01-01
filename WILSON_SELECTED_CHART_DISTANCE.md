# Distance to a small Coulomb chart at a selected link

30 December 2026 (New York) · Proposed proof for review · [Weak fibers](WILSON_WEAK_FIBER_TESTS.md) · [Earlier distances](WILSON_SELECTED_WILSON_APPROXIMATION.md) · [Use in a rotation](WILSON_SELECTED_SHELL_CHARGE.md)

## 1. Statement

Keep the hypotheses of [the earlier simultaneous approximation](WILSON_SELECTED_WILSON_APPROXIMATION.md#1-result). In particular the coefficient is $b=B^2$, $t_B=B^{1/100000}$, $S=\exp(t_B)$, $R\ge S^{200000}$, and the shortest period is at least $\exp(t_B^3)$ and greater than $4R+8$. The selection is by $a_i^2$ or $|c_i|^2$ normalized by their respective total expected masses. Those masses are asymptotically equal.

Write $P_r$ for the open cube of maximum radius $r$ centered at the selected tail. With probability tending to one, for every dyadic $(\log B)^2\le r\le S^{7/5}$ there is a field $W^{(r)}$ on the internal links of $P_r$ with
$$
 \boxed{\begin{aligned}
 \left(\sum_{k\subset P_r}|U_k-W^{(r)}_k|^2\right)^{1/2}
                                        &\le r B^{-.996},\\
      \|u^{(r)}\|_\infty+\|T_{\rm op}^*u^{(r)}\|_\infty
                                        &\le B^{-1+1/128},\quad
                                 D^*u^{(r)}=0 .
 \end{aligned}}                                                       \tag{1}
$$
Here $u^{(r)}$ is the **unscaled** principal logarithm of the comparison field in a vertex frame. The first norm compares the raw links before moving to that frame. The former exponents on $r$ times a power of $B^{-1}$ were $1/16$ below $B^2$ and $9/10$ above it. In (1) the bound is simultaneous with one exponent. Each cube can use a different comparison.

## 2. A test with zero cost on weak fibers

Use the blocks with $K=\lfloor S^{80000}\rfloor$ in [the sparse test](WILSON_SPARSE_WILSON_TESTS.md). On a grid of mesh $4r$ in each block take cells of side $D=32r$ in lattice steps, keeping only cells contained in the block. Every core tail has a cell center $y$ within $2r$ per coordinate, so its $P_r$ lies in the central half. Let $\mathcal G_y$ be the compact set of fields on that cell admitting the chart in [the finite chart estimate](WILSON_FINITE_WILSON_CHARTS.md#1-result), at threshold $B^{1/256}$ in scaled norms. It contains the identity. Its fields have face chords at most $4B^{-1+1/256}$, below $\tau=1/100$ for large $B$.

For a fixed integer $m$ specified below, use the [jump pseudometric](WILSON_WEAK_JUMP_BARRIER.md#1-statement) of the cell, and put
$$
             q_y=\min\{1,B^{.997}d_m(U,\mathcal G_y)/D\}.
$$
The scalar $Dq_y$ is $B^{.997}$-Lipschitz for product round distance, because ordinary paths are allowed. Bounded overlap at any one scale and $O(t_B)$ scales give full vector Lipschitz constant $C\sqrt{t_B}B^{.997}\le B^{.998}$.

Fix a block and a link $j$ used there. Omit all plaquettes containing $j$ and count the other rough plaquettes internal to the block. Except when there are more than $m-6$, every choice of $U_j$ gives at most $m$ rough plaquettes in every cell. If $|\Sigma_j|\le1$ then any two choices are connected by an allowed zero-cost jump in every cell using $j$. A boundary link of a cell is allowed regardless of the missing staples. All strengths in the block are therefore constant on that fiber.

The exception is measurable off $j$. For any fixed $h$ distinct prescribed faces the [simultaneous Laplace bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) with weights $1/4$ bounds the chance that all are rough by
$$
                      2^{3h/4}\exp(-b h \tau^2/8).
$$
There are at most $(C K^4)^h$ lists in a block. Choose $h$ so that $h\tau^2/8>C_1+1$ for the required exponent in the weak-fiber test and take $m=h+5$. This choice is fixed through the limit, so even a large constant and minimum side in the deterministic barrier are admissible. The upper bound is at most $e^{-C_1 b}$ eventually.

## 3. Counting the cells and restricting their charts

Each nonzero mark requires failure of the chart of side $D$ itself. For a given block and side, [the local count bound (3)](WILSON_FINITE_STRETCHED_CHARGE.md#2-local-exponential-moments-of-the-failure-count) applies in a cube of radius $4K$. We have $D\le S^{3/2}$ and $4K\le M/100$ for shortest period $M$. With probability at least $1-\exp(-(C_1+1)b)$ the count is at most $C b D^4 S^{50000}$. After weighting by $D$, summing over lengths and using the union bound, the count requirement $\sum_y D_y q_y^2\le S^{70000}$ holds off probability $e^{-C_1 b}$ for each prescribed block.

By [the centered product test (1)](WILSON_WEAK_FIBER_TESTS.md#1-a-conditional-replacement-for-the-oscillation-hypothesis), in either selected law the probability of a core tail with even one covering mark at one is $o(1)$. For a covering cell with $q_y<1$, minimize the continuous pseudodistance over $\mathcal G_y$. By [the barrier (1)](WILSON_WEAK_JUMP_BARRIER.md) the raw product chord error on the central half is at most $C_m D B^{-.997}\le r B^{-.996}$ eventually. Restricting the minimizing chart to $P_r$ costs a factor at most $C\log^2(2D)$ by [the restriction lemma](WILSON_SMOOTH_CURL_COMPARISON.md#3-obtaining-all-smaller-charts-from-a-large-chart). This gives the second line of (1) since $1/256+2/100000<1/128$.

Finally translate the partition with its grids uniformly over the torus. The probability of core membership for a fixed tail is bounded below by a positive constant. Failure of (1) depends only on the actual field and tail, independently of this translation. Averaging removes the core restriction. No density of a minimizing field in chart coordinates has been used.

## 4. An actual chart on a smaller range

For any fixed $0<\epsilon<.996$, the actual field on all these dyadic cubes up to $r\le B^{.996-\epsilon}$ has a rooted Coulomb representative with unscaled log and primitive sup norms bounded by $C(B^{-1+1/128}+r B^{-.996})$, with the same probability conclusion.

Indeed in the comparison frame the logarithms of the actual links differ in counting $\ell^2$ by at most $C r B^{-.996}$, using the smooth log on a fixed small ball. Write the actual logs as $d^*\Theta+v$ with $\Theta=T_{\rm op}^*u^{(r)}$ and $\|v\|_2\le C r B^{-.996}$. Use the [open gauge correction](WILSON_PRIMITIVE_GAUGE.md#3-removing-an-approximately-transverse-error) with mean-zero $\zeta$ in norm $\|D\zeta\|_2$. Now $\|\zeta\|_\infty\le C\|D\zeta\|_2$ since every row of the mean-zero inverse gradient $J$ is bounded by $C(1+\mathrm{dist})^{-3}$ and has bounded counting $\ell^2$ norm in dimension four. Also $\|DJ\|_{2\to2}\le1$. The product rule there gives
$$
   u'=d^*(O(\zeta)\Theta)-D\zeta+O(\zeta)v+\mathcal R(\zeta)
$$
where $O$ denotes the vertex adjoint action at the tail or face base. On the ball $\|D\zeta\|_2\le C_0\|v\|_2$, $\mathcal R(0)=0$ and the Lipschitz bound of the last two terms in counting $\ell^2$ is $C_{C_0}(\|\Theta\|_\infty+\|u^{(r)}\|_\infty+\|v\|_2)$. For the Taylor part the derivative in a joint shift is bounded by $C|D\zeta|$ and the derivative in the edge difference by the sum of the small arguments. For the product-rule error a difference of $O$ on incident vertices costs $C|D\zeta|$ with bounded shifts, and its variation obeys the same estimate with an additional joint shift times $|D\zeta|$. This proves the asserted bound by taking the undifferenced factors in the sup norm.

Apply $J$ to those last two terms to get a contraction into the ball. For the primitive subtract the original $d^*\Theta$. The perturbed term $T^*d^*((O-I)\Theta)$ costs at most $C\log(2r)\|\Theta\|_\infty\|v\|_2$ by the open kernel sums. The other terms cost $C\|v\|_2$ by $T^*D=0$ and the bounded counting $\ell^2$ row norms of $T^*$. Reroot by a constant rotation. This gives the claim without any factor of the diameter multiplying the error. For larger radii (1) alone allows outlying links. The [shell argument](WILSON_SHELL_FRAME_EXTENSION.md) handles those in an averaged norm.
