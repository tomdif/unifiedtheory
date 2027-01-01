# Simultaneous approximation by small-chart connections near a critical Wilson link

29 December 2026 · Proposed proof for review · [Sparse test](WILSON_SPARSE_WILSON_TESTS.md) · [Count estimate](WILSON_FINITE_STRETCHED_CHARGE.md#2-local-exponential-moments-of-the-failure-count)

**30 December follow-up.** The [weak jump argument](WILSON_SELECTED_CHART_DISTANCE.md) improves the distance exponent to $.996$ throughout the interval. The [shell rotation](WILSON_SELECTED_SHELL_CHARGE.md) keeps the conditional force on the sampled field during integration by parts.

## 1. Result

Assume the [critical hypotheses of the sparse test](WILSON_SPARSE_WILSON_TESTS.md#1-a-criterion-for-avoiding-the-marks), including $R\ge S^{200000}$ and $\log(16V/E)=O(b)$, and shortest period $M\ge e^{t_B^3}$. Write $B=\sqrt b$, $t_B=B^{1/100000}$, $S=e^{t_B}$, $\xi=1/128$. Use the joint probability on the link and field selected by $|a_i|^2/E$ or by $|c_i|^2/\sum_j\|c_j\|^2$, with counting measure on links and ordinary Wilson probability on fields.

At the starting vertex of the selected link, simultaneously for every dyadic radius $B^{1/4}\le r\le S^{7/5}$, with probability tending to one there is a comparison configuration $U^{(r)}$ on the open cube of maximum radius $r$ with
$$
 \boxed{\begin{aligned}
      &\|a^{(r)}\|_\infty+\|T_{\rm op}^*a^{(r)}\|_\infty\le B^\xi
                     \quad\text{in a rooted Coulomb section},\\
      &\sum_{k\ {\rm internal}} |U_k-U^{(r)}_k|^2
                                     \le r^2 B^{-2\eta(r)},\\
      &\eta(r)=
             \begin{cases}
                    1/16,&r<B^2,\\
                    9/10,&r\ge B^2.
             \end{cases}
 \end{aligned}}                                                       \tag{1}
$$
The sum uses quaternion chords before gauge fixing and has no volume normalization. The comparison configurations may differ at different radii. The first line concerns them, not a restriction imposed on the original Wilson variables in the selected probability. This distinction matters since a single large link error can fit in the second bound.

## 2. The mark on one cell

Use dyadic side $D=16r$ and a closed cell of side $D$ in lattice steps with center $y$. Let $\mathcal G_y$ be the set of connections on its internal links admitting the small section with both scaled norms summing to at most $B^{\xi/2}$ as in [the finite chart result](WILSON_FINITE_WILSON_CHARTS.md#1-result). This set contains identity and is compact by parametrizing the transverse logs with the bounds and the compact vertex frames. Use
$$
         q_y=\min\left(1,\frac{B^{2\eta(r)}}{r^2}
                       \min_{W\in\mathcal G_y}\sum_{k}|U_k-W_k|^2\right).
                                                                     \tag{2}
$$
It vanishes on the good set. The distance to this set in the product chord metric is 1-Lipschitz. The clipped square has global Lipschitz constant at most $2 B^{\eta(r)}/r$ for this metric, thus also for product round distance. On just **one** link the bound improves to $2 B^{2\eta(r)}/r^2$, since $|U_k-W_k|^2=2-2U_k\cdot W_k$ and the minimum preserves a common bound. Consequently $D q_y$ has full Lipschitz constant at most $C B^{9/10}$ and single-link Lipschitz constant at most $C B^{-1/8}$ on the specified ranges. The oscillation is at most $\pi$ times the latter. Both small and large ranges are used in verifying this claim.

## 3. The simultaneous family

Use the blocks of side lengths between $K=\lfloor S^{80000}\rfloor$ and $2K$ in the sparse test. Such a partition exists by dividing each period into nearly equal integer pieces. For each $r$ in (1) put a regular grid of mesh $4r$ in the local coordinates of every block. Keep cells of side $16r$ centered on this grid which fit inside the block. Every site in the core is within distance $2r$ per coordinate of some such center. In particular its radius-$r$ cube is contained in the cell, and the Euclidean center distance is at most $4r\le D$.

For a fixed length the cells have bounded overlap. The Euclidean vector of all $D q_y$ at that length therefore obeys the same two Lipschitz bounds up to fixed constants. For the full metric sum the squared input distances over cells. For a single link only boundedly many components can change. Across the $O(t_B)$ different lengths both bounds grow by at most $C\sqrt{t_B}$. They are therefore at most $B^{91/100}$ and $B^{-1/10}$ respectively at sufficiently large $B$.

For the count requirement note that $D\le S^{3/2}$ eventually, even with the constant 16. By the [local exponential moment (3)](WILSON_FINITE_STRETCHED_CHARGE.md#2-local-exponential-moments-of-the-failure-count) on a cube of maximum radius $4K$, except with probability at most $e^{-C_2 b}$ for any prescribed fixed $C_2$, at most $C_3 b\, D^4 S^{50000}$ cells of that length in a specified block are marked. The constant $C_3$ may depend on $C_2$. Sum over the lengths and multiply the counts by their side lengths. This gives at most
$$
           C_4 t_B b S^{50000+15/2}\le S^{70000}
$$
off a set of probability at most $e^{-C_1 b}$, by taking $C_2>C_1+1$. This uses only the count in a single specified block in the ordinary law.

Thus [the sparse result (2)](WILSON_SPARSE_WILSON_TESTS.md#1-a-criterion-for-avoiding-the-marks) applies. The probability in either selection of a root in the core having even one covering grid cell as above with $q_y=1$ is $o(1)$. On the complementary core event use an actual minimizer in (2) for one covering cell per radius. Restriction to the smaller cube preserves the distance bound and supplies a rooted section there by [the deterministic restriction estimate](WILSON_SMOOTH_CURL_COMPARISON.md#3-obtaining-all-smaller-charts-from-a-large-chart). The scaled norm bound is $C\log^2(2D)B^{\xi/2}\le B^\xi$ since $2/100000<\xi/2$. This proves (1) for selected roots in cores.

Finally translate the partition and its grids uniformly over the torus. The estimates in the sparse test are uniform in those choices. Each root belongs to a core for at least a fixed positive fraction of translations. The event of failure of (1) is defined independently of the partition. Averaging the bound on the intersection of that failure with the core proves (1) without the core condition.

## 4. Limit of this inference

Inequality (1) controls the minimum cost of a **change of the sampled links**. It cannot be used directly in the integration by parts of the [stretched rotation estimate](WILSON_LOCAL_ROTATION_IDENTITY.md). That calculation uses the probability density in a chart for the actual links. A deterministic comparison configuration could have a singular law in those coordinates. No interchange of the probability laws or replacement of the conditional force has been made here.

