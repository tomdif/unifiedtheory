# Translation against a nearly unchanged set of cuts

27 December 2026 (New York) · Proof for review · [Motion of one cut](WILSON_CUT_VELOCITY.md) · [Four-cut application](WILSON_CONSECUTIVE_CUTS.md)

## 1. Translation inequality

Use the original Wilson cubes with the trace budget and scales $M,b,B=\lfloor bD\rfloor$ of [the one-cut velocity bound](WILSON_CUT_VELOCITY.md#1-small-tests-cost-less), $b\ge1$. Fix an integer spacing $\ell\ge256b$. Read a finite grid $\mathcal X$ of complete spatial cuts at physical times $i\ell$ in a fixed arc of length at most $P/2$. The number of cuts may grow with $P$, but at each physical period it is fixed in the mesh limit. Take a real test $h(\mathcal X)$ with $|h|\le1$, and write
$$
       u_i(h)=\|h-\mathbb E[h\mid\mathcal X\text{ except cut }i]\|_2 .
$$
**Include both endpoints** in this list. Use a real reading $|F|\le1$ occupying times in $(n\ell+\ell/4,n\ell+\ell/3)$, with $n,n+1$ in the grid. Then
$$
      \boxed{\displaystyle
           |\mathbb E[h(\mathcal X)(F-\tau_1F)]|
               \le C_b\sqrt M\sum_i u_i(h)+o_D(1).}               \tag{1}
$$
Here $\tau_1$ is translation by one **physical** unit. The remainder tends to zero uniformly over all the bounded tests at fixed physical period and fixed grid, before any limit of large periods. No constraint on the spatial support of $F$ is needed. A corresponding bound for a smaller shift follows with its length multiplying the leading constant.

By translation invariance the second term equals $\mathbb E[h(\tau_{-1}\mathcal X)F]$. Move the entire grid one tick earlier at a time. Within each of the $D$ tick changes move one site at a time in the same order, keeping $F$ fixed. To compare two such observations differing at cut $i$, subtract the conditional mean of $h$ given all its other cuts in the **original grid law**, applied at the current values of the other cuts. The same subtraction appears twice, so it cancels exactly. Call the resulting residual function $h_i$.

Choose auxiliary end cuts at distances $50B$ to the left and right of the moving cut, allowing one tick of rounding. Every other observation including all links of $F$ lies on the complementary arc, throughout the whole motion. In particular the nearest advancing cut to the right of $F$ stays at least $2\ell/3-1$ away in physical time. Apply [the velocity bound (1)](WILSON_CUT_VELOCITY.md#1-small-tests-cost-less) to $F h_i/2$. Its norm at either tested position is bounded by half the norm of $h_i$ on that partially shifted grid.

For this norm, discard $F$. At fixed $P$ all partially shifted grids have laws within $o_D(1)$ in TV of a common translation of the original grid, uniformly in the step and all the observations. Indeed each such grid differs by at most **one tick per site** from that translated grid. Use the same velocity estimate with the crude sup bound for each individual change. The sum is over only the fixed number of cuts at this $P$. Thus the residual norms are at most $u_i(h)+o_D(1)$, uniformly since $|h_i|\le2$. Inserting this in the leading term of the velocity estimate and summing the $D$ tick changes gives (1), because $D/B=O_b(1)$ and $D B^{-3/2}\to0$. The factor $C_M$ in that latter remainder is held fixed as $D$ increases.

This use of one-tick comparisons avoids comparing a full collection of fields after a fixed **physical** deformation in TV. Smallness of such a TV distance uniformly in volume would be a much stronger input.

## 2. A stopped interval of updates

Assume the [four consecutive cut inequality (1)](WILSON_FOUR_CUT_ANGLES.md#1-the-only-numerical-input) with parameters $\rho,\epsilon$, where $0<\rho<1/2$. Use a consecutive grid of $m+2$ cuts. Write $P_i$ for the conditional projection removing one cut given the others, and $\mathcal P=m^{-1}\sum_{i=1}^m P_i$ updating **only interior sites**, numbered in their order. Denote by $u(f)$ just the vector of interior errors. Put
$$
       \kappa=1-2\rho,\quad H=(1-1/m)I_m+(\rho/m)J,\qquad
              r=\frac{1-\sqrt{1-4\rho^2}}{2\rho}
$$
where $J$ is path adjacency. If $|f|\le1$ starts on two neighboring interior sites each at least $L$ sites from either extreme interior site, then
$$
 \boxed{\begin{aligned}
   \sum_{i=0}^{m+1}u_i(\mathcal P^T f)
      &\le 2e^{-\kappa T/m}
          +\frac{4r^L}{\sqrt{1-4\rho^2}}
          +\frac{2\sqrt\epsilon}{\rho\kappa}
                           (m+2T/m),\\
 |\langle f-\mathcal P^T f,g\rangle|
      &\le u(g)^\top(I_m-\rho J)^{-1}u(f)
               +\frac{2T\sqrt\epsilon}{m\rho\kappa}
                                            \sum_{i=1}^m u_i(g)
 \end{aligned}}                                                   \tag{2}
$$
for every bounded real $g$. In particular no cost growing with $T$ and independent of $\epsilon$ occurs in either line.

For the interior vector, iterate the local comparison (2) of [the path proof](WILSON_FOUR_CUT_ANGLES.md) to get
$$
           u(\mathcal P^t f)\le H^t u(f)
                            +\frac{2\sqrt\epsilon}{\rho\kappa}\mathbf1 .
$$
Both the column and row sums of $H$ are at most $1-\kappa/m$. This gives the interior contribution to the first line, and summing with $u(g)/m$ gives the second line.

At the left endpoint site zero the projections at all sites $i>1$ commute with $P_0$, since only site one and the opposite endpoint neighbor zero in the cut law on the circle. For the site one term use just the triangle inequality and $D_0=1-P_0$:
$$
       \|D_0 P_1 h\|_2\le u_0(h)+u_1(h),\qquad
       u_0(\mathcal P h)\le u_0(h)+u_1(h)/m.
$$
Since $u_0(f)=0$, summing the bound for the first interior gradient over $t<T$ with weight $1/m$ costs at most the first entry of $(I_m-\rho J)^{-1}u(f)$ and $2T\sqrt\epsilon/(m\rho\kappa)$. The same holds at the other end. The [line inverse bound](WILSON_FOUR_CUT_ANGLES.md#3-inverting-the-path-matrix) gives exactly the remaining terms of (2).

The two ends are not part of the dynamics. Their small sensitivity comes from the distance of the initial support, and does not require any comparison across the large remaining arc.

