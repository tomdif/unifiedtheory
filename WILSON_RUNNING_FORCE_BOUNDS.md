# Bounds for the first four coefficients of the running Wilson force

29 December 2026 · Proof for review · [Running polynomials](WILSON_RUNNING_POLYNOMIALS.md) · [Quadratic cancellation](WILSON_FLAT_SHIFT_CANCELLATION.md) · [Marked price](WILSON_RUNNING_PRICE_BOUNDS.md)

## 1. Target

Use the notation and deterministic norm $N_r$ of [the polynomial calculation](WILSON_RUNNING_POLYNOMIALS.md#2-a-deterministic-norm-for-the-estimates), $r=2^s$ at time $s\le T$, $H_*=2^T$ polynomially bounded in $B$, and $\ell=\log(2B)$. A bound $\lesssim_\ell$ allows a fixed power of $\ell$. For the order $n$ force we show
$$
           \boxed{\displaystyle
        N_r(F_n(s))\lesssim_\ell r^{-3+\delta_n},\qquad
            (\delta_1,\delta_2,\delta_3,\delta_4)=(0,0,1,2).}        \tag{1}
$$
All estimates apply separately to each homogeneous piece. In particular the order-two linear force is bounded by $C\ell^C r^{-3}$ on $\mathcal B_r$.

## 2. Orders one and two

The first force $F_1$ has just degree two and is independent of $s$, since its only possible derivative in time is constant and forbidden by color. Its bound is [the bare bound](WILSON_SHORT_GHOST_CYCLES.md#4-bare-coefficients-on-smooth-inputs). By (2) of the polynomial calculation,
$$
 \dot F_{2,3}=-\nabla F_1\,\dot C_s F_1,\qquad
 \dot F_{2,1}=\tfrac12\dot C_s:\nabla^2 F_{2,3}.                     \tag{2}
$$
At time $v$ of scale $u=2^v$ the first right side has $N_u$ bound $C u^{-3}$ by the last estimate in (5) there. Integrating at target $r\ge u$ costs only an extra logarithm using the degree-three factor $(u/r)^3$ of (4) there, and $F_{2,3}(0)$ costs $C r^{-3}$. The second right side then has $N_u$ bound $C\ell^C u^{-3}$. It is a linear convolution of range $O(u)$ since $F_{2,3}$ uses only face terms and covariances at scales at most $u$. Direct rescaling by degree one in the last integration would only give $O_\ell(r^{-1})$.

## 3. Removing the constant and affine parts

Fix one output link, using its geometric midpoint as origin. For each input direction $\nu$ let $c_\nu$ be $x_\nu$ at the base vertex of that output, and choose the four slopes by forward differences there, for a field $x\in\mathcal B_r$. For any radius $1\le u\le r$ we can choose a constant $c'_\nu=c_\nu+O(r^{-2})$ so that the same affine fit is
$$
                       p_\nu(y)=c'_\nu+\sum_j h_{\nu j} y_j,
$$
where $y$ is the **midpoint displacement** of the input from the output. Indeed the difference in origins is a fixed half-link displacement. The slopes are at most $r^{-2}$ in magnitude. By summing ordinary first and second differences on the lattice, on any ball $|y|_\infty\le C u$ the difference $x-p$ and its differences of orders one and two have magnitudes bounded respectively by
$$
                     C u^2 r^{-3},\quad C u r^{-3},\quad C r^{-3}.  \tag{3}
$$
These estimates hold also on bounded shifts of the ball. Cut off this residual smoothly beyond a ball of twice a sufficiently large fixed radius times $u$. It then belongs to $C(u/r)^3\mathcal B_u$, by the product rule and cutoff differences of order $j$ bounded by $C u^{-j}$.

The row of $\dot F_{2,1}(v)$ is invariant under central inversion about the output midpoint. Indeed this is a lattice translation composed with simultaneous coordinate inversion, the two orientation signs in the linear map cancel, and all covariances and summed action terms have that symmetry. Thus its action on the linear part $\sum_j h_{\nu j}y_j$ vanishes. On the residual the output is $O_\ell(r^{-3})$ by (3) and the bound after (2). Integrating in time costs only another logarithm.

For the bare $F_{2,1}(0)$ the kernel has the same inversion symmetry and is bounded by $C K_6$ from the bare calculation. The same affine estimate, now with $u$ replaced by $1+|y|_\infty$ without a cutoff, costs $C\ell r^{-3}$ since the absolute second moment through $O(H_*)$ is logarithmic. The difference estimate by summing second differences is valid even past radius $r$. All constants $c'_\nu$ were chosen once for the output and do not depend on $v$. The **sum** on $c'$ from the bare kernel and the integrated derivative is $F_{2,1}(s)(c')$. It costs $C r^{-3}$ by [the constant-field cancellation (1)](WILSON_FLAT_SHIFT_CANCELLATION.md#1-the-statement) and $|c'|\le C/r$. This proves (1) at order two.

## 4. The remaining orders

For each $n=3,4$ the quadratic source terms $\nabla F_i\,\dot C_v F_j$, $i+j=n$ with $i,j>0$, have $N_u$ bound $C\ell^C u^{-3+\delta_i+\delta_j}$ by (5) of the polynomial calculation. These losses satisfy $\delta_i+\delta_j\le\delta_n$. Proceed in decreasing field degree within order $n$. The Hessian source at a degree uses only the degree two higher already bounded, and costs at most $C\ell^C u^{-3+\delta_n}$. Each bare term is bounded by $C\ell^C r^{-3+\delta_n}$. For the time integrals use
$$
     (u/r)^k u^{-3+\delta_n}\le r^{-3+\delta_n}
                         \quad\text{if } k\ge 3-\delta_n .
$$
All degrees present meet the condition since they are $2,4$ in order three and $1,3,5$ in order four. This proves (1).

For later use the same proof gives the bound for the **sum** at a fixed input without any derivative losses. More precisely for scale $u$ as above and even rough sup-norm-one $v'$,
$$
      N_u\!\left(x\mapsto \nabla F_n(v)(x)\,\dot C_v v'\right)
                      \lesssim_\ell u^{\delta_n}.
$$
This is exactly the operator estimate of the polynomial calculation and (1). At $u\le C B^{51/50}$ the sum over $n$ after multiplication by $g^n$ is $O_\ell(B^{-1})$.

