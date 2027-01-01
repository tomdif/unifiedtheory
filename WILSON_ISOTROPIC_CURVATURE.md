# Isotropic Wilson interpolation at every intermediate level

26 December 2026 · Proof for review · [Current subdivision](WILSON_CURRENT_SUBDIVISION.md) · [Matrix covariance](WILSON_ISOTROPIC_ALIASES.md) · [Comparison](scripts/wilson_isotropic_curvature.py) · [Data](data/wilson_isotropic_curvature.json)

## 1. Results

Take the actual 79-path isotropic observation of [Gemini MH1U](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1U_ISO4D_KILL_G2_AND_G1_REINSERTION.md), full flat precision 12, and the Wilson input. A stack of $s$ steps minimizes the quadratic price
$$
     \tfrac12\|d A_0\|_2^2+6\sum_{i=1}^s\|A_i-Q A_{i-1}\|_2^2
$$
at fixed $A_s$. Here $Q$ is unshifted and $d$ is the lattice curl. The minimum as a function of $A_s$ has Hessian $K_s$. Currents and covariances below concern one color, with three identical copies. Write $r=s-j$, $N=2^r$. In each $N^4$ cell write $y$ for the position at level $j$, $0\le y_i<N$.

**Theorem.** There are $C<\infty$ and $\rho>0$ independent of $j,r$, box and $y$, with the following properties.

* With the norm $\|H\|_\rho=\sum_x e^{\rho|x|_1}\|H(x)\|$ on convolution kernels in coarse sites,
  $$
       K_s=d^*(I+B_s)d,\qquad
       \|K_s\|_\rho+\|B_s\|_\rho\le C,\quad
                     B_s(q)=O(|q|^2)\text{ at zero momentum}.        \tag{1}
  $$
* At every intermediate level the minimizing curvature has an extension to arbitrary input faces satisfying
  $$
      d A_j(NX+y)=\sum_Z P_{j,r,y}(X-Z)\,dA_s(Z),
             \qquad\boxed{\ \sup_y\|P_{j,r,y}\|_\rho\le C N^{-2}.\ }  \tag{2}
  $$
  In particular the maximum absolute curvature is bounded by $C4^{-(s-j)}$ times the maximum input curvature, **without any smoothness condition on its spatial variation**.
* In the polynomially shifted four-component Gaussian representation of [MH1W](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1W_SUNIFORM_CURVED_NEUMANN_AND_G1VAR_DERIVATIVES.md), the conditional covariance of the level-$j$ links at a fixed last field, divided by $N^2$, is exponentially local in cell operator norm, uniformly in $j,r$. This includes the full array of off-axis aliases. Section 4 distinguishes this representation from a gauge-fixed physical covariance.

These are statements for the linearized problem. In (2) the bound is stronger than a bound averaged across the $N^4$ fine origins. The proof uses both the averaged and the pointwise estimates of [the subdivision theorem](WILSON_CURRENT_SUBDIVISION.md#1-an-all-depth-estimate-on-the-full-link-space).

## 2. Precision and the complex pole

Use unitary Fourier transforms and link origins except where midpoint phases are specified. Let $g_i(q)=e^{iq_i}-1$, $\omega=g^\sharp g=4\sum_i\sin^2(q_i/2)$, and $d(q)=g(q)\wedge$. A sharp means the analytic continuation of the adjoint, conjugate transpose at conjugated momentum. Use $\widetilde Q$ for the shifted one-step map and $Q_{[a]}$ for its $a$-step product as in the subdivision calculation. At a coarse momentum $q$, the $a$-step aliases are $p_\ell=(q+2\pi\ell)/L$, $L=2^a$, $-L/2\le\ell_i<L/2$ for $a\ge1$. The zeroth step has just $p_0=q$ and the identity map. Define the full covariance
$$
 M_a(q)=\sum_\ell Q_{[a],\ell}\frac{I}{\omega(p_\ell)}
                  Q_{[a],\ell}^\sharp
         +\frac1{12}\sum_{h=0}^{a-1} Q_{[h]} Q_{[h]}^\sharp .          \tag{3}
$$
This uses unprojected input and independent errors at each pin. On transverse covectors the shift vanishes, and the lifted covectors are again transverse. Thus the compression is the true inverse transverse precision by [the quadratic dual](WILSON_ISOTROPIC_ALIASES.md#2-exact-matrix-calculation). No intermediate projection is needed.

Work on a sufficiently narrow fixed complex neighborhood of the real zone $[-\pi,\pi]^4$. Put
$$
 F_a=L Q_{[a],0},\quad u_a=L^2\omega(q/L),\qquad
                    M_a=F_a F_a^\sharp/u_a+W_a .                     \tag{4}
$$
By [the full alias estimate (3)](WILSON_CURRENT_SUBDIVISION.md#1-an-all-depth-estimate-on-the-full-link-space) $F_a,W_a$ are uniformly bounded and holomorphic there. Indeed for $\ell\ne0$, $\Re\omega(p_\ell)\ge c|\ell|^2/L^2$ by the real chord bound and the $O(|\Im q|^2/L^2)$ loss. For a fixed nonzero distance from the origin the principal term is bounded as well, after narrowing the strip. On real momenta with $a\ge1$ the last noise gives $M_a\succeq I/12$. For $a=0$ the inverse is $\omega I$. Consequently away from the origin the inverse and the transverse precision
$$
       K_a=M_a^{-1}
       -\frac{M_a^{-1}g g^\sharp M_a^{-1}}{g^\sharp M_a^{-1}g}        \tag{5}
$$
are uniformly analytic on a smaller strip. Here and below real lower bounds and uniform analytic upper bounds on larger neighborhoods give a common complex neighborhood by Cauchy estimates.

Near zero use the midpoint frames of MH1W, so $g_i=2i\sin(q_i/2)$. We have
$$
 F_a=I+O(|q|^2),\qquad F_a\big(Lg(q/L)\big)=\tau_a(q)g(q),
                          \qquad \tau_a=1+O(|q|^2).
$$
Indeed on the principal branch each twice-normalized one-step matrix $2\widetilde Q(q/2)$ is $I+O(|q|^2)$ in those frames. Its gradient multiplier before normalization is $1/4$ plus an analytic scalar vanishing to second order, by telescoping paths and the polynomial rank-one shift. Iterate with $q/2^h$ and sum the geometric bounds. These estimates are uniform for complex $q$ in a small ball.

Write $G=(F_a F_a^\sharp+u_a W_a)^{-1}$. This matrix is $I+O(|q|^2)$ and $G=(F_a F_a^\sharp)^{-1}+u_a G_1$ with $G_1$ analytic and bounded. Therefore
$$
 M_a^{-1}=u_a G,\qquad
 g^\sharp Gg=u_a\,b,\quad
 b=(\tau_a^\sharp\tau_a)^{-1}+g^\sharp G_1g=1+O(|q|^2).
$$
In (5) this gives $K_a=u_a G-Gg g^\sharp G/b$. In particular it is analytic even across the complex zero set of $u_a$. Since $u_a-\omega(q)=O(|q|^4)$, $K_a-d^\sharp d$ vanishes to order four. The equality extends to zero on constants by direct minimization.

Returning to origin frames gives periodic symbols. The uniform strip and the two gradient identities now give (1) by [the two-index division in §6](WILSON_SYM27_LOCALITY.md#6-a-local-face-representation-with-two-vanishing-orders), applied to $K_a-d^\sharp d$. That operation divides once in each index and loses two Taylor orders on a fixed smaller strip. Choose real self-adjoint coefficients by averaging with the adjoint. We also have the real comparison
$$
      (1+16/9)^{-1}d^\sharp d\ \preceq K_a\preceq C d^\sharp d
$$
by [the pole bounds](WILSON_ISOTROPIC_ALIASES.md#5-consequences-at-every-depth) and (1). At one further step with the original pin, the Hessian on the internal gauge quotient and its inverse are uniformly local. Indeed the real lower bound is obtained from the Wilson curl and the squared pin by compactness of the one-cell fibers, removing internal gradients vanishing at the retained site. A null field is a gradient plus a possible constant, the pin kills the constant and restricts the gradient to the internal group. Either use a local cell tree or add the gauge square as in [the pinned proof §7](WILSON_SYM27_LOCALITY.md#7-uniform-pinned-locality). The same argument works for each fixed number of steps, with constants allowed to depend on that number.

A consequence of (4) used below is that, for small real $p\ne0$ and $|\Im p|\le c|\Re p|$ in its complex neighborhood, 
$$
            \|\partial^b[d(p)M_j(p)]\|\le C_b |\Re p|^{-1-|b|}.       \tag{6}
$$
Indeed $|u_j(p)|\ge c'|\Re p|^2$ in such a cone by Taylor expansion. Apply the Cauchy estimate on balls of radius proportional to $|\Re p|$. Away from real zero all fixed-order derivatives are uniformly bounded.


## 3. Curvature at one specified fine origin

In this section $L=N=2^r$, $p_\ell=(q+2\pi\ell)/N$, $Q_\ell=Q_{[r],\ell}$ and
$$
  M_s=\sum_\ell Q_\ell M_j(p_\ell) Q_\ell^\sharp
                 +\tfrac1{12}\sum_{a<r}Q_{[a]}Q_{[a]}^\sharp
     = Q_0 M_j(p_0) Q_0^\sharp + R.                                   \tag{7}
$$
Here $Q_0$ denotes the principal branch of these $r$ steps. The remainder $R$ is uniformly analytic and bounded in the strip by (3)–(4) and the estimate on $\omega(p_\ell)$ for $\ell\ne0$, also applied to $2^{2j}\omega(p_\ell/2^j)$. More explicitly $\|M_j(p_\ell)\|\le C N^2$ there and $\|Q_{[r]}\|\le C/N$.

At real $q\ne0$ the linear interpolation to level-$j$ curvature from the last link vector $A$ is
$$
      \left[d(p_\ell) M_j(p_\ell) Q_\ell^\sharp K_s A\right]_\ell.     \tag{8}
$$
This follows by completing the quadratic action against the final source $K_s A$. The lifted source is transverse, so the unprojected $M_j$ gives the correct minimizing response modulo a gradient, removed by the curl. The last output differs from $A$ by at most a gradient since $M_s K_s$ equals the identity modulo gradients. Such a difference can be matched by a fine gauge, which has arbitrary restriction to the last sites. Positive definiteness modulo these gauges gives the assertion.

The contribution at $y$ is $N^{-2}\sum_\ell e^{ip_\ell\cdot y}$ times the corresponding entries in (8). For the principal alias the bracket in (8) is uniformly bounded away from $q=0$ since the three factors before $K_s$ have bounds $C/N,C N^2,C/N$. Near zero use
$$
       d(p_0)M_j(p_0)Q_0^\sharp K_s
                = d(p_0)Q_0^{-1}(I-RK_s).                           \tag{9}
$$
Indeed $M_s K_s-I$ takes values in the gradient direction, and $Q_0^{-1}$ maps that direction into the gradient at $p_0$. This removes even the complex pole by analytic continuation from the real identity. The right side is bounded since $\|Q_0^{-1}\|\le C N$ near zero. Including the normalization gives a bound $C N^{-2}$ for this contribution on the common complex neighborhood.

For all other aliases together, first act with the full lifted current $Q_{[r]}^\sharp K_s A$, then apply the multiplier $dM_j$ with the principal alias **set to zero**. In physical coordinates the current in the cell is the restriction of
$$
             N^{-3} T^r J,\qquad J(X)=e^{iq\cdot X} K_s(q) A.          \tag{10}
$$
This is simply the adjoint stencil on a Bloch wave, extended analytically. With the cell phases removed, the second multiplier has convolution kernel on the $N$-cycle in each coordinate
$$
 G^>(q;z)=N^{-4}\sum_{\ell\ne0} e^{2\pi i\ell\cdot z/N}
                                       d(p_\ell)M_j(p_\ell).
$$
Uniformly in the strip, with shortest lifts for $z$, one has
$$
                         \|G^>(q;z)\|\le C(1+|z|)^{-3}.              \tag{11}
$$

Here is a direct proof of (11). Use smooth dyadic shells at lengths $L'=1,2,4,\ldots$ in the frequency index, up to a last periodic shell of size comparable with $N$. These can be formed by subtracting nested smooth cutoffs supported strictly within the centered cube and using one minus the outer cutoff at the end. By (6), a shell multiplier has finite differences of orders $b\le5$ in any coordinate bounded by $C_b N(L')^{-1-b}$. Indeed the change of fine momentum per index is $2\pi/N$. Near the seam use periodicity in fine momentum, and on the bounded innermost shells use the value bound and the assigned zero. Smooth cutoffs have the corresponding bounds $(L')^{-b}$. Summation by parts five times in a largest coordinate of $z$, or the trivial bound, gives
$$
            C N^{-3}(L')^3 (1+L'|z|/N)^{-5}
$$
for this part of the kernel. Summing over the shells proves (11).

In applying this kernel inside the cell the omitted phase factors $e^{iq\cdot(y-y')/N}$ are bounded, even across the seam. For $|A|\le1$ the parent values of $J$ on the bounded neighborhood of this cell are bounded. By [the local estimate (6)](WILSON_CURRENT_SUBDIVISION.md#5-complex-momenta-and-local-estimates), the counting $\ell^2$ norm of the current (10) on a dyadic shell of radius $R'$ is at most $C N^{-3}(R')^2(N/R')^\gamma$. A wrapped shell takes only a fixed number of cubes. By (11) the kernel norm on the same shell is at most $C/R'$, including the origin in the first shell. Cauchy-Schwarz and summation give
$$
              C N^{-3}\sum_{R'\le N} R'(N/R')^\gamma\le C' N^{-2}.     \tag{12}
$$
All sums in this display are dyadic. This is where $\gamma<1$ suffices.

The full row to a fine face is a periodic analytic function in coarse momentum with sup bound $C N^{-2}$. Periodicity follows by reindexing aliases, or from its physical meaning on real momenta. It kills coarse gradients, since these lift to fine gradients. The one-index version of [the bounded division](WILSON_SYM27_LOCALITY.md#6-a-local-face-representation-with-two-vanishing-orders) gives a factorization through coarse curl with bound $C' N^{-2}$ on a smaller strip. More explicitly the transposed row is killed by contraction with $e^{iq}-1$. Apply the exterior homotopy there to obtain a two-form whose contraction equals the row. Fourier contour shifts and a final reduction of the exponent give (2). Summing kernels over translates gives the same result on periodic boxes, with no lower bound on their size needed for the quadratic estimate. At zero momentum the formula gives zero curvature by continuity and the direct constant solution.

## 4. Full conditional Gaussian blocks

In the **shifted, unprojected** Gaussian model give the input at level $j$ covariance $\operatorname{diag}_\ell M_j(p_\ell)$. Use the shifted observations with independent noise through the remaining $r$ levels. The conditional covariance divided by $N^2$ is
$$
       \mathcal C=\mathcal M-\mathcal M U^\sharp D U\mathcal M,\qquad
       \mathcal M=\operatorname{diag}_\ell M_j(p_\ell)/N^2,\quad
       U=N Q_{[r]},\quad D=M_s^{-1}.                                 \tag{13}
$$
This description at nonzero real momentum extends to zero by taking the limit. Split into principal and remaining blocks, using subscript $h$ for the latter. In a neighborhood of zero,
$$
 \begin{aligned}
 \mathcal C_{00}&=U_0^{-1}(R-RDR)U_0^{-\sharp},\\
 \mathcal C_{0h}&=-U_0^{-1}(I-RD)U_h\mathcal M_h,\\
 \mathcal C_{hh}&=\mathcal M_h-\mathcal M_h U_h^\sharp D U_h\mathcal M_h.
 \end{aligned}                                                       \tag{14}
$$
Indeed $U_0\mathcal M_0 U_0^\sharp=M_s-R$. The remaining block is obtained by the sharp operation. Every term in (14) is analytic with a uniform operator bound by (3)–(7) and the full array norm. Outside the neighborhood this follows directly from (13). Convert aliases to ordinary cell coordinates with the same uniformly bounded changes of basis as for the subdivision calculation. The result is periodic and analytic. Fourier estimates in operator norm imply
$$
       \|\mathcal C(X,Y)\|_{\rm op}\le C e^{-\rho|X-Y|_1}
$$
with **no factor growing with $s$ or the number of aliases**.

This calculation is in the indicated full-rank auxiliary model. In the physical conditional covariance on curvatures the formula has $D$ replaced by $K_s$ and a curl on both outside legs. To check it, pair a fine curvature source and a final transverse link source in the unconstrained quadratic dual, then minimize over the latter source to impose the fixed final field modulo gradients. All lifted currents are transverse at every stage. The high blocks in (14) then have the same bounds. The cancellations in the first two lines continue to hold after applying the outside curls, since $M_s K_s-I$ is gradient-valued and $K_s M_s K_s=K_s$. This gives a uniform bound for the normalized physical curl blocks too. No bound for the link covariance in an arbitrary choice of gauge is implied.

