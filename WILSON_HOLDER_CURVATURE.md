# A uniform discrete Hölder estimate for the pinned double derivative

26 December 2026 · Proof for review · [Isotropic interpolation](WILSON_ISOTROPIC_CURVATURE.md) · [Current subdivision](WILSON_CURRENT_SUBDIVISION.md) · [Gemini MH1X](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1X_ALL_ALIAS_PROPAGATOR_AND_SADREG_CLOSURE.md)

## 1. The estimate

This addresses the flat operator in the open target G1-HolderCZ of MH1X §2.2. Use the isotropic 79 paths and precision 12. Put
$$
        N=2^s,\qquad \gamma=\log_2\sqrt{35/18},\qquad
        \eta=1-\gamma>1/2,\qquad 0<\alpha<\eta .
$$
On fine sites with periodic distance in fine lattice units set
$$
 \|f\|_{C^\alpha_N}=\|f\|_\infty+
       \sup_{x\ne y}\frac{|f(x)-f(y)|}{(d(x,y)/N)^\alpha}.
$$
Components are at link or face origins. Let $G_s$ be the covariance of the level-zero links given the last field in the shifted Gaussian model [of the interpolation proof (13)](WILSON_ISOTROPIC_CURVATURE.md#4-full-conditional-gaussian-blocks), **without** dividing by $N^2$. Denote any unscaled lattice first difference by $\nabla$, and the ordinary curl by $d_0$.

**Theorem.** With constants independent of $s$ and the volume,
$$
 \begin{aligned}
 \|G_s\|_{\infty\to\infty}&\le C N^2,\qquad
 \|\nabla G_s\|_{\infty\to\infty}+
                    \|G_s\nabla^*\|_{\infty\to\infty}\le C N,\\
 \|\nabla G_s\nabla^*\|_{\infty\to\infty}&\le Cs,\qquad
 \boxed{\displaystyle
        \|\nabla G_s\nabla^* f\|_{C^\alpha_N}
                           \le C_\alpha\|f\|_{C^\alpha_N}.}           \tag{1}
 \end{aligned}
$$
The last line also holds for **the physical pinned curvature covariance** $d_0 G_s^{\rm phys}d_0^*$ of the original, unshifted Wilson quadratic problem. In this expression one can take the physical covariance in the simultaneous tree gauge, or any right inverse on the gauge quotient. We make no assertion about the undifferentiated norm of a link covariance in an arbitrary gauge.

The same estimates hold starting from the true incoming Gaussian action at level $i$, using $s$ further doublings and distance measured at level $i$. The exponent includes $\alpha=1/2$. Constants need not be small. This is a flat estimate. The nonlinear curvature bound at a fixed positive radius for the actual classical minimizer is obtained separately by [the nonlinear stationary argument](WILSON_ISOTROPIC_SADDLES.md) and [the absolute comparison](WILSON_ISOTROPIC_MINIMUM.md).

## 2. Row regularity for the interpolation

We give details for an arbitrary bottom index $i$ and an intermediate endpoint $i+j$. In this section $n=2^j$. Use the shifted full covariances $M_i$ and transverse precisions $K_i$ from [the interpolation theorem](WILSON_ISOTROPIC_CURVATURE.md#2-precision-and-the-complex-pole). Let $Q_\ell$ be the shifted $j$-step matrix on aliases $p_\ell=(q+2\pi\ell)/n$. In the full model the interpolation $P$ of lower links from the endpoint link has fiber entries
$$
              P_\ell=M_i(p_\ell)Q_\ell^\sharp M_{i+j}(q)^{-1}.         \tag{2}
$$
Use $R$ for any fixed first difference of $P$. In the physical calculation take
$$
              R_\ell=d(p_\ell)M_i(p_\ell)Q_\ell^\sharp K_{i+j}(q) .     \tag{3}
$$
This is the actual curvature response to the endpoint link, as proved in [the physical calculation (8)](WILSON_ISOTROPIC_CURVATURE.md#3-curvature-at-one-specified-fine-origin). At $j=0$ use the identity interpolation and the actual difference or curl. Each row is in physical coordinates, **from links**, with $x$ a lower origin and $X$ an endpoint site. For a row $a$ let
$$
                 |a|_{\rho,x}=\sum_X e^{\rho |X-x/n|_1}|a(X)|
$$
on the cover. For one $\rho>0$ independent of $i,j$ we claim
$$
 \begin{aligned}
 |P(x,\cdot)|_{\rho,x}&\le C n^{-1},\qquad
 |R(x,\cdot)|_{\rho,x}\le C n^{-2},\\
 |R(x+h,\cdot)-R(x,\cdot)|_{\rho,x}
             &\le C n^{-2}(|h|_1/n)^\eta,\qquad 1\le |h|_1\le n.      \tag{4}
 \end{aligned}
$$
Throughout, periods are imposed after establishing bounds on the cover.

### 2.1 The principal alias

Work in a fixed complex neighborhood of the real coarse zone. Put $D=M_{i+j}^{-1}$ and
$M_{i+j}=Q_0 M_i(p_0)Q_0^\sharp+S$, with $S$ the bounded analytic noise and other aliases. Near zero,
$$
 P_0=Q_0^{-1}(I-SD),\qquad
 R^{\rm phys}_0=d(p_0)Q_0^{-1}(I-SK_{i+j}).
$$
The identities hold as analytic continuations at all complex poles there. This follows by multiplication for the first and by the gradient cancellation of [the principal alias calculation (9)](WILSON_ISOTROPIC_CURVATURE.md#3-curvature-at-one-specified-fine-origin) for the second. Here $\|Q_0^{-1}\|\le Cn$, $d(p_0)=O(1/n)$, and $D,K_{i+j}$ are uniformly bounded analytic matrices. Away from zero use (2)–(3) directly with $\|M_i(p_0)\|\le Cn^2$, $\|Q_0\|\le C/n$. Thus the principal terms have bounds $Cn,C$ before multiplication by $n^{-2}e^{ip_0 x}$ in reconstructing a physical row at offset $x$ in the cell. Increments at displacement $h$ gain $C|h|_1/n$. This suffices for that alias.

### 2.2 The other aliases

First act on a coarse plane wave by the source multiplier $D$ or $K_{i+j}$. For a unit input vector the resulting current lifted to the lower lattice has the local bound
$$
        \|J\|_{\ell^2(\text{cube of side }r)}
                  \le C n^{-3}r^2(n/r)^\gamma,\qquad 1\le r\le n,     \tag{5}
$$
within a bounded number of cells, uniformly also for complex $q$ in the chosen strip. This is [the subdivision estimate (6)](WILSON_CURRENT_SUBDIVISION.md#5-complex-momenta-and-local-estimates), including the factor $n^{-3}$ in the actual current. Use the convolution on the cell for $M_i$ with the principal alias set to zero. Denote the kernel including the Bloch phase by $L$:
$$
         L(z)=n^{-4}\sum_{\ell\ne0}e^{ip_\ell\cdot z}M_i(p_\ell).
$$
For $b=0,1,2$, any $b$ lattice differences satisfy
$$
             |\nabla^b L(z)|\le C(1+|z|_{\rm per})^{-2-b}             \tag{6}
$$
for representatives in a bounded number of cells, with $|z|_{\rm per}$ the shortest distance modulo $n$. Indeed the multiplier with $b$ factors of $g(p_\ell)$ or its reversed difference has index differences of order $k$ bounded by $C_k n^{2-b}r^{b-2-k}$ on dyadic frequency shells $|\ell|\asymp r$. This uses the pole representation and Cauchy estimates of [the linear proof (4)–(6)](WILSON_ISOTROPIC_CURVATURE.md#2-precision-and-the-complex-pole). On the innermost shells use the value bounds including the assigned zero. For the last shell use periodicity of the symbols across the seam. With smooth cutoffs, six summations by parts or the trivial estimate give a bound
$$
        C n^{-2-b}r^{2+b}(1+r|z|_{\rm per}/n)^{-6}
$$
per shell. Here first strip off the common bounded phase $e^{iq\cdot z/n}$ after differencing the full kernel. Summing proves (6).

In a physical dyadic shell of size $r$ the counting $\ell^2$ norm of $\nabla^b L$ is at most $C r^{-b}$, including the origin in the first shell. A wrapped shell takes only a bounded number of cubes. Multiplying by (5) and summing for $b=0,1$ gives $C n^{-1-b}$. For the increment of a first difference put $t=|h|_1$. Within distance $2t$ of either endpoint use the first-difference bound separately, giving
$$
       Cn^{-3+\gamma}\sum_{r\lesssim t} r^{1-\gamma}
                    \le C n^{-2}(t/n)^{1-\gamma}
$$
over dyadic $r$. Outside, use $t$ second differences from (6), giving
$$
       C n^{-3+\gamma}t\sum_{r\gtrsim t}r^{-\gamma}
                    \le C n^{-2}(t/n)^{1-\gamma}.
$$
These estimates include displacements crossing the cell boundary. One and the same cell of sources is used in the two evaluations, with the quasi-periodic phase in the kernel. In particular no discontinuous choice of a new ancestor is differentiated.

The assembled rows and increments, with a common initial cell, are periodic analytic functions of coarse $q$ by reindexing the aliases. Their Fourier coefficients have the exponential row bounds (4) on a smaller strip. This concludes the proof of (4).


## 3. A cancellation at each scale in both problems

Write $P_j,R_j$ for the interpolations of §2 across $j$ steps starting from $i$. In the full shifted problem let $C_j$ be the conditional covariance of the links at $i+j$ in one step with the next level fixed, with incoming full covariance $M_{i+j}$. In the physical problem let $C_j$ be the inverse of the one-step Hessian with incoming precision $K_{i+j}$, using a local cell tree for the internal gauge and extending by zero on its tree links. In both cases
$$
               |C_j(X,Y)|\le C e^{-c|X-Y|_1}                         \tag{7}
$$
in level-$(i+j)$ sites, by [the general fixed-step bound and the full formula (14)](WILSON_ISOTROPIC_CURVATURE.md). The period of the kernel can be two in those coordinates. There is no growing cell multiplicity at this step.

In the full problem the covariance is $\sum_{j=0}^{s-1}P_j C_j P_j^*$, with the corresponding formula upon first differencing either or both external legs. In the physical problem
$$
                 d_i G_s^{\rm phys} d_i^*
                           =\sum_{j=0}^{s-1} R_j C_j R_j^* .           \tag{8}
$$
Indeed complete the squares successively in the integrated variables. Conditional on the next field the fluctuation has covariance $C_j$ and the conditional mean is the linear minimizing interpolation. The centered innovations are independent in this change of variables. The response to an innovation at level $i+j$ down to the first level is obtained by solving the earlier equations with that innovation as endpoint. Its curl is exactly (3), since the choice of trees for the earlier minimization can only change the lower solution by an internal gradient. Alternatively the triangle change gives (8) by the Schur inverse formula. The shifted model uses (2) by the same argument. In the full problem the formulas on constant modes are read by removable continuation, equivalently by the nonsingular pinned precision.

Let $T_j=R_j C_j R_j^*$ in either problem. Then
$$
              \boxed{\displaystyle T_j\,\mathbf c=0}                 \tag{9}
$$
for every spatially constant array of component values $\mathbf c$, independently for each $j$. In the full model the rightmost difference adjoint kills constants. In the physical model the response to **any** endpoint link field is an exact lower curl and therefore sums to zero in each component on a torus. The cover identity also follows by periodization on increasing tori, using absolute summability. In particular the cancellation does not require translation invariance of the pinned kernel under shifts by one fine step.

For $n=2^j$, (4) and (7) give
$$
 \begin{aligned}
  \sum_y e^{c'|x-y|_1/n}|T_j(x,y)|&\le C,\\
  \sum_y e^{c'|x-y|_1/n}|T_j(x+h,y)-T_j(x,y)|
                               &\le C (|h|_1/n)^\eta,\quad |h|_1\le n. \tag{10}
 \end{aligned}
$$
Indeed summing a column of $R_j$ costs at most $Cn^2$ since the row bound is $Cn^{-2}$ and there are $O(n^4)$ sites per effective cell. This holds with an exponential weight at a smaller rate, by summing $e^{-\rho|X-y/n|_1/2}$. Combine with the other row and (7) by the triangle inequality. For each undifferentiated full leg in place of $R_j$ the analogous first bound costs an extra $n$. All bounds periodize using shortest displacements. The first three estimates of (1) follow by summation.

## 4. Summation in Hölder norm

Let $[f]_\alpha$ use unscaled fine distances. By (9) one can subtract $f(x)$ on the input in (10), also in the increment. This gives
$$
 \begin{aligned}
 |T_j f(x)|&\le C n^\alpha [f]_\alpha,\\
 |T_j f(x+h)-T_j f(x)|
   &\le C n^\alpha [f]_\alpha\min(1,(|h|_1/n)^\eta).
 \end{aligned}
$$
For $|h|_1>n$ use the value bound at both sites. The sum for $n\le |h|_1$ is at most $C_\alpha |h|_1^\alpha[f]_\alpha$ by $\alpha>0$. For $n>|h|_1$ it has the same bound by $\alpha<\eta$. Summing the value bound gives $C_\alpha N^\alpha[f]_\alpha$. This proves (1), actually with just the scaled seminorm on the right. The estimate controls both orientations of the first differences and their fixed finite linear combinations.

## 5. Interpretation

The integer identity $4^{s-i}=4^{s-k}4^{k-i}$ in the MH1X calculation does not by itself control the fine increments of an interpolation in a periodic cell. The local current estimate (5) supplies that regularity. The norm in (1) retains oscillations down to the fine lattice spacing. There is no assertion of a bound independent of $s$ on the raw sup-to-sup double derivative. There is also no identification of the shifted full precision with the tree-slice Hessian. In the physical proof the exact-curl response and the local one-step pivots avoid that identification entirely.


The [diagnostic](scripts/wilson_holder_curvature.py) compares the covariance sums with direct inversion on the full 64-link one-step fibers and on the 49 free cell links, for successive levels and three endpoint modes at depths one through three. It also checks the two entries of (1X.1)–(1X.2) on 64 modes and reconstructs the mixed block in [the flat counterexample](WILSON_ISOTROPIC_SADDLES.md#6-what-curvature-control-does-for-the-hessian) from the directed paths with rational weights. The [record](data/wilson_holder_curvature.json) concerns finite checks only.
