# A velocity for link logs at the walls of a large open section

29 December 2026 · Proof for review · [Setting](WILSON_INNER_FORCE_IN_LARGE_CHART.md) · [Use for cross products](WILSON_LONG_QUADRATIC_TESTS.md)

## 1. Representation on an enlarged cube

Work with [the sizes and probability estimates (1)–(4)](WILSON_INNER_FORCE_IN_LARGE_CHART.md). In particular $s=\lfloor B^{99/100}\rfloor$, $L\le C B^{51/50}$, $g=B^{-1}$, $m=B^{1/20}$, $\theta=B^{-2/5}$ and $\ell=\log(2B)$. Take $P$ of side comparable to $L$ and a fixed enlargement $P^+$ with the required interior margins around every face of $P$. Use one common root $o$ in the intersection. Denote the relative rotation from the enlarged to the smaller section by $O_i=r_i(r_i^+)^{-1}$ at any common base. We use $D_0$ for the open gradient, $J=(D_0^*D_0)^\dagger D_0^*$ and $P_1=I-D_0J$ on $P$, and $D_e$ for the scaled raw derivative.

Let $T$ be the inverse curl on $P$, and let $V^+_{i,h}$ for color $u_h$ be the corrected short velocity on $P^+$ from (3) of the setting. Write $V_l^\alpha$ for the following velocity on the enlarged cube, defined even for a log $a_l$ at a wall of $P$:
$$
  V_l^\alpha=\sum_{i,h} T(l,i)(O_i)_{\alpha h} V^+_{i,h},\qquad
  a_l^\alpha=\delta_D V_l^\alpha+E_l^\alpha,\quad
               E_l^\alpha=O_{p,\ell}(B^{-91/100}).                 \tag{1}
$$
Here $\delta_D$ is the probability adjoint of $D$, and $\alpha$ a color index. The velocity **can extend through a wall** of the measured patch, so we use (1) in unconditional estimates. In particular the derivative of $a_l$ in the smaller cube is zero in outside inputs.

To verify (1), in $a=T da$ write
$$
              da=O_i F_i^+ +g Q_{\rm loc}(a,a)+O_p(g^2)             \tag{2}
$$
at each face $i$ of $P$, with $Q_{\rm loc}$ a sum of cross products at bounded shifts. By (2) of the setting each such product has deterministic tests of scale $t$ bounded by $C_p m/\min(t,s)$ in moment norm. For $t>s$ partition into boxes of radius $s$. Thus $T Q_{\rm loc}=O_{p,\ell}(m L/s)$ using dyadic $K_3$ sums. The total nonlinear cost including the next error is $O_{p,\ell}(g m L/s+g^2 L)$. The residual including the terminal in $F_i^+$ costs at most $C_p\ell^C m/s^2$ per face or $C_p\ell^C m L/s^2$ after $T$. This last power is at most $C_p\ell^C B^{-91/100}$.

Moving the rotation into the adjoint costs at most
$$
         C_p(g^2+g\theta K_2(i,o))                                  \tag{3}
$$
in fixed moments per face. This uses the absolute two-frame estimate of [the earlier self derivative](WILSON_PATH_INSERTION.md#2-derivative-on-the-same-transport), with the following checks. The working-frame leading generator hits its own color, giving zero. In the smaller frame use $\|O_e-O_i\|_p\le C_p g(1+|e-i|)$ on an intersection path for the endpoint part and $C_p\theta$ for the root part. The remaining generator error is $O_p(g K_2)$ before the $g$ by [the large-frame bound (5)](WILSON_LARGE_FRAME_DERIVATIVE.md#3-raw-derivatives-on-the-large-chart). The correction carries the extra factor $g$ and a $K_2$ coefficient bound. The product sums with $K_3$ are bounded. This proves (3), and summing with $|T(l,i)|$ costs at most $C_p(g^2 L+g\theta)$. These bounds prove (1). We retain the individual error types in (2)–(3) for the quadratic calculation.

## 2. Pair contraction

In any fixed moments the velocity has bound $C_p K_2(l,e)$ at $e$, since $K_3*K_3\le C K_2$ and $gK_2(i,e)\le C K_3(i,e)$ on each radius-$O(s)$ support. For any two links of $P$ we have
$$
          D a_j^\beta(V_l^\alpha)=
               {\bf1}_{\alpha=\beta} C_{lj}+O_{p,\ell}(g),          \tag{4}
$$
where the bounded number $C_{lj}$ is the sum of $T(l,i)\beta_{i,R}(e)P_1(j,e)$ over $i$ in $P$ and $e$ in $P$ on the leading insertion. This formula uses the **restricted** kernel, without assuming that restriction preserves divergence.

Indeed the leading input at $e$ in the smaller frame, after summing over $h$, is $\beta_{i,R}(e)O_e O_i^T u_\alpha$. Replace $O_e O_i^T$ by identity at cost bounded by
$$
 C_p g\sum_{i,e}K_3(l,i)K_2(i,e)K_4(j,e)
                  \le C'_p g\sum_e K_1(l,e)K_4(j,e)\le C''_p g .
$$
The corrected velocity contracted with the leading $P_1$ costs the same by its $g K_2(i,e)$ bound. For the derivative error of the log use $g\ell(K_3(j,e)+K_3(o,e))$ against $K_2(l,e)$ and the bounded product sums. The absolute leading sum is bounded by $K_2*K_4$ at arbitrary centers, also bounded by summing the product on the two near regions and the dyadic tail. This proves (4).

## 3. Cubics with deterministic offsets

For $1\le r\le C s$ take any deterministic weights of a test of radius $r$ on the links of $P$, of magnitude at most $C r^{-4}$. Let $j(l),k(l)$ be translations by any two **fixed** offsets with fixed orientations, setting the coefficient zero when either input is absent. Offsets may depend on $B$. For any three components,
$$
   \sum_l w_l a_l^\alpha a_{j(l)}^\beta a_{k(l)}^\gamma
                     =O_{p,\ell}(B^{-91/100}+m/r).                 \tag{5}
$$
In one factor of an even moment use (1) on $a_l^\alpha$. The residual costs $O_{p,\ell}(B^{-91/100})$ times bounded individual moments, using a sufficiently high moment. If the derivative hits either of the other logs inside the same factor, the leading term of (4) leaves a **deterministic** linear test at a translated center. Its cost is $O_p(m/r)$ by (2) of the setting. The error of (4) contributes $O_{p,\ell}(g)$.

The summed first coefficient at a fixed $e$ for the derivative on a partner is bounded in fixed moments by $C_p\sum_l |w_l|K_2(l,e)\le C'_p r^{-2}$. The sum over all derivative inputs of the norms of the derivative of the cubic test is $O_\ell(1+gL)$ by the large-frame derivative estimates and the bounded individual moments. The square root of the partner bound is therefore $O_\ell((1+gL)^{1/2}/r)=O_\ell(m/r)$. As usual include the first-factor costs when solving the moment inequality. This proves (5) without any prior smallness requirement on a product at a growing offset.

