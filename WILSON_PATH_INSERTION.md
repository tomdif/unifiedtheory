# Estimating the differentiated transport inside a curvature test

29 December 2026 · Proof for review · [Velocity estimates](WILSON_VARIABLE_TEST_ROWS.md) · [Iteration](WILSON_SMOOTHED_PATCH_BOUNDS.md)

## 1. Comparison of frames

Take [the open patch setting](WILSON_SIGNED_PATCH_ROWS.md#1-setup), a working patch $P$, a deterministic test $w_i$ of radius $1\le r\le C L$, and room for all stencils of [the comparable force](WILSON_COMPARABLE_FORCE.md#1-formula) around these faces inside $P$. Use one orientation at a time. At the base of each face $i$ let $H_i=I-P_i$ where $P_i$ is either of the following.

1. A rotation along a path from a common vertex $o$ to $i$ in the working frame. Take ordinary time links along a common line followed by noiseless normalized midpoint links in the transverse slice as in [the untested paths](WILSON_TIME_TRANSPORTED_CURVATURE.md#2-paths-of-untested-links). The three transverse coordinates are followed successively, each monotonically. Use the base slice for each midpoint, pulling the parallel link at the next time back by the two time links. Thus for any occurrence of a raw link $e$ the remaining length to $i$ is at most $C(1+|i-e|_\infty)$, allowing the bounded offsets inside a midpoint. Root the working frame at $o$.
2. The rotation $P_i=r_i' r_i^{-1}$ from the working frame to a second open section containing the tested faces, with both frames rooted at the same $o$ in the intersection. The second section can end at the tested faces. Take sides comparable to $L$ for now.

In both cases
$$
 \boxed{\displaystyle
       \left\|\sum_i w_i H_i F_i\right\|_p
            \lesssim_\ell x r^{-2}\big(1+F_q(P)+A_q(P)\big).}      \tag{1}
$$
The two quantities on the right are defined by [the signed tests (3)](WILSON_SIGNED_PATCH_ROWS.md#2-three-quantities-to-be-estimated), still without improved bounds. In particular the right side uses the **working** patch. All local estimates below have their original probability norms, including those in the second frame.

Call one component $Y$. In $\mathbb E Y^{2n}$, insert the comparable force formula for $F_i$ on one factor. Since $H_i=O_p(x)$ by the chord bound, the residual including the terminal costs at most
$$
              C_p\ell^C x L^{-2}\big(1+F_q(P)+A_q(P)\big)
$$
in the coefficient of $\|Y\|_{2n}^{2n-1}$. We treat the two differentiated terms separately.

## 2. Derivative on the same transport

In a basis color $u$ the leading vector at a link $e$ is $\beta_{i,R}(e)r_e^{-1}u$. The output of the differentiated $H_i$ acts on that same $u$. We show
$$
    \left\|\sum_e\beta_{i,R}(e)(D_{e,r_e^{-1}u}H_i)u\right\|_p
                       \le C_p(g^2+g x K_2(i,o)).                  \tag{2}
$$
In the path case first freeze the gauge. Each differentiated ordinary or midpoint factor, in the moving frame and divided by $g$, has at identity a signed multiple of $\operatorname{ad}_u$. For a midpoint those multiples include halves. Its error from that value is $O_p(g)$ by smoothness, bounded local log moments and the bounded number of links in one factor. For negative occurrences the same conclusion follows by inversion. The product to the **left** is a rotation and need not be replaced. The product to the **right** acts on $u$. Its difference from $u$ costs $C_p g(1+|i-e|_\infty)$ by the remaining path length. Since $\operatorname{ad}_u u=0$, this gives a contribution bounded by
$$
                C_p g^2\sum_e m_i(e)K_2(i,e)\le C'_p g^2
$$
where $m_i$ counts the occurrences including both midpoint alternatives. The line sum of $K_2$ is bounded. Restoring the frame leaves only an endpoint generator on the right of $P_i$, since the starting vertex is the root. Its scalar leading terms $g(J(i,e)-J(o,e))u$ kill $u$ in the bracket, and its remaining cost is $O_p(g^2(K_2(i,e)+K_2(o,e)))$ per insertion. The product sum with $K_3(i,e)$ is bounded after removing $g^2$.

For a relative rotation the generator of the working frame again acts on the right. The other frame, for $e$ in it, contributes on the left a leading bracket of $P_e u$ with $P_i u$ times the scalar $g(J'(i,e)-J'(o,e))$. For the first term use $\|P_e-P_i\|_p\le C_p g(1+|i-e|_\infty)$ by a path between their bases in the intersection. The product sum is bounded by $C_p g^2\sum_e K_5(i,e)$. For the second use $C_p x$ for the difference and $K_3*K_3\le C K_2$ to get the last term in (2). The other generator errors are bounded as before. Outside the second cube its generator contributes zero. This proves (2).

The correction velocity has the factor $g$ and norm at most $C_p K_2(i,e)$ after removing that factor. Its contribution costs $C_p g^2$ per $i$, since
$$
 \|D_e H_i\|_p\le C_p g\big(m_i(e)+K_3(i,e)+K_3(o,e)\big)
$$
with $m_i=0$ for the relative frame. The relevant sum of $K_2$ on a path and its product sums with $K_3$ are bounded. Summing both contributions with $|w_i|$ costs at most $C_p(g^2+gx/r^2)\le C'_p x^2 r^{-2}$, using $r\le C L$, $g\le Cx$.

## 3. Derivative on a partner

Combine the leading and correction vectors with weights $w_i$ and the tested components of $H_i$ exactly as in [formula (5) of the velocity argument](WILSON_VARIABLE_TEST_ROWS.md#4-combining-the-insertions). Thus the unnormalized combined raw velocity is $x r^{-3}r_{\cdot}^{-1} h$, where $h$ has [the two derivative sums (1)](WILSON_VARIABLE_TEST_ROWS.md#1-the-two-derivative-sums) and $dh=O_{p,\ell}(1/r)$. Here $H_i/x$ satisfies those estimates by the path and relative-frame examples in §2 of that argument.

To calculate the derivative of a partner $Y$ first remove $x r^{-3}$. Write $D_h$ for the pointwise derivative with the raw velocity $r_{\cdot}^{-1}h$. We only differentiate the partner. We have
$$
    D_h(H_j F_j)
       =H_j\big((dh)_j+O_{p,\ell}(g)\big)+x C_j F_j,                \tag{3}
$$
where $C_j$ has the two derivative sums (1) of the velocity argument. To check this assertion use the frozen-frame derivative of $F_j$ in [the local score formula (2)](WILSON_LOCAL_ACTION_SCORE.md#2-the-trace-improvement-and-the-score). It has the indicated local error since the velocity entries have bounded fixed moments up to logarithms. The restoring term is a bracket with $g(\zeta_j(h)-\zeta_o(h))$. After division by $x$ its coefficient has the required bounds by [the restoring estimate (3)](WILSON_VARIABLE_TEST_ROWS.md#3-restoring-velocities).

For $D_hH_j/x$ in the path case the frozen derivative is $1/L$ times a sum of at most $C L$ products of the following entries. Each product uses two subpaths, a local smooth derivative on one factor and one of the moving inputs. Each has the required bounds by §§1–2 of the velocity argument. The endpoints use the same restoring estimate. In the two-frame case use that estimate in the working frame and also with the velocity $P_e h_e$ restricted to the second cube. The relative rotations are among the examples satisfying the bounds, and setting inputs to zero outside a deterministic set preserves them. This proves (3), including the needed regularity of its last coefficient. The derivative of this coefficient in a subsequent estimate includes the derivative of $h$ itself.

The first term on the right of (3) costs $O_{p,\ell}(x/r)$ on summation against $w_j$. For the second use [the short insertion estimate (2)](WILSON_VARIABLE_TEST_ROWS.md#1-the-two-derivative-sums), giving the same cost. Restoring the factor $x r^{-3}$, the partner term in the original moment calculation has coefficient bounded by $C_n\ell^C x^2 r^{-4}$ against $\|Y\|_{2n}^{2n-2}$. This gains one power of $r$ in the squared estimate over using an absolute bound for the last term of (3). The moment inequality, §2 and the residual estimate now prove (1).

