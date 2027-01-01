# Local polynomial approximation of the transverse Wilson force

29 December 2026 · Proof for review · [Density](WILSON_TRANSVERSE_WILSON_SCORE.md) · [Compact kernels](WILSON_SMOOTH_LINK_SHELLS.md)

## 1. Statement

Use $H_*=2^T\ge1$, $P$ a cube of side $L$ comparable to $H_*$ with a sufficiently large fixed factor, $B=\sqrt b$, $g=B^{-1}$, $\ell=\log(2B)$ and $0<\epsilon\le 1/1000$. Use the small chart and the notation of [the density calculation](WILSON_TRANSVERSE_WILSON_SCORE.md). Distinguish the endpoint matrix $H$ there from the length $H_*$. Let $J_T$ be the compact inverse gradient in [the filter calculation (1)](WILSON_SMOOTH_LINK_SHELLS.md#1-filters). On the infinite grid take the following formal interaction, keeping coefficients through degree four in $g$:
$$
 \begin{aligned}
 I^T(a;g)={}&\sum_f \left\{g^{-2}(1-\operatorname{Re} U_f(a))
                                      -\tfrac12|(da)_f|^2\right\}
  -\sum_e\log\det R_e\\
 &+\sum_{k=1}^4\frac{(-1)^k}{k}
                  \operatorname{Tr}[(J_T Q(a))^k]
                    \pmod {g^5},\qquad F^T=\nabla I^T.              \tag{1}
 \end{aligned}
$$
In this expression translation-invariant sums are used by taking their local derivatives, or on arbitrarily large tori before identifying a local coefficient. Each traced cyclic product is sometimes called a ghost loop. The coefficient of a fixed output in $F^T$ uses a bounded multiple of $H_*$ around that output.

For every interior link $e$ with room for such stencils,
$$
 \boxed{\displaystyle
        |F^{\rm ex}_e(a)-F^T_e(a)|\le C\ell^C
              \left(g^5 B^{6\epsilon}+g^2 B^\epsilon H_*^{-3}\right).} \tag{2}
$$
This holds on the cutoff, with $\|a\|_\infty+\|T_{\rm curl}^*a\|_\infty\le C B^\epsilon$, where $T_{\rm curl}=d^*\Delta_2^{-1}$ is the open inverse curl. We use (2) only for sizes polynomial in $B$. We also record size estimates on the bare polynomial coefficients applied to arbitrary slow fields.

## 2. Taylor expansion on the open cube

Use $J$ for the open inverse gradient. First expand (3) of the density calculation with this $J$. The local plaquette terms begin at order one since the quadratic term is the curl square. The Haar term begins at order two. Their Taylor remainders in the force are bounded by $C g^5 B^{6\epsilon}$ for the face and $C g^5 B^{4\epsilon}$ for Haar by ordinary Taylor expansion. For the face the first omitted potential has degree seven in $a$, hence its gradient has degree six.

For the last determinant use the analytic functions of a complex scalar $z$ in place of $g$ in $Q$. Only the Taylor functions of $z a$ are used, with the analytic expansion of $\alpha$ in $z^2 |a|^2$. By the product rule (2) there, $JQ=J\Lambda D$ with $\Lambda$ local, $O(|z| B^\epsilon)$ for small $|z| B^\epsilon$. The identity is exact for complex $z$ as well. Consequently
$$
              |[(JQ)^k J]_{ye}|
               \le C(C_1 |z| B^\epsilon \ell)^k K_3(y,e),          \tag{3}
$$
where $K_j(x,y)=(1+|x-y|_\infty)^{-j}$. Use the corresponding gradient estimate with $K_4$ inside the induction, $K_4*K_4\le C\ell K_4$ and $K_3*K_4\le C\ell K_3$ on the cube. All bounded shifts are harmless. In the trace derivative the factor $\partial_{a_e} Q$ is local at $e$, of size $O(|z|)$, and is multiplied by $(I+JQ)^{-1}J$. Thus the derivative is bounded by $C |z|$ on $|z|\le c B^{-\epsilon}/\ell$. The Taylor remainder starting at degree five costs $C g^5 B^{4\epsilon}\ell^4$ by Cauchy's estimate. Coefficients through four are the indicated finite traces with open $J$, by the log determinant series. The degree one trace vanishes since the cross product has trace zero in color.

## 3. Shortening the cycles

At orders $k=1,\ldots,4$ in cycle length, the differentiated trace at $e$ uses endpoints of
$$
              (JQ)^{k-1}J
$$
with the final link input fixed at $e$. Replace it by $(J_T Q)^{k-1}J_T$ at the same entries. For $k\le4$ and each degree $n\le4$ after including the derivative on $Q$, the change of the coefficient of $g^n$ is bounded by
$$
                   C\ell^C B^{(n-1)\epsilon} H_*^{-3}.              \tag{4}
$$
Here degree counts powers of $g$. We give details to preserve the third power in the cutoff length.

Use $J Q=J\Lambda D$ and $J_T Q=J_T\Lambda D$ whenever the row of $J_T$ is in the interior. This is the same local multiplier $\Lambda$ since both annihilate $d^*$. The coefficients of $\Lambda$ of degree $j$ are bounded by $C B^{j\epsilon}$ at bounded offsets. Telescope the chain
$$
                 J\Lambda D J\cdots \Lambda D J
$$
by replacing $J$ slots from the output side first. Rows reached by the compact slots are all a fixed distance of order $H_*$ from the wall, by taking the initial margin large enough. In the term with difference $J-J_T$, everything to the right of that difference has column sum at most $C\ell^C B^{a\epsilon}$ in degree $a$, since only multipliers and $D J$ remain. By [the open filter identity (3)](WILSON_SMOOTH_LINK_SHELLS.md#2-bounds) the difference then costs $C H_*^{-3}$, or $C H_*^{-4}$ if hit on the left by $D$. In the latter case the earlier compact slots cost at most $C H_*\ell^C$ besides the powers of $B^\epsilon$, since only the first $J_T$ lacks a left difference. Including $\partial_{a_e}Q$ gives (4). The product rule was applied after differentiating the trace, so it only requires the original $a$ to be transverse.

The degree one difference is zero. Sum (4) with $g^n$ for $n=2,3,4$ to obtain (2), together with §2. No claim about a density on the infinite lattice is used in this approximation.

## 4. Bare coefficients on smooth inputs

Write $F^T_n$ for the coefficient of $g^n$ in (1). The face part has degree $n+1$ in the field. The Haar and cyclic parts have degree $n-1$. In particular the first force is purely quadratic. If $|a|\le s^{-1}$, $|\partial a|\le s^{-2}$ with $s\ge1$, the face forces of orders one to four have respective bounds
$$
                     C s^{-3},\quad C s^{-3},\quad
                     C s^{-4},\quad C s^{-5}.
$$
For the first, the cubic price is $(da)_f\cdot Q_f(a,a)$ with $Q_f$ a local quadratic from the imaginary face product. In the force, differentiating the first factor gives $d^*Q$, which costs $O(s^{-3})$ by translation invariance and the bound on first differences. The other differentiation keeps $da$. The higher estimates follow by degree.

The remaining orders $n=2,3,4$ have bounds $C\ell^C s^{1-n}$. Indeed after fixing the differentiated site, the absolute coefficient sum for a cycle of length $k$ is bounded by the diagonal convolution of $k$ copies of $C K_3$ with steps restricted to length $O(H_*)$, allowing bounded offsets. For $k=1,2$ this is bounded by a constant. For $k=3$ use $K_3*K_3\le C K_2$ and summability of $K_5$. For $k=4$ use the logarithmic sum of $K_2^2$. At order two the nonlocal Hessian kernel of the bare interaction is bounded by $C K_6$ because its only nonlocal term is a pair of $J_T$ kernels. At constant input its sum changes by $O(H_*^{-2})$ upon replacing $J_T$ by $J_\infty=D^*/\lambda$. Indeed on a ball of radius $C H_*$ one difference costs $C H_*^{-3}$ by (2) of the filter calculation and the other row has absolute sum $O(H_*)$. Outside use the $K_6$ tail. The single-slot difference costs $O(H_*^{-3})$ as well.

The polynomial sums are invariant under common color rotation, translations, and simultaneous inversion of all coordinates, using oriented cells. For the last property a link based at $x$ in direction $\mu$ maps to the negative of the link at $-x-\hat\mu$. The endpoint sum $S$ is unchanged under reversal while $A$ changes sign and $H$ does not. Thus both summands in $Q$ transform as links. The kernels in (1) respect these transformations, as does the plaquette sum by cyclicity and reversal of real traces. This parity will remove the first moment of the running quadratic kernel.

