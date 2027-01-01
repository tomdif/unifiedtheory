# A corrected force with two comparable radii

29 December 2026 · Proof for review · [Setup](WILSON_SIGNED_PATCH_ROWS.md) · [Reordering](WILSON_REORDERED_CUBIC.md) · [Transport application](WILSON_PATH_INSERTION.md)

## 1. Formula

In the [open patch notation](WILSON_SIGNED_PATCH_ROWS.md#1-setup) assume an interior face $f$ has room for the leading compact radius $R\asymp L$, a smaller fixed fraction $s\asymp L$ for its subsidiary stencils, and the short insertions at $s_0\asymp\sqrt B$ around the required entries. Use the chart cutoff convention, any fixed root and a unit color $u$. For the compact kernels let
$$
 \begin{aligned}
    T_{i,t}&=\sum_j \phi_t(j-i) F_j,\qquad
       \phi_t=\delta_0-\Delta G_t,\\
    v_e&=\beta_{f,R}(e)u,\qquad
    w_e=\sum_i c_i\beta_{i,s}(e)(u\times A_i),\qquad
    V_{f,u}=r^{-1}(v+g w).
 \end{aligned}
$$
The first line uses the face orientation at $i$. Here $A_i$ are bounded local linear combinations of the logs and $|c_i|\le C K_3(f,i)$ from the [score and cube expansion (4)–(6)](WILSON_LOCAL_ACTION_SCORE.md#2-the-trace-improvement-and-the-score), as detailed below. The finite sum over types is implicit. Write $F_q,A_q$ for the quantities of [the row setup (3)](WILSON_SIGNED_PATCH_ROWS.md#2-three-quantities-to-be-estimated), before obtaining their improved bounds. Then
$$
 \boxed{\displaystyle
 \left\|u\cdot F_f-\delta V_{f,u}-u\cdot T_{f,R}\right\|_p
       \lesssim_\ell L^{-2}\big(x F_q+x^2(1+A_q)\big),
       \qquad \|T_{f,R}\|_p\le C_p L^{-2} F_p.}                     \tag{1}
$$
Indeed $|\phi_R|\le C R^{-4}$ on support of diameter $O(R)$ gives the second assertion. When using (1) with an added negligible error one can always include $1$ in the row quantities.

## 2. One expansion before the product rule

For an interior face $h$ and $t=R$ or $s$, expand componentwise to obtain
$$
  F_h=\delta(\beta_{h,t}r^{-1})+T_{h,t}
          +g\sum_i k_{hi} A_i\times F_i
          +O_{p,\ell}\big(g^2(1+A_q)\big),\qquad
                    |k_{hi}|\le C K_3(h,i).                        \tag{2}
$$
For $h=f,t=R$ these $k_{fi}$ are the $c_i$ of §1. For the vector notation in the first term take the indicated constant basis color, as for $v$.

Specifically, in (6) of the score calculation use $\kappa=G_t(\cdot-h)$ on the single orientation. In $-\eta\cdot Z^1+\xi\cdot Z^3$ replace the first entry of each $F_j\times F_i$ by $(da)_j$. Use the resulting scalar coefficients and local combinations for $k_{hi},A_i$. We check the improved remainder, referring for the Taylor identities alone to [the compact force expansion](WILSON_SECOND_FORCE_TAIL.md#3-compact-force-and-remainders).

* After extracting the factor $g^2$ the local next terms in the score are quadratic in the logs times $F$. In the oriented cube product they are of the forms $a a F$, $a F F$ and $F F F$, by the second-order rotation expansion and $y_i=1-g^2|F_i|^2/2+O_p(g^4)$ for the real part. The substitution for $F_j$ also gives $a a F$ by the local log product. All coefficients are bounded by $C K_3(h,i)$. Thus the first estimate in [the reordered calculation (1)](WILSON_REORDERED_CUBIC.md#1-statements-and-derivative-bounds) costs $C_p\ell^C(1+A_q)$. The higher terms have temperature factor $g^3$ and absolute sum $O_p(g^3 L)=O_p(g^2)$.
* The divergence of the moving frame begins with $g^2$ times a linear combination of the logs by [the divergence estimate (4)](WILSON_SECOND_FORCE_TAIL.md#2-linear-part-of-the-derivative-error). After the compact sum the part based at the link tail has coefficient at $k$ bounded by $C(K_3*K_6)(h,k)\le C' K_3(h,k)$. Use the first signed estimate (5) of the row setup. The root part has bounded absolute sum by summing $K_2(h,k)K_3(o,k)$. The remaining $O_p(g^3 L)$ is admissible.

This proves (2) independently of any larger-radius curvature bound.

## 3. The correction

In the $g$ term of (2) at $f,R$ apply (2) again on each $F_i$ with radius $s$. The terminal contribution costs $C_p g L F_q/L^2$ by Hölder. The second remainder costs $O_{p,\ell}(g^3L(1+A_q))$ by the improved form of (2). The double term costs $O_{p,\ell}(g^2(1+A_q))$ by [the last line of (1)](WILSON_REORDERED_CUBIC.md#3-the-two-different-orders-of-summation), since the first index is at bounded offset from the argument of $A_i$ and analogously at the second site.

Pairing with $u$, move $u\times A_i$ into the adjoint. Its differentiated part against the leading derivative of $a_l$, a scalar times the same color as the insertion, is zero. Use [the first-order derivative expansion (3)](WILSON_SECOND_FORCE_TAIL.md#2-linear-part-of-the-derivative-error) on the rest. The linear coefficient in a log at $k$, apart from $g^2$, is bounded in the non-root part by
$$
 C\sum_i K_3(f,i) K_4(i,k)\sum_e K_3(i,e)K_3(k,e)
                                                 \le C' K_3(f,k).
$$
This again costs $C_p\ell A_p$ for the signed expression. The root part is summable using $K_3(f,i)K_2(i,o)$. The remaining errors cost $O_p(g^3 L\ell)$, since the derivative remainder has $K_2$ kernels whose products with $K_3$ have bounded sums. This proves (1).

## 4. Bounds for the velocities

Write $w=W a$. Direct convolution gives
$$
 \|w_e\|_p\le C_p K_2(f,e),\quad
 \|(dw)_j\|_p\le C_p\ell K_3(f,j),\quad
          \|W\|_{\rm HS}\le C.
$$
The first two estimates hold for the sum of the absolute coefficients in each entry as well, using $K_3*K_3$ and $K_3*K_4$. For the last, each input column at $i$ has norm at most $C K_3(f,i)$ from the bounded square sum of a $K_3$ row. The stronger estimate $\|w_e\|_p\le C_p\ell A_p K_3(f,e)$ also follows by (5) of the row setup. In every case $Jv=Jw=0$ exactly on the open patch by $D_0^*d^*=0$ and the compact support. The rooted adjoints use velocities on the indicated internal links only.

