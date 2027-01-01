# The residual of the corrected Wilson force through side $B^{3/4}$

29 December 2026 · Proof for review · [Odd sums](WILSON_ODD_FORCE_ROWS.md) · [Original force](WILSON_CORRECTED_FORCE.md) · [Square](WILSON_WIDE_FORCE_SQUARE.md)

## 1. Construction

Use the [patch assumptions](WILSON_CHART_ROWS.md#1-setting-and-scales), $g=1/B$, with
$$
         c B^{1/2}\le R\le C B^{3/4},\qquad L\asymp R .
$$
Take fixed fractional margins for a compact stencil of radius $R$ centered at $f$, subsidiary stencils of radius $s_1\asymp\min(R,B^{2/3})$ and the short radius $s_0\asymp B^{1/2}$ nested as needed. The constants for the subsidiary radii may be small fixed fractions of the corresponding scales. All relevant coefficients are real, deterministic and can carry a bounded number of types and shifts. The frame has a fixed root $o$ in the patch, possibly different from the base of $f$. Use $D=g\nabla$, $\delta=D^*$ and the nested smooth cutoff convention of the patch assumptions.

There are coefficients $|c_i|\le C K_3(f,i)$ and vector-valued real scalar-coefficient linear combinations $A_i$ of the local link logs with uniformly bounded offsets, numbers of terms and coefficients. Use the same form of vector as in [the first correction (3)](WILSON_CORRECTED_FORCE.md#1-target-and-construction), with a **larger subsidiary stencil**:
$$
 \begin{aligned}
       v_e&=\beta_{f,R}(e)u,\qquad
       w_e=\sum_i c_i\beta_{i,s_1}(e)(u\times A_i),\\
       V_e&=\psi\,r_e^{-1}(v_e+g w_e),\qquad
       T_{f,R}=\sum_i\phi_R(i-f) F_i .
 \end{aligned}
$$
Here $u$ is a fixed color unit and $\psi$ a chart cutoff. The terminal sum uses the same orientation as $f$. The claim is
$$
     \boxed{\displaystyle
        \psi\,u\cdot F_f-\delta V=u\cdot T_{f,R}+O_p(B^{-3/2}),
                           \qquad T_{f,R}=O_p(R^{-2}).}             \tag{1}
$$
The second statement follows from [the curvature estimate (1)](WILSON_WIDE_PATCH_CURVATURE.md#1-estimate-and-frame-comparison). The direct absolute bound for a $g^2$ remainder with one $K_3$ sum would be $O_p(g^2R)$ and would be too large here. We give details for those terms.

## 2. Linear part of the derivative error

For clarity use $J=(D_0^*D_0)^\dagger D_0^*$ on the open patch, $P_1=I-D_0J$. Under a single insertion $u$ in the moving frame on $e$, first take the mean-zero restoring parameter $\zeta$ of [the score calculation](WILSON_LOCAL_ACTION_SCORE.md#1-lift-and-derivatives). At link $k=yz$ the unrooted log derivative has the form
$$
  \dot a_k={\bf1}_{k=e}u-D_0\zeta_k+E_k,\qquad
  E_k=g B_k(a_k;{\bf1}_{k=e}u,\zeta_y,\zeta_z)
                        +O_p(g^2 K_3(k,e)).
$$
Here $B_k$ is a fixed bilinear map in the log and the three input slots taken together. This is the first-order Taylor expansion of the log derivative. It is linear in the velocities before expansion, the coefficients are smooth in $g a_k$, and $|\zeta_y|+|\zeta_z|\le C K_3(k,e)$ on the cutoff. The equation $\zeta=J({\bf1}_e u+E)$ and $\zeta_x=J(x,e)u+O_p(g K_2(x,e))$ therefore allow
$$
           E_k=g\,B_{ke}(a_k;u)+O_p(g^2 K_2(k,e)),
                \qquad |B_{ke}|_{\rm coef}\le C K_3(k,e),          \tag{2}
$$
where $B_{ke}$ uses the leading $J$ in both endpoint slots. The coefficient norm refers to the deterministic linear map on $a_k$ at unit $u$.

For the rooted frame, the log derivative is $P_1({\bf1}_e u+E)_l-g[\zeta_o,a_l]$. Thus
$$
 \begin{aligned}
 D_{e,r_e^{-1}u}a_l
   &=P_1(l,e)u+g\left\{\sum_k P_1(l,k)B_{ke}(a_k;u)
                             -[J(o,e)u,a_l]\right\}\\
   &\quad+O_p\left(g^2\{\Lambda K_2(l,e)+K_2(o,e)\}\right),
                                   \qquad \Lambda=\log(2L).       \tag{3}
 \end{aligned}
$$
We used $K_4*K_2\le C\Lambda K_2$. Subtraction of the constant rotation is exact at first derivative since a common conjugation acts linearly on every log.

For the frame divergence in the moving adjoint at $e$, use the expression in [the score calculation following (3)](WILSON_LOCAL_ACTION_SCORE.md#2-the-trace-improvement-and-the-score), now with the parameter $\zeta_{\operatorname{tail}(e)}-\zeta_o$. Each contraction of $J(\cdot,e)u$ with the same basis element in the bracket vanishes. Substituting (2) in $J E$, the divergence is $g^2$ times a linear combination of the $a_k$ with coefficients bounded by
$$
             C\left(K_3(e,k)+K_3(o,k)\right)K_3(k,e)               \tag{4}
$$
plus $O_p(g^3)$. Indeed the remaining convolution $K_3*K_2$ is bounded. Summing (4) with weights at most $C K_3(f,e)$ gives $O_p(B^{1/2})$ for the linear combination. The first term convolves $K_3$ with $K_6$ and uses [the linear estimate (3)](WILSON_ODD_FORCE_ROWS.md#1-rows-and-polynomials). The root term costs a bounded absolute sum by $K_3*K_3\le C K_2$ followed by bounded $K_2*K_3$. This treatment includes the part of the score that is nonlocal in the representative.

## 3. Compact force and remainders

Use the [score and cube identities (4)–(6)](WILSON_LOCAL_ACTION_SCORE.md#2-the-trace-improvement-and-the-score) with the compact two-form Green test of radius $R$. The equations in the rooted lift have precisely the changed frame divergence just treated. The density derivative and cube product are unchanged. They give
$$
          F_f=\delta(\beta_{f,R} r^{-1})+T_{f,R}
                         +g\sum_i c_i A_i\times F_i+O_p(B^{-3/2}) . \tag{5}
$$
As usual the adjoint is read one color at a time and all formulas have cutoffs. To specify the coefficients in the sum, take the terms $-\eta\cdot Z^1+\xi\cdot Z^3$ of (6) in that link for $\eta=d^*G_R,\ \xi=d_2G_R$. In the first factor of any product $F_j\times F_i$ replace $F_j$ by $(da)_j$. Collect the resulting linear combinations as $c_i,A_i$, allowing multiple types with the same $i$.

Here are the errors in (5).

* In the density derivative the transported base rotation is a product of adjoints of links and has second-order term quadratic in local $a$, multiplied by one $F$. In the oriented cube product write each oriented factor after transport as $y_j+g\sigma_j R_j F_j$, where $y_j=1-g^2|F_j|^2/2+O_p(g^4)$, $\sigma_j$ is the orientation and $R_j=I+g R_{j1}+g^2 R_{j2}+O_p(g^3)$. The order-three imaginary terms before division by $g$ have types $a a F$, $a F F$ and $F F F$, since real factors with no imaginary insertion contribute zero. The replacement of $F_j$ in the first factor above uses the local quadratic term from the link exponential product and likewise gives type $a a F$. The link and cube words have uniformly bounded length. Their Taylor remainders after these terms cost $O_p(g^3)$ per entry in the force.
* All these cubic polynomials are multiplied by $g^2$ and coefficients bounded by $C K_3(f,i)$. Thus [the odd estimate (1)](WILSON_ODD_FORCE_ROWS.md#1-rows-and-polynomials) bounds this part by $C_p g^2 B^{1/2}$. The other second-order term is the divergence from §2 with this same bound. The remaining absolute errors cost $C_p g^3 L$. This proves (5).

For each $F_i$ in the sum of (5) make one more compact expansion, now at radius $s_1$. Only a rough estimate of its second-order terms is needed:
$$
          F_i=\delta(\beta_{i,s_1}r^{-1})+T_{i,s_1}
                   +g\sum_j k_{ij} A'_j\times F_j+O_p(g^2 s_1).
$$
The same coefficient convention applies, with $|k_{ij}|\le C K_3(i,j)$ and the support cutoff at $C s_1$. By (1) for averaged curvature, the terminal cost in (5) is $O_p(g L s_1^{-2})$. The final remainder costs $O_p(g^3 L s_1)$. When $R\ge B^{2/3}$ both are $O_p(B^{-19/12})$ or smaller. Below that scale the first costs $O_p(g/R)$ and the second $O_p(g^3 R^2)$, both within $O_p(B^{-3/2})$. The double cross product costs $O_p(g^2 B^{1/2})$ by [the odd estimate (2)](WILSON_ODD_FORCE_ROWS.md#3-the-double-sum).

## 4. Moving the remaining coefficient into the adjoint

Pair the remaining sum with $u$. The product rule moves $u\times A_i$ into the adjoint of $\beta_{i,s_1}$, giving exactly $g w$. The derivative on $A_i$ under a moving basis direction $h$ has the leading scalar multiple of $h$ in (3). It gives zero by $(u\times h)\cdot h=0$. For the order-$g$ coefficient in (3), the terms containing a log at $k$ from $P_1(l,k)B_{ke}$, $l$ a bounded shift of $i$, have summed absolute deterministic coefficients at most
$$
      C\sum_i K_3(f,i) K_4(i,k)
                           \sum_e K_3(i,e) K_3(k,e)\le C' K_3(f,k).
$$
This uses $K_4(i,k)K_2(i,k)=K_6(i,k)$. The root term is bounded absolutely using $K_3(f,i)K_2(i,o)$ after summing in $e$. Thus the coefficient, as a **signed linear combination** of the logs, is $O_p(B^{1/2})$ by [the linear estimate](WILSON_ODD_FORCE_ROWS.md#1-rows-and-polynomials). After the two factors of $g$ it costs $O_p(B^{-3/2})$. The rest of (3) costs $O_p(g^3 L\Lambda)$ by the bounded product sum of $K_3$ with $K_2$. These are all the terms from the product rule. This proves (1).

In particular this is the same perpendicular correction as before with different stencil sizes. The local vector field has not acquired a cubic term. The improvement comes from estimates on the signed terms in the residual.

