# One quadratic correction to the compact Wilson force

29 December 2026 · Proof for review · [Patch estimates](WILSON_LARGE_PATCH_TRANSPORT.md) · [The square](WILSON_CORRECTED_FORCE_SQUARE.md) · [Main result](WILSON_INTERIOR_SECOND_PRICE.md)

## 1. Target and construction

Use [the large patch and its notation](WILSON_LARGE_PATCH_TRANSPORT.md#1-scales-and-chart), $B=\sqrt b$, $g=B^{-1}$ and $c_0 B^{1/2}\le R\le C_0 B^{2/3}$. The target face $f$ is at the center, and the root $o$ fixing the common rotation is its base. Choose the compact stencil of radius $R$ with room for all smaller stencils. Write $\beta(e)=\beta_{f,R}(e)$ for $d^*G_R(\cdot-f)$ on links. Use the local cutoff convention of the patch estimate, $D=g\nabla$ on the raw links, with weighted adjoint $\delta$.

For each unit imaginary color $u$ there is an explicit deterministic matrix $W$ from the scaled link logs to link vectors, depending on $u$ and the stencils. Put $w_e=(Wa)_e$, $v_e=\beta(e)u$ and
$$
               V(e)=\psi\,r_e^{-1}(v_e+g w_e),
$$
where $\psi$ is the smooth interior cutoff on the frame chart. Then
$$
              \boxed{\displaystyle
         \|\psi\, u\cdot F_f-\delta V\|_p\le C_p R^{-2}.}           \tag{1}
$$
This improves on using just the first term through radius $\sqrt B$. The correction is linear in $a$ in the vector field, quadratic in the associated force identity, and satisfies $u\cdot w_e=0$ identically.

To specify $W$, use (3) of [the shorter calculation](WILSON_COULOMB_FORCE_SQUARE.md#2-local-estimates-and-the-initial-error) at scale $R$. The local expansion there is valid also on this chart by [the score calculation (4)–(6)](WILSON_LOCAL_ACTION_SCORE.md#3-the-other-half-of-the-hodge-identity). Only the local Taylor expansion and the bounded first correction of the frame derivative are needed. The difference in the root convention does not change the first-order term since the extra infinitesimal rotation at leading order is parallel to the inserted axis. Thus
$$
        F_f=\delta(\beta r_{\cdot})+T_f+
                  g\sum_i k_i A_i\times F_i+O_p(g^2 R),             \tag{2}
$$
where $|k_i|\le C K_3(f,i)$, and $T_f=O_p(R^{-2})$ by (4) of the large-patch calculation. Here and below the index $i$ may carry a bounded list of types and shifts. Each $A_i$ is a **deterministic real vector combination of local link logs** with scalar coefficients and uniformly bounded support size, offsets and coefficients. Indeed in (2) replace any face appearing in the first factor by $(d a)_j$ at its corresponding position. The error is at most $O_p(g^2 R)$ by $\sum|k_i|\le C R$. More explicitly the coefficients before that replacement can be read off as $-\beta\cdot Z^1+(d_2G_R)\cdot Z^3$ using (4) and (5) there. The compact Green test is taken on the target orientation throughout.

With $r$ the smaller stencil radius in [the large-patch estimate (3)](WILSON_LARGE_PATCH_TRANSPORT.md#1-scales-and-chart), choose
$$
                    w_e=\sum_i k_i\beta_{i,r}(e)\,(u\times A_i).     \tag{3}
$$
Insert the smaller estimate on $F_i$ in (2) and pair with $u$, using $(u\times A_i)\cdot F_i=u\cdot(A_i\times F_i)$. The residual costs $O_p(g^2 R)$. Moving $u\times A_i$ inside the adjoint leaves a derivative on $A_i$. For any fixed basis direction $h$ its leading derivative in the rooted frame is a scalar times $r_e h$, so the leading contraction is zero by $(u\times r_e h)\cdot r_e h=0$.

For this step use the **local** logarithm from [the derivative estimate (1)](WILSON_LOCAL_ACTION_SCORE.md#1-lift-and-derivatives). With $H(i,e)=K_3(i,e)\log(2+|i-e|)$ and $P_1$ the ordinary transverse projection, for $l$ near $i$,
$$
         D_{e,h}a_l=P_1(l,e)r_e h+
                            O_p\big(g[H(i,e)+K_3(o,e)]\big).        \tag{4}
$$
This follows from convolution of $K_4$ with $K_3$ in the derivative of the restoring rotation. Both local kernels in (4) have uniformly bounded square sums, so their product with $|\beta_{i,r}(e)|$ sums to a bounded number. This avoids a factor $\log R$ multiplying the error at every $i$. Hence the derivative costs $O_p(g^2 R)$. Combining these estimates gives (1) since $g^2 R\le C R^{-2}$.

## 2. Bounds needed for the quadratic form

The following estimates on the deterministic coefficients will be used. For a linear form write $|\cdot|_{\rm coef}$ for the sum of absolute values of its entries in the coordinates of $a$. Use the same convention for a vector by adding its three coordinates. For $d w$ take the ordinary spatial curl in all four directions, with $w$ already in the patch frame. Then
$$
 \begin{aligned}
      |v_e|&\le C K_3(f,e),\\
      |w_e|_{\rm coef}&\le C K_2(f,e),&
               |(d w)_j|_{\rm coef}&\le C H(f,j),\\
      \|W\|_{\rm HS}&\le C .
 \end{aligned}                                                       \tag{5}
$$
Indeed $K_3*K_3\le C K_2$. In the curl the difference acts on $\beta_{i,r}$ alone since $A_i$ does not depend on the output index $e$. A difference of this kernel is bounded by $C K_4$ including its cutoff annulus. Thus $K_3*K_4\le C H$ applies. Each input column for a given log uses only boundedly many $i$ at bounded offsets. The sum of its squared entries is at most $C K_3(f,i)^2$ by the square summability of each $\beta_{i,r}$ and bounded multiplicity. Summing proves the Hilbert–Schmidt bound. The distinction between the row coefficient sum and this matrix bound matters. In particular
$$
       \||w|_{\ell^2}\|_p\le C_p\sqrt{\log(2R)},\qquad
       \||d w|_{\ell^2}\|_p\le C_p                                  \tag{6}
$$
by (5) and the uniform moments of the log entries. The curl in these bounds is taken **after** putting the vectors into the common frame. No spatial derivative of the chosen gauge is omitted in evaluating the Hessian with its frame frozen.
