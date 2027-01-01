# Reordering the double cubic in the Wilson force

29 December 2026 · Proof for review · [Row setup](WILSON_SIGNED_PATCH_ROWS.md) · [Corrected adjoint](WILSON_COMPARABLE_FORCE.md)

## 1. Statements and derivative bounds

Use [the open section and notation (1)–(5)](WILSON_SIGNED_PATCH_ROWS.md) with $x=gL$, $\ell=\log(2B)$ and $A_p=A_p(P)$ still unknown. All indices where we insert the short formula (2) there have room for its interior stencils. Let $|c_i|\le C K_3(f,i)$ and $|k_{ij}|\le C K_3(i,j)$ with no smaller support restriction. The entries $A_i,A'_j$ below are real scalar-coefficient linear combinations of boundedly many local link vectors $a_l$, with uniformly bounded deterministic coefficients. They need not be the same combination. Use $q$ a sufficiently large fixed moment, for instance by choosing an even moment above $p$ and applying Hölder to the finite number of factors below.

For any components $U_i,V_i$ of local logs or local face vectors and a component of $F_i$, and for the indicated cross products, we obtain
$$
\begin{aligned}
 \left\|\sum_i c_i U_i V_i F_i\right\|_p
                         &\lesssim_\ell 1+A_q,\\
 \left\|\sum_j k_{ij}\,A'_j\times F_j\right\|_p
                         &\lesssim_\ell 1,\\
 \left\|\sum_{i,j}c_i k_{ij}\,A_i\times(A'_j\times F_j)\right\|_p
                         &\lesssim_\ell 1+A_q .                    \tag{1}
\end{aligned}
$$
Components and contractions with fixed bounded tensors are allowed in the first line. In every line suppressed local offsets and link types can be separated into a bounded number of sums with the stated bounds. The last line uses the cross product at the **inner** site.

For a component $Y$ of a sum, insert the short formula on the displayed $F$ in the first factor of $\mathbb E Y^{2n}$, $2n\ge p$. Write $\beta_i=\beta_{i,s_0}$. For the moving derivative in direction $u$ at $e$, the leading derivative of $a_l$ is $P_1(l,e)u$, and of $F_j$ it is $d(j,e)u$. The error for a local quantity at $i$ obeys
$$
           C_p g\ell\big(K_3(i,e)+K_3(o,e)\big)                    \tag{2}
$$
in fixed moment norms. The leading derivative is at most $C K_4(i,e)$. These are the estimates of §1 in the row setup. Products use Hölder in all the coefficient estimates.

Here and below, a bound $a$ for the residual and differentiated coefficients in the first factor, and $b^2$ for the coefficient for the derivative on $Y^{2n-1}$, give $\|Y\|_{2n}\le C_n(a+b)$ up to negligible errors. Indeed for $z=\|Y\|_{2n}$ the inequality is $z^{2n}\le C_n(a z^{2n-1}+b^2 z^{2n-2})$ up to such errors. This just uses the product rule for the adjoint and Hölder, before taking any lower moments. In particular the two coefficient estimates can be in $L^{2n}$ and $L^n$, respectively.

## 2. The two single sums

For the first line of (1) the short residual costs $C_p g L$. Differentiating either of $U_i,V_i$ inside the same factor with the leading derivative leaves a single local log or face with deterministic coefficient bounded by $C K_3(f,i)$ after summing in $e$, by the product sum of $K_3$ with $K_4$. Thus the total signed leading term costs $C_p(1+\ell A_q)$ by (5) of the row setup. The error (2) costs $C_p gL\ell$ since the product sum of two $K_3$ kernels is bounded.

For the second line the short residual and derivative errors have the same bounds with center $i$. Its leading same-factor derivative vanishes exactly. In the expansion in a color basis $u$ for $F_j$ the derivative of $A'_j$ is a multiple of $u$ and $u\times u=0$.

For both sums the absolute moment bound for the combined insertion coefficient at each $e$ is $C_p K_2(f,e)$, replacing $f$ by $i$ for the second line. This follows from $K_3*K_3\le C K_2$. The differentiated partner has estimate
$$
   \|D_e Y\|_p\lesssim_\ell
        K_3(f,e)+g K_2(f,e)+g L K_3(o,e)=:H_f(e),                  \tag{3}
$$
by convolution with (2) and the leading derivatives. We have
$\sum_e K_2(f,e) H_f(e)\lesssim_\ell 1$ by bounded $K_2*K_3$, the logarithmic square sum of $K_2$ and $gL\le C$. This proves the first two lines.

## 3. The two different orders of summation

Write
$$
      Z_j=\sum_i c_i k_{ij} A_i,\qquad
      U'_i=\sum_j k_{ij} A'_j\times F_j .
$$
By [the second bound of (5)](WILSON_SIGNED_PATCH_ROWS.md#3-keeping-one-link-sum-signed) and the second line just proved,
$$
        \|Z_j\|_p\le C\ell A_p K_3(f,j),
                        \qquad \|U'_i\|_p\lesssim_\ell 1 .           \tag{4}
$$
These bounds can be used in the same calculation even though the variables involved are dependent.

Take a component $Y$ of the last sum in (1). In the first factor write the vector as $\sum_j Z_j\times(A'_j\times F_j)$ and insert (2) of the row setup. By (4), the cost of the residual is at most $C_p\ell A_q gL$. The leading derivative on $A'_j$ still vanishes and the remainder costs at most $C_p\ell^2 A_q gL$.

For the derivative on $Z_j$, open its defining sum. If the leading derivative hits $A_i$, its kernel after contraction with $\beta_j$ is bounded by $C\ell K_3(i,j)$ from $K_4*K_3$. Collect the remaining $A'_j$ with scalar tensor coefficients of size at most
$$
             C\ell\sum_i K_3(f,i)K_6(i,j)\le C'\ell K_3(f,j).
$$
The row bound (5) gives cost $C_p\ell^2 A_q$. For the remainder in that derivative one must keep the distance dependence. By (2) the cost is at most
$$
 C_p g\ell\sum_{i,j} K_3(f,i)K_3(i,j)
                   \big(K_2(i,j)+K_2(o,j)\big)
                \le C'_p g\ell(L+\ell).                            \tag{5}
$$
For the first term $K_5$ is summable. For the second use $K_3*K_2\le C K_1$ and $K_3*K_1\le C\ell$ on the patch.

In the partner estimate, (4) bounds the first combined coefficient by $C_p\ell A_q K_2(f,e)$. For the differentiated partner, use the product rule before any absolute values. When the derivative hits the first $A_i$ the sum over $j$ left intact is $U'_i$. The bound for that part is thus (3) up to a logarithmic factor. When the derivative hits either quantity at $j$, the undifferentiated sum over $i$ is $Z_j$, so that part has the bound of (3) times $C_p\ell A_q$. We obtain
$$
   \|D_eY\|_p\lesssim_\ell (1+A_q) H_f(e).
$$
The partner cost is at most $C_p\ell^C(1+A_q)^2$ by the sum after (3). The moment inequality proves the last line of (1).

If all the coefficients in $Z_j$ were summed absolutely before taking the probability norm, the estimate there would have $K_2$ and the combined coefficient would have $K_1$. The signed linear test permits both inner and outer stencils to be comparable to $L$.

