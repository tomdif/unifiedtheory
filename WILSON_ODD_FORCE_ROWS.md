# Summation bounds for the odd terms in the Wilson force

29 December 2026 · Proof for review · [Patch rows](WILSON_CHART_ROWS.md) · [Force expansion](WILSON_SECOND_FORCE_TAIL.md)

## 1. Rows and polynomials

Let $B=\sqrt b$, $g=1/B$ as in [the open-patch setting](WILSON_CHART_ROWS.md#1-setting-and-scales), with $B^{1/2}\le C L$ and $L\le C B^{3/4}$. Fix an interior center $f$, root $o$ and short dyadic $s_0\asymp B^{1/2}$ as there. Use any fixed count of local types and bounded shifts in changes of link, face and cell indices. The centers are in the patch interior with room for the short stencils. Use $H_j(x,y)=K_j(x,y)\log(2+|x-y|_\infty)$.

We need the following two estimates for deterministic real coefficients with $|c_i|\le C K_3(f,i)$. In all of them the vector and tensor contractions are by fixed bounded tensors.

* For any components $A_i,B_i$ of scaled link logs or face vectors at bounded offsets and any component of $F_i$,
$$
                     \sum_i c_i A_i B_i F_i=O_p(B^{1/2}).          \tag{1}
$$
* Take $s_1\asymp\min(L,B^{2/3})$, $|k_{ij}|\le C K_3(i,j)$ supported in $|i-j|\le C s_1$. Let $A_i$ and $A'_j$ be vector-valued real scalar-coefficient combinations of boundedly many local link logs with bounded coefficients. Then
$$
          \sum_{i,j}c_i k_{ij}\,A_i\times(A'_j\times F_j)
                                                       =O_p(B^{1/2}). \tag{2}
$$
The inner cross product in (2) matters. In (1) the three components can have arbitrary color indices. In particular all the local cubic monomials with at least one face vector are covered.

We record the estimates for linearly weighted fields. From [the link row bound (5)](WILSON_CHART_ROWS.md#4-link-tests),
$$
              \sum_i v_i a_i,\quad \sum_i v_i F_i=O_p(B^{1/2})
                  \qquad (|v_i|\le C K_3(f,i)).                    \tag{3}
$$
For the face write $F_i=(da)_i+O_p(g)$ and sum, at cost $O_p(g L)$. The more precise proof for the link is that $\sum_i |v_i|K_3(i,e)\le C K_2(f,e)$, of squared sum $O(\log(2L))$, so the error and linear costs are at most $C_p(gL^2+B^{1/8}\sqrt{\log(2L)})$. We also use $K_3*K_3\le C K_2$, $K_3*K_2\le C K_1$, $K_3*K_4\le C H_3$ and $K_3*(K_6\log(2+|\cdot|))\le C K_3$. These bounds follow by splitting at half the separation around each endpoint, then into comparable and larger dyadic annuli. Sums of $K_j$ through distance $L$ in four dimensions cost $C(1+L^{4-j})$ for $j\ne4$, or $C\log(2L)$ for $j=4$.

## 2. The cubic with one sum

Let $Y$ denote the left side of (1), taken componentwise. In the first factor of $\mathbb E Y^{2k}$ insert the short force formula
$$
                 u\cdot F_i=\delta(\beta_{i,s_0} r^{-1}u)+O_p(g)
$$
in this section, with $u$ the component direction. Use the cutoffs as in the row proof. The residual costs $O_p(gL)$ in the first factor. A derivative on either of the same $A_i,B_i$ uses the rooted derivative bounds of [the compact calculation (2)](WILSON_COULOMB_FORCE_SQUARE.md#2-local-estimates-and-the-initial-error). For a link log the leading moving derivative is $P_1(l,e)u$, and for a face it is $d(j,e)u$. Contracting with $\beta_{i,s_0}(e)$ thus leaves a deterministic bounded coefficient times a single remaining factor at bounded offset. The sum is $O_p(B^{1/2})$ by (3). The derivative remainder is bounded by $C_p g\log(2L)(K_3(i,e)+K_3(o,e))$ and costs at most $C'_p gL\log(2L)$ after the two sums. These bounds multiply $\|Y\|_{2k}^{2k-1}$ by Hölder.

For the partner derivative the first absolute coefficient at $e$ in fixed moment norms is at most $C_p K_2(f,e)$, by convolution. Writing $\Lambda=\log(2L)$, the derivative of $Y$ at $e$ is bounded in moment norms by
$$
      C_p\left(H_3(f,e)+g\Lambda K_2(f,e)
                                   +g\Lambda L K_3(o,e)\right).
$$
Here the first term uses the $K_4$ bound on $P_1$ and the local incidence of $d$. The sum of the products of these two coefficient bounds is at most $C_p(1+g\Lambda^2+g\Lambda L)$, since $K_2H_3$ is summable about one center and $K_2*K_3$ is bounded. This multiplies $\|Y\|_{2k}^{2k-2}$. Solving the moment inequality proves (1).

## 3. The double sum

Take a component of the left side of (2) for $Y$. The short insertion on $F_j$ in its first factor now has total residual cost $O_p(gL s_1)$, since $\sum_j |k_{ij}|\le C s_1$. This is $O_p(B^{5/12})$. For derivatives on either $A_i$ or $A'_j$ their remainders cost at most $C_p g L s_1\Lambda$, using the uniform bounded product sum of $\beta_{j,s_0}$ with a $K_3$ about any center. This is $O_p(B^{1/2})$.

When the derivative acts on $A'_j$, the leading scalar times $u$ in its moving derivative gives a cross product of $u$ with the very same $u$ in the insertion direction for $F_j$. Hence this term is zero. When it acts on $A_i$, the leading contraction costs at most
$$
              C\sum_e K_4(i,e) K_3(j,e)\le C' H_3(i,j).
$$
The remaining sum is a linear combination of the $A'_j$ with deterministic coefficient bounded by $C\sum_i K_3(f,i) K_3(i,j) H_3(i,j)\le C' K_3(f,j)$. Use (3). Thus all terms so far have coefficient $O(B^{1/2})$ against $\|Y\|_{2k}^{2k-1}$.

For the partner derivative, the combined first coefficient at $e$ apart from the power of $Y$ has norm at most
$$
          C_p\sum_{i,j}K_3(f,i)K_3(i,j)K_3(j,e)\le C'_p K_1(f,e).
$$
The norms of $D_e Y$ are bounded by a constant times
$$
  s_1 H_3(f,e)+\Lambda K_2(f,e)
    +g\Lambda\left(s_1 K_2(f,e)+K_1(f,e)+L s_1 K_3(o,e)\right).      \tag{4}
$$
Indeed differentiation at the first site uses $\sum_j |k_{ij}|\le C s_1$ and then the derivative from §2. At the second site sum in $i$ first to get $C K_2(f,j)$, then use $K_2*K_4\le C\Lambda K_2$ for the leading part and $K_2*K_3\le C K_1$ for the local error. For the root contribution use the full coefficient sum $C L s_1$.

The sum of (4) times $K_1(f,e)$ is bounded by
$$
 C\left(s_1\Lambda^2+\Lambda L+
      g\Lambda(s_1L+L^2+L s_1\Lambda)\right)\le C' B .
$$
In the last convolution $\sum_e K_1(f,e)K_3(o,e)\le C\Lambda$ for arbitrary centers, by the same dyadic calculation. This term multiplies $\|Y\|_{2k}^{2k-2}$. The resulting moment inequality gives $\|Y\|_{2k}\le C_k B^{1/2}$ and proves (2). No independence of either of the potentials and the face under differentiation has been used.

