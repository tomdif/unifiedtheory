# A smoother potential and its conditional second moments

29 December 2026 · Proof for review · [Curvature up to the walls](WILSON_WIDE_PATCH_CURVATURE.md) · [Earlier potential argument](WILSON_POTENTIAL_SECOND_MOMENTS.md) · [Window](WILSON_THREE_EIGHTHS_WINDOW.md)

## 1. The logarithm's quadratic term

Use [the patch setting](WILSON_CHART_ROWS.md#1-setting-and-scales) with $s_0\asymp\sqrt B\le C L$, $L\le C B^{3/4}$. We first show that any weighted sum of a local cross product obeys
$$
             \sum_l w_l\,a_l\times a_{j(l)}
                 =O_p\!\left(gL+\frac{\sqrt{\log(2L)}}{r}\right)   \tag{1}
$$
for $|j(l)-l|\le C$, deterministic $|w_l|\le C r^{-4}$ in a box of side $C r$ and $s_0\le C r\le C' L$. Use only pairs with both links in the open patch. Orientation indices may be different. There is no wall margin.

Let $Z$ be a scalar component of this sum. Write $a=T da$ with the exact open inverse and $da=F+O_p(g)$ as in [the row proof](WILSON_CHART_ROWS.md#4-link-tests). In the first factor in the moment $\mathbb E Z^{2k}$ replace $a_l$ by $\sum_i T(l,i) O_i F_i^+$, and use the short adjoint on every $F_i^+$ in an enlarged working cube as in [formula (2)](WILSON_CHART_ROWS.md#2-a-short-stencil-in-the-surrounding-cube). Here $O_i=r_i(r_i^+)^{-1}$ is the relative frame. The combined residual costs $O_p(g L)$ before multiplication by $Z^{2k-1}$ by the absolute row sum of $T$. Differentiating the same $O_i$ costs at most this much too, by the derivative bound in [§3 there](WILSON_CHART_ROWS.md#3-a-norm-estimate-for-arbitrary-deterministic-rows). For this test both frames may be rooted at a common vertex of the smaller patch.

Consider the derivative on the same $a_{j(l)}$. At input $(e,(r_e^+)^{-1}u)$ for a color unit $u$, the leading derivative is $P_1(j(l),e)O_e u$ inside the smaller cube, zero outside, where $P_1$ is the small cube's transverse projection. The partner vector in the cross product is $O_i u$. Replacing $O_e$ by $O_i$ thus kills the leading term. The replacement costs $O_p(g L)$ by comparison along paths in the two frames, just using the individual chord bounds. The coefficient for this error for each $l$ has absolute sum bounded by
$$
       C\sum_e K_2(l,e)K_4(j(l),e)\le C'
$$
since $\sum_i |T(l,i)\beta_{i,s_0}(e)|\le C K_2(l,e)$ and $|P_1(j,e)|\le C K_4(j,e)$. For the derivative remainder use [the rooted estimate (4)](WILSON_CORRECTED_FORCE.md#1-target-and-construction), costing at most $C_p g$ times a sum of $K_2(l,e)$ against $K_3(j(l),e)\log(2+|j(l)-e|)$ and $K_3(o,e)$. This is bounded by $C'_p g$, uniformly even for the root contribution by the bounded convolution. The derivative estimate uses only the chart bounds, which are valid here.

Finally the absolute coefficient at any $e$ for the partner derivative is bounded in moment norms by
$$
              C_p\sum_l |w_l| K_2(l,e)\le C'_p r^{-2},
        \qquad   \sum_e\|D_e Z\|_p\le C_p\log(2L).
$$
The last bound uses $P_1$ and the same derivative remainder, whose absolute row sum is at most $C_p gL\log(2L)$. Thus the partner part costs at most $C_k r^{-2}\log(2L)\|Z\|_{2k}^{2k-2}$. The moment inequality proves (1).

## 2. Smoothing at radius proportional to $\sqrt B$

For any deterministic row $w$ on links, of size $C t^{-4}$ on a box of side $C t$ with $t\asymp\sqrt B$, we claim
$$
                         a(w)=O_p(B^{-1/2}).                        \tag{2}
$$
In $a(w)=wT da$, the entries of $wT$ are bounded by $C(t+|x-i|_\infty)^{-3}$ at a face $i$ with $x$ the center. Use the $K_3$ kernel, summing first on the ball of radius $C t$ and using the pointwise bound beyond it. The product of the four link exponentials on a face gives
$$
                 da=F+g Q_{\rm loc}(a,a)+O_p(g^2),
$$
where the quadratic term is a finite sum of local cross products, with signs depending on the chosen word. This follows by taking the imaginary part. Each second-order term within one exponential is real. On the inner ball and dyadic shells of radii $r\ge t$, the coefficients of $wT$ are $O(r)$ times permitted average weights. By [the curvature bound (1)](WILSON_WIDE_PATCH_CURVATURE.md#1-estimate-and-frame-comparison) and (1) here,
$$
  \|a(w)\|_p\le C_p\sum_{r}\left(r^{-1}+
                     g^2 Lr+g\sqrt{\log(2L)}+g^2 r\right)
                   \le C'_p B^{-1/2}.
$$
The radii are dyadic through $C L$ and include the inner ball once. In particular $g^2 L^2\le C B^{-1/2}$. The wall estimates ensure this calculation uses the open inverse on its entire domain.

## 3. An improved conditional comparison

For interior links $l,l'$ with room for fixed fractions of $\sqrt B$ and unit colors $u,v$, the earlier [deterministic formula (5)](WILSON_POTENTIAL_SECOND_MOMENTS.md#3-squaring-a-deterministic-kernel) now gives
$$
  \boxed{\displaystyle
   \mathbb E[(u\cdot a_l)(v\cdot a_{l'})\mid\mathcal E]
          =(u\cdot v)C_{ll'}+O_p(g\log(2B)).}                      \tag{3}
$$
Here $\mathcal E$ is exterior information beyond the patch with a layer of separation. Use both deterministic stencils of that formula at sufficiently small fixed fractions of $\sqrt B$, with the inner one allowed to be a smaller fraction. The numbers $C_{ll'}$ can depend on the chosen stencils. Rooting is fixed. No derivative outside the patch is used in this conditional comparison.

Indeed use the scalar compact Green identity for $a_l$ as in §3 there. Its terminal row costs $O_p(B^{-1/2})$ by (2). Replacing $da$ by $F$ on the compact stencil costs $O_p(g\sqrt B)$ by the absolute $K_3$ sum. Each $F_i$ uses its short adjoint **in the current patch**, where all these smaller stencils fit with the required margins. The error costs another $O_p(g\sqrt B)$. Thus
$$
    u\cdot a_l=\delta(q_l r^{-1}u)+O_p(B^{-1/2}),\qquad
    q_l(e)=\sum_i (dG_t(\cdot-l))_i\beta_{i,s_0}(e),
$$
with the cutoffs understood. The bounds $|q_l(e)|\le C K_2(l,e)$, $\|q_l\|_2^2\le C\log(2B)$ and $P_1 q_l=q_l$ are unchanged. The square identity for any sum of two such terms makes the residual contribute only $O_p(B^{-1})$. The derivative error after contracting with $q$ is $O_p(g\log(2B))$ by the summability of $K_2 K_3$ with the possible root translation. The Hessian error is $O_p(g\|q\|_2^2)$ and the scaled connection and frame terms are $O_p(g^2\log(2B))$ as in that proof. The result after polarization is (3), with
$$
       C_{ll'}=q_l(l')+q_{l'}(l)-\langle d q_l,d q_{l'}\rangle.
$$
All the error norms here use conditional Jensen from ordinary fixed moments. In particular (2) can be proved using a surrounding section even though all derivatives for the final adjoint identity are internal.

## 4. Removing the logarithm in the conditional result

In fact (3) has error $O_p(g)$, and for individual log entries $a_j$ (including their color labels) we have
$$
   \boxed{\displaystyle
   \begin{aligned}
      \mathbb E[a_1\mid\mathcal E]&=O_p(B^{-1/2}),\\
      \mathbb E[a_1a_2a_3\mid\mathcal E]&=O_p(B^{-1/2}),\\
      \mathbb E[a_1a_2\mid\mathcal E]&=\mathcal C(a_1a_2)+O_p(g).
   \end{aligned}}                                                   \tag{4}
$$
Here $\mathcal C$ is the color contraction with the $C_{ll'}$ of §3. Use the same interior room for all the links. For the first line take conditional expectation in the adjoint representation of §3. For the second, insert the same representation on the first log. The residual is bounded in moments times bounded moments of both other factors. Differentiating either of the other factors gives a bounded deterministic term from $P_1 q=q$ and $O_p(g\log(2B))$ error. Use the first line on the undifferentiated remaining factor in the leading term. This proves the first two lines.

For the last line retain the square identity of §3 but expand each derivative and Hessian error to first order in $g$ before taking the conditional mean. In the derivative use [the direct log expansion (3)](WILSON_SECOND_FORCE_TAIL.md#2-linear-part-of-the-derivative-error), which only needs the chart. Contracting its first-order linear coefficient in $a$ with a row $q$ costs a bounded absolute coefficient sum. Indeed for the $P_1 B$ term sum the majorants
$$
            \sum_{k,e} K_4(l,k)K_3(k,e)K_2(l',e)\le C,
$$
using $K_3*K_2\le C K_1$ and bounded $K_4*K_1$. For the root use bounded $K_3*K_2$. The remainder after contraction is $O_p(g^2\log^2(2B))$ by the $K_2$ row norms and that same expansion. In the frozen-frame Hessian the first-order coefficient is linear in the logs on each incident face with absolute coefficient sum at most $C\|q\|_2^2\le C'\log(2B)$ over all faces. The second-order remainder costs $O_p(g^2\log(2B))$ by bounded incidence and the individual log moments. The first-order term from the derivative therefore costs $O_p(g)$ by the bounded coefficient sum and the unconditional log moments followed by conditional Jensen. This usage covers even a log $a_k$ right at the wall in the $P_1 B$ sum. For the Hessian term all the incident logs are interior, by the fractional margins on both compact stencils. Thus its first-order term after conditioning costs at most $C_p g B^{-1/2}\log(2B)$ by the first line of (4). The scaled connection and frame estimates in §3 and the squared residual are already $O_p(g)$. This proves the last line by polarization. Nothing in the proof of the derivative expansion used here requires (4).

