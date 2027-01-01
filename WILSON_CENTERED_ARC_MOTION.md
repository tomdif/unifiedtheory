# Moving a cut with the linear part of the pressure removed

27 December 2026 (New York) · Analytic proof for review · [Two reversals](WILSON_BRIDGE_GRADIENT.md) · [Longer ring correction](WILSON_LONGER_RING.md) · [Time curvature](WILSON_CLOCK_FEEDBACK.md)

## 1. Estimate near the middle of a ring

Use the positive integer kernels, complete cuts, trace and mesh conventions of the [moving bridge estimate](WILSON_BRIDGE_GRADIENT.md#1-a-square-root-in-the-speed-of-a-pair-law). Fix a spatial box, let $s$ tend to infinity in ticks at a fixed physical time $t$, and denote the Perron log trace in ticks by $Y_s(v)$. Assume convergence of the trace series near the clocks used in this proof, to the physical log trace $Y$. Take $0<r\le1/32$ fixed and assume the log trace at $rs/16$ is bounded along this mesh. That earlier bound can be arbitrarily large. It is only used in vanishing errors. Write
$$
 V=t^2Y''(t),\qquad
 \Delta_r=\max_{|u-1|\le8r}
       [Y(ut)-Y(t)-(u-1)tY'(t)] .
$$
Let $\mu_l$ be the law of the two cuts at separation $l$ on this one ring. Then
$$
 \boxed{\displaystyle
  \limsup_{\rm mesh} s
    \sup_{\substack{1/2-2r\le l/s\le1/2-r/2\\ |f|\le1}}
       |\mu_l f-\mu_{l-1}f|
             \le \frac{\sqrt{2\Delta_r}}r+2\sqrt V .}              \tag{1}
$$
In particular if $W=\sup_{|u-1|\le8r}(ut)^2Y''(ut)$, the right side is at most $13\sqrt W$. Indeed $\Delta_r\le32r^2 W/(1-8r)^2$. Neither a thermal multiplicity nor the mean energy occurs on the right.

Use convergence also for the first two derivatives in the dimensionless variable $v/s$ on the interior of the clock interval. This follows from convergence on a neighborhood and the earlier trace bound. For instance the trace series of the dimensionless energy $X=-s\log\lambda$ have uniform tails for each differentiated series there, by bounding $X^k e^{-c X}$ with a spare positive $c$. Equivalently take weak limits of the finite measures weighted at an earlier time and use uniqueness of the Laplace transform. In particular neighboring tick evaluations of these derivatives have the same limit.

## 2. A single reversal with one fixed endpoint

Take integers
$$
       A=\lceil(1/2-4r)s\rceil,\qquad B=\lfloor(1/2-3r)s\rfloor,
       \qquad I=\{A,\ldots,B-1\}.
$$
For $i\in I$ put $a=l-i-1,\ b=s-l,\ T=a+b=s-i-1$. In kernels and densities suppress the mesh index. The following is a conditional mean:
$$
         H_i(x,y)=\frac{\int K_a(y,z)f(x,z)K_b(z,x)\,dz}{K_T(y,x)}.
$$
Give $(x,y',y)$ the density
$$
         \alpha_i=K_i(x,y')K_1(y',y)K_T(y,x)/z(s)
$$
and put $G_i=H_i(x,y)-H_i(x,y')$. For the same three coordinates use also
$$
        \beta_i=K_{i+1}(x,y)K_1(y,y')K_{T+1}(y',x)/z(s+2).
$$
Let $\alpha_i^*$ be the simple swap of the two adjacent cuts in $\alpha_i$. With $F_j=\int \log K_j\,d\mu_j$ and $d_j=F_j-F_{j+1}$, the exact relative entropy is
$$
          D_{\rm KL}(\alpha_i\Vert\beta_i)
                =d_i+d_{s-i-1}+Y_s(s+2)-Y_s(s).                   \tag{2}
$$
In particular this expression is for the **longer ring**. Every logarithm of a kernel is averaged at the indicated lag under $\alpha_i$.

Sum (2). The sum of the two $d$ terms is
$$
          F_A-F_{s-A}-F_B+F_{s-B}.
$$
Jensen for $K_j/K_{s-j}$ under $\mu_j$ gives $F_j-F_{s-j}\le Y_s(2j)-Y_s(s)$. Use it at $A$ and $s-B$. Hence
$$
 \begin{aligned}
       \sum_{i\in I}D_{\rm KL}(\alpha_i\Vert\beta_i)
        &\le Y_s(2A)+Y_s(2s-2B)-2Y_s(s)\\
        &\qquad +(B-A)(Y_s(s+2)-Y_s(s))\\
        &\le 2\Delta_r+o(1).                                      \tag{3}
 \end{aligned}
$$
Indeed the three increments $2A-s,\ s-2B,\ 2(B-A)$ sum to zero. The linear terms cancel exactly. This would generally be lost by discarding the normalization term in (2).

## 3. The two squared costs

Write $d_{\rm root}(p,q)=\|\sqrt p-\sqrt q\|_2$. At this fixed spatial box and $r$,
$$
      d_{\rm root}(\beta_i,\alpha_i^*)=O(s^{-1}),\qquad
                 \sum_{i\in I}\mathbb E_{\alpha_i}G_i^2\le1+o(1). \tag{4}
$$
Here and below these estimates are uniform in $l,i$ and all bounded tests as specified.

For the first bound change the two long lengths by one, then normalize. With the original denominator, the squared root difference for one change has the form
$$
      \frac1{z(s)}\int(\sqrt{K_{j+1}}-\sqrt{K_j})^2 K_m
$$
with both $j,m$ long after integrating out the remaining point. Use [the scalar positivity argument](WILSON_BRIDGE_GRADIENT.md#4-error-from-the-one-step-change-of-a-conditional-mean) for the density $K_j K_m/z(s)$ in the variable $j$. The resulting integral is $O(s^{-2})$. Normalization costs at most the size of the change in the root norm.

For the second bound expose the path forward from $X_0=x$. The conditional means $M_i$ of $f(X_0,X_l)$ given the path through $i$ form a bounded martingale. Its $(i+1)$st value is $H_i(x,y)$ on these coordinates. Its $i$th value uses $y'$ and replaces $a,T$ by $a+1,T+1$. Orthogonality gives
$$
     \mathbb E_{\alpha_i}G_i^2=
       \mathbb E(M_{i+1}-M_i)^2+
                      \mathbb E|M_i-H_i(x,y')|^2.
$$
The first terms sum to at most one. Each second term is $O(s^{-2})$ by the same scalar argument for $K_i(x,y')K_a(y',z)K_b(z,x)/z(s)$ as $a$ changes to $a+1$. Indeed a change in a conditional mean bounded by one costs at most twice the conditional root distance, and in the integrated square normalization costs at most another factor four. The estimates in both uses hold with integer comparison range $\lfloor rs/4\rfloor$ in that argument. The varying lengths are at least $rs$ before the change. Integrated second-derivative suprema are $O(s^{-2})$ by the Hilbert–Schmidt product estimate with the earlier clock $rs/16$. This verifies the margins after shrinking $r$.

By antisymmetry and Cauchy–Schwarz as in [(5) of the two-reversal proof](WILSON_BRIDGE_GRADIENT.md#2-the-two-reversals),
$$
      |\mathbb E_{\alpha_i}G_i|
           \le(\mathbb E_{\alpha_i}G_i^2)^{1/2}
                              d_{\rm root}(\alpha_i,\alpha_i^*).
$$
The sum of squared root distances on the right is at most $2\Delta_r+o(1)$ by (3), the triangle inequality in the direct sum, (4) and $d_{\rm root}^2\le D_{\rm KL}$. Thus
$$
       \sum_{i\in I}|\mathbb E_{\alpha_i}G_i|
                                      \le\sqrt{2\Delta_r}+o(1).    \tag{5}
$$

## 4. The correction at the fixed endpoint

We have $\mathbb E_{\alpha_i}G_i=\mu_l f-\mu_i H_i$. It remains to compare $\mu_i H_i$ with $\mu_{l-1}f$. Both can be compared to the **same** expectation on the shorter ring of $s-1$ ticks. Write $\nu_j$ for a pair at lag $j$ there. By construction $\nu_i H_i=\nu_{l-1}f$. We claim that for every $j\le s/2$ and $|g|\le1$,
$$
     |\nu_j g-\mu_j g|\le
                \sqrt{\frac{z(s)z(s-2)}{z(s-1)^2}-1}.              \tag{6}
$$
Observe the first half-path of length $s/2$ on both rings. Against the longer law the likelihood of the shorter one is
$$
            \frac{z(s)}{z(s-1)}\frac{K_{s/2-1}}{K_{s/2}}
$$
on its endpoints. Its mean is one and its second moment is $z(s)z(s-2)/z(s-1)^2$ by composition of the numerator kernels. This proves (6) by Cauchy–Schwarz. Its right side is $(\sqrt V+o(1))/s$ by the centered second difference at $s-1$.

Apply (6) twice, then average (5) over the $rs+O(1)$ choices of $i$. This proves (1). Keeping the fixed endpoint both makes (3) a centered expression and permits the shorter-ring correction (6). No bound on a derivative of the maximizing test is needed.
