# Mixed information on four cuts at a shrinking separation

28 December 2026 · Finite estimate for review · [Thermal variance](WILSON_LAG_VARIANCE.md) · [Information comparison](WILSON_SMALL_ARC_INFORMATION.md) · [Pair readings](WILSON_DIAMETER_READINGS.md)

## 1. One bound on the rough trace

Write $s$ for a period in ticks, $16\mid s$, $m=s/2$, $h=s/4$. Use a positive symmetric transfer $Q$ in Perron units, kernels $K_j$ of $Q^j$, traces $z(j)$ and $Y(j)=\log z(j)$ as in [the thermal variance calculation](WILSON_LAG_VARIANCE.md#1-a-single-thermal-law). In particular use the usual periodic law of all complete cuts $X_j$. Assume, for $P$ large and $B_0\ge1$ fixed,
$$
      Y(s/4)\le M=B_0 P^2,\qquad
      s\ge20000\lceil8M\rceil^2 .
$$
Let
$$
   D_{\rm arc}=\sup_f\operatorname{Cov}\big(f(X_0,X_h),f(X_m,X_{m+h})\big),
$$
for symmetric real $|f|\le1$. For Wilson one may impose independent gauge invariance on the two records. Use no spatial symmetry restriction in this definition. Set
$$
       k=\lceil P^2\rceil,\qquad u=\lfloor h/(2k)\rfloor,\qquad
       (A,B,C,D)=(X_0,X_u,X_m,X_{m+u}).
$$
Then, writing $p_0=1/z(s)$ and $\eta$ for the largest conditional mutual information between a coordinate of $A,B$ and one of $C,D$ given the remaining two,
$$
 \boxed{\displaystyle
      p_0(1-p_0)\le4\cdot10^{12} M^2 D_{\rm arc},\qquad
      \eta\le C_{B_0} M\big(\sqrt{D_{\rm arc}}+e^{-M}\big).}         \tag{1}
$$
For example if $D_{\rm arc}\le P^{-128}$ then $\eta=O(P^{-62})$, and either $Y(s)=O(P^{-124})$ or $p_0=O(P^{-124})$. Constants can be large and the qualification on $P$ depends on the fixed bounds. This estimate uses no assumption about the powers of $Q$ at nonintegral times.

## 2. Exponential moments over a narrow time interval

Use $X^*=-s\log\lambda_i$ under thermal probabilities $p_i=\lambda_i^s/z(s)$, omitting zero eigenvalues. The [first variance theorem (1)](WILSON_LAG_VARIANCE.md#1-a-single-thermal-law) gives the first bound of (1) and
$$
        \operatorname{sd}_p(X^*)\le 2\cdot10^6 M\sqrt{D_{\rm arc}}
                                                        +2e^{-5M/2}.
$$
In particular no estimate at $s/64$ will be needed. For $b=\mathbb E_p X^*$ we have $0\le b\le4M/3$ by $\mathbb E_p e^{3X^*/4}\le e^M$. Put $L_j=e^{jb/s} K_{m+j}/\sqrt{z(s)}$ for $j=0,\pm u$. Then
$$
 \|L_j-L_0\|_{\rm HS}^2
      =\mathbb E_p\big|\exp[-j(X^*-b)/s]-1\big|^2
      \le C_{B_0}(D_{\rm arc}+e^{-4M}).                             \tag{2}
$$
Indeed $|j|/s\le B_0/(8M)$. Up to $X^*=16M$ use the derivative, bounded in modulus by $C_{B_0}/M$. Beyond that point the squared difference is at most $4e^{X^*/4}$ and its integrated cost at most $4e^{-7M}$. This proves (2).

## 3. A bound linear in the root distance

The joint densities of two cuts at lag $m-u$ and at lag $m$ are $L_{-u} L_u$ and $L_0^2$ relative to the two cut references. Pointwise the geometric mean lies between its two positive arguments. Thus the $L^2$ distance of the square roots of the densities is at most $\|L_u-L_0\|_{\rm HS}+\|L_{-u}-L_0\|_{\rm HS}$.

Switch to the common product of the actual one-cut marginals as reference, which leaves that distance unchanged, and denote the densities by $p,q$. From [the diagonal estimate in §3](WILSON_SMALL_ARC_INFORMATION.md#3-conditional-information),
$$
         \int p(1+|\log p|)^2+\int q(1+|\log q|)^2=O(M^2).
$$
On $p\ge q$, use
$$
  |p\log p-q\log q|
       \le 2\sqrt p\,|\sqrt p-\sqrt q|\,(1+|\log p|),
$$
and on $q>p$ interchange the two. Integration and Cauchy–Schwarz bound the difference of the mutual informations by $O(M)$ times the root distance. Exactly as in the [four-cut density computation](WILSON_SMALL_ARC_INFORMATION.md#3-conditional-information), this difference is $I(B;C\mid A,D)=I(A;D\mid B,C)$. The other two conditional informations are zero because the two alternate cuts are independent given the other two. This proves (1). Splitting at $p_0=1/2$ and using $-\log p_0\le2(1-p_0)$ on the upper part gives the example.

In particular the estimate is on mixed conditionals, even in the case where the **unconditional** mutual information at the diameter becomes large.
