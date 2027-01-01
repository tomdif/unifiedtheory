# All degrees in the magnetic square estimate

25 December 2026 (New York) · Proof for review · [Interval verifier](scripts/wilson_magnetic_degrees.py) · [Record](data/wilson_magnetic_degrees.json) · [Finite algebra](UnifiedTheory/Audit/WilsonMagneticDegrees.lean)

## 1. Result and remaining hypothesis

Take the $6^3$ spatial Wilson cube at $b=1.020$. Use [the two remainder definitions](WILSON_MAGNETIC_ROWS.md#1-two-improved-sufficient-bounds). Both are **uncentered diagonal traces** in units of $A=H^2/Z_2$. The original $B$ omits the square products and the individual planar rectangles and short winding cycles. The smaller $B'$ also omits the retained products of these polygons with compatible squares. We obtain the sufficient test
$$
 \boxed{\displaystyle
 B\le .11076\quad\text{or}\quad B'\le .09404
 \ \Longrightarrow\ U(4;6^3)<.01030
 \ \Longrightarrow\ g_{\rm lattice}\ge .0102 .}
$$
The last step uses [the six-cube period argument](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail) for spatial sides at least six. **The two alternatives on the left are open.** Even the six-link cycles include shapes outside both retained lists. This is a fixed-coefficient calculation.

## 2. A magnetic exponential moment

Write $\mu$ for the one-slice magnetic law. Use $X_p=\operatorname{Tr}U_p$, $u=I_2(b)/I_1(b)$, $a=2u$, $w=u^4$, $\kappa=2aw$ and
$$
 L=\prod_p\frac{1+awX_p}{\sqrt{1+wa^2}},\qquad
 Z_p=\frac{\sqrt w(X_p-a)}{1+aw X_p},\qquad
 C_L=\mathbb E_\mu L^2,\qquad d\nu=L^2d\mu/C_L.
$$
Put $r=\sum_p Z_p^2$. Then
$$
              \log \mathbb E_\nu e^{9r} < 22.491422.               \tag{1}
$$
In fact $Z_p^2\le \zeta=w(2+a)^2/(1-\kappa)^2$. By the chord bound the exponential is at most $\prod_p(1+s_{\max} Z_p^2)$ with $s_{\max}=(e^{9\zeta}-1)/\zeta$. This product changes each face weight from $H_*$ to $H_s$ at $s=s_{\max}$, where
$$
  v=e^{b\chi_1/2}/(2I_1(b)/b),\quad H_*=v(1+aw\chi_1)^2,\quad
  h=(\chi_1-a)^2v,\quad H_s=H_*+sw h .
$$
Use the unnormalized characters $\chi_i$ of dimension $i+1$. All coefficients of $h$ are nonnegative. To see this let $d_i=(i+1)c_i(b)$, $c_i(x)=I_{i+1}(x)/I_1(x)$ and $d'_i=d_{i-1}+d_{i+1}$ for $i\ge0$, with negative subscripts on either sequence set to zero. Then
$$
 h_i=d'_{i-1}+d'_{i+1}-2a d'_i+a^2d_i .
$$
The two coefficients $h_0,h_1$ are positive by direct evaluation. For $i\ge2$ pair $d_{i-2}$ and $d_i$ respectively against $2ad_{i-1}$ and $2ad_{i+1}$. The Bessel series gives $d_{j+1}/d_j\le b/(2(j+1))$ and $2a<1$.

Let $F(s)$ be the partition function with all 648 weights $H_s$. Let $\mathbb E_s^-$ denote expectation with one such weight removed. By the [one-face transfer comparison](WILSON_MAGNETIC_ROWS.md#3-deleting-two-magnetic-faces) applied to $H_s$, whose coefficients are nonnegative, we have
$$
 \frac{F'(s)}{F(s)}
  =648w\,\frac{\mathbb E_s^- h}{\mathbb E_s^- H_s}
  \le 648w\,\frac{\mathbb E_s^- h}{c_*+sw h_0},\qquad
 c_*=\int H_* .
$$

Condition on the exterior of the four sides. At the deleted face these links are conditionally independent, each with three staples. For a single staple, write $t=\chi_1/2$. Compare its weight to the exponential with parameter $b_*=b+2\kappa$. Up to an additive constant the log ratio is
$$
       2(\log(1+\kappa t)-\kappa t)+\log(1+sZ^2).
$$
Its range has length at most $\kappa^2/(1-\kappa)+\log(1+s\zeta)$ by the log series. Thus for the three staples the relative standard deviation of the multiplier under the exponential reference is at most
$$
       \epsilon(s)=\sinh\!\left(\tfrac32
                 [\kappa^2/(1-\kappa)+\log(1+s\zeta)]\right).
$$
Indeed for a multiplier in $[l,h']$, $l>0$, the variance at mean $m$ is at most $(m-l)(h'-m)$, giving this estimate upon division by $m^2$. By Cauchy–Schwarz on matrix elements between unit vectors, the change in each representation average has operator norm at most $\epsilon(s)$. The exponential reference has mean matrix norm at most $c_i(3b_*)$. Consequently
$$
          \mathbb E_s^- h\le h_0+
       \sum_{i\ge1}(i+1)h_i\min(1,c_i(3b_*)+\epsilon(s))^4 .
$$
Use terms through 12. The remaining sum is at most $(2+a)^2$ times the dimension-weighted tail of $v$ from 11, bounded by twice the first factorial majorant as in [the pair calculation](WILSON_MAGNETIC_PAIRS.md#2-conditional-choices-and-moment-rules). The verifier integrates to $s_{\max}$ on 512 equal subintervals, taking numerator at the right endpoint and denominator at the left. This bounds $\log F(s_{\max})-\log F(0)$ and proves (1).

## 3. From degree two to the other products

Write $z_S=\prod_{p\in S}Z_p$ and $\beta_k=\|(\mathbb E_\nu z_S z_T)_{|S|=|T|=k}\|$. The [weighted pair calculation](WILSON_MAGNETIC_PAIRS.md) gives $\beta_2<.0096$. For $3\le k\le14$ take $R=3.08$, $M=\log(F(s_{\max})/F(0))$, using its upper bound from the verifier. Then
$$
 \beta_k\le \frac{2\beta_2 R^{k-2}+L_k}{k!},\qquad
 L_k=\frac{(k-2)R^{k-1}e^{M-9R-1}}{9-(k-1)/R}.                    \tag{2}
$$
For unit coefficients $x_S$ put $f=\sum_{|S|=k}x_S z_S$, $C=\binom k2$. Split off an unordered pair to write
$$
  f=C^{-1}\sum_{|U|=k-2} z_U f_U,\qquad
  f_U=\sum_{\substack{|P|=2\\P\cap U=\emptyset}}x_{P\cup U}z_P.
$$
Cauchy–Schwarz and the elementary symmetric sum bound give
$$
 |f|^2\le \frac{r^{k-2}}{C^2(k-2)!}\sum_U |f_U|^2,\qquad
 \mathbb E_\nu\sum_U |f_U|^2\le C\beta_2,\qquad
 \sum_U |f_U|^2\le Cr^2/2.
$$
In the last two estimates each squared coefficient occurs $C$ times. Use the expected bound for the part up to $R^{k-2}$ and the pointwise bound for the excess. For $r=R+t$, $t>0$,
$$
 r^2(r^{k-2}-R^{k-2})\le (k-2)t R^{k-1}e^{(k-1)t/R}.
$$
The maximum of $t e^{-[9-(k-1)/R]t}$ together with (1) gives the $L_k$ term in (2).


## 4. Combining the operator and trace estimates

Let $y=U(4;6^3)^{1/4}$. Suppose $y^2\ge .1014889$, set $q_0=.31858$ and $\alpha=\min(1,q_0/y)$. Then $\alpha y\le q_0$ while $\alpha y^2\ge .1014889$, since $q_0^2>.1014889$.

Work in the open two-slice Hilbert space with scalar product $\langle f,T_\mu g\rangle_\mu/Z_2$. Project away from $L$ by $P$ and use the [positive feature enlargement and rotation](WILSON_SQUARE_OPERATOR.md#2-a-derivative-counts-all-the-square-factors). Normalize **all** projected operators by $\alpha/\lambda$, where $\lambda=\|A\|$. Write $J_k$ for the sum of the normalized rank-one terms from $PLz_S$ with $|S|=k$, $J=\sum_{k\ge1}J_k$. The constant coordinate vanishes. Let $\mathcal R$ be the positive operator for the remaining features, including the separately estimated polygons. By codimension-one interlacing followed by positive enlargement,
$$
                \alpha y^2\le\|J+\mathcal R\|_{\rm HS}.             \tag{3}
$$
Under either hypothesis of §1,
$$
 \operatorname{Tr}\mathcal R\le b_0=.07558.
$$
Indeed for the [individual polygons](WILSON_RECTANGLE_PATHS.md#5-combining-the-blocks) use $.009337+B/1.67219$, and for the [products with polygons](WILSON_DRESSED_RECTANGLES.md) use $.019336+B'/1.67219$. Both costs are already in $\lambda$ units and $\alpha\le1$.

By [the exterior-square estimate](WILSON_MAGNETIC_ROWS.md#2-use-the-second-singular-value-once-more) applied to $L\sum x_S z_S$ with unit coefficients at degree $k$,
$$
    \|J_k\|\le q_0\beta_k C_L^2/\langle L,T_\mu L\rangle_\mu .
$$
At $k=1$ use $q_0\cdot .033886$. At $k=2,\ldots,14$ use $q_0\beta_k/(1-\ell)^2$ with the sum $\ell<.02204$ of the [two recorded losses](data/wilson_magnetic_rows.json). Denote the resulting upper bounds by $c_k$, rounded up in the [degree record](data/wilson_magnetic_degrees.json) in units of $10^{-10}$. For every degree including $k\ge15$ the [partition derivative](WILSON_SQUARE_OPERATOR.md#2-a-derivative-counts-all-the-square-factors) gives the joint constraint
$$
            \sum_{k\ge1} k\operatorname{Tr} J_k
              \le .090617/.967086<d=.093702.                       \tag{4}
$$

For a unit vector $h$ put $x_i=\langle h,J_i h\rangle$, $x=\sum x_i$, $p=\sum i x_i$. We claim
$$
         x^2\le \eta p,\qquad x+(d-p)/15\le C_*=.025892,
         \qquad \eta=.0114.                                        \tag{5}
$$
Indeed, for each $1\le k\le15$,
$$
       x\le p/k+\sum_{i<k}(1-i/k)c_i.
$$
The lines bound $x$ by the polygon with vertices $(v_j,b_j)=(\sum_{i\le j}i c_i,\sum_{i\le j}c_i)$ for $j=0,\ldots,14$, and the last point $(d,b_{14}+(d-v_{14})/15)$. The last segment accounts for all higher degrees by (4). We have $v_{14}<d$, and the final height is below $.025892$. At each vertex $x^2\le\eta p$ even at the polygon height, with maximum nonzero ratio $x^2/p$ below $.011391$. Convexity of the square proves the first assertion throughout. The line for $k=15$ gives the second.

Use (5) for a top eigenvector of $J$, now writing $x=\|J\|$. Let $q$ be the sum of the $p$ values for the other eigenvectors in an orthonormal eigenbasis on its range. Then $0\le q\le d-p\le 15(C_*-x)$ and
$$
 \operatorname{Tr}J^2\le x^2+\eta q,\qquad
 \operatorname{Tr}(J\mathcal R)\le x b_0,\qquad
 \operatorname{Tr}\mathcal R^2\le b_0^2.
$$
No simultaneous diagonalization is required. Thus
$$
 \|J+\mathcal R\|_{\rm HS}^2
 \le (x+b_0)^2+\eta q
 \le (C_*+b_0)^2<.1014889^2 ,
$$
where $15\eta\le C_*+2b_0$. This contradicts (3). Since $.1014889^2<.01030$, the test follows.

~~~sh
python3 -B scripts/wilson_magnetic_pairs.py
python3 -B scripts/wilson_magnetic_degrees.py
~~~

The second replay uses the records of the preceding bounds. The outputs agree at 160 and 256 bits. The 16 Lean results cover the pair row comparisons and finite algebra of the last step. They do not formalize the analytic estimates, the geometry search, or a remainder bound.

