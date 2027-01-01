# Joining adjoint frames while preserving the leading energy

27 December 2026 · Proof for review · [One patch](WILSON_PROJECTED_PATCH_FRAMES.md) · [Lower bounds](WILSON_COVARIANT_ENERGY_DENSITY.md) · [Saturation](WILSON_ADJOINT_SATURATION.md)

## 1. The construction on growing cubes

Use the homogeneous four-dimensional $SU(2)$ Wilson law. Work in $d=3$ directions on a time slice or $d=4$ directions. Let $m\to\infty$, $m\log(2m)=o(b)$ and the shortest of all four periods be greater than $100m$. Write $Q_m$ for a cube of $m$ sites per side and fix a site $y$ in it. Use
$$
   D_U A(e)= A(x)-R_e A(x'),\quad R_e=\operatorname{Ad}_{U_e},
   \qquad e=(x,x')=(x,x+\hat\nu).
$$
There are random real $3\times3$ contractions $A_b(x)$, transforming between the color frames at $y$ and $x$, with
$$
 \boxed{\begin{aligned}
  \sup_{x\in Q_m}\mathbb E\|A_b(x)-P(x,y)\|_{\rm HS}^2
                                      &\le C\,m\log(2m)/b,\\
  b\sup_{x\in Q_m}\sum_{\nu:\,x+\hat\nu\in Q_m}
                 \mathbb E\|D_U A_b(x,\nu)\|_{\rm HS}^2
                                      &\le 3a+o(1),\qquad
                     a=8(d-1)G_4 .
 \end{aligned}}                                                       \tag{1}
$$
Here $P$ is the orthogonal coordinate-path transport of [the fixed-patch construction](WILSON_PROJECTED_PATCH_FRAMES.md#1-a-frame-close-to-the-coordinate-paths). In particular the site averages of both $I-A_b^T A_b$ and $I-A_b A_b^T$ go to zero in mean norm, even with the norm inside the averages. No rotation is chosen by taking an inverse of a small matrix.

## 2. Recursion

Choose an integer $s_0\ge3$ as specified below. At that radius use the [projected frames (1)](WILSON_PROJECTED_PATCH_FRAMES.md#1-a-frame-close-to-the-coordinate-paths) on every translated cube. Use all dyadic multiples $s$ of $s_0$ up to the first $R\ge2m$, with $s_0\le m$ so $R<4m$. Work in the unique short lifts for these calculations. At each doubling take
$$
 \begin{aligned}
   w_s(z)&=(2s-1)^{-d}\mathbf1_{\{|z|_\infty\le s-1\}},\\
   A_{2s}(x,y)&=\sum_z w_s(x-z)A_s(x,z)P(z,y),
                                  \qquad |x-y|_\infty\le 2s .
 \end{aligned}                                                        \tag{2}
$$
Translations and endpoint covariance are preserved, and all matrices are contractions by convexity. The argument $z$ can be up to $3s$ from $y$ in the coordinate path, which needs no patch frame at radius $3s$.

Put $e_s=\sup_{|x-y|_\infty\le s}\|A_s(x,y)-P(x,y)\|_{L^2({\rm HS})}$. For $|x-z|_\infty\le s$, $|x-y|_\infty\le 2s$,
$$
     \|P(x,z)P(z,y)-P(x,y)\|_{L^2({\rm HS})}
                                    \le C\sqrt{s\log(2s)/b}.           \tag{3}
$$
Indeed sort the at most $2d$ coordinate segments by direction, then join or cancel collinear pieces. Each adjacent exchange costs an ordinary coordinate rectangle of side lengths at most $3s$, up to orthogonal multipliers, translations and orientation. Use [the perimeter bound (1)](WILSON_OPEN_PATHS.md#1-result), $\|I-\operatorname{Ad}_u\|_{\rm HS}\le\sqrt8|1-u|$ and the triangle inequality. Zero segments cost nothing. The period assumption covers every comparison.

It follows that $e_{2s}\le e_s+C\sqrt{s\log(2s)/b}$. If $e_{s_0}\le C\sqrt{s_0\log(2s_0)/b}$, summing the geometric series gives the analogous estimate with an absolute constant at every scale up to $R$.

## 3. Energy

Write $T_s(x,\nu;y)=D_U A_s(x,\nu;y)$ for the internal directed differences, zero if one endpoint is outside the patch. On each internal edge of the doubled patch,
$$
 \begin{aligned}
 T_{2s}(x,\nu;y)
  &=\sum_z w_s(x-z)T_s(x,\nu;z)P(z,y)\\
  &\quad+ R_e\sum_z\big[w_s(x-z)-w_s(x'-z)\big]
                    \big[A_s(x',z)P(z,y)-P(x',y)\big].
 \end{aligned}                                                        \tag{4}
$$
Both endpoints lie in the patch at $z$ whenever either weight is nonzero. The difference of weights sums to zero and its absolute sum is $2/(2s-1)$. By (3) and the bound on $e_s$, after multiplication by $\sqrt b$ the second line has $L^2({\rm HS})$ norm at most $C\sqrt{\log(2s)/s}$.

Let $M_s$ be the supremum over $x,y$ in range of the square root of $b\sum_\nu\mathbb E\|T_s(x,\nu;y)\|_{\rm HS}^2$. In the first line of (4) apply Jensen with the **same weights for every direction**, and drop the right orthogonal multipliers inside each squared norm. This costs at most $M_s$ in that norm. At the very first doubling we can instead bound the square of the cost by
$$
             \frac{b}{(2s_0-1)^d}
                  \sum_{e\subset Q_{2s_0+1}}
                          \mathbb E\|D_U A_{s_0}(e;y_0)\|_{\rm HS}^2   \tag{5}
$$
with $y_0$ the center. Indeed translation invariance converts the sum over $z$ into a sum over initial vertices in one patch, counting each at most once. We have only increased it by allowing all its internal bonds. No decorrelation is used. At later doublings $M_{2s}\le M_s+C\sqrt{\log(2s)/s}$. Their total error, including the first doubling, is at most $C'\sqrt{\log(2s_0)/s_0}$.

By the two limits of the fixed-patch construction, choose $s_0\to\infty$ sufficiently slowly by diagonals, with $s_0\le m$, the initial error bound of §2 and (5) at most $3a+o(1)$. In fact for each fixed $s_0$ the limiting value of (5) is $24\operatorname{Tr}C_{2s_0+1}^\infty/(2s_0-1)^d$ and the ratio of the site and weight counts tends to one as $s_0$ grows. Taking $A_b(x)=A_R(x,y)$ now proves (1).

In particular this works at $m/\sqrt b\to L$ for any fixed positive $L$. The loss in using coordinate paths is paid through the **derivative of the averaging weights** at growing radii. The initial patch energy supplies the full leading term.
