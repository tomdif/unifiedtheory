# Bounding the operator on rotated squares

25 December 2026 · Proof for review · [Interval and geometry verifier](scripts/wilson_square_operator.py) · [Record](data/wilson_square_operator.json) · [Lean algebra](UnifiedTheory/Audit/WilsonSquareOperator.lean)

## 1. The fixed-coefficient implication

Take the two open Wilson layers at $b=1.020$ on $6^3$, with $A=H^2/Z_2$, $\lambda=\|A\|$ as in the [square-product calculation](WILSON_SQUARE_PRODUCTS.md). Let $B$ be the **uncentered** diagonal trace of $A$ left after the following orthonormal vectors have been used.

* The constant and one product per distinct support of an edge-disjoint family of fundamental squares.
* Fundamental simple winding polygons of lengths 6, 8 and 10.
* Fundamental planar $1\times 2$ rectangles.

Then
$$
 \boxed{\displaystyle
 U(4;6^3)^{1/2}\le .079108+B/1.67219 .}                           \tag{1}
$$
Consequently $B\le .03742$ would imply a Wilson transfer gap of at least $.0102$ per tick on all spatial rectangles with sides at least six by [the period test](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail). This leaves more than twice the allowance of [the rectangle estimate](WILSON_RECTANGLE_PATHS.md#5-combining-the-blocks). **The hypothesis on $B$ is open.** Bent and fully skew six-link cycles already belong to $B$, along with higher labels and other contractions. This test is for one bare lattice coefficient.

## 2. A derivative counts all the square factors

Write $u=I_2(b)/I_1(b)$, $w=u^4$, $a=2u$, $c=1+a^2w$, $m=648$. Use the full Hilbert space and projection $P$ of [the rectangle estimate](WILSON_RECTANGLE_PATHS.md#5-combining-the-blocks), with scalar product $\mathbb E_{\mathbb P}f(X)g(Y)$, modulo null vectors. Let $V$ send every subset of squares to its weighted product, even when there are repeated links. The empty subset is included. Write $D=\|V\xi\|^2$ for the coherent reference length squared, $P$ for projection away from $V\xi$.

Change orthonormal basis separately on each two-dimensional factor. In the new coordinates the functions are
$$
  L(X)\prod_{p\in S}Z_p(X),\qquad
  L(X)=\prod_{p}\frac{1+awX_p}{\sqrt c},\qquad
  Z_p(X)=\frac{\sqrt w(X_p-a)}{1+awX_p},
$$
where $X_p$ is the full fundamental trace. This is the rotation with rows $(1,a\sqrt w)/\sqrt c$ and $(-a\sqrt w,1)/\sqrt c$ applied to $(1,\sqrt w X_p)$. Thus the empty coordinate is $V\xi=L$. The Gram matrix after division by $D$ now uses the probability
$$
                     d\pi=L(X)L(Y)d\mathbb P/D.
$$
For the interpolation partition $Z(t)$ in [the square-product calculation §3](WILSON_SQUARE_PRODUCTS.md#3-the-interpolation-reduces-the-problem-to-one-square), we have
$$
 \frac{Z(t)}D=\sum_S t^{|S|}k_S,\qquad
 k_S=\mathbb E_\pi\prod_{p\in S} Z_p(X)Z_p(Y)\ \ge0 .
$$
Here positivity follows from the Hilbert space norm. In particular
$$
 \sum_S |S| k_S = Z'(1)/D
   \le (1+\delta)\frac{mw}{c^2}\widetilde W(1)<.090617=:d,           \tag{2}
$$
using the endpoint and integrated estimates of the same calculation. Put
$$
 K_{pq}=\mathbb E_\pi Z_p(X)Z_q(Y),\qquad \|K\|\le .044333=:h .     \tag{3}
$$
Sections 3–5 below prove (3).

For the projected, rotated columns of $PV/\sqrt D$ split the sum of the rank-one operators into $J$ from singletons and $R$ from degrees at least two. Use $s=\|J\|$, $x=\operatorname{Tr}J$, $y=\operatorname{Tr}R$. The empty term vanishes. Projection and (2)–(3) give $s\le\min(h,x)$ and $x+2y\le d$. Thus
$$
 \|J+R\|_{\rm HS}^2
 \le sx+2sy+y^2
 \le sd+\left(\frac{d-s}{2}\right)^2
 =\left(\frac{d+s}{2}\right)^2 .                                   \tag{4}
$$
This also bounds the Hilbert–Schmidt norm for the original retained square columns. The rotation preserves the full sum of rank-one operators, deleting columns in the original basis decreases that sum in positive order, and the Hilbert–Schmidt norm is monotone on positive operators.

The full physical sum before projection has the same nonzero spectrum as $A$. Its compression by $P$ interlaces, so its compressed Hilbert–Schmidt norm divided by $\lambda$ bounds $U(4)^{1/2}$. For winding, rectangles and $B$ use the trace bound on their positive sums. Using (4), $\lambda/D\ge .967086$, $\lambda\ge1.67219$, and [the earlier winding and rectangle costs](WILSON_RECTANGLE_PATHS.md#5-combining-the-blocks) with the same $P$ gives (1). The verifier keeps the finer upper endpoints for $d,h$ and the previous costs.

## 3. A double deletion at different positions

Use the normalized Wilson density $v$ and $F=(\chi_1-a)v=\sum_{j\ge1}\alpha_j\chi_j$ of [the two-slice calculation](WILSON_TWO_SLICE_SQUARE.md#2-deleting-both-faces-before-taking-an-absolute-value). Set $b_*(U)=(1+aw\chi_1(U))v(U)$. The spatial density in $\pi$ is proportional to a product of $b_*$ factors.

Suppose $p,q$ have no common edge. Delete $b_*$ at $X_p$ and $Y_q$, with resulting probability $\pi^-$. Then
$$
 K_{pq}=w\,\frac{\mathbb E^- F(U_p(X))F(U_q(Y))}
                  {\mathbb E^- b_*(U_p(X))b_*(U_q(Y))}.
$$
The denominator is at least $c^2$. Its reciprocal is the $\pi$ inner product of the two single-layer reciprocal factors. Cauchy–Schwarz in that positive kernel reduces the claim to deleting at the same site on both layers. In that case reflection through the common spatial seam gives the lower bound $c^2$ from the joint constant term. This use of positivity avoids postulating a reflection interchanging arbitrary $p,q$.

In the deleted law, condition on everything except the four sides of $X_p$ and the four sides of $Y_q$. These eight links are independent. In a single layer a second plaquette cannot contain two of the four sides. A temporal plaquette could join the two sets only on a shared edge. In particular the resulting conditional mean for the first $F$ is the same as if only its four sides were integrated. We bound its $L^2(\pi^-)$ norm uniformly, and use Cauchy–Schwarz for the two conditional means.

## 4. A transverse variance at the centers of the detours

Each free side has three spatial staples and one temporal staple. Put $\kappa=2aw$, $t_*=b+\kappa$, $\beta=b/t_*$. For the side $i$, write
$$
 h_i=\sum_{\ell=1}^4 b_\ell S_{i\ell},\qquad S_i=|h_i|^2,\qquad
 (b_\ell)=(1,1,1,\beta),\quad n=3+\beta^2,
$$
where $S_{i\ell}$ is the unit quaternion on the three-link detour. The ordering accounts for the common orientation of the square. Let $T$ be the half trace of the product of the four unit field directions, with reversals as appropriate. At zero field the products below are read by continuity.

For opposite sides $i,j$ we claim
$$
              \mathbb E^- S_i S_j\le 42.574,\qquad
              \mathbb E^- S_i S_j T^2\le 34.224.                  \tag{5}
$$
Here are the details. Use the [tilted moment bounds](WILSON_SQUARE_PRODUCTS.md#b-the-recursion) at interpolation parameter zero. At this endpoint the tilt splits between the two layers and remains a product after deleting the specified one-layer interactions. The same recursion applies. Each retained linear factor in a single layer is $1+awX_p$ up to a constant. Counts of interactions, groups and possible conflicts used in the bounds can only decrease, and terms from absent interactions cost zero.

Write $S_i=n+D_i$. With $R,r$ from the recursion, $\mathbb E^-D_i\le l=6(R+r)$ since there are three pairs of spatial detours and three mixed pairs. Write $\mathbb E^- D_i D_j\le4M$. To obtain $M$, consider the 36 choices of two offsets on each opposite side. The four selected detours have twelve distinct links. Choose on each detour a single link or two consecutive links so that no plaquette contains members of different groups. Integrating these groups conditionally replaces their ordered products by quaternion means. Hölder with all exponents four now bounds a term by the geometric mean of the four prices in the following table.

| Code | Group | Fourth moment upper |
|---|---|---:|
| 0 | Pair on a spatial plaquette | .0351 |
| 1 | Pair on a temporal plaquette | .1000 |
| 2 | Spatial single | .1105 |
| 3 | Temporal single | .1530 |

Codes 0 and 2 use $P,N$ of the recursion. For 1 multiply the second moment bound $r-.00792$ on the conditional product mean by the pointwise squared bound from [the radius-five test](WILSON_WINDING_MOMENTS.md#2-local-inputs), allowing spatial field length $4+4(.00356)/b$, temporal length 5 and the four-factor approximation error. For 3 the fourth power of the mean length is bounded by $.0119$ times the squared field through length $6b$, checked on 4096 intervals. The expected squared field is at most $b^2(6+30r)$. The geometry search in the verifier tries all $5^4$ choices for each term and selects the least product of prices.

| Sorted code | 0000 | 0001 | 0002 | 0012 | 0013 | 0022 | 0123 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Multiplicity | 2 | 10 | 6 | 8 | 7 | 1 | 2 |

It follows that $M<1.991737$ and the first bound in (5) follows from $16+8l+4M$ with unrounded inputs.

For the second bound, condition on everything except the middle links of the four detours of $i$, including the original square links in the conditioning data. These middle links are mutually noncofacial, spatial, and absent from all three other fields. The verifier checks these assertions for each side. Thus $S_j$ and a unit vector $e$ with $S_i T^2=(h_i\cdot e)^2$ are fixed. Each detour transports its middle link isometrically. Each middle link has conditional variance of at least $.33$ in the three-dimensional space perpendicular to an arbitrary direction, using the **sum** of variances on that space.

Indeed, after replacing each linear tilt by its exponential, the law is spherical with parameter $v_0\le5t_*<5.12$. Write $m_0=c_1(v_0)=I_2(v_0)/I_1(v_0)$. Its total variance is $1-m_0^2$, and its largest covariance eigenvalue is $m_0/v_0$. The tangential eigenvalues follow by differentiating the vector mean with respect to the field. The radial eigenvalue $m_0'$ is at most $m_0/v_0$ since the Bessel series gives decreasing $m_0/v_0$. The verifier lower bounds $1-m_0^2-m_0/v_0$ by monotone endpoints on 4096 intervals. The [exponential replacement error](WILSON_SQUARE_PRODUCTS.md#a-one-group) for the mean of a unit-bounded function is at most $\epsilon_k=\sinh(k\kappa^2/(4(1-\kappa)))$ for $k$ factors. The variance in any projection changes by at most $3\epsilon_5$ using its second moment and squared vector mean. The resulting lower bound exceeds $.33216$.

Consequently $\mathbb E^-[S_i(1-T^2)S_j]\ge .33 n\,\mathbb E^- S_j$ by conditional independence. Combining before substituting upper bounds gives
$$
 \mathbb E^-[S_iS_jT^2]\le n^2+2nl+4M-.33 n(n+l).
$$
Indeed the coefficients on $\mathbb E^-D_i$ and $\mathbb E^-D_j$ remain nonnegative. This upper bound is increasing in $n\le4$. This proves (5).

## 5. Completing the row bound

In the conditional integration over the four square sides replace the twelve incident spatial linear factors by their exponentials. The field of side $i$ becomes $t_* h_i$. The total error on the conditional mean of $F$ is at most $\epsilon_{12}\sum_{j\ge1}(j+1)\alpha_j<.000137$. Here and in (5) all **outer** expectations are still under the deleted law with its linear factors.

Set $m_i=c_1(t_*\sqrt{S_i})$. Conditioning in the exponential approximation and integrating representations gives the degree-one term $2\alpha_1 T\prod_i m_i$. The absolute contribution of higher degrees is at most $C\prod_i m_i$ with
$$
 C=\sum_{k\ge2}(k+1)\alpha_k
              \left(\frac{c_k(4t_*)}{c_1(4t_*)}\right)^4<.105448 .
$$
Use the monotonicity of successive Bessel ratios, and bound the ratio above by one for the tail from degree 13. The checker uses $\alpha_k\le 2(k+1)(1+k/b)(b/2)^k/(k+1)!$ there.

The fourth-power estimate for a single field gives $m_i^4\le .0119 t_*^2 S_i$. Apply the arithmetic-geometric mean inequality to the two opposite-side products of fourth powers, retaining $T^2$ for degree one. With (5) and the approximation error, Minkowski gives
$$
 \left\|\mathbb E^-[F(U_p(X))\mid\text{outside its sides}]\right\|_2
 \le .0119 t_*^2(2\alpha_1\sqrt{34.224}+C\sqrt{42.574})+.000137
 < .13748.
$$
For disjoint $p,q$ this gives an entry bound after squaring and multiplying by $w/c^2$. For the other entries use positive-matrix Cauchy–Schwarz and the single-site bound $w\widetilde W(0)/c^2$ from the interpolation. By symmetry the same diagonal bound applies at every site. Each row has 635 disjoint positions and 13 others, counting the diagonal. The sum of the absolute values is at most $.0443325123$ with the unrounded inputs, proving (3).

~~~sh
python3 -B scripts/wilson_square_products.py
python3 -B scripts/wilson_rectangle_paths.py
python3 -B scripts/wilson_square_operator.py
~~~

The interval calculations reproduce the same record at 160 and 256 bits. The Lean file checks the finite scalar identities, row inequality, degree weighting and Hilbert–Schmidt cost given the scalar inputs. The probabilistic and operator arguments, geometry and Bessel bounds require separate review.
