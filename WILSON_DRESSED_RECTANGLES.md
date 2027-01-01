# A rectangle or winding polygon with arbitrary square factors

25 December 2026 (New York) · Proof for review · [Interval and geometry checks](scripts/wilson_dressed_rectangles.py) · [Data](data/wilson_dressed_rectangles.json)

## 1. Scope

Take $b=1.020$, the $6^3$ spatial cube and the [rotated square estimate](WILSON_SQUARE_OPERATOR.md). Extend the retained basis in the following order.

1. Keep the constant and one fundamental product for each distinct support of an edge-disjoint family of squares.
2. Then include a fundamental planar $1\times2$ rectangle times any edge-disjoint family of fundamental squares avoiding its boundary links.
3. Include a simple fundamental winding polygon of length 6, 8 or 10 times any edge-disjoint family of fundamental squares avoiding its links.

**Use only one product per distinct link support**, first retaining all the earlier single polygons. The support of a simple cycle cannot be a union of several edge-disjoint cycles. Each selected product has unit norm under product Haar and different supports are orthogonal in distinct degree labels. Additional invariant vectors on the same support remain in the complement.

For the raw diagonal trace $B'$ of $A=H^2/Z_2$ on this complement,
$$
 \boxed{ U(4;6^3)^{1/2}\le .089107+B'/1.67219. }                  \tag{1}
$$
Thus $B'\le .02070$ would suffice for the [period test](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail). This is a bound for a larger set of coordinates than the earlier $.079108$. **The needed bound on $B'$ remains open.** In particular $B'$ contains the other hexagons, the extra invariant at a touching pair of squares, higher spins, and longer loops. The [Wave 110 audit](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE110_OPENAI_202_204_AND_B_TAXONOMY.md#42-critical-strategic-finding--upgrade-e110-1) proposed the rectangle product identity and identified 6480 extra touching-pair vectors. Its estimates of the size of the remainder use simulations. The multiplicity factors and the estimate for the remaining product term are derived below.

## 2. How often a square coordinate occurs

Use $u,w,a,c,D,T,\delta,V,P$ from [the square product and projection arguments](WILSON_SQUARE_OPERATOR.md#2-a-derivative-counts-all-the-square-factors), so $w=u^4$, $a=2u$, $t=a\sqrt w=2u^3$, $c=1+t^2$, $\|PV\|_{\rm HS}^2\le \delta D$. Let $Y_J$ be the columns of $PV/\sqrt D$ in the rotated orthonormal basis. In particular
$$
   Y_\varnothing=0,\qquad \sum_J\|Y_J\|^2\le\delta,\qquad
   \sum_J |J|\|Y_J\|^2\le d,\quad d=Z'(1)/D \le .090617.              \tag{2}
$$

The following estimate works on either set of neighboring pairs $p,q$ of squares. For a planar pair each square has $k=4$ neighbors, for a perpendicular pair $k=8$. There are $n=324 k$ pairs. Denote by $r$ the hexagon bounding their union and by $\chi_r$ its trace. Put $X_S=\prod_{p\in S}X_p$. For a compatible $S$ neither $p$ nor $q$ can be in $S$. Use
$$
   X_S\chi_r=X_S B_r+u X_S(X_p+X_q)-2u^2 X_S,\qquad
   B_r=\chi_r-u(X_p+X_q)+2u^2.
$$
The internal edge may be occupied by a square from $S$. The enlarged system of all subsets allows the linear terms even in that case. To bound their total projected squared norm with weights $u^6 w^{|S|}/D$ we enlarge to all subsets avoiding $p,q$. Relative to the columns of $PV/\sqrt D$ each input is
$$
             u^2 e_S\otimes \ell,\qquad
             \ell=|10\rangle+|01\rangle-t|00\rangle
$$
on the other coordinates and on $p,q$ respectively. After rotation on $p,q$, the coefficient vector in order $00,01,10,11$ is
$$
                        (t,1,1,-2t-t^3)/c.
$$
Rotate the remaining coordinates as well, which preserves the sum of squared norms for each fixed pair. Then the total root sum of squares is at most
$$
 \boxed{L_k=\frac{u^2}{c}
        \left[t\sqrt{n\delta}+\sqrt{2kd}
                    +(2t+t^3)\sqrt{kd/2}\right].}                  \tag{3}
$$
Indeed a subset occurs as the $00$ term at most $n$ times. As a $01$ or $10$ term it occurs at most $k|J|$ times, with a factor of two for the square of a sum. For $11$ the pair lies inside $J$ and there are at most $k|J|/2$ choices. Use (2) and the triangle inequality over the array of projected columns. This gives $L_4<.070295$ and $L_8<.099412$.

## 3. The product of a rectangle with squares

It remains to bound the term $X_S B_r$. For any polygon $\gamma$ let $I_\gamma$ consist of **all** squares with no link on it. Put $g_p=1+wX_pY_p$ and
$$
 T_\gamma=\mathbb E_{\mathbb P}\prod_{p\in I_\gamma} g_p,\qquad
 d\pi_\gamma=T_\gamma^{-1}\prod_{p\in I_\gamma}g_p\,d\mathbb P.
$$
By expanding in subsets, $T_\gamma\le T$ since each subset contributes a nonnegative squared length. Likewise for any real bounded $f$,
$$
 \sum_{S\subset I_\gamma} w^{|S|}\|X_S f\|_{\mathbb P}^2
      = T_\gamma\mathbb E_{\pi_\gamma} f(X)f(Y).                    \tag{4}
$$
The subset expansion includes incompatible families, which increases the bound. Every link of $\gamma$ is free of additional tilt factors in its conditional density.

Take $\gamma=r$ planar and $f=B_r$. Delete the interactions at $p,q$ on both layers. The normalizing denominator is at least one by reflection across the plane bisecting their common link. That reflection preserves $I_r$, and crossing products $g_p$ are positive in the spatial reflection decomposition as in [the interpolation argument](WILSON_SQUARE_PRODUCTS.md#3-the-interpolation-reduces-the-problem-to-one-square). None of the four deleted factors had an extra tilt. In fact we have the slightly stronger combined bound
$$
        T_r\mathbb E_{\pi_r}B_r(X)B_r(Y) \le (T/c^2) C^2.            \tag{5}
$$
To check the factor $c^2$, call the deleted normalization $T_r^-$. Restore the interactions together with their $g_p,g_q$. This gives joint character constant coefficient $c$ on each restored pair, with all other coefficients nonnegative. Spatial reflection gives normalization at least $c^2 T_r^-$. The restored normalization is at most $T$ by the subset argument. Consequently $T_r^-\le T/c^2$. Expression (5) follows once the numerator under the deleted probability is at most $C^2$.

The six outer matched pairs remain conditionally independent with the original three-staple fields. Thus [the centered three-link path proof](WILSON_RECTANGLE_PATHS.md#3-conditional-products-on-the-two-paths) applies with the **same** sixth-power matrix inequalities. Only the exterior averages change. The [tilt recursion](WILSON_SQUARE_PRODUCTS.md#b-the-recursion) at parameter one applies to a subset of the extra factors, since all bounds allow a missing factor on a retained interaction and count potential contacts in the full geometry. For $j=3,4$ available spatial staples put $d_j=j(j-1)$ and $\epsilon=.0144$. The estimates are
$$
 \begin{split}
 s_j &= j+d_j R,\\
 h_j &= j^2+2j d_j R+
  4\sum_{i=0}^2\binom j2\binom 2i\binom{j-2}{2-i}
             \left[(P_*^{4-i}N^i)^{1/4}+(2+i)\epsilon\right],\\
 z_j &=d_j\sqrt{P_* H}+j\sqrt{RM}+j^2\epsilon .
 \end{split}                                                       \tag{6}
$$
Here $P_*$ denotes the spatial-pair fourth moment in the recursion, distinct from the projection $P$. These bound either mean squared field, the mean product of squared fields and the mean signed scalar product. For the mixed product the verifier selects $4-i$ pairs and $i$ singles with at most $2+i$ shared factors when $i$ offsets coincide. The signed-product estimate needs at most one removal per term. The following inputs round up.

| $j$ | $s_j$ | $h_j$ | $z_j$ |
|---:|---:|---:|---:|
| 3 | 4.19017 | 20.03822 | 1.69662 |
| 4 | 6.38034 | 49.25109 | 2.84142 |

Using the first row in the rectangle calculation gives $C<.090177$. Put $g\le\lambda/D$ as before. By (3), (4), (5) and the triangle inequality the normalized cost for all the planar products is bounded by
$$
       g^{-1}\left(L_4+\sqrt{1296 u^6(1+\delta)}\,C/c\right)^2
       <.014804.                                                  \tag{7}
$$
For perpendicular pairs the two corner interactions still require a separate bound in place of (5).

## 4. Winding terms

Use (4) with $f=\chi_\gamma$. As in [the winding proof](WILSON_WINDING_MOMENTS.md#5-winding-through-every-cut), select an axial edge from each of six cuts. The matched pairs are independent in the conditioning, with no extra factors touching them and four spatial staples. By the sixth-power bound and the second row of (6),
$$
 S_6\le .00040+.000253 h_4+.00031 z_4 < .013742.
$$
Consequently the contribution for all the indicated winding products is at most
$$
 \frac{1+\delta}{g} S_6(108u^6+6480u^8+246240u^{10})<.004532 .
$$
The square-only estimate costs at most $.069771$. With unrounded endpoints the sum of the three costs is below $.089106410$, proving (1).

~~~sh
python3 -B scripts/wilson_dressed_rectangles.py
~~~

The script uses the preceding interval and sixth-power records, checks the rotation identity in the integer polynomial ring, and replays the new arithmetic at 160 and 256 bits. It does not convert the simulations into rigorous input.
