# A common bound for the square, planar, bent and winding terms

25 December 2026 (New York) · Proof for review · [Verifier](scripts/wilson_joint_polygons.py) · [Record](data/wilson_joint_polygons.json) · [Finite algebra](UnifiedTheory/Audit/WilsonJointPolygons.lean)

## 1. Which electric features have been included

Use the isotropic $SU(2)$ Wilson coefficient $b=1.020$ and the spatial torus $6^3$. In the feature representation of $A=H^2/Z_2$, keep [the previous list](WILSON_DRESSED_RECTANGLES.md#1-scope), followed by fundamental bent six-link loops times compatible fundamental square products. As before keep just one vector per distinct support. Concretely the list consists of

* the empty support and the edge-disjoint families of squares,
* one planar $1\times2$ rectangle or one simple winding loop of length 6, 8 or 10 with arbitrary edge-disjoint squares avoiding its links,
* the boundary of a perpendicular pair of squares with arbitrary edge-disjoint squares avoiding its boundary links.

All individual cycles in these lists are retained. The individual squares need not avoid the internal edge of a two-square surface. Put $B_{\rm left}$ equal to the **uncentered diagonal trace of $A$ on the complement**. We obtain
$$
 \boxed{\displaystyle B_{\rm left}\le .0268\
  \Longrightarrow\ U(4;6^3)<.01030\
  \Longrightarrow\ g_{\rm lattice}\ge .0102.}
$$
The last implication is [the period calculation](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail) on all spatial rectangles of sides at least six. The trace hypothesis is **open**. The remaining list includes the 864 fully skew simple six-link loops, longer loops, higher representations, other products and extra intertwiners on supports already visited. [Gemini's Wave 60](mass_gap_swarm_20261221/route_f_formal_comp/WAVE60_COMPLEMENT_B_ANATOMY_AND_4STEP_RG_LAB.md) estimates some sectors empirically. We use none of those estimates.

The argument is designed for the large linear cost found in [Route A, Hunt 1E §6.2](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1E_PROVE_3D_Q1_SEED_OMEGA_STAR.md#62-theorem-mh1e-6b-proved-conditionally-on-wave-110-audited-202205--207208-at-b_w--1020). An operator norm bound for a singleton cannot simply multiply its entire trace. We estimate the linear part in each unit direction and retain the same direction in the square term. A second trace estimate gives particular control over the higher degrees.

## 2. A second price for the degree

Use all the notation of [the degree argument §4](WILSON_MAGNETIC_DEGREES.md#4-combining-the-operator-and-trace-estimates). We recall the definitions to specify the units. Put
$$
 y=U(4;6^3)^{1/4},\quad \lambda=\|A\|,\quad
 u=I_2(b)/I_1(b),\quad w=u^4,\quad a=2u,\quad t=2u^3,\quad c=1+t^2 .
$$
Assume $y^2\ge .1014889$ and normalize every projected operator by $\alpha/\lambda$ where $\alpha=\min(1,.31858/y)$. Use the projection $P$ perpendicular to $L$ and the enlarged square family rotated into $L\prod_{p\in S}Z_p$. Write $J_i$ for its normalized projected rank-one sum at degree $i$, $J=\sum_i J_i$. Degree zero vanishes. We have $\|J_i\|\le c_i$ at $1\le i\le4$ with
$$
         10^{10}(c_1,c_2,c_3,c_4)=(107954019,31977051,34073598,27271904).
$$
These use [the magnetic pair bound](WILSON_MAGNETIC_PAIRS.md) and its moment extension. We use two constraints
$$
  \sum_i i\operatorname{Tr}J_i\le .093702,\qquad
  \sum_i i 2^{i-1}\operatorname{Tr}J_i\le .195.                     \tag{1}
$$
The first is the earlier derivative at one. For the second take the [same interpolation](WILSON_SQUARE_PRODUCTS.md#3-the-interpolation-reduces-the-problem-to-one-square) to $\theta=2$. Write $Z(\theta)$ for its partition function, $D=Z(0)$, $T=Z(1)$ and $g=.967086\le\lambda/D$. Before projection the sum on the right of (1) equals $\alpha Z'(2)/\lambda$.

Here are the changes to the proof for $1\le\theta\le2$. With local Wilson weight $v$ and $F(x)=(x-a)v(x)$, we have
$$
 c g_\theta(x,y)=1+\theta wa^2+(1-\theta)aw(x+y)+w(\theta+a^2w)xy ,
$$
$$
 c v(x)v(y)g_\theta(x,y)
   = v(x)(1+aw x)v(y)(1+aw y)+\theta w F(x)F(y).
$$
The second identity gives nonnegative joint character coefficients and constant coefficient $c$ after dividing by $c$, as the single-layer $F$ has zero constant coefficient and nonnegative higher coefficients. Thus the same seam denominator bound holds. The first identity and the two endpoint estimates permit
$$
 \Delta=.01435\theta+.00790(\theta-1),\quad |g_\theta-1|\le\Delta,\quad
 d=\Delta/\sqrt{1-\Delta^2}<.037,
$$
$$
 e=\frac{2(\theta-1)aw+4w(\theta+a^2 w)}{1-2(\theta-1)wa}<.0325 .
$$
Here $d$ pays for a conditional removal and $e$ bounds the absolute linear perturbation after division by the constant at fixed opposite argument. In particular the interpolating law is positive.

In [the moment recursion](WILSON_SQUARE_PRODUCTS.md#b-the-recursion) use $x_*=3e/b$ for the two spatial-pair shifts and $4e/b$ for the temporal pair. In a common spatial face each link has only three other spatial faces. Thus the radius for the former is at most $4+3e/b<4.1$ and for the latter the spatial member has radius at most $4+4e/b<5$. The one-link estimates are rechecked through field length $5(b+.0325)$. In the perturbation term of [the fourth-moment estimate](WILSON_SQUARE_PRODUCTS.md#4-a-coefficient-estimate-for-all-degrees) take $l=(\theta-1)m_0+\theta m_1$ with the same two endpoint norms $m_0,m_1$. All remaining updates are unchanged. The verifier uses 256 right endpoints for the increasing upper bounds on the log derivative, obtaining
$$
 \log(Z(2)/T)<.114933,\qquad Z(2)/D<1.212331,\qquad
                   Z'(2)/(Dg)<.191773 .
$$
Projection decreases each term and this proves (1).


## 3. Linear and residual operators

For a perpendicular or planar union with boundary $r$ write
$$
      \chi_r = [u(X_p+X_q)-2u^2]+B_r .
$$
Use $k=4$ for the planar pairs, $k=8$ for the perpendicular pairs. Let $\mathcal L_k$ and $\mathcal B_k$ denote the normalized positive sums from the bracket and from $B_r$ respectively, each multiplied by the compatible $X_S$ with total feature weight $u^6 w^{|S|}$. We may include every compatible product, even if omitted from the orthonormal list. For $\mathcal L_k$ we enlarge further to every subset avoiding $p,q$. For any unit vector $h$ put
$$
 x_i=\langle h,J_i h\rangle,\quad x=\sum_i x_i,\quad z=\sum_i i x_i .
$$
By the [rotation and multiplicity argument](WILSON_DRESSED_RECTANGLES.md#2-how-often-a-square-coordinate-occurs) in this one direction,
$$
 \langle h,\mathcal L_k h\rangle\le
 \frac{k}{12}\frac{w}{c^2}\,(A_0\sqrt{x}+B_0\sqrt z)^2,\qquad
 A_0=t\sqrt{3888},\quad B_0=(2+2t+t^3)\sqrt6 .                    \tag{2}
$$
In detail, use the rotated components of the bracket, $(t,1,1,-2t-t^3)u^2/c$, and apply the linear functional $\langle h,\cdot\rangle$ to the projected, normalized columns. Each column for $00$ appears at most $324k$ times. For $01,10$ together it occurs at most $k|S|$ times, with the factor of two in the squared sum. For $11$ use $k|S|/2$. The root sum of squares of the scalar readings is bounded by the sum for these three groups. The factors of $D$ cancel in (2) because both sets of columns have been normalized by $\sqrt{\alpha/\lambda}$.

Put $s_4=1.02,s_8=2.15$. The normalized projected operator on the physical features is bounded above in positive order by
$$
  Q+R,\qquad Q=J+\sum_{k=4,8}(1+s_k)\mathcal L_k .
$$
Indeed use $(x+y)^2\le(1+s_k)x^2+(1+1/s_k)y^2$ on each reading. Put the $\mathcal B_k$ terms with their remaining multipliers into $R$, along with the winding terms and the full complement under projection. These last terms may be bounded by their unprojected lengths. With $C_4=.090177$ from [the planar proof](WILSON_DRESSED_RECTANGLES.md#3-the-product-of-a-rectangle-with-squares), and $C_8=.195089$ from [the Gaussian calculation](WILSON_BENT_PATHS.md), use
$$
 \begin{split}
 \operatorname{Tr}R
 &\le \frac{1296u^6\cdot1.080704}{c^2 g}
       \left[(1+1/s_4) C_4^2+2(1+1/s_8) C_8^2\right]
        +.004532+B_{\rm left}/1.67219\\
 &<.03953478+.004532+B_{\rm left}/1.67219 .
 \end{split}                                                       \tag{3}
$$
This uses $T/D\le1.080704$, $\lambda\ge1.67219$ and [the winding sum](WILSON_DRESSED_RECTANGLES.md#4-winding-terms). Under the hypothesis of §1 the result is less than $r_0=.06010$.

## 4. Reduction to six vertices

Define
$$
 l=(1+(s_4+2s_8)/3)w/c^2,\qquad
 a_0=1+lA_0(A_0+\sqrt2 B_0),\quad b_0=l B_0(B_0+A_0/\sqrt2).
$$
Bounding $2\sqrt{xz}\le \sqrt2 x+z/\sqrt2$ in (2) gives the following two sums for a unit vector $h$,
$$
 \langle h,Qh\rangle\le \sum_i (a_0+i b_0)x_i,\qquad
 p(h)=\sum_i f_i x_i,\qquad
 f_i=i(.3/.093702+.7\cdot 2^{i-1}/.195).
$$
For an orthonormal basis the sum of all $p(h)$ is at most one by (1). For given $p=p(h)$ the first sum is bounded by a polygonal function. Take the origin, the four cumulative sums of $(f_i c_i,(a_0+i b_0)c_i)$ and the point at abscissa 1 using slope $(a_0+5 b_0)/f_5$ after the fourth sum. Indeed the ratios $(a_0+i b_0)/f_i$ are decreasing. Subtracting the slope of any segment times $p$ leaves positive coefficients only at the preceding indices, where the caps apply. In particular the argument includes every degree above four.

With $\eta=.003476$ write $\xi=\langle h,Qh\rangle$. Then
$$
      \xi^2\le\eta p,\qquad
      (\xi+r_0)^2+\eta(1-p)<.1014889^2.                             \tag{4}
$$
These inequalities hold at the six vertices even with the following adverse rounding. The verifier bounds the actual vertex coordinates against this table. Both assertions then follow on each segment by convexity and below it by monotonicity in the height.

| $p$ down | Height up |
|---:|---:|
| 0 | 0 |
| .073315707 | .015962601 |
| .139707268 | .021703197 |
| .319213255 | .028898859 |
| .667416430 | .035521501 |
| 1 | .038532592 |

Use an eigenbasis for the finite-rank operator $Q$ and take a top eigenvector $h$, so that $\xi=\|Q\|$. By the first part of (4) for all other eigenvectors and the second part for $h$,
$$
 \operatorname{Tr}(Q+R)^2
    \le \xi^2+\eta(1-p(h))+2\xi r_0+r_0^2<.1014889^2.
$$
By the projection and interlacing argument this contradicts $\alpha y^2\ge .1014889$. The sufficient test follows.

~~~sh
python3 -B scripts/wilson_bent_paths.py
python3 -B scripts/wilson_joint_polygons.py
~~~

Both records replay at 160 and 256 bits. The [19 Lean results](UnifiedTheory/Audit/WilsonJointPolygons.lean) check scalar algebra, including the six rounded vertices, interpolation and final trace estimate. The analytic reductions, the interval checks and the bound still required on the complement are outside the Lean file.

