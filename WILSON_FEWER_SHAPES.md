# Three spatial shapes and a common set of clocks

[Rectangle argument](WILSON_RECTANGLE_DEFICIT.md) · [Finite checks](scripts/wilson_fewer_shapes.py) · [Record](data/wilson_fewer_shapes.json)

We can reduce the ten spatial triples in the clock-curvature version of the rectangle test to **three**. We use a denser sequence of physical sizes and move the intermediate spatial length. The clock ratios stay $1:2:4$, and the longest side on any box is at most four times the shortest. There is no comparison of two large signed totals. This is an alternative to the six-integral test, which can require fewer individual integrals.

## 1. Test

Use the hypotheses of [the rectangle theorem, §1](WILSON_RECTANGLE_DEFICIT.md#1-the-test) on one common extraction, including its ordered-level and field assumptions. Use
$$
 r=13/10,\qquad b=r^2=169/100,\qquad L_j=r^{j-1}L_1 .
$$
At each fixed index take $n/D\to L_j$ ticks at the actual common bare coefficient, with $n$ divisible by 200. Sizes at different indices need only agree in the physical limit. For the ordinary all-sector Wilson integral $Z(t;X)$ with clock $tn$ and spatial sides $nX$, put
$$
 D_X=2\log Z(1/2;X)+\log Z(2;X)-3\log Z(1;X)\ge0 .
$$
This is the same temporal second difference as in [the signed test](WILSON_RECTANGLE_DEFICIT.md#6-a-signed-comparison-of-local-correlations) with the short tick length $n/2$. It cancels the bulk. Choose either row in
$$
 \mathcal A=\{(1,1,1),(1,1,b),(1,b,b)\},\qquad
 \mathcal B=\{(1,1,1),(1,1,b),(1,b,2)\}.
$$
Let $d_j$ be the maximum of the three extracted deficits in that row. A sufficient condition for separation of zero from positive spectrum is
$$
                    \boxed{\limsup_j j d_j<1/24000.}              \tag{1}
$$
One can use ordered upper limits at each fixed index as upper bounds. Neither the estimate (1) nor the physical construction is proved here. In particular the result changes the sampling schedule and does not assert that any specified subset of the original ten dyadic samples suffices unchanged.

## 2. Recovering an unmeasured line

Write $F_j(x)=\log Z(L_jx)$ with common bulk subtraction. For a one-variable restriction $f$ of this separately convex function let $D$ be the above functional, and set
$$
 p=2(b-1)\delta_{1/2}-(2b-1)\delta_1+\delta_b,
 \qquad q=\frac{2-b}{b-1}\delta_1-\frac1{b-1}\delta_b+\delta_2 .
$$
Both give nonnegative chord deficits and $D=p/(b-1)+q$. Subscripts specify the three fixed spectators.

With row $\mathcal B$, fix spectators $1,b$ and apply $p,q$ on the two other axes. They commute and the log is symmetric. Collecting terms,
$$
 \frac{p_{1bb}}{b-1}+2(b-1)q_{1,b,1/2}+q_{1bb}
    =p_{1b2}+(2b-1)D_{11b}-3p_{11b}.
$$
Thus $p_{1bb}/(b-1)\le(3b-2)d_j$. This only uses measured upper bounds on two lines. With row $\mathcal A$ the better $p_{1bb}/(b-1)\le d_j$ holds directly.

## 3. From edges to the interior

Let $P_j$ be the separately affine interpolant at the corners of $[1,b]^4$. Write $g=P_j-F_j$ and $M_j=\max(d_j,d_{j+2})$. We have $g\ge0$ on the box. Put $a=b/2<1$. On **every** edge, extrapolate from the two endpoints $1,b$ to $a$. For all corner spectators $X$,
$$
                    g(a,X)\ge-M_j/2 .                              \tag{2}
$$
Indeed the extrapolation error $-g(a,X)$ equals $1-a$ times the difference of the secants on $[1,b]$ and $[a,1]$. For $111,11b,1bb$ this is at most $(1-a)p_X/(b-1)$ by moving $a$ down to $1/2$ in the second secant. Section 2 and $(1-a)(3b-2)=9517/20000<1/2$ give (2). For $bbb$ use the cube measurement two indices later, with clocks $a,b,2b$. Use the secant bound $f(2b)-f(b)\ge b[f(b)-f(1)]/(b-1)$ to get
$$
 2[f(a)-f(1)+(1-a)(f(b)-f(1))/(b-1)]
      \le 2 f(a)+ f(2b)-3 f(b).
$$
This is precisely (2).

Separate concavity extends (2) to arbitrary remaining coordinates in $[1,b]$. In one coordinate at $x\in[1,b]$, extrapolation of the concavity inequality at 1 gives
$$
  g(x,Y)+M_j/2\le \left(1+\frac{x-1}{1-a}\right)(g(1,Y)+M_j/2).
$$
Iterate, leaving any endpoint coordinates fixed. With $k$ interior coordinates each at most $z\in[1,b]$ this gives
$$
 0\le g\le A_k(z)M_j,\qquad A_k(z)=\tfrac12\big[(1+(z-1)/(1-a))^k-1\big].   \tag{3}
$$
Only one-coordinate extensions of edges were needed, even though the estimate holds in the full box.

## 4. Overlap and the constant term

Set $Q_j=P_j(0)$. On $[1,r]^4$ we have $F_{j+1}(x)=F_j(rx)$. In particular the separately affine polynomial $P_{j+1}(x)-P_j(rx)$ is bounded there by $O(M_j+M_{j+1})$. At a vertex with $k$ entries $r$ the polynomial equals $g_{j+1}(x)-g_j(rx)$. The first residual has at most $k$ interior coordinates at $r$ and the second has $4-k$, since $r^2=b$. Extrapolate at zero with weights $(r\delta_1-\delta_r)/(r-1)$ in every coordinate. Keeping the sign of each term in this expansion gives
$$
 Q_{j+1}-Q_j\le C\max_{j\le i\le j+3}d_i,\qquad
 C=\sum_{k=0}^4\binom4k\frac{r^{4-k}}{(r-1)^4}
   \begin{cases}A_k(r)& k\text{ even},\\ A_{4-k}(r)& k\text{ odd}\end{cases}
 =\frac{575757004400}{24935067}<24000 .                            \tag{4}
$$

Here is the remaining argument to make the change of scale explicit. By interpolation at the overlap vertices the coefficient of the degree-$\ell$ elementary symmetric polynomial satisfies $a_{j+1,\ell}=r^\ell a_{j,\ell}+O(1/j)$ under (1). For $\ell>0$ summation after division by $r^{(j+1)\ell}$ gives $a_{j,\ell}=C_\ell r^{j\ell}+O(1/j)$. The constant term is $O(\log j)$ in absolute value and (4) gives $Q_j\le C'+\gamma\log j$ for some $\gamma<1$. The bulk limit rules out degree four.

The [entropy argument](WILSON_RECTANGLE_DEFICIT.md#4-entropy-cannot-follow-a-positive-degree) now rules out degrees one through three. In detail, for a largest surviving degree $p$, on any compact nontrivial subinterval of $1<x<b$ the cube log has leading term $H=\binom4p C_p r^{jp}x^p$ with $C_p>0$. The relative clock secant gives mean dimensionless energy $-pH/4+o(r^{jp})$. Formula (3) and two opposite small clock shifts give variance $O(1/j)$ by the independent-copy hyperbolic cosine estimate there. Thus entropy is $(1-p/4)H+o(r^{jp})$. The ordered-level estimate there bounds the root mean square of the energy derivatives in $\log x$ by $O(r^{jp})$, since the two vacuum terms are bounded by the cube logs at this length and half this length. Those logs are $O(r^{jp})$ by the expansion on boxes covering all large sizes. Differentiating entropy gives minus the covariance with the energy derivative. Its integral over this interval is $o(r^{jp})$, contradicting the two endpoint values. This leaves $F_j=Q_j+O(1/j)$ uniformly on the whole box.

## 5. Rounding with shorter steps

For any $L\in[L_j,rL_j]$ use the spatial cube of side $L$. Put $z_i=\exp(L_j\eta_i/3)$ for its bulk-subtracted time exponents. The clocks $1,4/3,5/3$ in units of $L_j$ all belong to $[1,b]$. The three sums of $z_i^3,z_i^4,z_i^5$ and the cube partition $W(L)$ differ by $O(j^{\gamma-1})=o(1)$. Hence
$$
                 \sum_i z_i^3(1-z_i)^2=o(1).
$$
Since $z_1\ge1$, this gives $Lh(L,L,L)\to0$. For $z\ge1/2$, $1-4z^3+3z^4=(1-z)^2(1+2z+3z^2)$ and the last quadratic is at most $22 z^3$. On $[0,1/2)$, $|4z^3-3z^4|\le16z^3(1-z)^2$. Thus the number of $z_i\ge1/2$ differs from $W(L)$ by $o(1)$ uniformly on the tail. Continuity gives convergence of $W$ to one finite integer. Apply [K1345–46](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) and the field hypotheses of [the scale argument](WILSON_SCALE_CLOSURE.md#5-the-remaining-wilson-input) to obtain (1)'s implication.
