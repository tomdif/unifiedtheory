# Removing the vacuum from the family of square products

25 December 2026 AST · Proof for review · [Arb and integer checks](scripts/wilson_square_products.py) · [Results](data/wilson_square_products.json) · [Six-cube propagation and winding loops](WILSON_WINDING_MOMENTS.md)

## 1. One input still needed

Use the actual Wilson coefficient **$b=1.020$**, the open two-slice law $\mathbb P$ and the electric basis of [the middle-slice comparison](WILSON_MIDDLE_SLICE.md#4-a-normalized-replacement-on-a-finite-seed). The positive trace-class operator is
$$
  A=H^2/Z_2,\qquad A_{ij}=\sqrt{d_id_j}\,\mathbb E_{\mathbb P}
       \Psi_i(X)\Psi_j(Y),\qquad \lambda=\|A\|.
$$
The electric weight $d_i$ is the product of representation coefficients, $u=I_2(b)/I_1(b)$ is the fundamental one. All basis elements are real. Use the following orthonormal set on the spatial $6^3$ cube.

* Include the constant.
* Include the product of fundamental traces for each family of edge-disjoint elementary squares, retaining one such product for each distinct link support. This includes all 648 squares and all 205740 edge-disjoint two-square products. Squares may touch at vertices.
* Include the single fundamental simple winding polygons of lengths 6, 8 and 10.

Complete the set by an orthonormal basis in each electric label. Write $B$ for the **uncentered** trace of $A$ on this complement. The calculation below gives
$$
 \boxed{\displaystyle
   \sum_{i>0}\frac{\lambda_i(A)}{\lambda}
   \le .085365 + B/1.67219.}                                      \tag{1}
$$
In particular **$B\le .02696$ would suffice** for a Wilson transfer gap of at least $.0102$ per step on every spatial rectangle with sides at least six. Use the more precise bounds in §6, or $.085365+.02696/1.67219<.1014889$, then square the sum to bound $U(4;6^3)<.01030$, and apply the [verified period calculation](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail). This is a different trace test from $\operatorname{Tr} C_2/t_2$. The rank-one direction here is chosen for the entire family before bounding individual covariances.

**The estimate on $B$ is open.** For instance, most simple contractible hexagons, further combinations, additional invariant vectors at multivalent vertices and higher spins remain. No factorization hypothesis on separated squares is used. This responds to the product question in [Route C, Mechanism 3H §2.3](mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3H_CLOSE_OMEGA_STAR_1055.md) and the measurements in [Route F, Wave 58](mass_gap_swarm_20261221/route_f_formal_comp/WAVE58_SIXCUBE_HK_BUDGET_AND_SD_EFFECTIVE_ACTION_LAB.md).

## 2. An enlarged positive matrix

Let $m=3L^3$ and put $X_p=\operatorname{Tr} U_p(X)$ and similarly $Y_p$, with values in $[-2,2]$. Put
$$
        a=2u,\qquad w=u^4,\qquad c=1+wa^2.
$$
Temporarily include a coordinate $w^{|S|/2}\prod_{p\in S}X_p$ for **every** subset $S$ of squares. Use the two-layer expectation of the outer product of these coordinates as the enlarged matrix $Q$. It is positive by the positive electric kernel between identical magnetic layers. The empty set and the retained edge-disjoint products give a principal submatrix of $Q$ equal to the corresponding compression of $A$. Indeed a product on edge-disjoint squares has unit norm under product Haar, occupies the fundamental representation on exactly the displayed links, and therefore has electric weight $w^{|S|}$. Distinct supports are orthogonal. The winding vectors occupy different supports by their mod-two winding. No orthogonality of the added coordinates is required.

Use a unit vector $\xi_S=c^{-m/2}(a\sqrt w)^{|S|}$ and define
$$
\begin{split}
 D&=\xi^\top Q\xi=\mathbb E_{\mathbb P}\prod_p g_0(X_p,Y_p),
 &g_0(x,y)&=(1+awx)(1+awy)/c,\\
 T&=\operatorname{Tr}Q=\mathbb E_{\mathbb P}\prod_p g_1(X_p,Y_p),
 &g_1(x,y)&=1+wxy.
\end{split}                                                        \tag{2}
$$
We prove $T-D\le\delta D$ with $\delta<.080704$ at $L=6$. If $E$ is the projection onto the retained coordinates, interlacing implies
$$
 \operatorname{Tr}(EQE)-\|EQE\|\le T-\|Q\|\le T-D .
$$
Also $\lambda\ge\|EQE\|$. With $p_*=\|(I-E)\xi\|^2$, for $v=E\xi/\sqrt{1-p_*}$ we have $v=\sqrt{1-p_*}\,\xi+\sqrt{p_*}\,v_\perp$ with a unit $v_\perp\perp\xi$ when $p_*>0$. The norm of $Q^{1/2}v_\perp$ is bounded by $\sqrt{T-D}$. Thus, when the bracket is positive,
$$
 \lambda \ge D\left(\sqrt{1-p_*}-\sqrt{\delta p_*}\right)^2.         \tag{3}
$$

Under the squared coordinates of $\xi$ the subset is independent Bernoulli with probability $\rho=wa^2/c$. There are $6m$ unordered cofacial contacts between squares sharing a link. For a lost representation of a link support by edge-disjoint squares there must be some square with no private corner. Indeed at any private corner the two incident occupied links determine the square in *every* such representation. At each corner there are 12 incident squares, seven of which use one of the two original links. Another edge-disjoint square can meet only one corner of this square on either box considered. Hence
$$
                   p_*\le 6m\rho^2+625m\rho^5.                     \tag{4}
$$
This also proves uniqueness for all edge-disjoint two-square products.

A lower bound on $D$ follows by Jensen. We have $\mathbb E X_p\ge a$ in the full two-layer law. To see this, tilt the coefficient of this face on one layer, divide the interaction by its constant coefficient, and expand in characters. The other factors give a nonnegative integral against each character by the [spatial seam argument](WILSON_TWO_SLICE_SQUARE.md#2-deleting-both-faces-before-taking-an-absolute-value). Each nonconstant normalized coefficient increases by the Bessel variance argument. The log derivative is $\mathbb E X_p/2-u$ at the specified field. With $\log(1+x)\ge x-x^2/(2(1-|x|))$ this gives
$$
 \log D\ \ge\ m\left(2a^2w-\frac{(2aw)^2}{1-2aw}-\log c\right).      \tag{5}
$$


## 3. The interpolation reduces the problem to one square

Let $g_\theta=(1-\theta)g_0+\theta g_1$ and $Z(\theta)=\mathbb E_{\mathbb P}\prod_p g_\theta(X_p,Y_p)$ for $0\le\theta\le1$. These factors are strictly positive throughout. Crucially
$$
             g_1-g_0=(w/c)(x-a)(y-a).
$$
Write $v(U)=\exp(b\operatorname{Tr}U/2)/(2I_1(b)/b)$ and $F(U)=(\operatorname{Tr}U-a)v(U)$. Delete from the tilted law the two magnetic interactions at $p$ and their factor $g_\theta$. With resulting expectation $\mathbb E^-$,
$$
 (\log Z)'(\theta)
  =\frac{mw}{c}\frac{\mathbb E^- F(U_p(X))F(U_p(Y))}
     {\mathbb E^- v(U_p(X))v(U_p(Y))g_\theta(X_p,Y_p)} .            \tag{6}
$$
The denominator is at least $c$. All crossing factors in a spatial reflection through $p$ have nonnegative character expansions, including products of characters on the two layers. The matching of crossing links may be gauged to identity. On an odd box use fixed tangential variables at the opposite plane. The halves have the same weights, also for spatial $g_\theta$ factors. This proves the required positivity for each term as in the seam argument. The joint constant coefficient of the restored factor is exactly $c$ at both endpoints of the interpolation because $\int v\operatorname{Tr}=a$.

Condition on everything except the eight sides of the two missing squares. There are still four independent pairs. No other square of the spatial graph touches two of the four sides and the extra factors couple only matched spatial faces. Use the notation of [the square calculation](WILSON_TWO_SLICE_SQUARE.md#2-deleting-both-faces-before-taking-an-absolute-value). Without the extra factors the conditional law of each pair is
$$
 d\nu\propto e^{b(A_0\cdot g+B_0\cdot h+g\cdot h)}\,dg\,dh,
 \qquad |A_0|,|B_0|\le3.
$$
The conditional law with the factors is $f\,d\nu/\nu f$, where $f$ is a product of three $g_\theta$ factors with fixed staple arguments. Define $K_{jk}=\mathbb E_\nu D_j(g)\otimes D_k(h)$ and $\widetilde K_{jk}$ with the actual conditional law. Expand $F=\sum_{j\ge1}\alpha_j\chi_j$ with the nonnegative coefficients of the square calculation. By trace Hölder on four sides and arithmetic-geometric mean, the numerator of (6) is at most the average over sides of
$$
     \widetilde W=\sum_{j,k\ge1}\alpha_j\alpha_k
                       \mathbb E^-\|\widetilde K_{jk}\|_{S_4}^4 .
$$
Use $W$ for the same expression with the original $K_{jk}$ but still averaging in the **tilted** exterior distribution. The next two sections justify the distinction.


## 4. A coefficient estimate for all degrees

Write $c_j(t)=I_{j+1}(t)/I_1(t)$, $d_j=j+1$ in this section, and
$$
 r_j=\frac{1}{d_j}\sum_{i=0}^j(2i+1)c_{2i}(4b).
$$
For the one-link spherical exponential law with field length at most $4b$, and every complex matrix $B$ on the representation space,
$$
 \mathbb E |\operatorname{Tr} B^*D_j|^2\le r_j\|B\|_{\rm HS}^2.       \tag{7}
$$
Absorb the mean field direction into $B$. The integral of $D_j\otimes\overline{D_j}$ is a sum of orthogonal projections of ranks $2i+1$ with coefficients $c_{2i}$ at the field length, by the $SU(2)$ tensor product rule. The partial traces of each projection are $(2i+1)I/d_j$ by Schur's lemma. The absolute trace of $B^*\otimes\overline{B^*}$ against it is at most $(2i+1)\|B\|_{\rm HS}^2/d_j$, by splitting the two factors and applying Hilbert–Schmidt Cauchy–Schwarz. This proves (7).

Under $\nu$ each conditional single link has field length at most $4b$, and each marginal is a mixture of such laws. Apply (7) first conditionally to $g$ and then to the marginal of $h$, entry by entry on the remaining coefficient matrix. The constant for the tensor is $r_j r_k$. By duality and $\|\cdot\|_{S_4}\le\|\cdot\|_{\rm HS}$,
$$
 \|\widetilde K_{jk}-K_{jk}\|_{S_4}
 \le\sqrt{r_jr_k}\,\epsilon,\qquad
 \epsilon\ \ge\ \|f/(\nu f)-1\|_{L^2(\nu)} .
$$
Minkowski in the combined character and exterior sum gives
$$
 \widetilde W^{1/4}\le W^{1/4}+
        \left(\sum_{j\ge1}\alpha_j r_j^2\right)^{1/2}\epsilon
 \le W^{1/4}+1.114\,\epsilon.                                      \tag{8}
$$
Sum through 12 and bound the rest by $r_j\le j+1$, $c_j(b)\le (b/2)^j/(j+1)!$, with ratio below one half in the resulting majorant.

For later use put
$$
 d=.00792+.00648\theta,\qquad e=.00356+.01084\theta .
$$
The factor $g_\theta$ differs from one by at most $d$, and multiplying any probability by one such factor and renormalizing changes the expectation of a unit-bounded quantity by at most $d$. Indeed for a multiplier in $[1-D_0,1+D_0]$, the relative standard deviation is bounded by $D_0/\sqrt{1-D_0^2}$ by optimizing over its mean. Use $D_0\le(1-\theta).00790+\theta .01435$ and convexity of this last bound. This permits successive removal in arbitrary conditional distributions.

Under $\nu$, for any two character factors $x,y$ consisting of the link and fixed staple on the respective layers, $\|x\|_2,\|y\|_2\le\sqrt C$, $\|xy\|_2\le C$ with $C=1+3c_2(4b)$. Use $\chi_1^2=1+\chi_2$ first conditionally and then on the marginal. Subtract the constant term from each $g_\theta$ as a polynomial in $x,y$. The remaining $L^2$ norm is at most
$$
 l=(1-\theta)w(2a\sqrt C+a^2w C)/c+\theta wC .
$$
Telescoping the product of three factors against the product of the constants, and using the optimality of subtraction of the mean in $L^2$, permits
$$
                    \epsilon=3(1+d)^2 l/(1-d)^3.                   \tag{9}
$$
All these estimates are uniform in the exterior.

## 5. The exterior estimate in the tilted law

This section gives the full perturbation argument for $W$. Use the geometry and notation $r,R,M,N,P,H$ of [the signed staple proof §§2–4](WILSON_WINDING_MOMENTS.md#3-iterating-the-pair-estimate). A conditional group is either a single link or an ordered consecutive pair on a retained plaquette. Groups used simultaneously have no Wilson plaquette between them. An extra $g_\theta$ factor can still touch more than one group, through its opposite layers. Remove all such factors **within the conditioning**, at cost $d$ per factor for a normalized trace, or product of normalized traces. A factor touching both layers of a single group can also be removed at this cost. All other extra factors now have just one participating layer and the groups are independent. The exterior distribution itself has not been changed.

For the single-group bounds allow an arbitrary fixed subset of its incident extra factors to have been removed in computing its conditional mean. The outer expectation is always under the actual tilted law with the square deleted. In particular, the moment bounds used to estimate that exterior are available even if a different set of factors was removed in an earlier conditioning. The subsets needed below are fixed by incidence, independently of the values of the links.

### A. One group

With the other layer fixed, divide each remaining factor by its positive constant term in the participating character. It takes the form $1+\beta x$ with $|2\beta|\le e$. This follows directly from (2), using $1-2wa$ as a lower bound on the denominator after clearing $c$, and bounding the numerator at each endpoint. For a single occurrence change this to $e^{\beta x}$. The log error lies between $-q$ and zero, $q=e^2/(2(1-e))$. For $k$ factors the change in the expectation of a unit-bounded quantity is at most
$$
                     L_k=\sinh(kq/2),
$$
by the same relative standard deviation estimate. For two links in a common spatial plaquette, omit its extra factor until the end, at cost at most $e/\sqrt{1-e^2}$. There is no extra factor on a common temporal plaquette. Thus the ordinary pair law applies with altered fields and **unchanged pair coupling**. Each altered spatial-link field in staple units changes by at most $x_*=4e/b$ for a pair. A temporal link field does not change.

Let $J$ denote the norm of the ordinary pair product mean. Use the radius-five estimate in [the signed staple proof (2)](WILSON_WINDING_MOMENTS.md#2-local-inputs) for a temporal pair. For the common spatial plaquette use these estimates extended to both field lengths at most $4.1$:
$$
\begin{split}
 J^2&\le .07952+.005350(s+t)+.009900z,\\
 J^4&\le .00404+.001650(s+t)+.003170z.
\end{split}                                                        \tag{10}
$$
Here $s,t$ are the two altered squared lengths, $z$ their signed scalar product. The verifier uses exactly the earlier polynomial method with radius $41/10$, temporal cutoff 7, radial cutoff 23 and constant-term reserves $.00002,.00004$. It checks 38416 and 270750 positive Bernstein coefficients. The one-link upper bounds (3) of that proof are checked through squared field $25(b+.0144)^2$ for spatial links. The old temporal bound applies unchanged.


### B. The recursion

Here $R,P$ bound the second and fourth moments of the conditional product mean for a spatial pair. $r$ bounds the second moment for any pair and the expected scalar product of distinct retained staples. For two spatial staples of a spatial link the latter uses $R$ since there is no shared factor between the two groups on a single layer. $M,N$ bound the second and fourth moments of the spatial single-link mean length, and $H$ bounds the temporal second moment.

Start all bounds at one. At each step form
$$
\begin{array}{ll}
 v=4+6(r+R),&v_s=(\sqrt v+x_*)^2,\\
 v_a=4+12R,\quad v_b=5+20r,&v_t=(\sqrt{v_a}+x_*)^2+v_b,\\
 h=13\sqrt{RN}+3\sqrt{RM}+16d,&h_s=h+2x_*\sqrt v+x_*^2,\\
 l_1=16\sqrt{rN}+4\sqrt{rM}+40d,&l_t=l_1+x_*\sqrt{v_b}.
\end{array}
$$
The expressions on the left count unaltered field products. The ones on the right use Cauchy–Schwarz for the shift in the fields. The estimates for $h,l_1$ use the same complementary pair and independent singles as in the signed staple proof. The explicit costs for extra factors follow from the following maximum counts.

| Groups used for | Upper bound on factors touching both layers |
|---|---:|
| Two distinct staples, general case | 1 |
| Two spatial staples of a spatial link | 0 |
| Complementary pair and one or two singles, spatial pair | 1 |
| Complementary pair and one or two singles, temporal pair | 2 |
| One term of the original matched scalar product | 1 |
| Mixed term in the product of squared fields, $j$ common offsets | $2+j$ |

The function *geom* enumerates the signed offsets on both boxes, taking all potentially present faces for the conflict check. It intersects the sets of spatial plaquettes touching the chosen links on the two layers after forgetting time. For the mixed term it tries all four possibilities per detour (either end, with or without the center), requiring $4-j$ pairs, $j$ singles and no cofacial contact between groups. The table uses an upper bound on the minimum over eligible choices. The $d$ costs above apply to each of 16 or 20 replacement terms as appropriate.

Use (10) and the radius-five estimate after the shifts, then Minkowski for the replacement errors. Write $C_*=e/\sqrt{1-e^2}+L_8$. The updates are
$$
\begin{split}
 R'&=\left(\sqrt{.07952+.01070 v_s+.00990h_s}+C_*\right)^2,\\
 P'&=\left((.00404+.00330 v_s+.00317h_s)^{1/4}+C_*\right)^4,\\
 J_t&=\left(\sqrt{.08952+.00530v_t+.00790l_t}+L_4\right)^2,\\
 r'&=\max(R',J_t)+d .
\end{split}
$$
For the last line the two-pair bound by Cauchy–Schwarz may require one removal in the conditioning. Put $y=(b\sqrt{5+12R'+8r'}+5e)^2$ and $V(u)=.35+.0175(u-10.321)$. Then
$$
 M'=(\sqrt{V(y)}+L_5)^2,\qquad
 N'=((.0119y)^{1/4}+L_5)^4,\qquad H'=V(b^2(6+30r')) .
$$
Only an expectation bound on the squared field is needed in the affine scalar inequalities. The pointwise ranges come from the actual number of staples irrespective of the initial loose iteration values.

After 12 steps apply the last two rows of the table and the three-staple estimates of the signed staple proof:
$$
\begin{split}
 s_*&=3+6R,\\
 t_*&=9+36R+24\big((NP^3)^{1/4}+3d\big)+12\big(\sqrt{NP}+4d\big),\\
 z_*&=6\sqrt{PH}+3\sqrt{RM}+9d,\\
 W&\le .00595+.000068s_*+.000805t_*+.00345 z_* .
\end{split}                                                        \tag{11}
$$
Indeed here the conditional base matrices use the original unaltered three-staple fields. Only the distribution of those fields has changed. The last line is the complete [fourth-power estimate (8)](WILSON_TWO_SLICE_SQUARE.md#3-two-finite-pair-inequalities), including the high-degree remainder.


## 6. Combining the estimates

Integrate (6) with (8)–(11) using 256 equal intervals. Each upper expression can use the right endpoint throughout an interval. The error bounds, the finite update and the last evaluation are increasing in their nonnegative inputs, and the affine $l$ in (9) is increasing. The integrated upper bound for $\widetilde W$ is $.0335076391$. Consequently
$$
  \log(T/D)\le mw(.0335076391)/c^2,\qquad
  \delta=\exp\big(mw(.0335076391)/c^2\big)-1
$$
is admissible. The following table rounds outwards. The last column adds the raw diagonal winding trace of [the listed simple polygons](WILSON_WINDING_MOMENTS.md#5-winding-through-every-cut) divided by the lower bound on $\lambda$, **without** a second division by $t_2$.

| $L$ | $\delta$ upper | $p_*$ upper | $D$ lower | $\lambda$ lower | Square excess divided by $\lambda$ | With winding |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | .045939 | .001650 | 1.372865 | 1.346821 | .046827 | .055490 |
| 6 | .080704 | .002851 | 1.729105 | 1.672194 | .083450 | .085365 |

The smaller box does not clear its earlier target with this bound. For the larger box, use $\operatorname{Tr} A-\lambda\le \operatorname{Tr}(EQE)-\|EQE\|+\operatorname{Tr}(A_{\rm wind})+B$. This proves (1).

~~~sh
python3 -B scripts/wilson_winding_moments.py
python3 -B scripts/wilson_square_products.py
python3 -B scripts/wilson_six_clock.py
~~~

The calculations reproduce integer and interval records, with powers of ten indicated in the verifiers. They use both 160 and 256 bits. The probability argument, the choice of compression and the reduction to local tests are mathematical proofs for review. This calculation concerns a fixed lattice coefficient. It supplies neither the remaining trace input nor a bound uniform on a continuum trajectory.

