# Extending the two-link estimates from one Wilson coupling

26 December 2026 (New York) · Proof for review · [Rational and interval check](scripts/wilson_pair_extension.py) · [Record](data/wilson_pair_extension.json) · [Scalar Lean proofs](UnifiedTheory/Audit/WilsonPairExtension.lean)

## 1. Scope

Fix $B=1.020$ and write $b=xB$, $0<x\le1$. We work on the spatial $6^3$ lattice. All group variables have normalized Haar measure. We will use the endpoint $B$ of the [parallel contacts calculation](WILSON_PARALLEL_CONTACTS.md). In particular we keep the *numerical upper estimates* from that calculation, not the actual expectations in the endpoint theory.

The following parts of the calculation extend to **the whole interval**.

* The local moment recursions of [winding moments](WILSON_WINDING_MOMENTS.md), [square products](WILSON_SQUARE_PRODUCTS.md), [joint polygons](WILSON_JOINT_POLYGONS.md), [magnetic rows](WILSON_MAGNETIC_ROWS.md) and [link dilation](WILSON_LINK_DILATION.md) have the same upper bounds when the fields and pair couplings are scaled as below.
* In the [square rotation](WILSON_EIGENVALUE_BUDGET.md#2-scaling-the-actual-compression), $T/D\le1.080704$, $g=\lambda/D\ge .967086$, $\lambda\ge 1.67219\,x^{3.5}$ and the total degree-weighted trace at two is at most $.191773$ in units of $\lambda$. The lower bound $\ell_0/C_L\ge .97796^2$ continues to hold.
* The centered path norm prices, including partly fixed paths, may be multiplied by $x^{-.56}$. Their squared costs with the electric weights and deletion factors retain the endpoint caps. The quadratic form used to include the adjoint rung extends by convexity.

These are ingredients for an interval proof. Additional estimates are needed on the magnetic matrices, the large supports and the raw remainder. We do not assume that a gap or a ratio of two partition functions is monotone in $b$.

## 2. A ball of pair interactions

Represent $SU(2)$ by unit quaternions. Use fields $A,C$ in **units of $B$**, with their actual sizes for the point of evaluation. For $z\in\mathbb R^4$ let
$$
 Z(z)=\int e^{B(A\cdot g+C\cdot h)+z\cdot(gh^{-1})}\,dg\,dh,
 \qquad M(z)=\mathbb E_z F(g,h)
$$
for any fixed bounded real vector or matrix observable, including a complex matrix regarded as a real vector. Since $|gh^{-1}|=1$, differentiation under the compact integral gives
$$
 (\Delta-1)Z=(\Delta-1)(ZM)=0,\qquad
 \mathcal L M=0,\quad \mathcal L=\Delta+2\nabla\log Z\cdot\nabla,
 \qquad |\nabla\log Z|\le1.                                         \tag{1}
$$
For a smooth convex function $\Phi$, $\mathcal L\Phi(M)\ge0$ by the chain rule. The comparison with a smooth supersolution on a closed ball extends to continuous convex functions by convolution followed by a uniform limit on the compact range. Indeed for smooth data one can add $\varepsilon |z|^2$ to the difference to make the differential inequality strict in a ball of radius $<2$, apply the ordinary second derivative test and send $\varepsilon$ to zero.

Take any of the following functions of expectations.

1. A power $p\ge1$ of the length of the quaternionic product mean.
2. The $p$-th Schatten power of $M_{jk}=\mathbb E_z[D_j(g)\otimes D_k(h)]$, or a nonnegative weighted sum of such functions. Here $D_j$ has dimension $j+1$. Absolutely summable weights with the dimension factors are allowed by uniform convergence, or one can take increasing partial sums under the same boundary bound.
3. $(\|M_{jk}\|_{S_p}-\varepsilon_{jk})_+^p$. This is convex since the scalar function of the norm is convex and nondecreasing.

On the sphere $|z|=H$, $0<H<2$, change variables to $h'=(z/H)h$. The common interaction becomes $H\,g\cdot h'$, the second field becomes $(z/H)C$, and the product $gh^{-1}$ becomes $g(h')^{-1}(z/H)$. The changes to the representations are unitary. All three classes are invariant under these changes of frame.

Suppose at interaction $H$ on the real axis, throughout the given field range, the observable has an upper bound
$$
                 a+l(s+t)+cst+d\,A\cdot C,\qquad
 s=|A|^2,\quad t=|C|^2,\quad l,c,d\ge0 .
$$
The radii of the fields are unchanged by the rotation. A supersolution on the ball is obtained by replacing $A\cdot C$ by
$$
 \frac{A\cdot(zC)}{H}
       +\frac{\sqrt{st}}{H}\frac{H^2-|z|^2}{4-2H}.
$$
Indeed the first term has $\mathcal L$ at most $2\sqrt{st}/H$, and $\mathcal L(H^2-|z|^2)\le-8+4H$. The boundary values agree with the angular bound in the rotated frame. At the real point $xH$ comparison gives
$$
 \boxed{\displaystyle
 a+l(s+t)+cst+d\,x A\cdot C
         +d(1-x^2)\frac{H}{4-2H}\sqrt{st}.}                        \tag{2}
$$
Here and below a displayed majorant bounds the observable defined just above it. In particular one must scale the *signed* product before averaging. The estimate would not follow by dropping the change to its coefficient on configurations where it is negative.

## 3. The cost of the angular correction

First let $A=x A_0,\ C=x C_0$. The unscaled fields may be random and depend on $x$. Let $S,P,V$ be nonnegative upper bounds, respectively, on the expectations of
$$
 |A_0|^2+|C_0|^2,\qquad |A_0|^2|C_0|^2,\qquad A_0\cdot C_0 .
$$
Set $L=lS,\ E=cP,\ K=d\,H S/(8-4H)$. In (2) use $2\sqrt{st}\le s+t$. The averaged upper bound is at most the original numerical price $a+L+E+dV$ provided
$$
                       K\le L+2E.                                 \tag{3}
$$
In fact $x^3 V\le V$, and
$$
 L+E-x^2L-x^4E-Kx^2(1-x^2)
  =(1-x^2)\left[(1-x^2)(L+E)+x^2(L+2E-K)\right].
$$

For the first seven rows below $c=0$. For the next six use $P\ge S$. This condition applies to the chosen **upper numbers**. With $n=3,4$ staples the ordinary moment formulas use $S=2(n+n(n-1)R)$ and $P\ge n^2+2n^2(n-1)R$. This includes the mixed-moment formulas with removals. It also holds for the supremum $S=18,P=81$ at three staples. No lower moment estimate is involved. The columns are in units of $10^{-9}$.

| Endpoint estimate | $l$ | $c$ | $d$ |
|---|---:|---:|---:|
| [Elementary square](WILSON_TWO_SLICE_SQUARE.md#3-two-finite-pair-inequalities), (7) | 9000000 | 0 | 0 |
| [Winding](WILSON_WINDING_MOMENTS.md#2-local-inputs), (2), $J^2$ at 5 | 5300000 | 0 | 7900000 |
| Same, $J^2$ at 4 | 5300000 | 0 | 10000000 |
| Same, $J^4$ | 1620000 | 0 | 3150000 |
| [Shifted](WILSON_SQUARE_PRODUCTS.md#a-one-group), (10), $J^2$ | 5350000 | 0 | 9900000 |
| Same, $J^4$ | 1650000 | 0 | 3170000 |
| [Unequal](WILSON_LINK_DILATION.md#8-pair-moments-at-unequal-couplings), (5) | 6000000 | 0 | 7400000 |
| Elementary square (8), $W$ | 34000 | 805000 | 3450000 |
| Winding (2), $S_4$ | 880000 | 655000 | 4900000 |
| Same, $S_6$ | 0 | 253000 | 310000 |
| [Planar](WILSON_RECTANGLE_PATHS.md#4-low-degrees-and-a-tail), $11$ | 8000 | 231000 | 410000 |
| Same, $12,21$ | 1350 | 6900 | 14700 |
| Same, $22$ | 5 | 435 | 490 |

Each row satisfies $l+2c>.35d$ and $H/(4-2H)<.70$ up to $H=1.16$. Hence (3) holds. Use exactly the original radii, constants and truncation reserves. In the planar rows the computed boundary majorants are for truncated matrices. Use case 3 in §2 with $p=6$ and $\varepsilon_{jk}=4\cdot10^{-6}((j+1)(k+1))^{1/6}$, since the boundary **operator** error is at most $4\cdot10^{-6}$. Add the reserve to the sixth root after integration by Minkowski. No interior approximation of the representation integral is necessary.

In the unequal case use the unscaled pair parameter $H$ in $[1,1.16]$ and unscaled exterior coefficients in the fields, including altered fields divided by $x$. Thus the term $.144(H-B)$ in [the intercept](WILSON_LINK_DILATION.md#8-pair-moments-at-unequal-couplings) is evaluated at the unscaled point. For an unscaled spatial upper coefficient $s_*>1.16$, start the derivative estimate at $1.16x$ and integrate for length at most $x(s_*-1.16)$. The variance cap at the unscaled upper field is still an upper bound by monotonicity of the single-link coefficient. The recursion applies also if the actual common coefficient is smaller than its upper bound. Choose the sphere radius equal to the **actual common coefficient divided by $x$**, clipped above at $1.16$. Its intercept can be bounded by the old increasing one. This assumes the common coefficient before clipping is at least $x$ in the unequal case, as for the retained dilated faces with a shift of at most $.0144x$.

## 4. The Gaussian corners

At a split corner of [the perpendicular paths](WILSON_BENT_PATHS.md#3-moment-estimates-after-the-split), in units of $B$ the fields are
$$
 A=x(A_0+g)+\sqrt{x/B}\,N,\qquad
 C=x(C_0+h)+\sqrt{x/B}\,N',
$$
given the original links, with independent standard noises on the two layers. The bounds on the unsplit fields are unchanged by §3 and the recursions below. The estimates for $A_0\cdot g$ and for its products there apply with the same numbers by monotonicity of $u$ in the one-link formula. The selected links have no remaining extra factors. With $S_0,T_*,V$ the endpoint caps in that calculation, integration of the noises gives
$$
 \mathbb E(s+t)\le x S,\qquad \mathbb E st\le x^2P,\qquad
 \mathbb E A\cdot C\le x^2 V,\qquad S=2S_0,\quad P=T_* .
$$
Indeed each conditional squared length is bounded by $x$ times the original formula with shift $A_0+g$ or $C_0+h$ and noise variance $1/B$. Multiply these inequalities before the exterior average. The two Gaussians touching different links **on one layer** need not be independent.

Under these bounds it suffices to have $2K\le L+E$, since
$$
 L+E-xL-x^2 E-Kx(1-x^2)
   =(1-x)[(L+E-2K)+xE+K(2-x-x^2)] .
$$
Here $H=B$, $H/(4-2H)<.53$. We have $P\ge 4S$. In the notation of the corner calculation this follows from
$$
 T_*-8S_0=(t_0-16)+(l_0-4)^2+2(l_0-4)s_0
                   +4(l_0-4)d_0+4e_0+4f_0\ge0 ,
$$
where $s_0,t_0$ are the unsplit numerical caps in its table or the corresponding unrounded inputs, $t_0\ge16$, and $l_0=1+4/B$. The [three corner rows](WILSON_BENT_PATHS.md#4-representation-matrices-on-the-enlarged-range) have $(l,c,d)$ in billionths equal to $(0,197000,1315000),(2000,50000,120000),(1,9750,0)$, each with $l+4c>.53d$.

On the tested event $|A|,|C|\le9$ use case 3 again. Its polynomial upper estimate (2) is nonnegative for all fields, since $4ac\ge ((d-2l)_+)^2$ and $x\le1$. Hence one can integrate the polynomial unconditionally. For the excluded event, after dividing by $\sqrt x$ the shift is no longer than four and the threshold is at least nine. The endpoint noncentral chi-square tail still applies. For higher representations the eighth moment of the field **including** the partner has the polynomial from the corner proof with shift $x(A_0+h+g)$ and coordinate variance $x/B$. Every coefficient is nonnegative, so the original estimate with shift $A_0+h+g$ and variance $1/B$ suffices. The radial bounds are used with the field in units of $B$.

## 5. Radial factors and the shared edge

Put $r_i=I_{i+1}(b)/I_i(b)$, $c_j=I_{j+1}(b)/I_1(b)$, $u=c_1$, $v=c_2$. A bar means evaluation at $B$. From the continued fraction,
$$
 \frac b{2i+2+b^2/(2i+4)}\le r_i\le\frac b{2i+2},\qquad
 .90\le b(\log r_i)'=1-b(r_i-r_{i+1})\le1 \quad(i\ge1).
$$
Indeed the lower bound for $r_i$ exceeds the upper bound for $r_{i+1}$. The difference is at most $.09b$ by the opposite bounds, checked directly through $i=3$ and by $1/(2i+2)-1/(2i+5)$ thereafter. Consequently
$$
            x^j\bar c_j\le c_j\le x^{.90j}\bar c_j .               \tag{4}
$$
For the centered amplitudes $\alpha_j=2(j+1)c_j'$ of [the double deletion](WILSON_TWO_SLICE_SQUARE.md#2-deleting-both-faces-before-taking-an-absolute-value) and $L_j$ of [the path expansion](WILSON_RECTANGLE_PATHS.md#2-a-matrix-expansion-before-taking-absolute-values) we have
$$
         0\le\alpha_j\le x^{-.28}\bar\alpha_j,\qquad
         L_j\le x^{-.28}\bar L_j .                                  \tag{5}
$$
For $j\ge2$,
$$
 \frac{b^2 c_j''}{c_j}
   = (b(\log c_j)')^2-j+b^2(r'_{j+1}-u')
   \ge (.90j)^2-j-.261>0,
$$
using $0\le u'\le u/b\le1/4$. For $j=1$, $u'=1-3u/b-u^2$ gives
$$
 b\,u''/u'=3(u/(bu')-1)-2bu
          \ge b(u-3r_2)\ge b^2(.239-1/2)>-.28 .
$$
Here $1/(1-y)-1\ge y$ with $y=b(u-r_2)\in[0,1)$. Integration proves the first bound. The other term in $L_j$ is proportional to $c_{j-1}-c_{j+1}=2(j+1)c_j/b$, so (4) suffices.

Another consequence is
$$
      (\log(v/u^2))'=r_1-2r_2+r_3
      \ge b(.239-1/3+.123)>0.
$$
Thus $p=v/\bar v\in[0,1]$ satisfies $p\,\bar u^2\le u^2$. For arbitrary real readings $l,s,r$, write $\chi=l+s+r$, $\Psi=(3l+3s-r)/\sqrt3$. Then
$$
 \chi^2+v\Psi^2-u^2(2l+2s)^2\le
 (1-p)\chi^2+p\{\chi^2+\bar v\Psi^2-\bar u^2(2l+2s)^2\}.
$$
Young's inequality controls the first term, the [endpoint quadratic form](WILSON_EIGENVALUE_BUDGET.md#3-a-shared-edge-costs-very-little-extra) controls the second, with the same parameters. This applies in particular to the final [unused sides parameters](WILSON_UNUSED_SIDES.md#5-one-sufficient-remainder-for-all-the-selected-graphs). The readings themselves can depend on $b$.

## 6. The recursions with extra plaquette factors

Use the notation of [square products](WILSON_SQUARE_PRODUCTS.md) and put
$$
 a=2u,\quad w=u^4,\quad t=2u^3,\quad h=a^2w=t^2,\qquad
 c_0=1+h,\quad r=2aw,\quad c_*=1+2h+(aw)^2(1+3v).
$$
In the earlier notes $c_0$ is called $c$. Logarithmic differentiation with respect to $b$ using §5 yields
$$
  \bar c_0/c_0\le x^{-.0053},\qquad \bar c_*/c_*\le x^{-.011}.
                                                                    \tag{6}
$$
Indeed the derivative with respect to $\log b$ of the first denominator is at most $6\bar h$, the second at most $12\bar h+4\bar u^{10}(10+36\bar v)$. Both denominators are at least one.

Here are details justifying reuse of the endpoint recursions.

* For the interpolation $0\le\theta\le1$ use $|g_0-1|\le 2r+r^2+h\le .00790x$ and $|g_1-1|\le4w\le .01435x$. The relative standard deviation bound allows $x$ times the old removal error $d$. After division by the constant with one participating layer, the shift is at most
$$
    \frac{(1-\theta)r+4w(\theta+h)}{1-r}
    \le x(.00356+.01084\theta).
$$
The endpoint comparison follows at $\theta=0,1$ from the verifier and (4). Above one use [the extrapolated bounds](WILSON_JOINT_POLYGONS.md#2-a-second-price-for-the-degree), all with nonnegative numerator terms of degree at least four in $u$ and decreasing positive denominators, or the absolute sum of the two previous deviations. Each bound is at most $x$ times the corresponding unscaled one. The additional exponential replacement errors do not increase.
* Consequently after division by $x$ the same field radii and deterministic shift bounds apply. All signed staple estimates are expectations with deterministic coefficients outside, or have shift errors estimated by Cauchy–Schwarz. For a consecutive pair use (3) with $c=0$. For each single link use the same positive-slope affine estimates on the shorter field range. This gives the same upper numbers by induction through **each finite update**, including the step bounding a product of two staples by independent groups. This applies also to [magnetic rows §4](WILSON_MAGNETIC_ROWS.md#4-magnetic-field-moments), where $\kappa=r$ and $(b+2\kappa)/b\le(B+2\bar\kappa)/B$. For unequal coefficients at most $x$ times the old ones, use the shifted radii and the upper moment formulas in [link dilation §8](WILSON_LINK_DILATION.md#8-pair-moments-at-unequal-couplings) after dividing the actual coefficients by $x$. Each removed factor or extra shift has the same or a smaller price.
* For a matched pair use the resulting bounds on $S,P,V$, then (3) with the relevant row. For $W$ first keep the **endpoint weights** $\bar\alpha_j\bar\alpha_k$ in the whole boundary test, including its high-degree reserve. Its summability follows from the factorial estimate there. Afterwards (5) gives an overall multiplier $x^{-.56}$ by positivity of each Schatten power. In particular the change of $\alpha_1$ is allowed. For the perturbation of $W^{1/4}$ the factor $1.114$ may increase to $1.114\, x^{-.14}$ by (5), since the other single-link constants in [square products (7)–(8)](WILSON_SQUARE_PRODUCTS.md#4-a-coefficient-estimate-for-all-degrees) are increasing in field length. The two polynomial $L^2$ upper bounds in (9) are no larger by (4), (6). Take the same upper interpolation between them when $\theta\le1$, and the same positive absolute combination when $\theta>1$. Hence $\widetilde W\le x^{-.56}$ times its old upper bound in every quadrature interval.

The scale multiplying this last estimate is $648w/c_0^2$. The product thus gains a factor at most $x^{3.6-.56-.0106}\le1$. The reflection denominator and the projection argument are unchanged since the character signs hold throughout. This proves
$$
        T/D\le1.080704,\qquad
        Z'(2)/(D\cdot .967086)\le .191773,\qquad
        \lambda/D\ge .967086 .                                    \tag{7}
$$
For the last inequality the probability of an omitted column is bounded by the increasing polynomial in $h/(1+h)$ of [square products (4)](WILSON_SQUARE_PRODUCTS.md#2-an-enlarged-positive-matrix). For the absolute size of $\lambda$, let $f=648[2h-r^2/(1-r)-\log(1+h)]$. The same Jensen argument as in that reference gives $D\ge e^f$. Since $r$ increases,
$$
 \frac{df}{d\log b}\le648\cdot 6\bar h(1+\bar h)<3.5,\qquad
          \lambda\ge .967086\,e^{\bar f}x^{3.5}>1.67219\,x^{3.5}.   \tag{8}
$$
The bound on $\ell_0/C_L$ uses [magnetic rows §6](WILSON_MAGNETIC_ROWS.md#6-controlling-the-missing-terms-of-the-coherent-function). The insertion ratios use the same $r$ cap. In the bound on $\mathbb E_\nu X_p^2$ use the same positive estimates for the constant coefficient of $X_p^2H_*$ and its supremum, the same exponential replacement error and the same upper single-link coefficients. Therefore both losses in that argument retain their numerical caps.

## 7. The path prices

The [three-link sums](WILSON_RECTANGLE_PATHS.md#4-low-degrees-and-a-tail), their [tilted versions](WILSON_DRESSED_RECTANGLES.md#3-the-product-of-a-rectangle-with-squares), and the [partly fixed arc sums](WILSON_TWO_EARS.md#3-three-selected-links-or-two) are nonnegative sums of terms with two amplitudes $L_i L_j$. Sections 3–4 bound the matrix factors with the old upper numbers, and (5) allows the common multiplier $x^{-.56}$, including in the summed tail. In particular the planar and bent paths can use $.090177 x^{-.56}$ and $.195089 x^{-.56}$. The tilted winding sixth-power estimate uses the row $S_6$ directly and retains $.013742$.

For a residual squared norm use $x^{-1.12}$. This also bounds products of the prices at different retained lengths, and the shortcut surcharges in [two ears §4](WILSON_TWO_EARS.md#4-a-square-in-the-product-can-use-a-shortcut) have only additional positive powers of $u$. The factors $u^6/c_0^2$ or $u^8/c_0^2$ absorb this multiplier by (4) and (6). The gains for linear terms have positive coefficient bounds in $t$, multiplied by $w/c_0^2$ or $w^2/c_0^3$. They keep the original upper numbers. The higher spin cycles in [the eigenvalue budget §4](WILSON_EIGENVALUE_BUDGET.md#4-other-additions-in-the-third-row) have increasing coefficient bounds including those for $\chi_2 v_b$. For the special denominator on the adjoint square, $c_2(b)^4/c_0$ uses (4), (6). All these conclusions concern **upper prices** before any further optimization.

~~~sh
python3 -B scripts/wilson_pair_extension.py
~~~

The replay checks the rational margins on all sixteen local tests and compares the endpoint calculations at 160 and 256 bits. The Lean file establishes scalar implications, including both correction budgets, the rung comparison and the slope estimate. The differential equation, maximum principle, conditional group arguments and previously computed boundary tests remain part of the mathematical proof.

