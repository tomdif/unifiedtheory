# Wilson score tails and the derivative of an averaged frame

29 December 2026 · Analytic argument for review · [Products with curvature](WILSON_SCORE_PRODUCTS.md) · [Application to color](WILSON_THREE_QUARTER_CHARGE.md)

## 1. A uniform divergence estimate

Use the actual four-dimensional periodic $SU(2)$ Wilson probability, with action $S=\sum_p(1-\operatorname{Re}U_p)$, density proportional to $e^{-\beta S}$ and $g=\beta^{-1/2}\le1$. Write $D_{k,a}$ for left multiplication at link $k$ at speed $a\in\{i,j,k_{\rm quat}\}$, and $X=gD$. Use $j$ also as a combined link and color index when subscripts run over all three directions. Set
$$
 \mathcal D V=\sum_j X_j^*V_j=\sum_j\big((D_j S)V_j/g-X_jV_j\big).
$$
The following estimate concerns the adjoint applied to a **variable** list, even for a nonconvex action. Suppose uniformly on configuration space
$$
                |V|+\|XV\|_{\rm HS}\le L
$$
in counting norms for a smooth real list. Then for absolute $c,C>0$,
$$
        \boxed{\displaystyle
        \mathbb E e^{t\mathcal D V}\le e^{C t^2L^2}
                      \quad (|t|L\le c).}                         \tag{1}
$$
The same holds with independent auxiliary data when the bounds hold at fixed data, using only raw link derivatives in the formula. A finite number of vector components may be tested separately.

For the proof apply $U_j\mapsto\exp(-t g V_j(U))U_j$ simultaneously on the links, here grouping the three entries at a link into one imaginary quaternion. In left multiplication coordinates the derivative consists of orthogonal diagonal blocks $\operatorname{Ad}_{\exp(-t g V_j)}$ of determinant one, plus the term differentiating $V$. On factoring out the orthogonal diagonal this gives determinant
$$
                  \det(I-t B\,XV)
$$
where $B$ is block diagonal, $B_j$ an average of adjoint rotations on the segment from zero to $t g V_j$. Thus $\|B\|\le1$ and $\|B-I\|_{\rm HS}\le C |t|g|V|$. This follows also by differentiating the exponential by the integral of its left and right factors. The derivative is invertible throughout the homotopy if $|t|L<1/2$. A local diffeomorphism of this compact connected product is a finite covering. It preserves orientation and has degree one by the homotopy, hence is bijective. By the power series for the log determinant and Cauchy–Schwarz,
$$
             \log\det(I-tB\,XV)=-t\operatorname{tr} XV+O(t^2L^2).
$$
For powers $m\ge2$ use $|\operatorname{tr} H^m|\le\|H\|_{\rm HS}^2\|H\|^{m-2}$. On the path for each fixed configuration the speeds are frozen. The second derivative of $S$ is bounded by $C g^2 |V|^2$, by the bounded face derivatives and bounded incidence. The log of the full density change including the Jacobian is therefore $t\mathcal D V+O(t^2L^2)$. The expectation of its exponential is one, proving (1).

For example for any fixed $\eta>0$ the divergence is bounded by $L\beta^\eta$ outside probability $C\exp(-c\beta^\eta)$. The argument is insensitive to polynomially many choices. The [second moment argument](WILSON_COMPOSITE_CURVATURE_BOUNDS.md#2-a-raw-divergence-estimate) only required square integrability. Here global bounds on the coefficients and their first derivatives give tails without higher derivatives.

## 2. Conventions for the four subsequent estimates

Take
$$
  2/3<v<3/4,\quad M=\lfloor\beta^v\rfloor,\quad
  \delta=(3/4-v)/4,\quad s\asymp\beta^{1/4-\delta},\quad t=s^2 .
$$
Take $s$ a power of two. All periods exceed $10^4 M$. Use the [rectangle statistic $T$](WILSON_PAIRED_GAUGE_CAPACITY.md#2-a-differentiable-common-frame) with $A=\beta^\epsilon$ and positive $\epsilon$ sufficiently small in terms of $\delta$. Thus on $T\le2$ all the rectangles in the enlarged cube have chord at most $2 g A d^{1/2+\epsilon}$ with $d$ the larger side. The [strip proof](WILSON_LONG_STRIPS.md#9-keeping-the-first-marked-link-at-every-derivative-order) works since $v<1$, with the period margin obtained by dividing into $O((1+\log\beta)^2)$ pieces when necessary. The event $T>1$ has probability $O_N(\beta^{-N})$ for every fixed $N$.

In these estimates $\lesssim_*$ permits a multiplicative $C\beta^{C'\epsilon}$ with fixed absolute exponent loss $C'$, independent of $\delta,\epsilon$. Powers of $\log\beta$ are absorbed as needed. Only finitely many successive losses occur. When a probability statement accompanies this notation, the exceptional probability is $O_N(\beta^{-N})$ for every fixed $N$. In particular one can make every total exponent loss smaller than any prescribed positive multiple of $\delta$ by choosing $\epsilon$ small enough. All lists to which we take union bounds are polynomial in $\beta$ with fixed exponents.

Let $p_x=R_x^*/|R_x|$, $O_x=\operatorname{Ad}_{p_x}$ on $T\le2$, using exactly the [two paths to a random target](WILSON_TWO_RADIUS_ROTATION.md#1-a-smooth-common-frame-with-bounded-total-derivative). Outside this event take smooth extensions by cutting the normalized quaternion off between lengths $1/2$ and $3/4$, and use its conjugation map on imaginary components. These extensions have norm at most one and bounded raw derivative in counting $\ell^2$, uniformly at each site. We use their values and derivative formulas on $T\le 2$ only at interior sites $|x|_\infty\le 2M+2$. There
$$
           W_{xy}=p_xU_{xy}p_y^*,\qquad
          |1-W_{\rm segment}|\lesssim_* g\sqrt d                  \tag{2}
$$
on coordinate segments of length $d$. The proof of the earlier frame bounds uses $g A M^{1/2+\epsilon}=o(1)$ and holds in this larger range. At the origin $p_0=1$ since $R_0$ is positive real on this event.

## 3. Keeping the direction of the differentiated link

For $x$ of maximum radius at most $7M/4$, write $O_k$ for the frame at a link tail, putting zero outside the available cube. For an unscaled input $D_{k,a}$ let
$$
                   z_{x;k,a}=(D_{k,a}p_x)p_x^* .
$$
On $T\le2$ there are real coefficients $b_{xk},b_{0k}$, independent of color, such that
$$
 \boxed{\begin{aligned}
     z_{x;k,a}&=(b_{0k}-b_{xk})O_k a+e_{x;k,a},\\
     |b_{xk}|&\le C(1+|x-x_k|)^{-3},\qquad
                  \|e_{x;\cdot}\|_2\lesssim_* g .
 \end{aligned}}                                                   \tag{3}
$$
Here $x_k$ denotes a tail. The same list $b_{0k}$ occurs at every $x$. Keeping this common summand is important for the derivative of a smoothed estimate. In particular the term with $k$ at the tail site being differentiated has a leading color-parallel derivative. Applied to $O_k a$ it contributes **zero** since $[O_k a,O_k a]=0$.

To prove this, expand $R_x$ in pairs of paths. The first goes from $x$ to the common target, the second from zero to that target and is traversed backwards. Each path in its forward orientation has a deterministic initial vertex, independent uniform draws in cubes centered at that vertex at radii $3,6,\ldots,r_*/2$, then a final target uniform in the common cube. Between two consecutive draws it uses an ordered coordinate path. Let $b_{xk}$ be the signed expected visit count of link $k$ on the forward path from $x$, **including** its final segment to the target. These counts only involve the marginal law of that path. For each dyadic size $d$ of a piece, the unsigned visit probabilities are bounded by $C d^{-3}$, supported within $Cd$ of the start and of sum at most $Cd$. Indeed the three spectator coordinates have to match the link, and the initial piece has bounded length. This proves the bound for $b$ and gives counting $\ell^2$ norm at most $C/d$ for the probabilities at that size.

Consider one occurrence on a piece at scale $d<c_0 M$, with $c_0$ a sufficiently small absolute constant. In the first path, differentiate by inserting a left multiplication at the **tail** of the visited link with the traversal sign. In the word for $R_x$ this is left multiplication by the signed generator conjugated by the prefix from $x$ to that tail. If the edge is traversed backwards the prefix includes the inverse edge. In the common frames this generator is $O_k a$ up to $O_*(g\sqrt d)$ by (2) and geometric summation on the preceding pieces. In raw coordinates it is $O_x^{-1}O_k a$ to the same accuracy.

Conditional on that signed occurrence, the mean of the original word differs from $R_x$ by $O_*(g\sqrt d)$. In fact the event uses only the two endpoints of this piece. Couple all subsequent draws starting with the endpoint of the **next** piece, and the whole other path, to those of an unconditioned word. The differing initial portions have a common endpoint and each has chord error $O_*(g\sqrt d)$ after the change of frame. This uses $c_0$ small enough that the next piece is still in the frame cube and does not use the common target. For occurrences on the second path apply the identical comparison in its forward orientation. In the word for $R_x$ these are negative right multiplications by $O_k a$ to leading order. The result for each piece is thus its signed count multiplying the corresponding rotation of the **mean** word, with errors bounded by its unsigned probabilities times $O_*(g\sqrt d)$.

Summing the error norms costs $O_*(g)\sum_d d^{-1/2}=O_*(g)$ over the dyadic scales. For $d\ge c_0M$ drop the entire comparison at cost $O(1/M)=o(g)$ by the unsigned norms. This handles all inputs beyond the frame cube too. Conjugate and normalize $R_x$ to obtain $p_x$. This operation has bounded derivative and takes the exact infinitesimal rotations of $R_x$ into the corresponding rotations of the normalized inverse. The first path gives the negative term in (3), the second the positive one. This proves (3).

## 4. Two consequences

For a directed positive interior link $l$ and a face $f$ set
$$
      a_l=\operatorname{Im}W_l/g,\qquad
      F_f=O_{x(f)}\operatorname{Im}U_f/g,\qquad
      J_l=O_l D_l S/g .
$$
Use the extensions for $p,O$ as needed. Scaled derivatives of $a,F$ have globally bounded counting norm per output. On $T\le 2$, both fields have size $\lesssim_*1$, and for either $D'=a_l,F_f$ there are real $\lambda_k$ such that
$$
       X_{k,u}D'=\lambda_k O_k u+\varepsilon_{k,u},
                    \qquad\|\varepsilon\|_2\lesssim_* g.           \tag{4}
$$
Indeed for the link use the unscaled variation
$$
     D_{k,u}W_{yz}=z_{y;k,u}W_{yz}
           +1_{k=l}(O_l u)W_{yz}-W_{yz}z_{z;k,u}.
$$
Replacing $W$ by one at these three places costs $O_*(g)$ in counting norm. Formula (3) now suffices. For a face, each raw derivative at a boundary link has the incidence sign times $O_k u$ up to $O_*(g)$, by the bounded path length. The differentiated base frame costs $O_*(g)$ in scaled derivative norm. Finally, at a link itself,
$$
                 \left|\sum_u X_{k,u}(O_k u)\right|
                                      \lesssim_* g^2 .             \tag{5}
$$
This follows from (3) and the extra $g$ in $X$. Thus using $J$ in a divergence can gain an additional power of $g$ on the diagonal derivative. These identities will be used with a fixed real orthonormal basis of imaginary quaternions and the usual cross product. They do not assume that the law in this moving frame is Gaussian.
