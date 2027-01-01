# A Gaussian lower bound for the Wilson plaquette covariance

[Two tori](WILSON_ORIENTATION_CURVATURE.md#2-summable-differences-on-two-tori) · [Marked moments](WILSON_MARKED_RECTANGLES.md) · [Scalar saturation](WILSON_SCALAR_SATURATION.md)

The conditional fluctuations in fixed boxes give a lower bound for the full plaquette covariance, including signed combinations of orientations. The proof keeps the boundary fixed during each conditional integration. Averaging the positions of the boxes makes the covariance comparison uniform in deterministic weights.

## 1. Statement

Take $b,n\to\infty$, $4\mid n$, $V=n^4$. On $\mathbb Z^4/\Lambda$ use either
$\Lambda_0=n\mathbb Z^4$ or $\Lambda_1$ obtained by replacing the two periods in directions $i,j$ by $(n/2)(e_i+e_j)$ and $n(e_i-e_j)$. In each case use the Wilson probability law
$$
        Z_\Lambda^{-1}\exp\!\left[-b\sum_f X_f\right]dU,\qquad
        X_f=1-W_f,\qquad W_f=\tfrac12\operatorname{Tr}U_f
$$
for $SU(2)$ with product probability Haar. Each elementary face appears once, based at its lower corner. Complex variance means $\mathbb E|Y-\mathbb E Y|^2$.

Write $P_\Lambda$ for the orthogonal projection of real face cochains onto the image of the ordinary lattice curl $d$ from link cochains, with counting inner products. Extend it complex linearly. For any deterministic complex face weights $w$ let $W=\operatorname{diag}(w_f)$. We prove, uniformly in $w$,
$$
 \boxed{\displaystyle
 b^2\operatorname{Var}_\Lambda\!\left(\sum_f w_f W_f\right)
 \ \ge\ \frac32\operatorname{Tr}(P_\Lambda W P_\Lambda W^*)
                -o(1)\sum_f |w_f|^2 .}                             \tag{1}
$$
Equivalently, $b^2$ times the covariance matrix is bounded below by the entrywise square of $P_\Lambda$ times $3/2$, up to an error tending to zero in the lower bound on unit vectors. There is no growth relation between $b$ and $n$ in (1).

In particular, take distinct $i,j,k$ and $D(x)=W_{ik}(x)-W_{jk}(x)$. Let $W$ on the six orientations have entries $+1$ at $ik$, $-1$ at $jk$ and zero elsewhere. Let $P$ on $\mathbb Z^4$ project onto the closure of curls. With $dp$ denoting normalized Lebesgue measure on $[-\pi,\pi]^4$,
$$
 \boxed{\displaystyle
 \liminf\frac{b^2}{V}\operatorname{Var}_\Lambda\!\left(\sum_x D(x)\right)
 \ \ge\ \mathcal G_D
 :=\frac32\int\operatorname{tr}\big[(P(p)W P(p))^2\big]\,dp .}    \tag{2}
$$
Here $\operatorname{tr}$ is over six orientations. Thus the integral is the infinite-lattice trace per site. Each torus in (1)–(2) is normalized by its own partition. If the integral on $\Lambda_1$ is divided by $Z_0$ instead, the lower bound in (2) becomes $z\mathcal G_D$ when $Z_1/Z_0\to z>0$. Indeed exchange of $i,j$ preserves either lattice and changes the sign of the sum, so its mean is exactly zero. In general the same conversion applies to a squared deviation centered in the probability law of $\Lambda_1$.

## 2. Boxes and the boundary condition

Fix an integer $L\ge 3$. Use boxes with vertices $\{0,\ldots,L\}^4$. In a box a link is interior when all three coordinates transverse to it are strictly between $0$ and $L$. These are exactly the links with at least one strictly interior endpoint. A face containing such a link belongs to that box and has both transverse coordinates strictly interior. It cannot involve interior links of any other box in a packing by boxes with disjoint interiors.

Take a fundamental parallelepiped for the displayed generators of $\Lambda$ and pack the translates of the box on an $L\mathbb Z^4$ grid whose closed boxes lie strictly inside it. For fixed $L$ and $n$ large all boxes embed. If $M$ is their number,
$$
             M L^4=V-O(Ln^3).
$$
Indeed every uncovered point is within $O(L)$ of the boundary of this parallelepiped of fixed shape. A common translation of the packing on the quotient gives the same count. Condition on all links except the interior links of these boxes. All variable faces split into disjoint groups, one per box. The conditional laws are independent, with action in each box $b\sum_{f\subset\text{box}} X_f$ up to terms fixed by the boundary. Consequently the total variance is at least the sum of the expected conditional variances in the boxes.

We first need a gauge in which the **boundary** links of any given box tend to the identity in probability. Under the hypotheses of [Marked moments (2) and (4)](WILSON_MARKED_RECTANGLES.md), bounded $H$, $\log b=O(n)$ and, on $\Lambda_1$, $Z_1/Z_0$ bounded below suffice even for tightness of $\sqrt b\,|1-U_f|$. The following weaker estimate is unconditional. On both quotients placing all $4V$ links in angular caps of radius $b^{-1/2}$ gives
$$
              -\log Z_\Lambda(b)\le C V(1+\log b).
$$
Each cap has Haar mass at least $c b^{-3/2}$ and each price is at most $8/b$. The expectation of the total price decreases with $b$, so
$$
 \frac b2\,\mathbb E_b\sum_f X_f
 \le\log Z_\Lambda(b/2)-\log Z_\Lambda(b)
 \le C V(1+\log b).
$$
Translation invariance for each orientation and nonnegativity give $\mathbb E_b X_f\le C(1+\log b)/b$ for every face. No interchange of orientations on the skew torus is required.

Use the unit quaternion coordinates, so that $|1-U_f|^2=2X_f$. Markov's inequality and a union bound for the fixed box imply that every plaquette chord there is at most $b^{-1/4}$ with probability $1-o_L(1)$, where this error tends to zero as $b\to\infty$ at fixed $L$. Choose a spanning tree of the connected boundary graph, based at the origin, and gauge its links to identity using only boundary links. Each other boundary link becomes a loop product, with chord at most $C_L$ times the largest plaquette chord in the box. To see the bound, compare coordinate paths from the origin to the endpoints of a positive link. Sorting the appended step across the other steps uses finitely many elementary squares in the box. Replacing each edge of a loop by the two coordinate paths telescopes all paths. The chord is bi-invariant, so errors add. The same procedure handles inverse links.

Thus with probability $1-o_L(1)$, the gauged boundary $h$ satisfies $\max_e|1-h_e|\le C_L b^{-1/4}$. This last event is measurable in the conditioned links. The estimate of its probability used the full-box plaquettes, which are **not** further conditioned on. Extending the boundary gauge to interior vertices induces a Haar-preserving change of variables for the conditional box integral. Each box can use its own boundary frame in calculating its variance. We never require all boxes to be good simultaneously.

## 3. The Dirichlet curl and a moving minimum

Hold the gauged boundary links $h$ fixed. For each strictly interior vertex choose the edge entering it from the previous layer in the fourth direction. These form a forest rooted on the lower boundary, with every interior vertex once as a child. Gauge these links to identity by transformations equal to the identity on all boundary vertices. Conditional on the forest links, this multiplies each remaining link on the left and right by fixed group elements. Haar invariance and gauge invariance integrate out the forest links exactly. There remain
$$
           r_L=4L(L-1)^3-(L-1)^4=(3L+1)(L-1)^3
$$
free links in the box.

Let $A_L$ be the real linear curl matrix from these free links to the box faces, with boundary and forest link increments set to zero. It is injective. A curl-free link cochain is a gradient by path independence on the box, as follows from the same square moves used above. Its potential is constant on the connected boundary and then on each rooted tree. Also $\operatorname{im} A_L$ equals the curl image of **all** cochains vanishing on boundary links. Indeed one can subtract a gradient with potential zero on the boundary to eliminate the forest values. Denote the projection onto this image by
$$
                  Q_L=A_L(A_L^* A_L)^{-1}A_L^* .
$$
Rows corresponding to fixed boundary faces are zero.

For boundary $h=\mathbf1$ the unique minimum of the box action after forest gauge is the identity configuration. Flatness gives path independence for the group products by square moves. Boundary and forest links then force all transports from the origin to be trivial. Use the exponential coordinates $U_e=\exp y_e$ for imaginary quaternions $y_e\in\mathbb R^3$ at the free links. If $S_h(y)=\sum_f X_f$ and $F_{h,w}(y)=\sum_f w_f X_f$ in the box, their Hessians at $h=\mathbf1,y=0$ are
$$
       H_0=(A_L^*A_L)\otimes I_3,\qquad
       B_w=(A_L^* W A_L)\otimes I_3,
$$
respectively. In fact $X_f=|1-U_f|^2/2$, and the linear term of the face holonomy is the componentwise curl. Here and in the box calculation $W$ is restricted to box faces and fixed faces can be given zero weight.

Since $H_0>0$, a small fixed coordinate ball has Hessian of $S_h$ uniformly positive for $h$ near the identity. There is a smooth critical point $y_h\to0$ by the implicit function theorem. It is the unique global minimum for such $h$. Compactness and uniqueness at $\mathbf1$ give a uniform positive action gap outside the ball, relative to $S_h(y_h)$, and strict convexity applies inside. In the ball the excess price lies between $c_L|y-y_h|^2$ and $C_L|y-y_h|^2$.

For any sequence of such boundaries tending to identity and $b\to\infty$, the conditional box probability of the ball tends to one. Indeed a ball of radius $b^{-1/2}$ about $y_h$ supplies at least $c_L b^{-3r_L/2}e^{-bS_h(y_h)}$ to the integral, while the exterior has the additional exponential gap. Under the box law further restricted to the coordinate ball, set
$$
                         Y=\sqrt b\,(y-y_h).
$$
Its law tends in all polynomial moments to $N(0,H_0^{-1})$. The Haar Jacobian is smooth and positive near zero. The rescaled excess exponent tends to $Y^*H_0 Y/2$ on each fixed compact, and the quadratic bound gives a dominating Gaussian for all moments. All these assertions are for fixed $L$.

## 4. Removing the linear term

Under this restricted law the expansion is
$$
 b F_{h,w}(y_h+Y/\sqrt b)
   = b F_{h,w}(y_h)+\sqrt b\,DF_{h,w}(y_h)Y
       +\tfrac12 Y^{\mathsf T}B_wY+R_{h,b,w}.
$$
For $\|w\|_2\le1$, $\|R_{h,b,w}\|_2=o_L(1)$ as $h\to\mathbf1$ and $b\to\infty$. The Hessian error at the minimum is $o_L(1)|Y|^2$ and the cubic remainder is at most $C_L b^{-1/2}|Y|^3$. No bound on $\sqrt b\,DF_{h,w}(y_h)$ is needed.

Take distance in complex $L^2$ from the space of all affine functions of $Y$. Its square is a lower bound on variance, and the first two terms disappear exactly. The distance of the quadratic term converges to its distance in the Gaussian law. Indeed the Gram matrix of $1,Y_1,\ldots,Y_{3r_L}$ tends to a nonsingular matrix, and its pairings with the quadratic and the squared norm of the quadratic converge by fourth moments. This is uniform for $\|w\|_2\le1$ by finite dimension. In the centered Gaussian law the centered quadratic is orthogonal to every linear function by parity. Equivalently, a deterministic shift of a Gaussian contributes an additional nonnegative variance of a linear term.

In that limit the three colors of $A_LY$ are independent with covariance $Q_L$. For one color the covariance of two squared components is $2(Q_L)_{fg}^2$ by the Gaussian fourth moment. Hence the limiting squared distance is
$$
            \frac32\sum_{f,g} w_f\overline{w_g}(Q_L)_{fg}^2
                     =\frac32\operatorname{Tr}(Q_L W Q_L W^*).     \tag{3}
$$
The full box variance is at least the restricted variance times the probability of the coordinate ball. The sequential argument above gives uniform convergence of the lower bound over $\max |1-h_e|\le C_L b^{-1/4}$. Otherwise a violating sequence would have $h\to\mathbf1$. On the other boundaries keep the lower bound zero. Since the trace in (3) is at most $\sum_f|w_f|^2$, taking expectations and using §2 gives the expected conditional variance of the weighted half traces, multiplied by $b^2$, at least (3) minus $\varepsilon_L(b)\sum_f|w_f|^2$, where $\varepsilon_L(b)\to0$ for fixed $L$. The use of prices instead of half traces only changes a constant and a sign.

## 5. Passing to the full curl projection

First consider a single box and the periodic cube of side $L$. Identify its interior links with periodic links and extend by zero at all omitted links. The Dirichlet curls agree exactly with the periodic curls on the nonboundary faces. They vanish on faces contained in the boundary, including all copies identified in the periodic cube. Thus the trace in (3) for weights constant by orientation equals the corresponding trace on the periodic cube for the projection onto this subspace. The rank lost is at most the number of omitted links,
$$
                  4L^4-4L(L-1)^3=O(L^3).
$$
In particular, for fixed orientation weights the difference of traces divided by $L^4$ tends to zero by the inequality below.

For (1) compare directly on the ambient torus. For a given translated packing let $Q$ be the direct sum of its box projections on variable faces, extended by zero to all other faces. The range lies in the range of $P_\Lambda$ by extending the interior link cochains by zero. As the variable faces are disjoint, the sum of (3) is $\frac32\operatorname{Tr}(QWQW^*)$. Put $P'=P_\Lambda$ and $R=P'-Q$. This is an orthogonal projection of rank at most
$$
      4V-4M L(L-1)^3\le C V(1/L+L/n).
$$
The bound counts the omitted links **before** eliminating the forest, since eliminating it does not change the curl image. For any diagonal $W$,
$$
 \begin{aligned}
   0\le\operatorname{Tr}(P'WP'W^*)-\operatorname{Tr}(QWQW^*)
      &=\operatorname{Tr}(RWP'W^*)+\operatorname{Tr}(QWRW^*)\\
      &\le 2\sum_f |w_f|^2 R_{ff}.                              \tag{4}
 \end{aligned}
$$
Both terms are nonnegative by positivity, and the upper bound uses $P',Q\le I$ and cyclicity.

Average the variance inequality over all $V$ translations of the packing, keeping $w$ fixed. The average of $R_{ff}$ at a fixed face is the sum of the diagonal entries in that orientation divided by $V$, at most $\operatorname{rank}(R)/V$. The total box error is at most $\varepsilon_L(b)\|w\|_2^2$ for each translation. This proves (1) with error coefficient bounded by
$$
                         \varepsilon_L(b)+C(1/L+L/n)
$$
for each fixed $L$ and all sufficiently large $n$. First send $b,n\to\infty$, then $L\to\infty$. No rate uniform in $L$ is being used.

## 6. The orientation constant

At a character $p$ put $q_a=e^{ip_a}-1$ and $A(p)v=q\wedge v$. For $q\ne0$ the curl projection is
$$
    P(p)=\frac{A(p)A(p)^*}{\sum_a|q_a|^2}.
$$
Indeed $A^*A=|q|^2 I-qq^*$ on one-forms. At the zero character set $P(0)=0$. This gives both the periodic projections and the infinite-lattice projection. In the latter case the orthogonal complement of the closure of finite curls is the kernel of $d^*$, which Fourier transformation identifies pointwise almost everywhere. The value at zero is irrelevant in the integral. For weights constant by orientation, division of the torus trace in (1) by $V$ gives the character average of $\operatorname{tr}(P(p)W P(p)W^*)$. Both lattices lie in $(n/2)\mathbb Z^4$, so their character sets contain the full grid of step $4\pi/n$ and split into translates of that grid. The integrand is bounded and continuous except possibly at zero. The grid averages converge to the integral. For real weights cyclicity and $P^2=P$ give (2).

In particular write $s_a=|q_a|^2/|q|^2$ away from zero. The diagonal entry for $ik$ is $s_i+s_k$ and the squared modulus of the off-diagonal entry between $ik$ and $jk$ is $s_i s_j$. Thus
$$
 \mathcal G_D
 =\frac32\int\!\big[(s_i+s_k)^2+(s_j+s_k)^2-2s_i s_j\big]\,dp
 =\frac32\left(1-10\int s_i s_j\,dp\right).
$$
For the last equality use permutation symmetry and $4\int s_i^2+12\int s_i s_j=1$. Since $\int s_i^2>1/16$, this gives $\mathcal G_D>9/16$. For the scalar sum with all six weights one the constant is $9/2$, by rank three at almost every character.

## 7. A uniform denominator for arbitrary weights

The comparison form on the right of (1) obeys
$$
 \frac{3}{64}\sum_f |w_f|^2
 \ \le\ \frac32\operatorname{Tr}(P_\Lambda W P_\Lambda W^*)
 \ \le\ \big(\tfrac34+o(1)\big)\sum_f |w_f|^2.                    \tag{5}
$$
Indeed, for sufficiently large $n$ each ordered pair of perpendicular unit links sharing an endpoint belongs together to exactly one elementary face. The entry of $d^* W d$ indexed by the pair is its weight up to sign. Each face has eight such ordered pairs, all distinct, so
$$
        8\sum_f|w_f|^2\le\|d^* W d\|_{\mathrm{HS}}^2
          =\|d^*P_\Lambda W P_\Lambda d\|_{\mathrm{HS}}^2
          \le 4^4\|P_\Lambda W P_\Lambda\|_{\mathrm{HS}}^2.
$$
Here $\|d\|\le4$ by the curl symbol in §6 and the final squared Hilbert–Schmidt norm equals the trace in (5). For the upper bound drop the last projection inside this norm and use $(P_\Lambda)_{ff}\to1/2$ uniformly by the six Riemann sums in §6 and symmetry of the limiting integral. On the ordinary cube the diagonal is exactly $(1-1/V)/2$ by translation, orientation symmetry and the rank $3(V-1)$. Thus (1) gives $b^2\operatorname{Var}_\Lambda(\sum_f w_f W_f)\ge(3/64-o(1))\|w\|_2^2$, even when the support and weights vary with the cutoff.

This lower bound accounts for fluctuations available inside finite boxes. It permits additional collective variance. The [signed transfer argument](WILSON_PLAQUETTE_LIMIT.md) rules out additional leading variance under the pressure and susceptibility hypotheses there.
