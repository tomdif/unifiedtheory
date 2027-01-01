# Exponential decay of the Wilson three-cylinder residual at strong coupling

1 January 2027 · [Lean audit](data/wilson_phase_transfer_lean_432.txt) · [Exact checks](scripts/check_wilson_cylinder_direct.py) · [Physical criterion](WILSON_MARKED_CUT.md)

**Scope.** Sections 1 and 2 describe the results checked in Lean. Sections 3–7 are a separate analytic argument for the defining half-trace of $SU(2)$. Both estimates apply directly to periodic Haar integrals. Neither covers the growing bare coefficient of the proposed four-dimensional continuum trajectory.

Let $P=2p$ be the even spatial period in physical units, $D$ the positive integer number of ticks per unit and $L=PD$. In this note $Z(t)$ has spatial sides $L$ and time length $t$ **in ticks**. Use one bare coefficient $\beta$ throughout and probability Haar on positive links. Put
$$
 V(P,d)=1-\frac{Z(L+2dD)^2}{Z(L)Z(L+4dD)},\qquad d\in\mathbb N.
$$

## 1. Actual inequalities proved in Lean

For every gauge in the pinned YM interface, every even $L\ge4$, and **all** offsets $d$, [WilsonCylinderDirect](external/yang_mills/ThreeReadings/WilsonCylinderDirect.lean) proves

| Bare coefficient | Bound on $V(P,d)$ | Theorem |
|---|---|---|
| $\lvert\beta\rvert\le1/3700$ | $0.997^{L/2}$ | `cylinder_wide` |
| $\lvert\beta\rvert\le1/5500$ | $0.39^{L/2}$ | `cylinder_fast` |

There is no assumption about a limiting field in these bounds. Here is the proof and its connection to the earlier pressure estimates.

**Multiplication.** For a nonnegative matrix $K$ define $A=K(i,x)K(j,y)$ and $B=K(i,y)K(j,x)$. Write $C_r(K)$ for $|A-B|\le r(A+B)$ for all four indices. Then
$$
 C_r(K),\ C_s(H)\quad\Longrightarrow\quad C_{rs}(KH).
$$
Expand the difference for $KH$ as one half the sum over the two intermediate states of the product of the two differences. The same identity holds with all plus signs. This gives the assertion by multiplication and summation. Putting $x=i,y=j$ and summing gives
$$
 (1-r^n)(\operatorname{Tr}K^n)^2\le(1+r^n)\operatorname{Tr}K^{2n}
 \qquad(n\ge1).
$$
See [WilsonCrossRatio](external/yang_mills/ThreeReadings/WilsonCrossRatio.lean).

**One tick.** Suppose the spatial graph has $E$ links. The $E$ temporal faces have total price between $0$ and $2E$. The two products use exactly the same positive endpoint weights. For each pair of temporal assignments, the two remaining products have ratio at most $\exp(4E|\beta|)$ in either order. The same bound holds after summing. Thus one can take
$$
 r=\frac{\exp(4E|\beta|)-1}{\exp(4E|\beta|)+1}\le 2E|\beta|.
$$
[WilsonCrossPrice](external/yang_mills/ThreeReadings/WilsonCrossPrice.lean) and [WilsonCrossTick](external/yang_mills/ThreeReadings/WilsonCrossTick.lean) do this at every positive quadrature. [WilsonCrossTrace](external/yang_mills/ThreeReadings/WilsonCrossTrace.lean) identifies the complex traces and bounds the log ratio. For $0\le x<1$ use $\log((1+x)/(1-x))\le 2x/(1-x)$. The quadrature limit is taken separately at fixed box and coefficient.

**First rectangle.** Define $\ell(m)$ on spatial side $4m$ and time lengths $2m,4m$ by $2\log Z(2m)-\log Z(4m)$, changing the spatial side of $Z$ accordingly. In [WilsonCrossBox](external/yang_mills/ThreeReadings/WilsonCrossBox.lean), $m=1$ has $E=192$. Thus
$$
 \ell(1)\le\frac{2r^2}{1-r^2},\qquad
 (2+H)(384|\beta|)^2<H\quad\Longrightarrow\quad \ell(1)<H.
$$
For the two rows in the table use $(H,q)=(16/700,0.997),(16/1500,0.39)$ respectively. The elementary upper bound at general $\beta$ is also available directly for $V$ with $E=3L^3$ and $2r^L/(1-r^L)$ in place of the rectangle bound. It becomes ineffective as $L$ increases.

**Enlargement without rounding the rate.** For any certified row $(H,q)$ and any positive $m$ with $\ell(m)<H$, the stronger statement is
$$
 \boxed{V(P,d)\le \exp\!\left(\frac{L\log q}{2m}\right)
                   \quad\text{whenever }L\ge4m.}                 \tag{1}
$$
At fine enough quadrature, put $t=L/2$ and choose $n=m2^j$ with $2n\le t\le4n$. The [box comparison](external/yang_mills/ThreeReadings/WilsonBoxStep.lean) on the actual enlarged spatial side gives $\sum_{i\ne0}(x_i^2)^n\le q^{2^j}$, where $x_i$ are the single-tick eigenvalues divided by a leading eigenvalue. Every term is nonnegative. Thus $|x_i|\le q^{1/(2m)}$ off the leading index. In the same sum at $t$, use this bound on just the $t-n$ extra factors. [WilsonCrossDecay](external/yang_mills/ThreeReadings/WilsonCrossDecay.lean) obtains the upper bound $q^{t/m}$. With $z(u)=\sum_i(x_i^2)^u$ and $a=dD$ one has
$$
 V_{\rm fin}=1-\frac{z(t+a)^2}{z(t)z(t+2a)}
 \le 1-\frac1{z(t)}\le\log z(t)\le z(t)-1 .
$$
Indeed $z(t+a)\ge z(t+2a)\ge1$. All three Haar limits have strictly positive denominators. This proves (1). The earlier inequality for $\ell$ only needed $z(t)$ at the preceding dyadic time. Interpolation here retains the exponent at the actual time.

## 2. Why this cannot by itself prove the physical gap

[WilsonCrossFloor](external/yang_mills/ThreeReadings/WilsonCrossFloor.lean) gives a converse for a simple group with a supplied final record. For each **fixed** tick clock $2m$ and certified threshold $H$, eventually in retained periods and then eventually in meshes,
$$
 \ell(m)\ge H,\qquad (2+H)(384|\beta|)^2\ge H,\qquad |\beta|>1/3700.
$$
The second inequality uses the first statement at $m=1$. The last uses the wide row. The proof uses the [positive physical clock restriction](external/yang_mills/ThreeReadings/WilsonFlexibleFloor.lean) and the diverging mesh denominator. In particular, an exponential rate per tick independent of refinement would produce an unbounded rate in physical units. The desired regime has a positive **finite** physical scale. The [specific bare trajectory](WILSON_RECT_FLOW_AUDIT.md#3-the-scalar-saving-and-the-actual-scale) has $\beta\sim(11/(3\pi^2))\log D$.

## 3. A larger interval for the defining $SU(2)$ action

The following is an analytic proof for review. The coefficient multiplies the scalar part of the plaquette quaternion. The price convention $1-\operatorname{Re}U_f$ gives an additional constant per face, which cancels from all ratios below. Keep the entire gauge-averaged transfer and every sector.

For $0<\beta\le7/40$ put
$$
 \rho=\frac{27}{20},\qquad c=\frac{4\beta}{3\pi},\qquad
 r=\frac{(2+\rho)c}{1-10c},\qquad
 \delta(L,N)=18\pi\beta\rho L^3 r^{N-1}.
$$
Here $r<469/484<1$ since $\pi>157/50$. For every even $L\ge500$ we obtain
$$
 \boxed{V(P,d)\le \tanh^2\!\left(\frac{\delta(L,L/2)}{2}\right)
             \le\frac{\delta(L,L/2)^2}{4}\quad(d\ge0).}             \tag{2}
$$
For a rectangle on the same spatial cube the estimate is
$$
 \boxed{2\log Z(2N)-\log Z(4N)
          \le 2\log\cosh\!\left(\frac{\delta(L,N)}2\right)
          \le \frac{\delta(L,N)^2}{4}.}                           \tag{3}
$$
The case $\beta=0$ is immediate by independence. The constant $500$ is a convenient sufficient side for closing the spatial gauge lines. The argument uses a partly fixed gauge to lower the number of variables interacting with a link. The [single-link estimate](WILSON_CYLINDER_SITE.md) is the only input about a tilted Haar spin. The [exact threshold for the unfixed single-link test](WILSON_BLOCK_DOBRUSHIN.md) concerns a different chain.

## 4. Fixing one link per plaquette except at sparse closing edges

Consider an open time slab of length $N\ge1$ between two fixed spatial fields $x,y$ in the side-$L$ torus. Let $K_N(x,y)$ be the integral kernel with half the spatial action at each boundary. Omit these endpoint factors when estimating the log cross ratio. They cancel. Call the coordinates $t,x_1,x_2,x_3$, with directions numbered $0,1,2,3$. Assign each vertex the entry of the following table at the parity index $a=t+2x_1+4x_2+8x_3$ computed **after reducing each coordinate modulo two**. Index from zero.
$$
       (0,0,2,3,3,1,2,1,1,2,1,3,3,2,0,0).
$$
Mark the outgoing link in that direction. At the upper boundary one may use the table on an extra fictitious slice and then discard all exterior links. The following checks use just 16 vertices and 96 oriented coordinate squares, with the smaller numbered direction taken first.

* The color $k$ at index $a$ is unchanged at $a$ with bit $k$ flipped. Hence the marked lines are disjoint, covering every vertex. A time line runs the whole slab. A spatial line winds once around the slice.
* Each square has exactly one marked edge. If its directions are $i<j$, the count is the indicator that the initial color is $i$ or $j$, plus the indicators of color $j$ after flipping bit $i$ and of color $i$ after flipping bit $j$.

Choose one closing edge on each marked spatial line at times $0,\ldots,N-1$. This includes the **bottom** boundary. The gauge choice will fix all the other links of those lines and every marked time link to identity. Leave the upper spatial lines unrestricted. We can choose the closing edges so **no unmarked link shares plaquettes with two closing edges**.

Indeed choose one of $L$ positions independently on each of these spatial lines. Declare a bad event for any two prescribed positions on distinct lines which share an unmarked neighbor. A candidate position has at most 18 unmarked neighbors. Each of those belongs to at most six plaquettes, leaving at most five other marked candidates. A line participates in at most $90L$ events. Each event has probability $L^{-2}$ and shares variables with at most $h=180L$ others. Put $u=1/(h+1)$. For $L\ge500$,
$$
 L^{-2}\le (e(h+1))^{-1}\le u(1-u)^h .
$$
For completeness, condition on avoidance of any set of other events. Inductively each such conditional probability of a bad event is at most $u$. In the conditional numerator drop the restrictions from its neighbors, using independence from all the non-neighbors. In the denominator the conditional probability of avoiding the at most $h$ neighbors given avoidance of the others is at least $(1-u)^h$ by the induction hypothesis and the chain rule. The empty conditioning starts the induction. The chain rule now gives a positive probability of avoiding all events.

First use separate gauge invariance of $K_N$ at its lower boundary. A change of spatial gauge at time zero is absorbed by a Haar change of the temporal links leaving that boundary. The bottom spatial action is unchanged. Thus we may replace **each** input $x$ by a representative having identity on its marked spatial lines except at the chosen closing edges. Rotate along the path left by deleting the closing edge. This representative depends only on $x$. Time-line roots lie off those spatial lines. The same closing positions are used for all inputs.

Next, with those bottom representatives fixed, condition on the values of the free links to be fixed. Rotate the vertices of each resulting tree starting from a root, so these links become identity. Each remaining free link is multiplied on the left and right by fixed group elements, preserving its Haar measure. Interior spatial trees touch neither boundary. On each time tree use its bottom vertex as root with identity rotation. The bottom field stays $x$, and the top becomes $y^g$ for rotations $g$ given by products of the conditioned links. All actions are preserved, including spatial boundary terms. Thus the original kernel is an average of gauge-fixed kernels $k_N(x,y^g)$ with a common mixing law independent of the endpoint fields. The conditioned interior spatial links contribute only normalized Haar factors. If
$$
 k_N(x,y)k_N(x',y')\le e^\delta k_N(x,y')k_N(x',y)
$$
holds uniformly, insert $y^g,(y')^{g'}$ and integrate **independently** over $g,g'$. This gives the same inequality for $K_N$. No equality between individual pinned boundary laws is required.

## 5. The influence of changing the bottom boundary

In the fixed gauge compare slab laws with lower representatives $x,x'$ and the same upper field $y$. Each free link, given all others, has density proportional to $e^{h\cdot U}$ on the unit three-sphere. Each of the at most six incident faces contributes $\beta$ times one unit vector to $h$. By [the one-site proof](WILSON_CYLINDER_SITE.md#1-statement), a change of one other link in one face changes this law by at most $c$ in total variation. Indeed $6\beta\le21/20$ and the change of parameter has norm at most $2\beta$. Count neighbors with multiplicity by faces. The bound holds on the whole admissible range of exterior fields.

We need only a coupling inequality for the free links. Start the two chains from any coupling of the two slab laws and repeatedly choose the same uniform random free link for both, resampling by maximal coupling of their two conditionals. One can draw from the common minimum density with its total mass and otherwise use the two residual densities. Each marginal remains stationary. If $d_e(k)$ is the probability of a disagreement at link $e$ after $k$ steps and $M$ is the number of free links, then
$$
 d_e(k+1)\le(1-1/M)d_e(k)+\frac cM\sum_{f\sim e}d_f(k).
$$
Allow $d_f=1$ for the changed boundary and zero for unchanged fixed links. The empty chain requires no estimate. Take Cesàro averages and a common convergent subsequence of these finitely many numbers. Telescoping gives $d_e\le c\sum_{f\sim e}d_f$ at the limit. Expectations of a function of selected links differ by at most its oscillation times the sum of their limiting disagreement bounds, by the union bound before taking averages.

Write $t(e)$ for the smaller endpoint time. Use weight $w_e=1$ for ordinary unmarked links and $w_e=\rho$ for closing edges. The following bounds count only free or changing links. Each varying bottom link is ordinary or a chosen closing edge.

* An ordinary free link has six faces, each with two other ordinary links and one marked link. At most one of the marked links can be a closing edge, including on the lower boundary.
* A closing edge has at most 18 ordinary neighbors. No other marked edge is in any of its faces.
* An ordinary spatial link can meet an earlier link only in its single backward temporal face. A temporal link has no neighbor of earlier initial time. A closing edge is spatial.

The normalized neighbor weight $\sum_{f\sim e}w_f/w_e$ is therefore at most $12+\rho$ for an ordinary link and $18/\rho$ for a closing edge. The contribution from earlier neighbors is at most $2+\rho$ and $3/\rho$ respectively. Including those earlier neighbors at their earlier time gives
$$
 c\sum_{f\sim e}w_f r^{t(f)}\le
 c[12+\rho+(2+\rho)(r^{-1}-1)] w_e r^{t(e)}=w_e r^{t(e)} .         \tag{4}
$$
Here $18/\rho\le12+\rho$, $3/\rho\le2+\rho$, and $c(12+\rho)<1$. The boundary values are bounded by the right hand side. Subtract this supersolution from the disagreement inequalities. A positive maximum of $(d_e-w_e r^{t(e)})/w_e$ would be bounded by $c(12+\rho)$ times itself, a contradiction. Consequently $d_e\le w_e r^{t(e)}$ throughout.

Move one upper spatial link at a time along a unit-speed great circle arc of length at most $\pi$. Only its one backward temporal plaquette contributes to the derivative of the log kernel after the spatial boundary terms cancel. Differentiation under the finite compact integral gives the expectation of the derivative of the log weight. Its absolute value is at most $\beta$ since quaternion multiplication by unit quaternions and inversion are orthogonal. Its other three links start at time $N-1$. The difference of the derivatives for the two bottom representatives is at most $2\beta\cdot 3\rho r^{N-1}$ by the coupling bound. If $N=1$, this includes the possible difference on a fixed bottom link. Integrating over the $3L^3$ arcs yields
$$
 \left|\log\frac{k_N(x,y) k_N(x',y')}{k_N(x,y') k_N(x',y)}\right|
       \le18\pi\beta\rho L^3 r^{N-1}.
$$
This estimate holds for any two lower representatives and all upper fields, as needed for the averaging in §4.

## 6. From a slab estimate to the original periodic partitions

Let $A=K_N$ denote the original symmetric kernel, including its endpoint factors. Fixing two lower fields, the ratio of the two positive rows as a function of the upper field has minimum $u>0$ and maximum $v$ with $v/u\le e^\delta$. Normalize the square of the second row to a probability density. If $R$ is the ratio and $a$ its mean under this density, then
$$
 \mathbb E R^2\le (u+v)a-uv
       \le\frac{(u+v)^2}{4uv}a^2.
$$
The first step integrates $(R-u)(R-v)\le0$. The second is a square. Thus the squared inner product of the two unit rows is at least $4uv/(u+v)^2\ge1/\cosh^2(\delta/2)$. Average against the two independent row squared norms normalized by $\operatorname{Tr}A^2$. Symmetry and kernel composition give
$$
 \frac{Z(4N)}{Z(2N)^2}=\frac{\operatorname{Tr}A^4}{(\operatorname{Tr}A^2)^2}
 \ge\frac1{\cosh^2(\delta/2)} .
$$
This proves (3) using $\log\cosh x\le x^2/2$ for $x\ge0$, by integration of $\tanh x\le x$.

For (2) take $N=L/2$. The real symmetric one-step transfer is Hilbert–Schmidt on compact link space. Write $\lambda_i$ for its eigenvalues and $p_i=\lambda_i^L/Z(L)$, numbering a largest-modulus eigenvalue first. At $d>0$ set $u_i=|\lambda_i/\lambda_0|^{2dD}$. Then
$$
 1-V(P,d)=\frac{(\sum_i p_i u_i)^2}{\sum_i p_i u_i^2}
 \ge\sum_i p_i u_i\ge p_0\ge\sum_i p_i^2=\frac{Z(2L)}{Z(L)^2}.
$$
Here $0\le u_i\le1$ and $u_0=1$. All traces used are absolutely summable. For $d=0$ the residual vanishes. This proves (2). No positivity of individual eigenvalues was used.

## 7. A terminal estimate at a coarse scale

For the short time $n=2048$ ticks, spatial side $2n$ and slab length $n/2$, (3) gives
$$
 2\log Z(n)-\log Z(2n)<1/40000\quad(0\le\beta\le 7/40).
$$
Indeed substituting $c\le35/471$, $r\le469/484$ and $\pi<22/7$ gives $\delta<1/100$. The [finite check](scripts/check_wilson_cylinder_direct.py) verifies the coloring, local lemma constants and these rational inequalities, using $\pi/4=\arctan(1/2)+\arctan(1/3)$ and alternating series. [Recorded output](data/wilson_cylinder_direct.json) covers these arithmetic checks only.

For example, in the [blocking comparison](WILSON_RECT_FLOW_AUDIT.md#1-a-flexible-clock-and-a-summable-comparison), take the original short time $n=2048\cdot2^J$, with $n\le KD$ for a fixed $K$. Suppose the terminal model is an ordinary $SU(2)$ Wilson law in the interval above, with the common volume term canceled. If the short minus long averaged residuals at the intervening scales $s_j=n/2^j$ obey $\int_0^1 d_j(v)\,dv\le s_j^{-5}$, the original rectangular loss is bounded above by
$$
 \frac1{40000}+16\sum_{j=1}^J s_j^{-1}
 \le\frac1{40000}+\frac{32}{2048}
 =\frac{313}{20000}<\frac{16}{700}.
$$
Thus the coarse endpoint can tolerate an explicit nonzero total error using the formal wide row. The missing part is a construction and estimate of the intervening blockings at the growing original coupling. [Partly weakened rows](WILSON_CYLINDER_REPEATS.md) give another comparison that keeps most of the original action. Arbitrary transformations need not obey the displayed residual bound.
