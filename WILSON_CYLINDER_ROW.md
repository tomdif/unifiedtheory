# A repeated row and a signed three-cylinder comparison

1 January 2027 · Analytic proof for review · [Local face interpolation](WILSON_CYLINDER_UPSTREAM.md) · [Three-cylinder criterion](WILSON_MARKED_CUT.md#test-2-three-cylinders-at-one-spatial-volume) · [Repeated steps for absolute traces](WILSON_REPEATED_STEPS.md) · [Convolution order](WILSON_FACE_LAPLACE_ORDER.md)

**Result.** One signed integral of three ordinary mean plaquette prices gives the exact cylinder log ratio. A second choice of the clocks uses just two, three and four marked rows and bounds the same ratio from above. All time graphs are rings throughout. The number of distinct face changes is linear in the spatial volume. The response interval can be taken to have length $O(\log(2+b))$ even at unbounded bare coefficient $b$. Section 5 removes one entire orientation at full strength and a short interval of the remaining two orientations with an explicit error.

The comparison keeps the cancellation of a common multiplicity in the three-cylinder criterion. It uses the same positive transfer idea as the earlier repeated-step calculation, with a different combination of powers. The missing estimate is on the **signed mean difference over the remaining coefficient interval**. No physical mass gap is inferred here.

## 1. Two choices of clocks

Use the four-dimensional periodic $SU(2)$ Wilson measure on positive links with probability Haar, half-trace price $p_f=1-\operatorname{Re}U_f$ in quaternion notation, and factors $\exp(-b p_f)$ with $b>0$. Keep all sectors. Fix the coefficient, physical period $P$ a positive multiple of four, and mesh denominator $D$ from one measurement pair. Keep spatial sides $L=PD$ ticks and write $Z(t)$ for the ordinary partition at **$t$ time ticks**. Put
$$
 \mathscr D_d=\log Z(L)-2\log Z(L+2dD)+\log Z(L+4dD),\qquad
 V_d=1-e^{-\mathscr D_d}.
$$
Choose a positive integer $d$ such that $s=2dD$ divides $L$ and $q=L/s\ge2$. The three rings have $j=q,q+1,q+2$ consecutive blocks, each of length $s$. Thus $s$ is the number of ticks between marked temporal rows, and $j$ counts the rows.

| Offset $d$ | Spacing $s$ in ticks | Repeat counts $j$ | Time lengths in physical units |
|---|---:|---:|---|
| $1$ | $2D$ | $P/2,P/2+1,P/2+2$ | $P,P+2,P+4$ |
| $P/4$ | $L/2$ | $2,3,4$ | $P,3P/2,2P$ |

For every allowed $d$, $0\le V_1\le V_d\le\mathscr D_d$. Indeed the positive transfer below gives convexity of $\log Z$ on the clock by Hölder on the eigenvalues, extending to all real times at least two by spectral powers. For $f=\log Z$, the function $f(L)-2f(L+h)+f(L+2h)$ increases with $h$ by monotonicity of the slopes. Equivalently, for integer offsets use the [offset proof](external/yang_mills/ThreeReadings/WilsonCylinderOffsets.lean).

On each ring modify only the temporal plaquettes of the ticks starting at $0,s,\ldots,(j-1)s$. Each such row has $3L^3$ faces indexed by spatial edges. Give corresponding faces on all marked rows a common coefficient $u_e$, initially zero, ultimately $b$. Every other term stays at $b$, including spatial plaquettes next to the marked rows. All links are integrated even when a plaquette coefficient vanishes.

Choose a spanning tree of the spatial slice. Activate its edges first. In any order activate the other $M=2L^3+1$ edges one at a time. At change $i$ take the active coefficient through $0\le u\le b$, keeping every other edge coefficient fixed. Write $m_{j,i}(u)$ for the expected price of the varied face on **one** of the $j$ marked rows. By periodicity it is the same on every marked row. Then
$$
 \boxed{\displaystyle
 \mathscr D_d=\sum_{i=1}^{M}\int_0^b
   [-q\,m_{q,i}(u)+2(q+1)m_{q+1,i}(u)-(q+2)m_{q+2,i}(u)]\,du .}    \tag{1}
$$
The three means are evaluated on the three rings in the table, with the same partial row and coefficient at a given change. The path need not be optimized. One can average over choices after forming the signed sum.

## 2. Positivity and the trace identity

Let $X$ be a spatial slice with product Haar, $a(X)=\exp[-b\sum_{f\ {\rm spatial}}p_f(X)/2]$ and $\Pi$ the orthogonal projection obtained by averaging the spatial vertex gauges. Write $C_u$ for convolution on one unit quaternion with kernel $e^{-u(1-x\cdot y)}$ against probability Haar. The one-step operator for the marked row is
$$
 S_{\boldsymbol u}=a\,\Pi\Big(\bigotimes_e C_{u_e}\Big)\Pi\,a,\qquad
 T=S_{(b,\ldots,b)} .
$$
In the temporal plaquette between two slices the time links act as the vertex gauges on the upper slice. Integrating them supplies one projection. Each convolution commutes with left and right translations, and $a$ commutes with the gauges, so the other projection changes nothing. Both kernels are continuous and strictly positive. Each $C_u$ is positive semidefinite by the power series of $e^{u x\cdot y}$ as a sum of Gram kernels. Hence the products and the compressed and sandwiched operators above are positive semidefinite as well.

Define
$$
 U_{\boldsymbol u}=T^{(s-1)/2} S_{\boldsymbol u} T^{(s-1)/2},
 \qquad F_j(\boldsymbol u)=\log\operatorname{Tr}U_{\boldsymbol u}^{\,j}.
$$
Each $U_{\boldsymbol u}$ is positive semidefinite and Hilbert–Schmidt. Since $j\ge2$ the powers are trace class. The fractional powers are just spectral calculus in the proof. They combine in the trace to give
$$
 \operatorname{Tr}U_{\boldsymbol u}^{\,j}
       =\operatorname{Tr}\big[(S_{\boldsymbol u}T^{s-1})^j\big],
$$
an integral of positive kernels for the integer ring just defined. Cyclicity uses at least two Hilbert–Schmidt factors. There is no need to commute $S_{\boldsymbol u}$ through $T$, or to assume a pointwise nonnegative kernel for $T^{1/2}$.

Use the combination
$$
  \Delta(\boldsymbol u)=F_q(\boldsymbol u)-2F_{q+1}(\boldsymbol u)+F_{q+2}(\boldsymbol u).
$$
It is nonnegative by Cauchy–Schwarz on the eigenvalues. It is unchanged by multiplying the three traces by $A B^j$ with $A,B>0$. In particular it vanishes for any positive scalar times a finite-rank orthogonal projector of nonzero rank, even if the rank is large. At the empty row $S_{\boldsymbol 0}=a\otimes a$ in rank-one notation. Thus $U_{\boldsymbol 0}$ is rank one, nonzero by the trace integral, and $\Delta(\boldsymbol 0)=0$. At the full row $U=T^s$, giving $\Delta=\mathscr D_d$.

For a forest of active spatial edges in the marked row, hold the two adjacent spatial arrays fixed. Each active face uses the time connectors at its two endpoint vertices. Integrating the connector at a leaf gives the scalar
$$
             w(u)=\int e^{-u(1-\operatorname{Re}x)}\,dx
$$
for that face, independent of all remaining variables. Iteration gives $S_{\boldsymbol u}=(\prod_e w(u_e))S_{\boldsymbol 0}$ until the first cycle. Consequently the tree contributes zero to (1). At a single subsequent change, differentiation of the compact positive integral gives $\partial_u F_j=-j\,m_{j,i}$. This proves (1).

## 3. A uniform oscillation bound at all coefficients

Put $\mu(u)=-w'(u)/w(u)$. For every partial row in (1),
$$
 \boxed{\displaystyle 0\le m_{j,i}(u)\le\mu(u)
                     \le\min(1,3/(2u))\qquad(u>0).}               \tag{2}
$$
At $u=0$ use $\mu(0)=1$. The first inequality is immediate. The second follows from positive semidefinite order on the **normalized** convolution for each repeat count separately.

Here are details of the one-link order. Put
$$
 I_n(u)=\sum_{k\ge0}\frac{(u/2)^{2k+n}}{k!(k+n)!}.
$$
On the restrictions of harmonic homogeneous polynomials of degree $l$ on $\mathbb R^4$, the eigenvalue of $C_u/w(u)$ is
$$
                   r_l(u)=I_{l+1}(u)/I_1(u).
$$
Indeed, for $G$ a standard four-dimensional real Gaussian and $H_l$ harmonic homogeneous, completing the square and using the spherical mean value identity gives
$\mathbb E H_l(G)e^{t x\cdot G}=t^l H_l(x)e^{t^2/2}$ at $|x|=1$. Compare powers of $t$ and use $\mathbb E|G|^{2(l+k)}=2^{l+k}(l+k+1)!$ and uniform independent direction. Thus convolution with $e^{u x\cdot y}$ has eigenvalue $2 I_{l+1}(u)/u$, including the constant case. These spaces span a dense subspace by polynomial approximation and harmonic decomposition. The latter follows inductively by applying the Laplacian to $|x|^{2a}H_l(x)$, which yields $4a(l+a+1)|x|^{2a-2}H_l(x)$.

The consecutive ratio $I_{n+1}/I_n$ is the derivative of $\log(u^{-n}I_n(u))$ by the series. Expanding the exponential and integrating the beta integrals shows $u^{-n}I_n(u)$ is a positive constant times $\int_{-1}^1 e^{ux}(1-x^2)^{n-1/2}dx$. The ratio is the tilted mean of $x$ and its derivative the variance. Thus each $r_l$, a product of consecutive ratios, increases from its value at zero and $r_l(u)\le r_1(u)$ for $l\ge1$. This proves $C_u/w(u)$ is nondecreasing in positive semidefinite order. The formula $\mu=1-r_1$ gives $\mu\le1$. Finally the coordinate density of $x$ on the unit three-sphere gives
$$
 u^{3/2}w(u)=\frac2\pi\int_0^{2u} e^{-y}\sqrt{y(2-y/u)}\,dy.
$$
This increases with $u$, giving $\mu(u)\le3/(2u)$, and shows $w(u)\asymp(1+u)^{-3/2}$.

Tensoring, projecting and sandwiching preserve the order when one factor varies. Thus $U_{\boldsymbol u}/w(u)$ is nondecreasing for this change. Its ordered eigenvalues are nondecreasing by min-max, so the derivative of $F_j-j\log w(u)$ is nonnegative. This proves (2). No operator monotonicity of the map $U\mapsto U^j$ is used.

An equivalent version uses just on/off changes. In the $j$-row ring at the start of change $i$ put
$$
 C_{j,i}=\mathbb E_{j,i,0}\prod_{\nu=1}^j e^{-b p_{i,\nu}},
$$
where $p_{i,\nu}$ is the price at the selected location on row $\nu$. Then
$$
 w(b)^j\le C_{j,i}\le1,\qquad
 \mathscr D_d=\sum_i \log\frac{C_{q,i}C_{q+2,i}}{C_{q+1,i}^2}.      \tag{3}
$$
Indeed $C_{j,i}$ is the ratio of the two trace integrals, and integration of (2) gives the bounds. These are estimates on integrated observables in the partially switched laws. An individual configuration can have a much smaller product.

For the signed formulation use the coordinate $\tau=-\log w(u)$ with $0\le\tau\le B_b=-\log w(b)$ and $d\tau=\mu(u)\,du$. Let $f_{j,i}(\tau)=m_{j,i}(u)/\mu(u)$ and
$$
 X_i(\tau)= f_{q+1,i}(\tau)-
           \frac{q f_{q,i}(\tau)+(q+2) f_{q+2,i}(\tau)}{2(q+1)}.
$$
The weights on the two outer values sum to one. Thus $|X_i|\le\max_j f_{j,i}-\min_j f_{j,i}\le1$ over these three counts, and
$$
 \boxed{\displaystyle
 V_1\le \mathscr D_d=2(q+1)\sum_{i=1}^{M}\int_0^{B_b} X_i(\tau)\,d\tau .}    \tag{4}
$$
In particular any one switch, or its contribution on a subinterval of width $\delta$ in $\tau$, costs in absolute value at most $2(q+1)B_b$ or $2(q+1)\delta$ respectively. This remains true with arbitrary nonnegative coefficients on the other marked faces, in common across all marked rows. The sign of an individual summand has not been assumed. The width $B_b$ is $\tfrac32\log b+O(1)$ at large $b$.

### 3.1. A lower bound for the same means by local rotations

The upper bound in (2) can be paired with a lower bound uniform in the repeat count, even with spatially inhomogeneous coefficients in $[0,b]$ on the marked rows. Put
$$
 a_b=\sqrt{1+(7/(16b))^2}-7/(16b),\qquad
 l_b(u)=1-\sqrt{\frac{a_b(17b/7+u)}{3+a_b(17b/7+u)}} .
$$
For the rows under consideration,
$$
                 1-a_b\le l_b(u)\le m_{j,i}(u)\le\mu(u).           \tag{4a}
$$
Hence in (4) the pointwise bound on $|X_i|$ improves to $1-l_b(u)/\mu(u)$. At $u=b\to\infty$ this upper bound tends to $17/24$, since $b(1-a_b)\to7/16$ and $b\mu(b)\to3/2$ by the radial integral. In particular the absolute bound for a complete switch can be reduced to $2(q+1)[B_b-\int_0^b l_b(u)\,du]$.

To prove (4a), condition on all links except the eight incident to a corner of the selected plaquette. Orient them outwards with values $V_i$. The incident plaquettes correspond to the 24 edges of $K_{2,2,2,2}$, one per pair from different axes. Each has real part $T_{ij}=(V_i A_{ij})\cdot V_j$ with fixed unit quaternion $A_{ij}$. The conditional log density is $\mathcal J=\sum b_{ij}T_{ij}$ up to constants, with $0\le b_{ij}\le b$. Write $c_{ij}=\mathbb E T_{ij}$ conditionally and $a_*=\max |c_{ij}|$.

For heights $\lambda_k$ and a unit imaginary $z$, let $D$ differentiate simultaneous left rotations by $\exp(t\lambda_k z)$ on spin $k$. The Haar flows give
$$
 \mathbb E(D\mathcal J)^2=-\mathbb E D^2\mathcal J
        =\sum_{kl} b_{kl}c_{kl}(\lambda_k-\lambda_l)^2 .
$$
Apply $(\mathbb E Df)^2\le\mathbb E f^2\,\mathbb E(D\mathcal J)^2$ with $f=(V_i A_{ij})\cdot(zV_j)$ and sum over three orthonormal imaginary axes. Since $Df=(\lambda_i-\lambda_j)T_{ij}$, at $\lambda_i-\lambda_j=1$ this gives
$$
           3 c_{ij}^2\le (1-c_{ij}^2)\,a_*
                          \sum_{kl}b_{kl}(\lambda_k-\lambda_l)^2 .
$$
The minimum unweighted sum of squared differences at unit difference on one edge is $24/7$. In fact the reciprocal is the squared norm of that edge coordinate restricted to the space of gradients in the 24 edge coordinates. The orthogonal projection onto the gradients has constant diagonal by graph symmetry, with rank seven by connectivity. Taking minimizing heights on an edge realizing $a_*$ gives $a_*^2+7a_*/(8b)\le1$, hence $a_*\le a_b$. For the specified edge take its own minimizing heights. Its coefficient is $u$, so the weighted sum is at most $24b/7-(b-u)=17b/7+u$. Substitution gives $c_{ij}\le1-l_b(u)$. Average over the exterior and use $l_b(b)=1-a_b$. This extends the [star estimate](WILSON_PINNED_SAVING_AUDIT.md#71-two-integration-by-parts-bounds) to these nonuniform rings.

## 4. A single common mean at each repeat count

One can avoid spatially inhomogeneous rows altogether. Vary all $3L^3$ faces on the marked row at once, identically on every repeat. Then the means in each ring agree by spatial symmetry. Write $X$ for the same expression as in §3 for one of these faces. We obtain
$$
               \mathscr D_d=6(q+1)L^3\int_0^{B_b}X(\tau)\,d\tau .    \tag{5}
$$
For a second version, keep all edges in direction one at coefficient $b$ and simultaneously vary the $2L^3$ others. Write $X^{(2)}$ for their common expression and $\Delta_*$ for $\Delta$ at the starting row of this path. Then
$$
               \mathscr D_d=\Delta_*+
                     4(q+1)L^3\int_0^{B_b}X^{(2)}(\tau)\,d\tau .  \tag{6}
$$
In both versions (2) applies to each face separately, by differentiating in a single location repeated on the rows before specializing all the coefficients. These formulas follow from the chain rule. The estimate below also allows the lower integration endpoint in (6) to be moved above zero, changing $\Delta_*$ to the value there.

## 5. Removing one full direction and a weak interval at unbounded $b$

Let $\Delta_v$ be the starting value in (6) when direction one remains at $b$ and directions two and three have common coefficient $v\in[0,b]$. The following estimates hold for arbitrary spatial arrays at the ends of the marked row. They need no earlier trace bound. Put
$$
 \begin{aligned}
  m&=r_1(b),\qquad
  H_k=w(b)^{-1}m^{k-2}\quad(k\ge2),\\
  C_L&=\frac{16}{1-H_L}
         \left(1+\frac{2m}{1-m}+L H_{L/2}\right),\\
  \Gamma_v&=2L^2 H_L+\frac{\mathrm e}{4}v^2 L^3 C_L,\qquad
  \epsilon_v=e^{\Gamma_v}-1.
 \end{aligned}
$$
If $H_L\le1/2$, $4Lv\le1$ and $\epsilon_v\le1$, then
$$
                    \boxed{0\le\Delta_v\le 2\epsilon_v^{\,q}.}        \tag{7}
$$
Here $m$ is the mean real part under a single link tilt.

In particular take $b\asymp\log D$ at fixed $P$ and refine. Then $L^2 H_L\to0$ faster than any inverse power of $L$, $C_L=O(1+b)$ and $\Delta_0\to0$. In fact for every fixed $\epsilon\in(0,1)$ there exists a constant $c_\epsilon>0$ such that
$$
            0\le v\le c_\epsilon L^{-3/2}(1+b)^{-1/2}
           \quad\Longrightarrow\quad \Delta_v\le 2\epsilon^{q}      \tag{8}
$$
on the mesh tail of each fixed period. For $q=P/2$ one may choose any prescribed fixed exponential rate in $P$ for this part of the integral by choosing $\epsilon$ sufficiently small. For the fixed repeat count $q=2$ one may take $v=o(L^{-3/2}(1+b)^{-1/2})$ to make this term vanish in the inner limit.

### 5.1. Conditional one-dimensional rings

At the marked tick, conditional on the lower and upper spatial arrays, the time connectors are spins $z_x\in S^3$. Each temporal half-trace is $z_x\cdot O_{xy}z_y$ for an orthogonal map depending only on the two spatial links, by multiplying quaternions. When just direction one is active these spins form $L^2$ independent rings of length $L$. Along each ring successive fixed rotations of the spin coordinates put all the orthogonal maps on the last edge. Let $K=C_b/w(b)$ have kernel $k$. The power $K^j$ has kernel differing from one by at most $H_j$ for $j\ge2$. Indeed $K$ on the centered subspace has operator norm $m$ by §3. The two outer kernel rows after subtracting their means have squared $L^2$ norm at most $1/w(b)$, since $0\le k\le1/w(b)$ and each row integrates to one. Apply Cauchy–Schwarz to the remaining centered power. Inserting the final twist and integrating gives a normalized ring partition in $[1-H_L,1+H_L]$. The logarithm of their product has absolute value at most $2L^2 H_L$.

For one such twisted ring and deterministic vectors $a_i\in\mathbb R^4$ of lengths at most four, let $Y=\sum_{i=1}^L a_i\cdot z_i$ in the rotated coordinates. Simultaneous negation preserves this law, so $\mathbb E Y=0$. Also
$$
                         \mathbb E Y^2\le L C_L .
$$
To verify the latter, consider two positions of shorter arc distance $k$, $1\le k\le L/2$. Move the twist to the longer arc by a further rotation if necessary. The weights after integrating both arcs are $K^k(x,y)$ and $K^{L-k}(y,Ox)$ in kernel notation. Replace the latter by one, at absolute cost at most $16H_{L/2}$ in the unnormalized product moment. The remaining integral has absolute value at most $16m^k$ by centered contraction. Divide by the ring partition, at least $1-H_L$. At a given site there are at most two other sites at each distance and at most $L-1$ in all. Adding the diagonal bound 16 yields the estimate.

For the growth of the constants, integration by parts with the coordinate density proportional to $e^{bx}\sqrt{1-x^2}$ gives $3m=b\,\mathbb E(1-x^2)\le2b(1-m)$. Therefore $1-m\ge3/(3+2b)$ and
$$
               H_k\le w(b)^{-1}\exp[-3(k-2)/(3+2b)] .
$$
This proves the claims about $H_L$ and $C_L$, with slack also at $H_{L/2}$.

### 5.2. Restoring the other two orientations

The transverse torus of ring indices is bipartite since $L$ is even. Condition on the connectors on its odd vertices. Relative to the direction-one law, after omitting the common constant $e^{-2vL^3}$, the added weight is $e^{v\sum Y}$, one $Y$ as above per even ring. Its fields are sums of four rotated unit vectors, fixed by the odd rings. The even rings are independent before this tilt. Since $|vY|\le4Lv\le1$,
$$
  1\le \mathbb E e^{vY}\le
       1+\tfrac{\mathrm e}2 v^2\mathbb E Y^2
       \le \exp\!\left(\tfrac{\mathrm e}2 v^2 L C_L\right).
$$
Multiply over the $L^2/2$ even rings and remove the conditioning. With $c=w(b)^{L^3}e^{-2vL^3}$ the full marked step thus satisfies
$$
        e^{-\Gamma_v} S_{\boldsymbol0}(X,Y)
         \ \le\ c^{-1}S_{(b,v,v)}(X,Y)
         \ \le\ e^{\Gamma_v} S_{\boldsymbol0}(X,Y).                       \tag{9}
$$
Here $(b,v,v)$ specifies coefficients by orientation and $X,Y$ denote the two spatial arrays. At $v=0$, (9) uses just the twisted rings. This argument extends the [full-direction estimate](WILSON_SEAM_CONTRAST.md#4-leaving-a-complete-direction-at-full-strength) by using the second moment on each ring before restoring the weak directions.

### 5.3. From the row estimate to the clock residual

Write $U=c^{-1}U_{(b,v,v)}$ and $U_0=U_{\boldsymbol0}$. The scalar $c$ cancels from $\Delta_v$. The bound (9) gives
$$
                \|U-U_0\|_{\rm HS}\le\epsilon_v\|U_0\|_{\rm HS}.    \tag{10}
$$
Indeed, on squaring, the two difference kernels of the marked steps are separated by $T^{s-1}$ on either side in the trace. These integer powers have positive kernels, so (9) can be applied under the integral. Moreover $U\succeq U_0$ by normalized convolution order, since $c\le w(b)^{L^3} w(v)^{2L^3}$ by Jensen. The top eigenvalue $\lambda_0$ of $U$ is consequently at least $\|U_0\|_{\rm HS}$.

For clarity, if $\lambda_i$ are the remaining eigenvalues, then $\sum_{i>0}\lambda_i^2\le\|U-U_0\|_{\rm HS}^2$. To see it, expand that squared distance and use $\operatorname{Tr}UU_0\le\lambda_0\|U_0\|_{\rm HS}$ by rank one. It follows that the tail $\sum_{i>0}(\lambda_i/\lambda_0)^j$ is at most $\epsilon_v^j$ for $j\ge2$. In the combination defining $\Delta_v$ the top linear term cancels. Drop the nonpositive middle term in the remaining combination of log sums to obtain (7). This proves (8) by the stated growth bounds, with $4Lv\to0$.

## 6. What remains at physical size

For the exact clocks take $q=P/2$ and choose $\epsilon<e^{-2a}$ for a fixed target $a>0$. With $v$ in (8),
$$
 V_1\le\mathscr D_1
      \le 2\epsilon^{P/2}+
        4(q+1)L^3\int_{-\log w(v)}^{B_b} X^{(2)}(\tau)\,d\tau .      \tag{11}
$$
It suffices to bound the last term by $e^{-EP}$ on cofinal witnesses for each $0<E<a$. For a requested rate $E$ apply this input at an intermediate rate $E<E'<a$ and absorb the first term on large periods. This is a signed integral of one mean at each of three repeat counts. It uses the **same** regulator and bare coefficient as the measurement family. No additional transfer gluing or quadrature approximation is needed for (11). The [physical implication](WILSON_MARKED_CUT.md#test-2-three-cylinders-at-one-spatial-volume) requires the given final record.

Conversely suppose a nonzero support point has mass $m_0$ and the cylinder lower theorem applies. For every $E>m_0$ on the ordered tails,
$$
 e^{-EP}<V_1\le\mathscr D_d.
$$
Thus (4) forces the average of $X_i$ over all switches and the full $\tau$ interval to be greater than $e^{-EP}/[2(q+1)M B_b]$. At any such fixed $P$, an upper bound $o(L^{-3})$ on each **integrated** switch, uniformly in the order, would contradict this lower bound. In (6) at $v=0$ the full-direction contribution vanishes in the inner limit on the logarithmic trajectory, so the same inverse-volume issue remains there.

The argument does not infer that log curvature is monotone in a face coefficient, or that a partial row remains a Wilson transfer after further blocking. The inequalities in (2) control each mean and (7) controls a genuine weak interval at growing bare coupling. They leave open the required cancellation of the three means on the rest of the interval.
