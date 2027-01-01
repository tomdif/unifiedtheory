# A direct estimate of the mean Wilson plaquette price

[Local box geometry](WILSON_SCALAR_SATURATION.md#7-a-quantitative-version-for-growing-boxes) · [Local Gaussian fields](WILSON_LOCAL_GAUSSIAN.md) · [Sparse links](WILSON_SPARSE_LINKS.md) · [Finite checks](scripts/wilson_mean_direct.py) · [Record](data/wilson_mean_direct.json)

The argument below uses only the finite lattice integral. It gives a quantitative mean at weak coupling without a prescribed recursion, an infinite-volume free energy formula or any reference-pressure hypothesis. We include the box and chart estimates in full. Section 6 separately sharpens the error by counting links on the interfaces.

## 1. Main estimate

Use the ordinary periodic four-cube of integer side $n$, with $V=n^4$ sites. Each positive link has probability Haar on $SU(2)$. Include every elementary face once, and put
$$
 S=\sum_f (1-W_f),\qquad W_f=\tfrac12\operatorname{Tr}U_f,\qquad
 Z(t)=\int e^{-tS}\,dU,\qquad f(t)=V^{-1}\log Z(t).
$$
For $b$ sufficiently large and $n\ge b$ take
$$
 \ell=\lfloor(b/2)^{1/29}\rfloor,\quad m=\lfloor n/\ell\rfloor,
 \quad N=m^4,\quad d_\ell=(3\ell+1)(\ell-1)^3 .
$$
Keep these parameters fixed throughout $b/2\le t\le2b$. We prove, with absolute constants,
$$
 \left| f(t)-\frac NV\log G_\ell(t)\right|
                    \le C\frac{\log b}{\ell},                     \tag{1}
$$
where $G_\ell$ is the zero-boundary Gaussian integral defined below. It is a fixed positive constant times $t^{-3d_\ell/2}$ for this whole comparison. Ordinary convex secants alone give
$$
 \left|\frac bV\mathbb E_b S-\frac92\right|
                \le C\sqrt{\frac{\log b}{\ell}} .                 \tag{2}
$$
By retaining the conditional fluctuations in the same boxes we obtain
$$
 \boxed{\displaystyle
 \left|\frac bV\mathbb E_b S-\frac92\right|
                       \le C\frac{\log b}{\ell}.}                 \tag{3}
$$
In particular $b\mathbb E_b(1-W_f)$ tends to $3/4$ on every face by translation and axis symmetry. The variance comparison used in (3) is one-sided. These estimates do not give a pointwise upper bound on the susceptibility.

## 2. One packing and its free coordinates

Use the $N$ closed boxes of $\ell$ steps per direction, vertices in $\{0,\ldots,\ell\}^4$ translated by multiples of $\ell$ from $0$ to $(m-1)\ell$ in each coordinate. Reduce the endpoints modulo $n$. Each box embeds and boxes meet at most along their boundaries. Uncovered strips may have positive width.

A link of a box in direction $\mu$ is interior if its three transverse coordinates are strictly between $0$ and $\ell$ in local coordinates. Call all links outside these interior sets fixed, and denote the information in them by $\mathcal B$. A face containing an interior link lies in the same box and touches no other box interior. In fact its two transverse coordinates are strictly interior. Conversely a face in a box with both transverse coordinates strictly interior contains an interior link since $\ell\ge2$. All its other faces lie on the boundary and have only fixed links. A boundary face belongs to at most four boxes, with at most two choices in each transverse direction.

Write $\Phi_B$ for the sum of the prices of **all** faces of box $B$, split as $\Phi_B^{\rm var}+\Phi_B^{\rm fix}$ according as they touch the interior or not. Conditional on $\mathcal B$ the interiors are independent. The price in the conditional law of a single interior can be taken to be $\Phi_B$, since the extra boundary terms are constant. Also $\sum_B\Phi_B\le4S$.

In a box, gauge the incoming fourth-direction link of each strictly interior vertex to identity. These links form a forest of lines rooted on the lower fourth-coordinate boundary, with one parent edge for each strictly interior vertex. The gauge at every boundary vertex is held fixed during this operation. Conditional on the forest links, the remaining interior links undergo predetermined left and right multiplications. Product Haar is preserved, and gauge invariance removes the forest links from the integral, with factor one. Of $4\ell(\ell-1)^3$ interior links there remain
$$
 4\ell(\ell-1)^3-(\ell-1)^4=d_\ell=3\ell^4-8\ell^3+6\ell^2-1
$$
free links. The number of fixed links on the torus is
$$
 4V-4N\ell(\ell-1)^3=O(V/\ell)
$$
because $1-N\ell^4/V=O(\ell/n)$.

For estimates at arbitrary boundary data one may first gauge a shortest-path tree of the boundary graph to identity. This change of boundary data preserves the box integral by the same left and right invariance on the interior variables, applied with an extension of the boundary transformation. Only the single box being integrated is involved. Every boundary vertex can be connected to the origin within the boundary in at most $4\ell$ steps by keeping one extreme coordinate fixed until the others have reached zero. This tree together with the forest has depth at most $5\ell$ and spans the box.

Identify $SU(2)$ with unit quaternions. Its chord distance is invariant on both sides, and $1-W_f=|U_f-1|^2/2$. With the combined tree at identity, every link satisfies
$$
         |U_e-1|\le C\ell^2\max_f|U_f-1| .                         \tag{4}
$$
Indeed close the link by the two tree paths, obtaining a loop of length at most $10\ell+1$. Compare each positive edge with the increasing coordinate paths from the origin to its endpoints, with axes taken in a fixed order. Appending the edge to the first path and moving it into order requires at most $4\ell$ elementary square swaps, each contributing at most the largest face chord. Reverse the comparison for negative edges. The ordered paths cancel consecutively around the loop, proving (4). The additive version on a vector-valued link field $x$ vanishing on the combined tree is $\|x\|_\infty\le C\ell^2\|dx\|_\infty$, with $d$ the signed face sum and $\|\cdot\|_\infty$ the maximum Euclidean length.

Let $D$ be the scalar matrix of $d$ acting on the free links with zero boundary and forest values. It is injective by the additive estimate. Put $B_0=D\otimes I_3$. The Gaussian mass in (1) is
$$
 \begin{aligned}
 G_\ell(t)
  &= (2\pi^2)^{-d_\ell}t^{-3d_\ell/2}
           \int_{\mathbb R^{3d_\ell}}\exp(-\|B_0X\|^2/2)\,dX\\
  &= (2\pi^2)^{-d_\ell}t^{-3d_\ell/2}
     (2\pi)^{3d_\ell/2}\det(D^{\mathsf T}D)^{-3/2}.                 \tag{5}
 \end{aligned}
$$
The determinant need not be evaluated. In particular $G_\ell(t)\ge e^{-C\ell^4\log t}$ by integrating over the product of unit balls, where each signed four-link sum is bounded. Here and below $b$ is sufficiently large.

## 3. A uniform box comparison

For each boundary, use the free variables of §2. In principal exponential coordinates write $U_e=\exp(x_e/\sqrt t)$ for the links, with $x_e$ imaginary, $X$ their free part and the forest entries zero. Let $r$ be the curl of the scaled boundary logs extended by zero. Thus $dx=B_0X+r$. The logarithm can always be taken in the small charts used below. The Haar volume element in a free coordinate is
$$
 \frac{t^{-3/2}}{2\pi^2}
       \left(\frac{\sin(|x_e|/\sqrt t)}{|x_e|/\sqrt t}\right)^2 d^3x_e .
$$
This follows from the angular element $\sin^2\theta\,d\theta\,d\Omega$ on the unit three-sphere of area $2\pi^2$.

On any fixed multiple of the region $\|x\|_\infty\le\ell^{9/2}$, Taylor expansion of four factors on each face gives
$$
 \|\sqrt t\,(U_f-1)_f-(B_0X+r)\|_2
 \le C\ell^2\|x\|_\infty^2/\sqrt t
 \le C\ell^{11}/\sqrt t\le C\ell^{-7/2}.                            \tag{6}
$$
The vectors on the right of the linear approximation are embedded as imaginary quaternions. The factor $\ell^2$ is the square root of the order of the number of faces. We used $t\ge b/2\ge\ell^{29}$. Whenever either norm in the comparison is also $O(\ell^{5/2})$, comparing squared norms gives
$$
 \left|t\Phi_B-\tfrac12\|B_0X+r\|^2\right|\le C/\ell .             \tag{7}
$$
The same error bound holds when each face has an individual multiplier in $[0,1]$ on both sides, by Cauchy–Schwarz. On this chart the absolute log of the product of the squared sinc factors is at most $C\ell^{13}/t$.

**Upper comparison.** At any boundary let $I_B$ be the interior Haar integral with price $\Psi_B=\Phi_B^{\rm var}+\Phi_B^{\rm fix}/8$. Then
$$
                         I_B\le e^{C/\ell}G_\ell(t).               \tag{8}
$$
To prove this, the part with $t\Psi_B>\ell^5$ contributes at most $e^{-\ell^5}$, which is $o(G_\ell(t)/\ell)$ by (5) and $\log t=o(\ell)$. On the remaining part $t\Phi_B\le8\ell^5$. Gauge the boundary tree as well as the forest. From (4) and the angular distance bound by a constant times the chord, all scaled logs have size $O(\ell^{9/2})$. Equations (6) and (7) apply, and the Haar sinc factors are at most one. Drop the nonnegative fixed-face part of the quadratic form and enlarge the free coordinate domain to all of $\mathbb R^{3d_\ell}$. The columns of $B_0$ vanish on fixed-face rows. Thus the linear map on the remaining rows has the same Gram matrix. Translating the Gaussian to its minimum adds only a factor $\exp(-\|r_{\perp}\|^2/2)\le1$, where the restricted shift is projected orthogonally off the range on those rows. This proves (8) also when the small-action part is empty. All forest and boundary choices were made for the integral at the given boundary, with no assumed probability law on it.

**Lower comparison.** Suppose instead that every fixed link in the box has angular distance at most $t^{-1/2}$ from identity in the given frame. Gauge only the forest, leaving the boundary in that frame. Now $\|r\|^2\le C\ell^3$ since there are $O(\ell^3)$ boundary links of scaled log norm at most one and at most six incident faces per link. Restrict the free coordinates to $\|B_0X\|\le6\ell^2$. The additive bound with zero boundary gives $\|X\|_\infty\le C\ell^4$. Thus the region maps injectively to the principal chart and (6)–(7) apply. In the Gaussian of (5), $B_0X$ is standard normal on its $3d_\ell$-dimensional range, so this region has probability at least $1/2$ by the first moment of $\|B_0X\|^2$. Symmetry of the region under $X\mapsto-X$ replaces the exponential of the cross term by its hyperbolic cosine, at least one. Restoring the Haar factors and (7) gives
$$
              \int e^{-t\Phi_B}\,dU_{\rm int}
                          \ge e^{-C\ell^3}G_\ell(t).              \tag{9}
$$

## 4. Pressure bounds and secants

For the upper bound observe that $\sum_B\Psi_B\le S$. Integrating the interiors at fixed exterior links and using (8) gives $Z(t)\le (e^{C/\ell}G_\ell(t))^N$. For the lower bound restrict every fixed link to the cap of angular radius $t^{-1/2}$. This costs at most $C(V/\ell)\log t$ in negative log Haar volume by the density in §3. On the caps, every face with only fixed links has scaled price at most eight, and their number is $O(V/\ell)$ by link incidence. Since $S$ is at most $\sum_B\Phi_B$ plus the price of these fixed faces, (9) gives
$$
       Z(t)\ge e^{-CV(\log t)/\ell-CN\ell^3}G_\ell(t)^N .
$$
This proves (1).

Write $F(t)=(N/V)\log G_\ell(t)=C_{n,\ell}-a\log t$ with $a=3Nd_\ell/(2V)=9/2+O(1/\ell)$. For $0<\eta\le1/2$ convexity of $f$ bounds $-bf'(b)$ between
$$
       \frac{f(b)-f(b(1+\eta))}{\eta}
          \quad\text{and}\quad
       \frac{f(b(1-\eta))-f(b)}{\eta}.
$$
By (1) these are respectively $a\log(1+\eta)/\eta$ and $-a\log(1-\eta)/\eta$, up to $O((\log b)/(\ell\eta))$. Choosing $\eta=\sqrt{(\log b)/\ell}$ proves (2). The same comparison, with the left endpoint $b/2$ fixed, gives
$$
            t\mathbb E_t S/V=-t f'(t)\le C
                 \qquad(3b/4\le t\le5b/4).                       \tag{10}
$$
Indeed $f(b/2)-f(t)$ stays bounded there and $t/(t-b/2)\le3$.

## 5. Using the conditional variance

On the interval of (10) we prove
$$
           t^2 f''(t)=V^{-1}\operatorname{Var}_t(tS)
                                  \ge a-C/\ell.                   \tag{11}
$$
Let $E_B$ be the event $t\Phi_B\le\ell^5$. Call a boundary admissible if some extension satisfies $E_B$. This is measurable by compactness. Gauge the boundary tree and forest as in the upper comparison. For an admissible boundary the scaled boundary logs are well defined and on $E_B$ we have $\|B_0 X+r\|\le2\ell^{5/2}$ by (4) and (6). Hence the orthogonal component $r_\perp$ off the full range of $B_0$ has norm at most $2\ell^{5/2}$. Use the ellipsoid
$$
               \mathcal C=\{X:\|B_0 X+r\|\le4\ell^{5/2}\}.
$$
By the additive bound on the combined tree all its scaled logs have norm at most $C\ell^{9/2}$. It maps injectively to the chart, contains the configurations of $E_B$ in that gauge, and satisfies (7).

On $\mathcal C$ the conditional Wilson law restricted and renormalized there dominates $e^{-C/\ell}$ times the restricted and renormalized Gaussian proportional to $e^{-\|B_0 X+r\|^2/2}$. This follows by bounding the density ratio before and after normalization using (7) and the log sinc estimate. Under the unrestricted Gaussian, $B_0 X+r=G+r_\perp$ with $G$ standard normal on the range. Thus the variance of the half squared norm is $3d_\ell/2$. Leaving $\mathcal C$ requires $\|G\|\ge2\ell^{5/2}$, and $\mathbb E e^{\|G\|^2/4}=2^{3d_\ell/2}$. The discarded moments through order two of $\|G+r_\perp\|^2$ are therefore $O(e^{-c\ell^5})$ by the same exponential bound with a polynomial factor absorbed in the tail. The restricted Gaussian variance differs by at most that order. The standard deviation changes by at most $C/\ell$ upon replacing the quadratic by $t\Phi_B$ in this law. Comparing variances by the infimum over constant centers using the density domination gives
$$
 \operatorname{Var}_t(t\Phi_B\mid\mathcal B)
    \ge \Pr_t(E_B\mid\mathcal B)\left(\frac{3d_\ell}2-C\ell^3\right).
$$
Here we multiplied by the conditional probability of $\mathcal C$, at least that of $E_B$. For inadmissible boundaries the right side is zero.

Conditional independence gives a lower bound on the full variance by summing the expected conditional variances. The boundary-only prices, even if repeated, are constant given $\mathcal B$. Also by (10),
$$
       \sum_B\Pr_t(E_B^c)\le4t\mathbb E_t S/\ell^5
                                         \le CV/\ell^5.
$$
This proves (11). Now $g=f-F$ has $g''\ge-C/(b^2\ell)$ throughout $[3b/4,5b/4]$. Adding $C(t-b)^2/(2b^2\ell)$ makes it convex. By (1) the absolute value of this adjusted function is $O((\log b)/\ell)$. Its two secants from the center to the endpoints imply $|bg'(b)|\le C(\log b)/\ell$, proving (3).

## 6. A separate refinement from the shared walls

The preceding proof charged the cap cost on every fixed link only in the lower bound. Counting the leading power of $t$ on both sides gives
$$
 \left| f(t)-\frac NV\log G_\ell(t)
                      +\frac{3d_\partial}{2V}\log t\right|
            \le C/\ell,\qquad d_\partial=3V+1-Nd_\ell .            \tag{12}
$$
This holds on the full comparison interval $b/2\le t\le2b$. In particular,
$$
       \boxed{\displaystyle
         \left|\frac bV\mathbb E_b S-\frac92\right|\le C/\ell .}  \tag{13}
$$

**Lower bound.** The graph of fixed links has the $V-N(\ell-1)^4$ vertices outside the strictly interior vertex sets. Each interior link has a strictly interior endpoint and every link at such a vertex is interior. The fixed graph is connected. Indeed at least one coordinate of a fixed vertex is outside all the open packing intervals in that coordinate. Keep it fixed and move every other coordinate to zero, then move the retained coordinate to zero. All links on this path are fixed. Gauge a spanning tree of the fixed graph to identity in the full Haar integral. For each fixed assignment of those tree links the other links have only been translated on the left and right. The remaining count of fixed links equals
$$
   4V-4N\ell(\ell-1)^3-\big(V-N(\ell-1)^4-1\big)=d_\partial .
$$
Impose the caps of §4 in this gauge. Their Haar cost factor is at least $(c t^{-3/2})^{d_\partial}$. The fixed-face action and the bound (9) are unchanged, giving
$$
              Z(t)\ge G_\ell(t)^N t^{-3d_\partial/2}e^{-CV/\ell}.
$$

**Upper bound.** Each fixed face occurring in the boxes has been charged at most $4/8$ in $\sum_B\Psi_B$. Thus after (8) we still have at least half the price available on every fixed face. Retain the following disjoint collections on the walls. Choose a normal axis and fix its coordinate to one of $0,\ell,\ldots,(m-1)\ell$. In each of the three remaining coordinates take a translated copy of $\{1,\ldots,\ell-1\}$ inside one of the $m$ packing intervals. This gives $4N$ vertex-disjoint three-dimensional pieces, since each vertex in a piece has precisely one chosen wall coordinate. No condition on the final remainder strips is necessary.

Within each piece choose one of its three axes as a clock. Keep the two types of plaquettes containing the clock direction, with coefficient $t/2$. Conditional on the clock links, each transverse link evolves along an open chain of $\ell-1$ layers. Integrate the last transverse link of each chain and proceed backward. Each step gives a factor
$$
 \int_{SU(2)} e^{-(t/2)(1-\operatorname{Re}U)}\,dU
   =\frac2\pi\int_0^\pi e^{-(t/2)(1-\cos\theta)}
                                    \sin^2\theta\,d\theta
   \le C t^{-3/2},
$$
by Haar invariance and $1-\cos\theta\ge 2\theta^2/\pi^2$. The first layer and clock variables then integrate to one. The number of steps is $2(\ell-2)^2(\ell-1)$ per piece. All retained plaquettes use fixed links alone. Hence
$$
 Z(t)\le\left(e^{C/\ell}G_\ell(t)\right)^N
                   (C t^{-3/2})^J,\qquad J=8N(\ell-2)^2(\ell-1).
$$
The leading count agrees with the lower bound. Indeed
$$
 d_\partial-J
   =3(V-N\ell^4)+1+N(34\ell^2-64\ell+33)
   =O(V/\ell^2).
$$
Here $V-N\ell^4=O(V\ell/n)$ and $n\ge b\ge 2\ell^{29}$. Since $\log t=O(\ell)$, the discrepancy in log weights is at most $CV/\ell$. This proves (12).

Finally the comparison function in (12) is
$$
       F_*(t)=F(t)-\frac{3d_\partial}{2V}\log t
             =C_{n,\ell}-\frac{3(3V+1)}{2V}\log t .
$$
Since $d_\partial/V=O(1/\ell)$, (11) still gives $(f-F_*)''\ge-C/(b^2\ell)$ on $[3b/4,5b/4]$. The same convex correction and secants as in §5 now cost $O(1/\ell)$ by (12). The extra $3/(2V)$ in the coefficient is within that error, proving (13).
