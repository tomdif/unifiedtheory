# A sufficient sum of covariances on six spatial shapes

27 December 2026 (New York) · Conditional proof for review · [Clock variance](WILSON_CLOCK_VARIANCE.md) · [Pressure comparison](WILSON_PRESSURE_DYNAMICS.md) · [Vacuum at one size](WILSON_ONE_CUBE_SEED.md) · [Finite checks](WILSON_THERMAL_SHAPE_TESTS.md) · [Alternative using cubes alone](WILSON_MEAN_CUBE_ENTROPY.md)

## 1. Statement

Use the ordinary isotropic Wilson law and common-coefficient rectangular extraction of [the bulk estimate](WILSON_BULK_TRACE.md#1-normalization-and-main-estimate), including A6, A69–76 and the limiting thermal trace series. Use the field approximation and reconstruction assumptions of [the cube comparison §5](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion) for the physical conclusion. We will only use scalar pressure comparisons in the spatial directions. In particular the individual comparison GBR1186 is unnecessary here.

Take $P_j=5^j P_0$, $j\ge0$, with $P_0$ above the reference. At each sufficiently large $j$, use the following six spatial shapes. All entries are in units of $P_j$.

| Spatial sides | Time period $v/P_j$ |
|---|---|
| $(1,1,1)$ | $[1/26,26]$ |
| $(5,1,1)$ | $[5/26,26]$ |
| $(5,5,1)$ | $[5/26,26]$ |
| $(25,1,1)$ | $[25/26,26]$ |
| $(25,5,1)$ | $[25/26,26]$ |
| $(25,25,1)$ | $[25/26,26]$ |

Every aspect ratio is at most 26. At each physical time use actual periodic rings, mesh limits first, and the covariance of the same bounded symmetric reading on two opposite pairs of cuts. On a ring of $s$ ticks, $16\mid s$, the statistic is
$$
 D_s=\sup_{f}\operatorname{Cov}\big(f(X_0,X_{s/4}),
                                f(X_{s/2},X_{3s/4})\big) .
$$
Here $X_i$ is a complete spatial cut, $|f|\le1$, and $f$ is real, symmetric in its arguments and gauge-invariant at the two cuts separately. The supremum precedes the mesh limit. Let $d_j$ bound the mesh lower limits at these geometries on the extraction. A dense subset of each interval suffices for the curvature estimates. Include the symmetric cube with time $P_j$ as well.

A sufficient **open** condition for a positive selected mass gap is
$$
                \boxed{\qquad \sum_{j} d_j <\infty .\qquad}         \tag{1}
$$
For instance $O((1+\log P_j)^{-1-\epsilon})$ for any $\epsilon>0$ works. The rates can be very slow. The comparison uses the same bare coefficient as the large reference volume at every auxiliary shape, without separate calibration on these shapes.

More specifically, write $F(L_1,L_2,L_3,L_4)$ for the limiting log partition with the full bulk term subtracted, $X(P)=F(P,P,P,P)$, and $Y_P(t)$ for the log trace at time $t$ in Perron units on the spatial $P$ cube. Then
$$
                \sup_j X(P_j)<\infty,\qquad Y_{P_j}(P_j)\to0 .
                                                                    \tag{2}
$$
Consequently some fixed cube meets the [single-size threshold](WILSON_ONE_CUBE_SEED.md#1-one-small-number-on-the-symmetric-geometry). Only a finite initial segment up to a successful size is used in the final mass bound. No practical estimate on that size is asserted.

## 2. Two scalar pressure comparisons

Write $p_r$ for pressure above bulk per four-volume with $r$ finite lengths and the rest infinite, so $F(L)=\prod_i L_i\,p_4(L)$. Pressures are nonnegative and nonincreasing in each length. By [the triangular estimate (2)](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison), for $r\le3$ and $u\ge1$,
$$
 p_r(uP,V)\le u^{-2}p_r(P,V)+(1-u^{-2})p_{r-1}(V),\qquad p_0=0.     \tag{3}
$$
In particular $p_3(uP,uP,uP)\le 3u^{-2}p_3(P,P,P)$ by applying (3) three times. Along the diagonal $X'(P)\le4P^3p_3(P,P,P)$ by the asymptotic slope bound in each length. The slope for one direction is the product of the other lengths times $p_3$ there, since the residual Perron log trace is decreasing. Integration gives
$$
       0\le X(uP)\le(6u^2-5) X(P) \qquad (u\ge1).                  \tag{4}
$$
This comparison is relative to $X(P)$ at the starting size.

For a second comparison abbreviate $F_P(t,x)=F(tP,xP,P,P)$ and $g(x)=P^4 p_3(xP,P,P)$. At fixed $x$ the slope of $F_P$ in $t$ is at most $x g(x)$ and $F_P(t,x)\ge t x g(x)$. Using (3) at $x=2$ and $p_2(P,P)\le p_3(5P,P,P)$, we get
$$
 \boxed{\displaystyle
 \frac{F_P(5,2)-F_P(1,2)}8
       \le g(2)\le\tfrac14 g(1)+\tfrac34 g(5)
       \le \frac{F_P(24,1)}{96}+\frac{F_P(24,5)}{160}.}            \tag{5}
$$
There is no covariance input on a spatial side of length $2P$ in (5). Those log partitions can be bounded by varying the clock in that direction at fixed transverse lengths.

## 3. Four-sided interpolation at each scale

Put
$$
     R_j=1+\max_{0\le k\le j} X(P_k),\qquad
                     e_j=d_{j-1}+d_j+d_{j+1}.
$$
By (4), $R_{j+1}\le150 R_j$. We use the dimensionless function
$$
                  G_j(x)=F(P_j x_1,P_j x_2,P_j x_3,P_j x_4).
$$
For any three fixed spectators in $\{1,5\}$, the remaining variable $t$ satisfies
$$
             0\le G_j''(t)\le C e_j R_j
                             \qquad (1/5\le t\le24).               \tag{6}
$$
To see this, apply [the variance bound (1)](WILSON_CLOCK_VARIANCE.md#1-thermal-notation-and-statement). All that is required around $t$ is a relative interval of radius at most $1/4096$. Even when all spectators are 5, this fits in the next scale's first row, where $t$ becomes $t/5$. The linear term in the clock vanishes in the second derivative. The factor $1+Y(t/8)-Y(2t)$ in that argument, using scaled times, is at most $C R_j$. Indeed the earlier log trace is bounded by the log partition above bulk at that rectangle. Each side is at least $P_{j-3}$ and at most $5P_j$ there. By monotonicity of the pressure per volume, the bound is at most $(5P_j/P_{j-3})^4 X(P_{j-3})$. All still earlier times required in the mesh-limit argument are above the reference on a tail. The smallness assumption for (6) holds eventually by (1). Constants here need not be modest.

Let $B_j(x)$ be the polynomial separately affine in all four variables agreeing with $G_j$ at the 16 corners $\{1,5\}^4$. It is unique by successive two-point interpolation and symmetric by the permutation symmetry. For each choice of three such spectators, (6) implies
$$
                 |G_j(t)-B_j(t)|\le C e_j R_j
                               \qquad(1/5\le t\le24) .             \tag{7}
$$
For example, integrate the bound on the second derivative about 1 and use the value at 5 to bound the discrepancy of slopes there. This also covers extrapolation. Equation (7) applies to all the terms of (5), choosing $x$ as variable on the left.

There is a fixed finite-dimensional recurrence. Write $E_r$ for the elementary symmetric polynomial of degree $r$ in four variables, including $E_0=1$, and put
$$
                  B_j(x)=\sum_{r=0}^4 a_{j,r} E_r(x).
$$
The corner values lie between zero and $5^4 X(P_j)$ by monotonicity of the pressure per volume. Hence $|a_{j,r}|\le C R_j$. We claim
$$
          \boxed{\quad
       |a_{j,r}-5^r a_{j-1,r}|\le C e_j R_j\quad(0\le r\le4).
                 \quad}                                             \tag{8}
$$
Indeed $B_j$ approximates $G_j$ on $\{1/5,1\}^4$ to $O(e_j R_j)$. For this step we need a mixed set of spectators. Whenever the other three coordinates belong to $\{1/5,1,5\}$, the bound (6) holds on $[1/5,5]$. If a spectator is $1/5$, go to scale $j-1$. The three spectators then belong to $\{1,5,25\}$, with at least one 1, and the needed interval becomes $[1,25]$. Here one needs enough room at both ends for the variance test. For triples containing a 25 the last three rows of the table provide that room. For triples containing only 1 and 5 at the smaller scale the first three rows extend to 26 as well.

Use linear interpolation from 1 and 5 in one variable evaluated at $1/5$, of norm $(6+1)/5$ on the two endpoint values, with error $O(e_j R_j)$ by the second derivative bound. Apply this in succession to each short coordinate. All spectators are among the three listed lengths, and the accumulated error stays of the same order since there are at most four variables. This proves the approximation on the lower grid. There $G_j(x)=G_{j-1}(5x)=B_{j-1}(5x)$ exactly. The difference $B_j(x)-B_{j-1}(5x)$ is separately affine, so its coefficients are bounded by a fixed constant times the maximum of its values in absolute value on this lower grid. This proves (8).

## 4. Eliminating all positive degrees in a limit

First suppose only $d_j\to0$. Along any subsequence tending to infinity extract a further one with
$$
                   a_{j,r}/R_j\to b_r \qquad (0\le r\le4).
$$
For every fixed integer $m\ge0$, (8) and the bound $R_{j+1}/R_j\le150$ give
$$
         \frac{B_{j+m}(x)}{R_j}
                  \ \longrightarrow\
                           \sum_{r=0}^4 5^{mr} b_r E_r(x).           \tag{9}
$$
Use $x=(1,1,1,1)$ in (9). The result lies in $[0,6\cdot25^m]$ for every $m$ by (4). Thus $b_3=b_4=0$, and any highest nonzero coefficient of positive degree must be positive.

Equation (5) holds in (9) for every $m$. Indeed each required value is covered by (7), and for fixed $m$ its error after division by $R_j$ tends to zero. If $r$ is the highest positive degree present, divide that limiting inequality by $5^{mr} b_r$ and send $m$ to infinity. Then $E_r$ itself must satisfy (5). The checks on $E_r(t,x,1,1)$ are
$$
\begin{array}{c|c|c|c}
 r & E_r(t,x,1,1) & \text{left of (5)} & \text{right of (5)}\\ \hline
 1 & t+x+2           & 1/2 & 19/40\\
 2 & t(x+2)+2x+1     & 2   & 19/10
\end{array}
$$
Both rows violate (5). Hence only the constant can remain. This gives
$$
     a_{j,r}=o(R_j)\quad (r\ge1),\qquad
              X(P_{j+1})-X(P_j)=o(R_j) .                           \tag{10}
$$
The last equality evaluates $B_j$ at the two diagonal corners. In particular $R_{j+1}/R_j\to1$, even when $X(P_j)$ is well below its running maximum.

## 5. From slow growth to a uniform bound

For every sufficiently late $j$, (10) gives $R_{j+n}\le2^n R_j$ for $n\ge0$. Solve (8) backwards for each $r\ge1$. The term at $j+n$ divided by $5^{nr}$ vanishes, since $|a_{j+n,r}|\le C2^n R_j$. The remaining bound is
$$
          |a_{j,r}|\le C R_j
                      \sum_{n\ge1}(2/5)^n e_{j+n} .                 \tag{11}
$$
Consequently $R_{j+1}\le R_j(1+C\sum_{n\ge1}(2/5)^n e_{j+n})$, again comparing the two corner values of $B_j$. Under (1) the sum of the relative increments is finite. The product bound proves $\sup_j R_j<\infty$.

If $d_j\to0$ without summability, the same argument gives the intermediate conclusion
$$
        \log R_j\le C_*+C\sum_{k\le j} d_k,\qquad
                            X(P_j)=P_j^{o(1)}\ \text{as an upper bound}.
                                                                    \tag{12}
$$
For the first estimate sum (11) up to $j$ and bound the later tail by the geometric weights and boundedness of $e_i$. The constant $C_*$ can depend on the starting segment. Neither bound alone gives a bounded earlier trace.

## 6. Ending at a fixed size

By (1) and (11), the earlier log traces $Y_{P_j}(P_j/4)$ stay bounded since the pressure per volume on those rectangles is bounded by $p_4(P_{j-1},\ldots,P_{j-1})$. In particular the vacuum thermal probability stays bounded below. The [opposite sign bound for the next probability](WILSON_LAG_VARIANCE.md#4-returning-to-the-energies-and-the-vacuum) gives $p_1\le4d_j$ on the cube in the limit. If a second level is present, $e^{-P_j E_1}=p_1/p_0\to0$, and
$$
        \exp(Y_{P_j}(P_j))-1
              \le e^{-P_j E_1/2} \exp(Y_{P_j}(P_j/2))\to0 .
$$
If the list has only the vacuum this is immediate. The signs in this step can depend on a spatially noninvariant state. All the other covariance estimates in (6) can use simultaneous spatial symmetries of their box.

Take a fixed $L\ge1000$ with slack above the late $Y_{P_j}(P_j/2)$. Fix a sufficiently large $j$ so $Y_{P_j}(P_j)<.0049/(2L^3)$. Then [the one-cube estimate](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion) applies at this size on the original fine meshes and gives a selected gap at least $1/(60P_j)$ under its hypotheses. For a uniform extraction statement the estimates must hold on the same families as the field limits. If the reference bounds and a summable majorant with a common tail are uniform, so is the choice of size. The compactness argument for (10) then works with a varying extraction at every $j$, and (4) bounds every fixed initial segment.

The comparisons are deterministic once the covariance estimates are supplied. They do not predict the size of those covariances in the nonlinear theory.
