# Direct continuation of the original Wilson trace through 0.820263

[Interval checks](scripts/wilson_mk_strong.py) · [Lean comparisons](UnifiedTheory/Audit/WilsonMkStrong.lean) · [Record](data/wilson_mk_strong.json) · [Starting calculation](WILSON_820_REPLAY.md) · [The decimation question](WILSON_MK_INTERVAL.md#4-a-missing-comparison-involving-ordinary-integrals)

The [follow-up thermal estimate](WILSON_WINDOW_THERMAL.md#6-the-starting-trace-and-the-clocks-used-here) sharpens the starting bound at $0.820$ from $0.00272716$ to $0.00271769$. Under the same hypotheses the [uniform bounds](WILSON_WINDOW_THERMAL.md#7-uniform-lattice-gaps-from-the-five-trace-bounds) now give the first rate below through $0.820007$ and the final rate through $0.82027$, both starting at zero.

## 1. Results and assumptions

For the ordinary isotropic four-dimensional periodic $SU(2)$ Wilson model let $U(t;\mathbf M)$ denote its excited transfer trace in Perron units, including every electric sector. On the $5^3$ magnetic slice put $U_b=U(4;5,5,5)$, $B=0.820$ and $D=0.820263$. The new estimates are
$$
 U_B\le0.00272716,\qquad
 (\log U_b)'\le463\quad(B\le b\le D,\ U_b\ge0.0027)
 \tag{1}
$$
where the second bound uses $\lambda_1/\lambda_0\le0.12$ at $B$. Both starting inequalities use the [same sector and feature assumptions as the previous replay](WILSON_820_REPLAY.md#1-what-is-checked). The derivative estimate above $B$ uses only elementary Wilson character, path and reflection estimates and that starting eigenvalue bound. It requires no extrapolation of a local heat gap, numerical resolvent, projected path budget or dual witness to a new coupling.

| Wilson interval | Upper bound on $U_b$ | Transfer gap per tick | Spatial rectangles |
|---|---:|---:|---|
| $b=B$ | 0.00272716 | $\ge0.14460107$ | $M_i\ge5$ |
| $[B,0.8202]$ | 0.00299176 | $\ge0.06518294$ | $M_i\ge5$ |
| $[B,0.82025]$ | 0.00306183 | $\ge0.03142249$ | $M_i\ge5$ |
| $[B,0.82026]$ | 0.00307604 | $\ge0.01877699$ | $M_i\ge5$ |
| $[B,0.820263]$ | 0.00308031 | $\ge0.01303046$ | $M_i\ge5$ |

Indeed $U_b\le0.00272716\exp(463(b-B))$ by a last crossing of the threshold in (1). Section 6 propagates each upper bound with a separate clock run. The previous conditional gap through $B$ is $0.06266975$. Thus the common lower bound on $[0,0.8202]$ is $0.06266975$, and each of the final three gap bounds holds down to zero. The stronger first row applies at $B$ itself. The fourth-moment bounds here use the displayed intervals.

This also bounds the original-action purity deficit in [the decimation test](WILSON_MK_INTERVAL.md). At $n=81920$ and $b\le D$ we get $D(f_0,n)\le2e^{-0.01303046 n/2}$, since the final clock applies at $t=n/2\ge1800$. Nonnegativity of the coarse deficit therefore bounds the telescoping difference there. This gives no comparison at $b=2.5$ or on a refining continuum trajectory. No claim about exact blocking is used.

## 2. A differential estimate on the original transfer

Write $S=\sum_{p\ {\rm spatial}}\tau(U_p)$, $\tau=\operatorname{Tr}/2$, with 375 faces. Set $Z_s(b)=\int e^{bS}$ on probability Haar, $M=e^{bS}/Z_s(b)$ and $\nu_b=M\,dU$. On the gauge-invariant Haar space take
$$
 K=M^{1/2}C M^{1/2},\qquad
 C\phi_{k,a}=\kappa_k\phi_{k,a},\qquad
 \kappa_k=\prod_e c_{k_e}(b),\quad c_j(b)=I_{j+1}(b)/I_1(b).
$$
This is the [ordinary transfer up to scalar normalization](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/path.md#1-the-transfer-and-its-features). The gauge projection is implicit. It commutes with $M$ and the convolution. The positive eigenvalues $\lambda_j$ of $K$ are counted with multiplicity and $\lambda_0\ge1$ by the constant convolution feature. Let $f_j$ be orthonormal eigenvectors and set
$$
 \psi_j=C^{1/2}M^{1/2}f_j/\sqrt{\lambda_j},\qquad
 L=C^{-1}C',\qquad u(b)=c_1(b).
$$
These $\psi_j$ have norm one. On a nonzero spectral branch, differentiation gives
$$
 (\log\lambda_j)'=\langle S\rangle_{f_j}-(\log Z_s)' +\langle L\rangle_{\psi_j}.
 \tag{2}
$$
The operator derivative exists in trace norm by the factorial character bound on the fixed finite graph, also after multiplying by total degree. Thus the trace derivative uses diagonal entries of (2) in any eigenbasis. At multiple eigenvalues the right derivative for the largest branch in an isolated cluster uses a unit vector in that eigenspace maximizing the derivative form. The estimates below hold for every such vector. Equivalently the second eigenvalue is locally Lipschitz by min-max, and its derivative bound holds almost everywhere.

Each $c_j$ is a product of the successive Bessel ratios. At fixed argument these ratios decrease with order. In the [one-variable integral representation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/path.md#1-the-transfer-and-its-features) the mean of the signed coordinate becomes the mean of the increasing function $r\tanh(br)$ of its modulus, and the next order reweights by the decreasing $1-r^2$. Thus $c_j\le u^j$. The series or Bessel derivative formula gives $0\le c_j'/c_j=j/b+c_{j+1}/c_j-u\le j/b$. Consequently
$$
 0\preceq L\preceq\frac{-\log C}{b\log(1/u)},\qquad
 \langle C^{-1}\rangle_{\psi_j}=\frac{\langle M\rangle_{f_j}}{\lambda_j}.
 \tag{3}
$$
The inverse in the last equation is a quadratic form. The identity follows by applying $C^{-1/2}$ to $\psi_j$. Jensen bounds the expectation of $-\log C$ by the log of this finite quantity, including arbitrarily high character degrees.

For the ground branch $\langle S\rangle_{f_0}\ge375u(b)$. Apply [the deleted-plaquette reflection](WILSON_STRONG_EXTENSION.md#1-a-lower-bound-from-a-spatial-reflection) along a spatial side of length five on a finite four-dimensional torus. Its proof is unchanged with time as a spectator. The ordinary magnetic face mean is at least $u(b)$. Send the time period to infinity using the positive simple Perron eigenvalue. The purely magnetic version also gives $Z_s(b)\ge Z_1(b)^{375}$ by integration from zero, with $Z_1(b)=2I_1(b)/b$.

### Two tilted traces suffice

For $w=1/4$ define bounds $P_1,P_2$ on the per-face log partition increases from $B$ to $D+w,2D$, respectively. Let $Y_1,Y_2$ bound the convolution trace integrated against magnetic laws $\nu_{b+w},\nu_{2b}$, with the convolution itself still at $b$. In other words $Y_i$ bounds $\operatorname{Tr}(M_a^{1/2} C_b M_a^{1/2})$ for $a=b+w,2b$ respectively. Then
$$
 \operatorname{Tr}(K e^{wS})\le Y_1 e^{375P_1},\qquad
 \operatorname{Tr}(K M)\le Y_2 e^{375(P_2-\log Z_1(B))}.
 \tag{4}
$$
The second trace has the factor $Z_s(2b)/Z_s(b)^2$. Keeping the second denominator is useful.

For convenience put
$$
 A(l)=\frac{\log Y_1+375P_1+l}{w}-375u(B),\qquad
 T(l)=\frac{\log Y_2+375(P_2-\log Z_1(B))+l}{B\log(1/u(D))}.
$$
Write $q=\lambda_1/\lambda_0$. For $q\ge a=0.12$, bound $\langle e^{wS}\rangle_{f_1}$ by $\operatorname{Tr}(K e^{wS})/a$ and (3)'s last quantity by $\operatorname{Tr}(KM)/a^2$. Subtract (2) for the ground state, discard its nonnegative temporal term and use Jensen. This gives
$$
 (\log q)'\le A(-\log a)+T(-2\log a)<55.630+71.591<128.
$$
At $B$ interlacing with the centered compression gives $q\le0.13041699/1.09551078<0.12$ from the [norm entries](WILSON_820_REPLAY.md#3-sector-arithmetic). Thus throughout the interval $q\le a e^{128(D-B)}<Q=1/8$.

Now take the excited mixture with weights $p_j=\lambda_j^4/(\lambda_0^4 U_b)$ for $j\ge1$. It satisfies
$$
 \sum p_j\langle e^{wS}\rangle_{f_j}\le\frac{Q^3}{U_b}\operatorname{Tr}(K e^{wS}),
 \qquad
 \sum p_j\langle C^{-1}\rangle_{\psi_j}\le\frac{Q^2}{U_b}\operatorname{Tr}(K M).
$$
These follow by retaining one power of $\lambda_j$ in each trace and using $\lambda_0\ge1$. With $F=0.0027$ and $U_b\ge F$, Jensen on this mixture gives
$$
 \tfrac14(\log U_b)'\le A(\log(Q^3/F))+T(\log(Q^2/F))
 <45.854+69.710<463/4.
$$
This proves the derivative claim once (4) is quantified. The estimate uses all excited states without a finite-rank cutoff.

## 3. The two traces in (4)

### Magnetic pressure

For one magnetic plaquette delete its weight at magnetic coupling $z$. Condition on the exterior of its four links. Each of these links now has an independent translated radial law with field length $r_i\le3z$. The three remaining staples at a chosen link use three distinct opposite parallel links, pairwise noncofacial. Conditioning on everything except those three, including the chosen link, makes them independent with fields of length at most $4z$. They enter the three staples by separate isometries. Therefore
$$
 \mathbb E r_i^2\le X(z):=z^2(3+6u(4z)^2).
 \tag{5}
$$
This works under both the deleted and restored laws, since the deleted face contains none of the three opposite links.

The Bessel recurrence gives $u(r)\le r/(4+r^2/(6+r^2/8))$. Hence $u(r)^4\le r^2 H(r^2)$ with $H(x)=x/(4+x/(6+x/8))^4$. Its derivative has the sign of $(x-16)(x-48)$ for $x\ge0$. For $z\in[l,h]$ with $3h<5$ put
$$
 \alpha_j=c_j(3h),\qquad
 R=\frac{X(h) H(\min(16,9h^2))}{\alpha_1^4}.
$$
In the deleted law set $a_j=\mathbb E\chi_j(U_p)/(j+1)$. Reflection gives $a_j\ge0$. The product of the four matrix coefficients and the increasing ratio $c_j(r)/u(r)$ for $j\ge1$ give
$$
 a_j\le\mathbb E\prod_i c_j(r_i)
   \le \alpha_j^4\,\mathbb E\prod_i \frac{u(r_i)}{\alpha_1}
   \le R\alpha_j^4 .
$$
The last inequality is Hölder and (5). No independence between the four background fields is required.

Restoring this one face and differentiating just its weight gives the full mean
$$
 u(z)+\frac{\sum_{j\ge1}(j+1)^2 c_j'(z)a_j}
               {1+\sum_{j\ge1}(j+1)^2 c_j(z)a_j}.
$$
Let $N$ upper bound $\sum_{j\ge1}(j+1)^2 c_j'(z)\alpha_j^4$. For $1\le j\le11$ use $(j/l-u(l))c_j(h)+c_{j+1}(h)$ for the derivative. For higher indices use $c_j'\le1$ by the character covariance and add $2\cdot13^2((3h/2)^{12}/13!)^4$ by the factorial tail. Put $r=RN/(1+4u(l)R\alpha_1^4)$. The checker requires $r<1/h-u(h)\le c_1'(z)/c_1(z)$. Subtract $r$ times the denominator from the numerator, use the upper bound for $a_1$ on the resulting nonnegative coefficient and omit the other denominator terms. The difference is nonpositive. Thus $u(h)+r$ bounds the face mean on the cell.

Summing the cell widths times these bounds over 128 equal subintervals of each integration range gives $P_1\le0.06938992$, $P_2\le0.30995254$.

### Convolution traces

The [elementary path estimate, equations (2)–(8)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/path.md) applies with two coefficients. Use $u=u(D)$, $q_*=D/(4u)$ and $a_*^2=2q_*^2/3$ in the strand weights. Only the convolution multipliers enter those weights, bounded at $D$ by monotonicity. In the private-link integration use $v=c_2(4d)$ with magnetic upper endpoint $d=D+w$ or $2D$. Choose
$$
 (A_4,A_5)=(2.25,1.55)\quad\text{or}\quad(2.58,1.83)
$$
respectively. The checks are $1+3v<A_4$, $1+3v^2<A_5<A_4$, $a_*<1$, and
$$
 4a_*^8<A_5,\qquad A_4 a_*^4<A_5,\qquad (4/9)A_4 q_*^2<A_5.
$$
Indeed any one private traversal gives the bound $1+3v$ on the integrated squared fundamental trace. At least five private traversals give two mutually noncofacial private links and the bound $1+3v^2$. With zero private traversals use the first penalty above. For lengths at least five and one through four private traversals use the second or third penalty by the simple-loop and repeated-visit cases of the cited charge argument. At length four the one-private-link bound alone suffices if a private link exists. This avoids the original estimate's tighter unit threshold for these penalties.

For the directed nonbacktracking matrix $\mathcal B$, $5u<1$. The path exponential now gives
$$
 \log Y_i\le-\tfrac{A_5}{2}\log\det(I-u\mathcal B)+(A_4-A_5)375u^4
$$
where $Y_i$ may be taken as the exponential of the right side. The length-four count is 375 unoriented squares. To evaluate this small scalar expression write $\mathcal B=HT^{\mathsf T}-J$ with $H,T$ the head and tail incidence matrices and $J$ directed reversal. Factor $I+uJ$ and use $\det(I-AB)=\det(I-BA)$ with $(I+uJ)^{-1}=(I-uJ)/(1-u^2)$. This gives
$$
 \det(I-u\mathcal B)=(1-u^2)^{250}
 \prod_{p\in(\mathbb Z/5)^3}\left(1+5u^2-2u\sum_i\cos(2\pi p_i/5)\right).
$$
The 27 distinct index triples after sign symmetry give $\log Y_1\le4.46791851$, $\log Y_2\le5.22956850$. No twisted resolvents are involved in this continuation.

## 4. The elementary plaquette at $B$

Here and in §5 we work **only at $b=B$**. Take the [one- and two-link conditional averages](WILSON_ENTROPY_EXTENSION.md#3-keep-the-covariance-of-two-link-averages) of $\phi=\chi_1(U_p)$ in the magnetic law. Write $E_i,E_{ij}$ for averaging one or two links and $D_1,D_2$ for upper bounds on $\|E_i\phi-2u(B)\|^2$ and $\|E_{ij}\phi-2u(B)\|^2$. Put $a=3B$ and $\alpha_j=c_j(a)$. The cited calculation gives the lower bound $L_4=0.94913291$ for the four-link normalizer relative to $Z_1(B)$ conditional on the exterior.

### One link

Condition on the exterior and omit $p$ temporarily as in §3. If the field on the chosen link has length $r$, let $t$ be the real coordinate of the product of the other three links after rotation into this field's frame. At $r=0$ take any frame. Its second moment in the product law is at most $(1+3\alpha_2^3)/4$ by $\chi_1^2=1+\chi_2$. With $s^2=B^2+r^2+2rBt$ and $p(s)=2u(s)/s$ by continuation, $E_i\phi=p(s)(B+rt)$ in the restored law. The other three links are reweighted by $Z_1(s)/(Z_1(r)Z_1(B))$ before dividing by the relative normalizer.

On $0\le r\le3B$, $|t|\le1$ the interval calculation verifies
$$
 \frac{Z_1(s)}{Z_1(r)Z_1(B)}
 \left[p(s)(B+rt)-2u(B)\right]^2
 \le 0.001+\frac{r^2}{1+r^2/14}\left(0.008+\frac{t^2}{4}\right).
 \tag{6}
$$
It covers the rectangle by 6,499 bisection cells. In the squared argument $y$, the coefficients for $Z_1$ are $1/(4^j j!(j+1)!)$, and for $pZ_1$ divide these by $j+2$. The remainder after degree 20 is bounded by twice the first omitted term of $Z_1$ at $y=11$ for either series. All actual squared arguments are at most $(4B)^2<11$.

First average (6) with the exterior fixed. Then average the exterior in the **restored** law, so (5) and concavity of $x/(1+x/14)$ give
$$
 D_1\le \frac{0.001+\frac{X(B)}{1+X(B)/14}
                \left(0.008+\frac{1+3\alpha_2^3}{16}\right)}{L_4}
 \le0.21028689 .
$$

### Two links

In [the two-link derivative calculation](WILSON_ENTROPY_EXTENSION.md#3-keep-the-covariance-of-two-link-averages), keep the two actual field lengths $r_i,r_j$ in the numerator. Each nonconstant character there carries $c_k(r_i)c_k(r_j)$ in place of $\alpha_k^2$. For every $k\ge1$ this saves the common factor $u(r_i)u(r_j)/\alpha_1^2$ in the $L^2$ norm estimate, including the factorial tail. The remaining two links in that norm still use the old uniform bounds. The two denominator lower bounds are unchanged. The checker recomputes $4J_*^2/(L_2L_4^{\rm raw})\le0.12549976$ using the unrounded lower normalizers and derivative majorant in that calculation.

Square the saving, take expectations under the restored exterior law and use Cauchy on the two factors. Since $a^2<16$, the function $H$ of §3 gives
$$
 D_2\le 0.12549976\frac{H(a^2)X(B)}{\alpha_1^4}\le0.07204255 .
$$
With $C=0.2008$ from the [pair comparison](WILSON_SWARM_820.md#2-local-checks-at-the-proposed-coefficient), the four diagonal and twelve off-diagonal terms give
$$
 \left\|\left(I-\frac{H_{\rm bath}}4\right)\Pi\phi\right\|^2
 \le\frac{(1+3C)D_1+3(1-C)D_2}{4}\le0.12742323 .                \tag{7}
$$
Here $H_{\rm bath}=\sum_i(I-E_i)$ and $\Pi$ subtracts the magnetic mean. In the last rounding the script uses the unrounded bounds for $D_1,D_2$.

## 5. An improved support bound

Use the [occupied-link estimates](WILSON_SHIFTED_RESOLVENT.md#4-averaging-links-outside-a-feature) at the [replayed endpoint mode constants](WILSON_820_REPLAY.md#3-sector-arithmetic). For a single gauge-invariant feature with support of size $m$ let $h_i$ count its occupied parallel opposites. For its centered version $\psi$,
$$
 \|E_i\psi\|^2\le r_i\|\psi\|^2,\qquad
 r_i=\min(c,b_0+d h_i),\quad (c,b_0,d)=(0.786,0.630,0.043).
$$
At a link of representation degree at least two one may take $r_i=0.369$. For any ordered pair of occupied links, the normalized real inner product of their two conditional means is at most $(r_i+r_j)/2$. For distinct noncofacial links one has the stronger $c(r_i+r_j)/2$ by commuting the two averages. With $N$ a lower bound for the ordered noncofacial count and $h$ an upper bound on average $h_i$, the squared residual fraction of $I-H_{\rm bath}/m$ is at most
$$
 R_m=\min(c,b_0+dh)-(1-c)b_0 N/m^2.                            \tag{8}
$$
Here (8) initially uses the degree-one bounds for all links. A single higher-degree link improves it by at least $c(b_0-0.369)/m$, since its coefficient in the averaged pair estimate is at least $c/m$.

### Using a free side of a partly occupied staple

Here is an improvement to the occupied-link estimate that only needs the old five affine bounds on a single-link conditional mean. Let $k_i$ count the **fully occupied plaquettes** containing $i$, so $0\le k_i\le h_i\le4$. We can use
$$
 r_i=\min\left(c,b_0+d\frac{h_i+2k_i}{3}\right),\qquad
 h_{\rm eff}\ \ge\ \frac1m\sum_i\frac{h_i+2k_i}{3}                 \tag{9}
$$
in place of the original $r_i,h$ in (8). The count $N$ in that formula must still use the actual geometry of occupied pairs.

To prove (9), abbreviate $h=h_i$, $k=k_i$, $\mu=u(4B)$. The squared field at $i$ is $B^2$ times four plus the ordered inner products of distinct staples, with the staples regarded as unit quaternions. In the expectation weighted by $|\phi|^2$, a link outside the support can be integrated conditionally because the feature is independent of that link. A staple with unoccupied opposite uses that opposite as the integration variable. In each of the $h-k$ remaining incomplete staples choose any free perpendicular side. These choices are fixed by the support. A chosen variable occurs in its own staple alone, linearly up to an orthogonal map, and its conditional mean has norm at most $\mu$. If two chosen variables share no plaquette, their joint conditional law factors. The corresponding inner product then costs at most $\mu^2$. Otherwise integrate only one and use $\mu$.

A chosen opposite shares no plaquette with any other choice. Indeed it runs parallel to $i$ translated by its signed transverse unit vector, and the perpendicular sides of other staples run from an endpoint of $i$ in a different signed direction. Two chosen perpendicular sides can conflict only at the same end of $i$ and in perpendicular directions. The four signed transverse directions form a square under perpendicular adjacency. Among $j=h-k$ directions the number of ordered conflicts is therefore bounded by $A_j=(0,0,2,4,8)_j$. The replay independently constructs every plaquette of the period-five torus and checks all $375\cdot3^4=30375$ selections of one link from each staple around each central edge. Every conflict uses both perpendicular axes, so a subset of $j$ side links also obeys $A_j=2\lfloor j^2/4\rfloor$ by bipartiteness. In the normalized $|\phi|^2$-weighted law the second moment of the field is at most
$$
 B^2[4+k(k-1)+2k(4-k)\mu+(4-k)(3-k)\mu^2
                      +A_{h-k}\mu(1-\mu)].
$$
For each of the 15 pairs $(h,k)$ the [replay](scripts/wilson_mk_strong.py) substitutes this moment in the five [verified affine majorants](scripts/wilson_820_replay.py). At least one bounds the squared conditional-mean fraction by $b_0+d(h+2k)/3$. The constant $c$ is also available. Subtracting the squared mean from both second moments preserves the bound since the fraction is at most one. The noncofacial pair argument retains the uniform constant $c$ for the second projection, so (8) follows with the improved average. A degree of at least two still saves $c(b_0-0.369)/m$.

### Counting parallel and perpendicular pairs

The occupied support has no degree-one vertex. In a transverse layer, $j$ parallel links have $2j$ distinct endpoints, so $2j\le m$. If equality holds, all other links must pair those endpoints. Only the occupied parallel links can connect the two transverse planes on that vertex set. Consequently $j$ is even, $m$ is divisible by four, and every vertex has degree two. Call this case saturated. The maximum possible layer size is $\min(25,m/2)$ there and $\min(25,\lfloor(m-1)/2\rfloor)$ otherwise.

For row counts $a_0,\ldots,a_4\in\{0,\ldots,5\}$ in one transverse torus, the ordered neighbor count is at most
$$
 2\sum_i \big[g(a_i)+\min(a_i,a_{i+1})\big],
 \qquad g(5)=5,\quad g(a)=\max(0,a-1)\ (a<5)
$$
with cyclic indices. For each total $j$ the checker maximizes this over $6^5$ lists. Use the maximum ratio of these bounds to $j$ over all permitted positive $j$ as $h$.

Let $v$ be the number of incident vertices. We have $v^v\ge4^m$. To see this, choose a uniform incident vertex and measure entropy in bits. A coordinate line containing $r$ of the vertices supports at most $g(r)\le r\log_2(r)/2$ edges for $1\le r\le5$. Summing line counts along a coordinate bounds the corresponding number of edges by $v/2$ times the conditional entropy of that coordinate given the other two. The sum of these three conditional entropies is at most $\log_2 v$ by the chain rule and conditioning. Thus $m\le(v/2)\log_2 v$.

At a vertex of degree $k=2,3,4,5,6$ the number of ordered perpendicular pairs is at most $2,6,10,16,24$ respectively, by excluding opposite directions. Their sum is at most
$$
 \min(8m,\ 2m+\sigma(2m-2v)),\quad
 \sigma=11/2,
$$
since each vertex contributes at most $2+\sigma(k-2)$, there are at most $m$ vertices and each edge is in at most eight ordered corners as the first edge. When $2m-2v\le2$ take $\sigma=4$. In the saturated case take $v=m$. Otherwise use the smallest integer allowed by $v^v\ge4^m$. Adding $mh$ bounds all ordered cofacial pairs. Cap by $3m^2/4$ by the [clique bound](WILSON_SHIFTED_RESOLVENT.md#4-averaging-links-outside-a-feature), then subtract from $m^2-m$ to obtain $N$.

### Counting full faces

For $m<12$ the boundaries of fully occupied squares are linearly independent over $\mathbb F_2$. Otherwise a nonempty family has even incidence at every edge in its union. At each vertex of a chosen square at least three edges must occur, since the two incident edges uniquely specify that square and each needs a second face. This applies at every vertex in the union. Each corner of the chosen square therefore needs an edge leaving the square. No outside vertex of the side-five torus is adjacent to two of its corners, so the union has at least eight vertices and hence at least twelve edges, a contradiction.

It follows that the number of full squares is at most the cycle rank $m-v+\#\mathrm{components}$. Each component has at least four vertices. For $m=6,\ldots,11$ the respective lower bounds on $v$ from $v^v\ge4^m$ are $6,6,7,7,8,8$. At $m=6$ all vertices have degree two and the support is one six-cycle. At $m=10,11$ a disconnected graph on eight vertices would consist of two four-cycles and have only eight edges. Using $m-v+\lfloor v/4\rfloor$ at the other sizes gives the respective upper bounds
$$
              F_m=0,\ 2,\ 2,\ 3,\ 3,\ 4 .
$$
Since $\sum k_i$ is four times the number of full squares, use $h_{\rm eff}=\min(h,(h+8F_m/m)/3)$ in (8). For $m\ge12$ keep $h$ unchanged.

For $m=7,9$ also separate the higher-degree case described after (8). If all occupied links have degree one in the representation, every vertex has even incidence by the central sign. The support decomposes into edge-disjoint simple cycles. With girth four this means a single cycle or at nine edges a square and a length-five cycle. The length-five cycle winds straight, so an edge-disjoint square can meet it at most once. The corner counts are therefore at most $2m$ and $2m+8$ for $m=7,9$ respectively. The full-face counts in these two degree-one cases are at most zero and one, since a simple cycle cannot switch between two cycles meeting at most once. Take the worse of the two representation cases.

With $\gamma=0.630$, the resulting exact check over $6\le m\le375$ gives
$$
 \max_m \left(\frac{1-\gamma/4}{1-\gamma/m}\right)^2 R_m
 \le \frac{1974760826507}{3672405600000}<0.53773.
$$
The largest upper bound occurs for nonsaturated $m=13$. The [straight winding estimate](WILSON_SWARM_SECTORS.md#4-revised-feature-estimates) at $b_0=0.630$ and the higher-degree bound cover size five. At size four only the fundamental square needs (7).

### Returning to the fourth moment

Use the [tangent trace calculation](WILSON_820_REPLAY.md#3-sector-arithmetic) with the same sector operator upper bounds and the same allocated path budgets. Replace the generic residual multiplier by $0.53773$. Each previously isolated group keeps the smaller of this and its own multiplier, with (7) for the elementary square divided by its centered budget $Q_c$. The checker first reconstructs all four earlier effective trace entries, then obtains the new entries
$$
 10^{-8}(134425440,\ 40745375,\ 24571256,\ 19555716).
$$
Multiplying by the respective cubes of the old operator bounds, summing with multiplicities $1,3,3,1$ and dividing by $1.09551078^4$ gives the first part of (1). No subtraction of an arbitrary upper bound from the actual trace is used. The deductions are from the specified terms in the same positive majorant.

## 6. Clock propagation

Use the [earlier clock program](scripts/wilson_820_replay.py) at ratio $1.55$ and offset 110. At $B$ use the [extended schedule](WILSON_820_REPLAY.md#5-reaching-every-clock-from-four) through $t=3600$, with the independent enlargements from $t=4$. The minimum direct rate is at least $0.14543547$. The other four rows use the [shorter schedule](WILSON_820_REPLAY.md#4-independent-clock-calculation), with the eight initial side lengths there, **the same ratio $1.55$ and offset 110**, and a last step to side $3600$ at time $1800$. In each run the verifier checks 134 frozen-axis comparisons and all three partial clipping cases on 74 steps. The attained lower bounds on $z_t$ at the respective final times in table order are
$$
 523.56770907,\quad120.33396777,\quad59.56515160,\quad36.80326099,\quad26.45950425.
$$
The rates quoted in §1 round $z_t/t-3.003/(t-1)$ down. In all five cases $tg>15$, so the [tail induction](WILSON_SWARM_BRIDGE.md#4-side-lengths-rectangles-and-the-infinite-tail) gives $U(t';\mathbf M)\le e^{-gt'}$ for $t'\ge t$ and $5\le M_i\le2t'$. Taking $t'\to\infty$ proves the gap on each fixed rectangle. This step needs no direct enlargement for shorter times.

The [scalar audit](scripts/CheckWilsonMkStrong.lean) checks the average in (9), the weighted sum of four sectors, the last-crossing argument for $\log U_b$ with a threshold, and the final row's tail arithmetic. It also covers the nonlinear variance comparison in the [separate estimate on the blocked actions](WILSON_MK_COMPARISON.md). The graph arguments, operator inequalities and finite interval runs remain separate from this formalization.

Run `python3 -B scripts/wilson_mk_strong.py` or add `--bits 256` for the second replay. Both outputs match [the record](data/wilson_mk_strong.json) byte for byte. Use `--write` to refresh it. The replay starts from the saved sector data and does not recompute the large path determinants. The [path classification and mixed-precision qualifications](WILSON_SWARM_820.md#4-what-the-optional-path-replay-changes) remain in effect.
