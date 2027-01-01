# Five signed changes suffice for the Wilson window test

22 December 2026 · [One-window inequality](WILSON_MK_WINDOW.md) · [Character intervals](WILSON_MK_INTERVAL.md) · [Arb replay](scripts/wilson_window_gauge.py) · [Record](data/wilson_window_gauge.json)

## 1. A bounded test at blocking factor 32

Keep the two independent ordinary Wilson rings, spatial side $81920$, period $T=40960$, $0\le b\le 2.5$, and the open-kernel log ratios $L_j$ of [the one-window test, §§1–3](WILSON_MK_WINDOW.md). In particular each projected edge at level five is a straight product of 32 fine links. Sampling uses the original action at all levels. For every window in the table there and every measurable odd $\phi$ with $|\phi|\le1$,
$$
                 \boxed{|\mathbb E\phi(L_5)|<0.000702.}             \tag{1}
$$
In fact the same bound holds for **any** reading of the four projected cuts bounded by one, invariant under independent vertex gauges on each cut and antisymmetric under exchanging either pair of copies at one end. The main estimate is on the law of the observed cuts. It requires no assumption on the mixing of the model obtained by blocking.

Use $m=T/w$, $\Delta=1-e^{-D_0}$ and take
$$
 \phi(x)=h_m(\tanh(x/2)),\qquad
 h_m(d)=\frac{2d\,|d|^{m-2}}{1+|d|^{m-2}} .
$$
By the signed one-window inequality, $\Delta\le\mathbb E\phi(L_0)$. Therefore
$$
 \boxed{\displaystyle
 \sum_{j=0}^4\mathbb E[\phi(L_j)-\phi(L_{j+1})]\le0.0622
                  \quad\Longrightarrow\quad D_0<0.065013 .}       \tag{2}
$$
Indeed $0.0622+0.000702<1-e^{-0.065013}$. This removes the need to control a sixth change for this test. The first five changes remain open at the upper end of the interval.

There is also a version with a clipped log. At $w=64$ let $c=0.1028$ and $B(x)=\max(-1/c,\min(x,1/c))$. Then
$$
 \boxed{\displaystyle
 \sum_{j=0}^4\mathbb E[B(L_j)-B(L_{j+1})]\le0.605
                  \quad\Longrightarrow\quad D_0<0.065013 .}       \tag{3}
$$
To verify it, replace $\phi$ above by $cB$. This dominates the signed score on the positive half-line. In [the conditional sign calculation](WILSON_MK_WINDOW.md#2-signed-estimate-by-conditioning-on-the-unordered-cuts), for product $r\ge0$ the conditional sign means are nonnegative at every nonzero magnitude, which gives the required domination in expectation. For $r<0$ the same pairing of the two smallest magnitudes as in that calculation works for **any** nonnegative nondecreasing function of the magnitude. Thus the average conditional clipped score is nonnegative while the orbit deficit is negative. This gives $\Delta\le c\mathbb EB(L_0)$, and $0.605c<0.0622$.

The difference in (3) is the ordinary log difference times the fraction of the segment between its two signed arguments inside $[-1/c,1/c]$, with a zero difference interpreted as zero. One can therefore still use the [local open-integral formula](WILSON_MK_WINDOW.md#3-six-changes-of-open-kernel-with-fixed-sampling-law) with this common factor for the four terms. This is a different test from assuming a bound on the sum of the **unclipped** differences. Section 6 gives partial estimates on the unclipped logarithm.

## 2. Two elementary estimates on the unit quaternion sphere

Use probability Haar on $SU(2)=S^3$ with its round metric. Let $m_1(H)=I_2(H)/I_1(H)$, extended by zero at $H=0$. A density proportional to $\exp(h\cdot U)$, $|h|=H$, has mean of length $m_1(H)$. Its Fourier matrix in representation $k$ of dimension $d_k=k+1$ has operator norm $I_{k+1}(H)/I_1(H)\le m_1(H)^k$ for $k\ge1$, with the same limiting convention. This uses [the decreasing successive ratios](WILSON_MK_STRONG.md#2-a-differential-estimate-on-the-original-transfer). The first ratio increases with $H$ by the variance identity. In representation one the operator norm of the mean matrix of an arbitrary random quaternion equals the Euclidean length of the mean quaternion, since the fundamental matrix is real-linear in its four coordinates.

For a positive smooth density $p$ suppose that along every unit-speed great circle
$$
                         (\log p)''\ge -K .
$$
Increase $K$ to at least one. Let $M(K)$ denote the mean of $\cos r$ on $[0,\pi]$ with weight $\exp(-Kr^2/2)\sin^2r$. Then
$$
 |\mathbb E_p U|\le M(K)\le
 \min\left(1,\frac{D\,e^{-1/(2K)}(1+e^{-2/K})/2+E}{D-E}\right),
 \quad
 D=\frac12\sqrt{\frac{\pi}{2K}}(1-e^{-2/K}),\quad
 E=\frac{e^{-K\pi^2/2}}{K\pi}.                                   \tag{4}
$$
Use the second fraction when $D>E$. For the first inequality pick the pole in the direction of the mean and average $p$ over rays from it. The resulting radial factor times $e^{Kr^2/2}$ is log convex by Hölder and has derivative zero at zero by angular symmetry. It is nondecreasing, so reweighting by it decreases the mean of $\cos r$. The full half-line Gaussian integrals for denominator and numerator are $D$ and $D e^{-1/(2K)}(1+e^{-2/K})/2$ by the cosine transform. Both tails in absolute value cost at most $E$. Also $M(K)$ increases with $K$ by the same monotone reweighting argument. Below write $Q(K)$ for the upper bound in (4) evaluated after increasing $K$ to at least one.

## 3. Local integration along the coarse edges

For an upper endpoint $b_*$ of a coupling interval set
$$
 q=m_1(6b_*),\qquad
 p=\min(q,Q(5b_*q)),\qquad
 a=\min\!\left(q,Q\left(b_*+\tfrac52 b_*m_1(10b_*)\right)\right).
                                                                    \tag{5}
$$
The level-five spatial graph has $V=2560^3$ vertices. At each sampled time number the fine links of every straight coarse path from 0 through 31. Reserve the whole path and also the six parallel neighbors of each link numbered 2 through 29. The neighbors are offset by one step in either sign of the three transverse directions, including time. Condition on all other links on both rings. The two times have disjoint reserved neighborhoods and no plaquette meets both, since both gaps are at least 64. Thus the remaining variables at the two ends are conditionally independent.

We will bound the Fourier blocks of the conditional density **separately**. For any selected set of coarse edges we may condition further, keeping the 30 middle links of each selected path, the six neighbors just specified for each of the central 28, and a choice of corner links (numbers 0 or 31) made below. These additional conditionings give bounds on a given block by convexity of the squared norm when they are averaged back.

The only interactions between the retained links are as follows.

* A central link and each of its six parallel neighbors share one face. Those six neighbors are pairwise noncofacial. Links in different longitudinal layers of a parallel family cannot share a face. Distinct parallel lines of the coarse grid have spacing at least 32.
* At a coarse vertex the reserved corner links on two perpendicular paths share one face. Collinear corner links have no common face. No other perpendicular pair of retained links shares a face. Indeed the endpoints of any retained parallel neighbor are at least two longitudinal units from the nearest coarse vertex plane. A perpendicular path and its neighbors stay within one unit of such a plane. For the remaining centerline links, perpendicular links can meet only at the grid vertices. These observations also exclude repeated use of a neighbor by two paths.

**The central 28 links.** After translating the six neighbors by fixed left and right multipliers, the conditional density of one such group is proportional to
$$
        \prod_{i=1}^6 \exp(b\,x\cdot y_i+h_i\cdot y_i),
                      \qquad |h_i|\le5b .
$$
The form follows from the six plaquettes meeting $x$ and the other five staples of each neighbor. Given $x$, each $y_i$ has mean of norm at most $q$. To bound the marginal log density along $x(s)=e^{sA}x$ with $A$ a unit imaginary quaternion, change variables $y_i(s)=e^{sA/6}y_i$. In the first term the relative rotation speed is $5/6$ and in the second it is $1/6$. The second derivative of the log integral is the expected second derivative of the exponent plus a nonnegative variance. It is at least
$$
           -6\left(\frac{25b}{36}+\frac{5b}{36}\right)q=-5bq .
$$
By (4) the fundamental norm is bounded by $p$, using also the direct $q$ bound obtained by fixing the neighbors. In all higher representations conditioning on the neighbors gives $q^k$. Each of the other two middle links has norm at most $q^k$ for every $k\ge1$.

**A pair at a corner.** For a simple cycle keep both corner links at every cycle vertex. Orient the path through the corner as $U,V$, with product $W=UV$. The density has exponent
$$
                    h\cdot U+j\cdot V+b\,z\cdot W,\quad
                   |h|,|j|\le 5b,\quad |z|\le1.
$$
If the two are collinear, take $z=0$ and use $|h|,|j|\le6b$ instead. In the perpendicular case at fixed $W$ the integration over $U$ is an exponential tilt with field at most $10b$, since $V=U^{-1}W$ is a real-linear isometry of $U$. Both means have norm at most $m_1(10b_*)$. Along $W(s)=e^{sA}W$ take $U(s)=e^{sA/2}U$ and $V(s)=U^{-1}e^{sA/2}W$. The two factors move with speed $1/2$. The log curvature lower bound is therefore $-b-(5b/2)m_1(10b_*)$. Conditioning on just one of the links also bounds the product multiplier by $q^k$. In the collinear case the links are independent, giving $q^{2k}$. The replay verifies $q^2\le a$ at each upper endpoint used in (5). Thus all corner products have norm at most $a$ for $k=1$ and $q^k$ for $k\ge2$.

For a connected component that is not a simple cycle, retain just one corner link on an incident selected edge at every vertex. Each is then independently tilted, with bound $q^k$. All the displayed estimates are uniform in the further conditioning.

### A sharper estimate for the six neighbors

The bound $Q(5b_*q)$ uses only curvature. We can improve it by keeping the six individual fields in the first line of the central-link calculation. Put $B=b_*>0$ and
$$
 Z(v)=\sum_{n\ge0}\frac{(v/4)^n}{n!(n+1)!},\quad
 W(t)=Z(B^2(26+10t)),\quad F=(\log W)',\quad D=-F',\quad t_0=1/8 .
$$
Here $Z$ takes a **squared** field length. In (5) and in all subsequent weights replace $p$ by the minimum of its old value and
$$
        p_{\rm a}=
        \frac{\int_{t_0}^1 t W(t)^6\sqrt{1-t^2}\,dt}
             {\int_{t_0}^1 W(t)^6\sqrt{1-t^2}\,dt}.
$$
At $B=2.5$ this lowers the per-link bound from $0.878852$ to $0.873603$. A fundamental square uses the bound to power 224 in the squared density.

**Reduction to maximal fields.** Fix a pole $e\in S^3$. To bound the expectation of $x\cdot e$ by $p_{\rm a}$, integrate $x\cdot e-p_{\rm a}$ against the unnormalized star weight. Allow a general coefficient $k_i\cdot(x\bar y_i)$, $|k_i|\le B$, in place of each central interaction, and $|h_i|\le5B$ for the external fields. As a function of any one of these four-dimensional coefficients this integral satisfies $\Delta I=I$, since the corresponding quaternion has unit length. A positive interior maximum is impossible. Therefore it suffices to prove nonpositivity on the product of boundary spheres. At $|k_i|=B$ a rotation of $y_i$ restores $B x\cdot y_i$ and preserves the length of its field. Integration of the six neighbors now gives a central density proportional to $\prod_i W(x\cdot n_i)$, for arbitrary unit directions $n_i$. This avoids any assumption about monotonicity in the original coupling.

**Scalar slope bounds.** Both $F,D$ are positive and decreasing. For $-1\le t,z\le1$,
$$
       F(z)\le F(t)-D(t)(z-t)+\tfrac58 D(t)(z-t)^2 .             \tag{8}
$$
Indeed $F(t)=5B^2 H_1(v)$ for $v=B^2(26+10t)$ and $H_j(v)=I_{j+1}(\sqrt v)/(\sqrt v I_j(\sqrt v))$. The power series give $H_j=1/(2(j+1)+vH_{j+1})$. Truncate with $H_{n+1}=0$. The resulting $H_1$ is the first diagonal entry of $(A+i\sqrt v\,C)^{-1}$ for $A_{jj}=2(j+1)$ and $C$ the adjacency of the $n$-vertex path. This follows by successive Schur complements. Factoring out $A^{1/2}$ and taking real parts expresses the entry as a positive sum of $1/(1+\lambda v)$, where $\lambda$ ranges over the squared eigenvalues of $A^{-1/2}CA^{-1/2}$. The recursion converges uniformly for bounded positive $v$ because each backward error factor is at most $v/(2(j+1))^2$. The derivatives converge too, for instance by the uniform bounds on all derivatives of these positive sums on a slightly larger compact positive interval and the difference quotient formula. The masses sum to $1/4$.

Thus one can check the assertions on positive multiples of $1/(r+dt)$ with $13d\le5r$, $d\ge0$, $r>0$. The exact Taylor remainder divided by the magnitude of the first derivative is $(z-t)^2 d/(r+dz)\le5(z-t)^2/8$ for $d>0$. Constant terms need no remainder. Positivity of $D$ also follows from the nonconstant decreasing convex slope on the full positive axis, or directly from the verified endpoint value.

**Controlling the angular average.** Write $x=te+s y$, $s=\sqrt{1-t^2}$, $y\in S^2$ perpendicular to $e$, and $n_i=c_i e+a_i$. Put $z_i=c_i t+s\,a_i\cdot y$, $d_i=\max(0,c_i)$, $S=\sum_i(1-d_i)$, and let $\rho(t)$ be the angular mean of the product density. Write $\langle\cdot\rangle$ for its normalized weighted angular average at $t$ and $\Pi_y$ for tangent projection on $S^2$. Define
$$
     G=\sum_i F(z_i)\Pi_y a_i,\qquad V_y=\sum_i d_i\Pi_y a_i .
$$
The angular log gradient is $sG$. For $t_0\le t<1$, integration by parts on $S^2$ using $\Delta_y(a_i\cdot y)=-2a_i\cdot y$ gives
$$
 (\log\rho)'=
 \left\langle\sum_i\left[c_i F(z_i)+\tfrac t2 D(z_i)|\Pi_y a_i|^2\right]
             -\tfrac t2 |G|^2\right\rangle .
$$
Indeed differentiate $z_i$ first, then integrate the terms $F(z_i)(a_i\cdot y)$. Apply (8) after replacing $c_i$ by $d_i$ in the first summands. For $c_i\ge0$, $(z_i-t)^2\le |n_i-e|^2=2(1-d_i)$. The terms with $c_i<0$ have zero multiplier after replacement. This bounds their sum together by
$$
 6F(t)-S[F(t)-(t+5/4)D(t)]-sD(t)\langle V_{\rm lin}\cdot y\rangle,
 \qquad V_{\rm lin}=\sum_i d_i a_i .
$$
A second integration by parts gives $\langle V_{\rm lin}\cdot y\rangle=s\langle V_y\cdot G\rangle/2$. Since $\sum_i|a_i|^2\le2S$ and $|V_y|^2\le12S$, completing the square with the negative $|G|^2$ term costs at most $3s^4D(t)^2S/(2t)$. Hence $(\log\rho)'\le6F(t)$ provided
$$
 F(t)-(t+5/4)D(t)-tD(-1)-\frac{3(1-t^2)^2D(t)^2}{2t}>0 .         \tag{9}
$$
The replay verifies this condition at each upper coupling endpoint on all 70 cells $[j/80,(j+1)/80]$ from $1/8$ to one. It uses $F$ at the right endpoint and $D$ at the left for the varying slopes. From $vZ''+2Z'=Z/4$ we have $D=F^2+(20F-25B^2)/(26+10t)$.

The ratio $\rho/W^6$ is therefore nonincreasing above $t_0$. Truncation below $t_0$ can only increase the mean of $t$. On the remaining interval the decreasing ratio gives the asserted upper bound by the aligned mean. For the two scalar integrals, truncate $Z$ at degree 48 and use twice the first omitted term evaluated at $36B^2$ as a uniform upper remainder. Integrate powers by $J_k=\int_{t_0}^1 t^k\sqrt{1-t^2}\,dt$. With $s_0=\sqrt{1-t_0^2}$,
$$
 J_0=(\arccos t_0-t_0s_0)/2,\quad J_1=s_0^3/3,\quad
 (k+2)J_k=(k-1)J_{k-2}+s_0^3 t_0^{k-1}\quad(k\ge2).
$$
The [Lean checks](UnifiedTheory/Audit/WilsonMkColumn.lean) include the scalar remainder and the completion of the square. The reductions and integration by parts are analytic.

## 4. Gauge projection and the whole cut

For one end let $G$ be the vertex gauge average of the conditional density of the coarse cut, **before** the additional conditioning specific to a Fourier block. We prove
$$
                  \|G-1\|_2^2\le\eta<0.0007014                      \tag{6}
$$
with product Haar as reference. All densities exist by the disjoint path products and smooth positive finite-volume integrals. The averaging is orthogonal projection and preserves each assignment of Peter–Weyl labels. Expand the squared norm by the support of nontrivial labels. A degree-one vertex kills a block, since averaging a nontrivial single representation gives zero. After the further conditioning of §3 the retained variables factor between vertex-disjoint components. The squared bounds below therefore multiply over components, even though the further conditioning can depend on the support.

**A simple cycle of length $l$.** At each vertex the invariant space forces a common representation on successive edges, with multiplicity one. The normalized basis function is $\chi_k$ of the cycle product, of norm one by Haar integration. Its conditional coefficient is the trace of a product of independent mean matrices in traversal order, grouping the two adjoining corner links into their product. Thus the total squared weight is at most
$$
 A_l=4r^l+\frac{9u^{2l}}{1-2u^l},\qquad
                  r=p^{56}q^4 a^2,\quad u=q^{62}.
$$
Here the fundamental uses 28 central and two other middle links per edge plus one corner product per vertex. In higher degrees use 31 factors bounded by $q^k$ per edge on average. The squared dimension ratios from $k=2$ onward are at most two.

**Other components.** After the further conditioning, each coarse edge now has independent random factors, including at most two independently retained corner links. Before projection a label $k$ costs $d_k$ times the squared Hilbert–Schmidt norm of its mean matrix by Plancherel. Bound this by $d_k^2$ times the squared operator norm. Projection only decreases the norm. Summing the positive-label bounds for one edge before its corners costs at most
$$
                  s=4p^{56}q^4+s_2,\qquad s_2=\frac{9q^{120}}{1-2q^{60}} .
$$
At least four vertices contribute retained corners, costing a factor at most $q^8$. For odd $l$ at least one edge must have even label. Indeed the odd-label subgraph has even degree at each vertex by the central sign in the gauge average. It decomposes into cycles of even length on this bipartite graph. Hence the squared bound for a component with $l$ edges is
$$
             W_l=q^8\begin{cases}
                    s^l& l\text{ even},\\
                    l\,s_2 s^{l-1}& l\text{ odd}.
                    \end{cases}
$$

**Counting.** In units of $3V$ the square count is one, and for even $c\ge6$ the simple cycle count is at most $N_c=5^{c-1}/c$ by directed nonbacktracking paths with a chosen start. Put $N_4=1$. Every other connected support has at least seven edges. Indeed a noncycle with at most six would have to contain a square and add a chord or a two-edge path between its vertices without leaves. There is no chord. Two opposite vertices already have both of their common neighbors on the square, and adjacent vertices have none.

For $7\le l\le12$, start with a contained simple cycle of length $c<l$. Explore from its $c$ edges as roots in the edge adjacency graph, which has degree 10. In a fixed queue order record a discovery bit for each of ten ordered slots at each visited edge. Exactly $l-c$ bits are set among $10l$ slots. The roots and the bits recover the edge set. For $l\ge13$ use the [rooted tree bound](WILSON_MK_WINDOW.md#4-the-sixth-open-kernel-on-the-original-samples) of $30^{l-1}$ per $3V$ and the simpler weight $s^l$. Consequently, in the same units, the sum of all connected bounds is at most
$$
 \begin{aligned}
 P={}&A_4+\frac{5^5}{6}\left(\frac{4r^6}{1-5r}
        +\frac{9u^{12}}{(1-2u^6)(1-5u^2)}\right)\\
   &+\sum_{l=7}^{12} W_l\sum_{\substack{4\le c<l\\c\ {\rm even}}}
         N_c\binom{10l}{l-c}+\frac{30^{12}s^{13}}{1-30s}.
 \end{aligned}
$$
Allowing overlaps in the sum over ordered lists of components and dividing by their factorial gives $\eta=\exp(3VP)-1$. The [replay](scripts/wilson_window_gauge.py) checks the geometric denominators and (6) on the full coupling interval. The largest upper bound is below $0.000701313$.

## 5. Antisymmetry removes the extensive factor

Let $G_1,G_2$ be the two conditional gauge densities at the first end, $H_1,H_2$ those at the second. Integrating any gauge-invariant reading may use their product because the ends and copies are conditionally independent. A reading antisymmetric at each end pairs only with
$$
   A_G\otimes A_H,\qquad A_G=\tfrac12(G_1\otimes G_2-G_2\otimes G_1)
$$
and similarly for $A_H$. The two rings are independent and identically distributed. Thus
$$
 \mathbb E\|A_G\|_2^2
  =\tfrac12\big[(\mathbb E\|G_1\|_2^2)^2-\mathbb E\langle G_1,G_2\rangle^2\big]
  \le \tfrac12[(1+\eta)^2-1],
$$
since $\mathbb E\langle G_1,G_2\rangle=\|\mathbb E G_1\|_2^2\ge1$. The identical estimate at the other end and Cauchy–Schwarz give $\eta+\eta^2/2<0.000702$ for the magnitude of the mean of any such unit-bounded reading. Swapping either pair changes $L_5$ to $-L_5$ and the open kernels are gauge invariant at each end, proving (1). This argument does not replace the fine sample law by the level-five plaquette model.

## 6. An estimate for the raw logarithm

The same calculation bounds the **unclipped** signed logarithm on a shorter interval. Each entry covers all $0\le b\le b_*$ and all six displayed window lengths of the original test.

| $b_*$ | Upper bound on $\lvert\mathbb E L_5\rvert$ |
|---:|---:|
| 1.875 | 0.000018 |
| 2 | 0.001 |
| 2.05 | 0.004 |
| 2.1 | 0.015 |
| 2.125 | 0.028 |
| 2.14 | 0.040 |
| 2.20 | 0.164 |
| 2.24 | 0.399 |
| 2.25 | 0.494 |
| 2.26 | 0.613 |
| 2.27 | 0.760 |
| 2.30 | 1.435 |
| 2.50 | 70.202 |

For $w=64$ the [reflection comparison](WILSON_WINDOW_REFLECTION.md#1-a-stronger-test-on-the-same-two-ordinary-rings) gives $\mathbb E L_0>0.8337568$ if $D_0\ge0.065013$. Consequently a bound on $\sum_{j=0}^4\mathbb E(L_j-L_{j+1})$ of $0.339$, $0.220$ or $0.073$ suffices through $b=2.25$, $2.26$ or $2.27$, respectively. In each case the two upper bounds sum to $0.833$. These five-term estimates remain to be proved. The last row illustrates the loss at $2.5$ when replacing the bounded odd test by the raw log.

Let $F(X,Y)$ be the level-five open log kernel in coarse variables. Subtract the constant and both one-end components in product Haar to obtain $F_{\rm mix}$. Conditional integration of the four log terms gives
$$
 |\mathbb E L_5|\le 2\eta\|F_{\rm mix}\|_2 .
$$
Indeed the paired density is twice $\mathbb E[(G_1-\mathbb E G_1)\otimes(H_1-\mathbb E H_1)]$, of norm at most $2\eta$ by (6). Every mixed Peter–Weyl block has at least four active links at the first end by gauge invariance. Thus if the Haar standard deviation of $F$ in any one such link with the others fixed is at most $\sigma$, summing the single-link conditional variances gives
$$
             4\|F_{\rm mix}\|_2^2\le3V\sigma^2,\qquad
             |\mathbb E L_5|\le \eta\sqrt{3V}\,\sigma .             \tag{7}
$$

For the one-link bound discard the purely one-end weights in $F$ first. Delete the sole temporal face of the given endpoint link. Condition on all links except the **three** others of that face in the remaining integral. The window at level five has at least two time steps, so all three are integrated variables. No other face contains a pair of them, and each has five incident faces left. They are independent, each with a product of five translates of $f_5$ as density up to normalization. Write $f_5(t)$ in the quaternion coordinate $t$, $L=\log f_5$. Take
$$
 K\ge\sup_{-1\le t\le1}\{tL'(t)-(1-t^2)L''(t)\}
$$
for a radial geodesic, and also $K\ge\sup_t tL'(t)$ for perpendicular tangents. These two requirements give the curvature bound for every great circle since the squared speed of the coordinate belongs to $[0,1-t^2]$. By (4) each of the three links has fundamental norm at most $v=Q(5K)$.

There is also a bound $v_2$ on the operator norm in the adjoint representation. A real unit matrix element has the form $\langle u,q u'\bar q\rangle$ for unit imaginary quaternions $u,u'$. After orthogonal changes of coordinates this is the difference of squared lengths of projections onto two orthogonal two-planes. Indeed rotate $u,u'$ separately to the same coordinate axis by left and right multiplication of $q$. Use $q=(\cos\theta\,z,\sin\theta\,z')$ in those planes with $z,z'\in S^1$ and $0\le\theta\le\pi/2$. The matrix element is $\cos(2\theta)$ and the Haar radial factor is $\sin(2\theta)$. The argument of (4), now averaging over both circles, gives
$$
 v_2=\frac{\int_0^{\pi/2}\cos(2\theta)\sin(2\theta)e^{-K'\theta^2/2}\,d\theta}
            {\int_0^{\pi/2}\sin(2\theta)e^{-K'\theta^2/2}\,d\theta},
 \qquad K'=\max(1,5K).
$$
The initial derivative of the angular average vanishes by symmetry in $z'$. The replay encloses both integrals on 512 equal angular intervals.

As a function of the endpoint link the open integral is, up to a constant, a mixture $J$ of translates of $f_5$ by products of the three links. Its constant coefficient is one. In representation one the mean product matrix has norm at most $v^3$ by conditional independence. For bounds $a_k$ on the absolute character coefficients of $f_5$ replace $a_1$ by $v^3 a_1$. With an omitted character norm at most $E$,
$$
  \|J-1\|_\infty\le R=\sum_{k=1}^{16}d_k a_k+E,\qquad
  \|J-1\|_2\le \left(\sum_{k=1}^{16}a_k^2+E^2\right)^{1/2}.
$$
This is the same matrix norm calculation as above, with a normalized Fourier coefficient $a_k/d_k$ in each mode before translation. For $R<1$ use $\sigma\le\|J-1\|_2[-\log(1-R)]/R$ by the scalar log inequality, with value one for the multiplier at zero. In all cases one also has $\sigma\le\frac12\log(\max f_5/\min f_5)$.

For a further estimate replace $a_2$ by $v_2^3 a_2$. The first nonconstant block of $J$ is a real linear form in the quaternion, hence after rotation it equals $\alpha' t$ with $0\le\alpha'\le\alpha=2a_1$. The remainder $J-1-\alpha't$ has supremum and $L^2$ bounds $\delta,\epsilon$ given by the preceding two sums starting at $k=2$. If $\alpha+\delta<1$, the mean value theorem in the remainder gives
$$
 \sigma\le
 \left(\sum_{j\ge1}\frac{H_{2j-1}}{j}\frac{\binom{2j}{j}}{j+1}
                  (\alpha^2/4)^j\right)^{1/2}
            +\frac{\epsilon}{1-\alpha-\delta}.
$$
Here $H_l=\sum_{i=1}^l1/i$. The sum comes from squaring the log series for $1+\alpha't$ and using the even Haar moments of one coordinate on $S^3$. The odd moments vanish. The checker keeps ten terms and uses $H_{2j-1}/j\le2$ and moments at most one on the tail.

The replay uses [the polynomial character enclosures](scripts/wilson_mk_interval.py) to level five. In each coefficient interval it covers the normalized interval coordinate by 8 subintervals and $[-1,1]$ by 256 subintervals for $t$. It evaluates the retained Chebyshev polynomials and their first two derivatives with balls. For the omitted modes the derivative errors are bounded by $18^2E$ and $18^4E$, using the Markov polynomial inequality twice on each character and the fourth-convolution tail $E=H^4/18^6$. Indeed the per-mode terms in this tail are $(d_k|a_k^{\rm in}|)^4/d_k^6$, and $d_k\ge18$ there. Run §7's checks for the table.

## 7. Replay and scope

Run `python3 -B scripts/wilson_window_gauge.py` from the repository root or add `--bits 256`. The bounds in (1)–(3) use only §§2–5, the previous window inequality and scalar arithmetic. Section 6 requires the additional level-five character enclosures. The replay checks the scalar and interval bounds. The conditional integration, Fourier counting and antisymmetry arguments are analytic.

At $b=2.5$ the raw-log estimate (7) still exceeds the target. A bound on a bounded odd score gives no comparable bound on the raw log without a tail estimate. The five unresolved changes in (2) or (3) still involve the fine Wilson kernel. No gap conclusion at that coupling follows here.
