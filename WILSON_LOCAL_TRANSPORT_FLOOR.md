# A gauge cost lower bound even after local equivariant smoothing

28 December 2026 · Analytic argument for review · [Original capacity](WILSON_GAUGE_CAPACITY_FLOOR.md) · [Averaged rotation identity](WILSON_ROTATION_CURRENTS.md) · [Applications](WILSON_DAMPED_STAPLES.md)

## 1. Statement

Use four-dimensional periodic $SU(2)$ Wilson probability, $\beta\to\infty$, periods greater than $4R+8$. Consider any list of triples $c_i$ with $|c_i|\le1$,
$C=\sum_i\|c_i\|^2>0$, $\log(16n/C)=O(\beta)$ where $n$ counts sites. Select a link and a field with density $|c_i|^2/C$ relative to counting measure times Wilson probability. These conditions hold for [the critical triples](WILSON_CRITICAL_MODE_EXCLUSION.md#1-the-open-inputs). Here we need **no** update inequality or covariance of the selecting triples.

Let $L\ge1$ be an integer, $\sqrt\beta L=O(R)$, and put $\delta=\log(2+\beta)/\sqrt\beta$. For each marked link allow a different prescribed map $U\mapsto V$ into unit link fields. Assume the following with the same constants.

* $V_k$ depends only on the input links within maximum distance $L$ of $k$ and is equivariant for the ordinary two-endpoint gauge action. Use link midpoints. It suffices to have equivariance on the good inputs used below. The map is measurable everywhere.
* On inputs in those neighborhoods with all link chords to one at most $A L\delta$, the output on the central link is $K$-Lipschitz for the **maximum** input chord distance, with $K\ge1$. Here $A$ can be taken to be any sufficiently large fixed constant depending only on the geometric choices below. Assume
$$
                              K L^2\delta=o(1).                    \tag{1}
$$
These conditions concern an ordinary chart near the identity. No regularity at arbitrary rough fields is assumed.

With the initial vertex of $i$ taken as zero use $w_k=1+\min(|x_k-x_i|^2,R^2)$ and put
$$
 \mathcal C_i(V)=\inf_{|b_0|=1}
                   \sum_{k=(y,z)} |b_y-\operatorname{Ad}_{V_k}b_z|^2/w_k .
$$
The infimum allows **any** assignments on the entire torus, even chosen using all of $U$. Then for every fixed $\epsilon>0$,
$$
 \boxed{\displaystyle
  \Pr_c\big\{\log(\sqrt\beta L)\,\mathcal C_i(V)<2\pi^2-\epsilon\big\}
                                    \longrightarrow0.}             \tag{2}
$$
For bounded $L$ this is the original leading lower constant $4\pi^2$ when using $\log\beta$. In particular (2) applies to $V_k=m_k$, the normalized staple sum left by the [exact angular cancellation](WILSON_ROTATION_CURRENTS.md#2-what-is-left-after-one-cancellation-per-link). At zero sum choose a fixed member of the six staples. The local Lipschitz assumption is automatic there near the identity since the denominator stays above five for sufficiently small input chords.

## 2. A change of variables in two disjoint tubes

Work first under ordinary Wilson probability. Fix a site $y$. Draw two positively oriented square loops of side $40L$ starting there, in planes $12$ and $34$, starting in directions 1 and 3 respectively. Each loop uses $V$, with inverse links on the return legs. Write $H_1,H_2$ for their holonomies. Let a box of radius $100L$ about $y$ be good if every internal plaquette of $U$ has chord to one at most $\delta$.

On the first leg of each loop take the middle interval $16L\le j<24L$ of longitudinal link bases. At each such slice change **only** links in the longitudinal direction. With $v$ the three transverse coordinates relative to the leg, take a cutoff $\chi(v)$ equal to one for $|v|_\infty\le 3L$, zero at $|v|_\infty\ge 6L$, with differences at most $1/L$. In a common frame described next, left multiply these links by
$$
                 \exp\big(\chi(v)u/(8L)\big),\qquad
                              |u|\le 1/\sqrt\beta .                 \tag{3}
$$
Use separate parameters $u_1,u_2$ for the two tubes. The changed links are disjoint, no face contains changes of both types, and no changed link is in the input radius of any other leg.

For each tube choose a local gauge on an enlarged rectangle, say $10L\le j\le30L$, $|v|_\infty\le 9L$. Join successive transverse slices by one longitudinal line at transverse coordinate $(8L,0,0)$. Within each slice take paths from this line to each vertex by the three transverse coordinate steps in order, of either sign as needed. Multiply along the line and then along these paths to form the site gauges, so tree links become one. These gauges use **none** of the changed links in either tube. The transformation in original variables is left multiplication conjugated by the fixed tail gauges, so it preserves product Haar, and changing the signs of both parameters gives the inverse. The maps and their inverses work also on rough fields. Site gauges on the two disjoint rectangles can be extended by identity elsewhere.

On a good input the gauged links in these rectangles have chords to one at most $C_0 L\delta$. For transverse edges the two paths and the edge differ by sliding one edge through at most $O(L)$ subsequent coordinate steps, and for longitudinal edges one slides that edge along the transverse path between slices. Each slide costs at most $\delta$ by bi-invariance and a single plaquette. Thus in the relevant neighborhoods the chart in §1 applies. In this gauge every such output $V_k$ lies within $A K L\delta$ of a central sign. Indeed on the identity input the output commutes with all constant gauges and so is a sign. This includes site-dependent choices of sign.

## 3. Uniformly bounded symmetric action change

Write $S$ for the full unscaled Wilson price and $U^\pm$ for the changes with both signs. For good $U$,
$$
            \beta\{ S(U^+)+S(U^-)-2S(U)\}\le C_1 .                 \tag{4}
$$
To verify the scaling, on a changed face write $S_p=\tfrac12|A T-D B|^2$ where $A,B$ are the two forward longitudinal links, $T,D$ the transverse links at the far and near ends. After (3) the difference norm equals
$$
       |A T-\exp(-s a)\,D\,\exp(s b) B|,\qquad -1\le s\le1 ,
$$
where $a,b$ are the exponents on $A,B$, including zero at the edge of the cutoff. Thus $|a|+|b|\le C/(\sqrt\beta L)$ and $|a-b|\le C/(\sqrt\beta L^2)$. The first derivative of the moving product has norm
$|a D-D b|\le C(1/L+L\delta)/(\sqrt\beta L)$ by the chart bound. The second derivative has norm at most this times $|a|+|b|$. By (1), $L\delta=o(1/L)$, and the difference norm itself is at most $\delta+C/(\sqrt\beta L^2)$. Differentiating the half squared norm twice therefore costs at most $C/(\beta L^4)$ per face, using also $\delta=O(1/L)$. Integrate the symmetric second difference and count $O(L^4)$ faces to get (4). This estimate avoids paying for the linear variation of the action.

## 4. A lower probability for two different color directions

On the part $13L\le j<27L$ of the first leg, (3) on the full input neighborhood differs little from a gauge change. In the chosen coordinates let $h_j=\exp(-\tau_j u)$ with $\tau_j$ rising by $1/(8L)$ per step on the middle interval and constant zero before and one afterwards. A link of the pure gauge modification is $h_j U_k h_{j'}^{-1}$. The actual modification on these neighborhoods is $\exp((\tau_{j'}-\tau_j)u) U_k$. The two differ by at most $C L\delta/\sqrt\beta$, by commuting the right multiplier past a link within $C_0 L\delta$ of one. All inputs still fit the chart, taking $A$ sufficiently large. The fixed gauges used for the chart do not change. The auxiliary $h$ only needs to agree on these neighborhoods and can be extended arbitrarily.

By the Lipschitz estimate and exact equivariance the output segment product changes from $P$ to $P\exp(u)$ with error at most $C K L^2\delta/\sqrt\beta=o(1/\sqrt\beta)$. Outside that segment every output on the loop is unchanged by locality. Hence in a fixed common frame at the base,
$$
      H_j(U^+)=A_j\exp(u_j)B_j+o(1/\sqrt\beta),\qquad
                            A_j B_j=H_j(U),\quad j=1,2 ,            \tag{5}
$$
uniformly over good inputs and the parameter balls. The factors are unit and independent of the parameters. No derivative of the map $V$ was used.

Call a site successful if for every unit color $e$
$$
           \max_{j=1,2}|\operatorname{Im}H_j\times e|
                                       \ge s_0/\sqrt\beta           \tag{6}
$$
with sufficiently small fixed $s_0>0$. Independently choose $u_j$ uniformly in the three-balls in (3). For any fixed line in color space the probability that $\operatorname{Im}(A_j\exp(u_j) B_j)$ is within $s/\sqrt\beta$ of the line is $O(s)$ for each fixed $0<s<1$ and all sufficiently large $\beta$. In fact at zero the differential of the quaternion product is an isometry into a three-plane in $\mathbb R^4$. That plane intersects the two-plane of perpendicular imaginary directions in dimension at least one. Projection on one such unit direction has linear part of norm one and a uniform $O(1/\beta)$ Taylor error. Slice the uniform ball by the resulting scalar slab. This argument is uniform even at holonomies with zero real part.

If (6) fails for the true outputs then the leading pair in (5) fails with $2s_0$ for large $\beta$. The shorter of their imaginary parts must be within $4s_0/\sqrt\beta$ of the line of the longer, by the triangle inequality for perpendicular projections. Ignore the ordering in each case and condition on the other vector. Zero vectors in the leading pair have probability zero. Thus at least $3/4$ of the parameter pairs give success for each good initial configuration, choosing $s_0$ small enough.

For fixed good input at least half of the parameter pairs have
$\beta(S(U^+)-S(U))\le C_1/2$ by (4) and sign symmetry. At least $1/4$ therefore have this and success together. Integrate over good inputs and use the Haar change of variables at fixed parameters. All transformations are internal, so also conditionally on the exterior of the box,
$$
          \Pr(\text{success}\mid{\rm out})
                \ge \tfrac14 e^{-C_1/2}\Pr(\text{good}\mid{\rm out}). \tag{7}
$$
Consequently the probability of **success or a bad box** is bounded below by a positive constant uniformly in the exterior. This step does not require good boxes at every location.

## 5. A positive density of successful sites

Use $m=\lfloor c\sqrt\beta L\rfloor$ for fixed $c>0$ small enough that $4m+8<R$ eventually. In the cube $B_m$ about the marked root, split all sites into residue classes modulo $210L$ on each axis in lifted lattice coordinates. Every class has $N\asymp(m/L)^4\asymp\beta^2$ sites. Their boxes have disjoint internal links and no shared interactions. Given the other links the indicators in (7) for success or bad box are independent, since the output loops use only internal inputs. Except with probability $e^{-c_2N}$ at least $c_3 N$ of them occur, for fixed positive $c_2,c_3$. For example apply Markov to the exponential of minus their sum and use the uniform lower bound.

The probability that at least $c_3N/2$ of these boxes are bad is at most $e^{-c_4 N\log^2(2+\beta)}$ for large $\beta$. Pick $j=\lceil c_3N/2\rceil$ boxes and one offending plaquette in each. Each has price above $\delta^2/2$. By [the sparse erasure bound](WILSON_SPARSE_PRICE_ERASURE.md#1-erasure-on-arbitrary-periodic-rectangles), the probability for the chosen faces is at most
$$
      e^{-\beta j\delta^2/2}(2+\beta)^{C j}.
$$
The union costs at most $2^N(C L^4)^j$, negligible since (1) gives $L\le\beta^{1/4}$ eventually. Taking all classes, a fixed positive fraction of **all** sites in $B_m$ are successful except on ordinary probability at most $\exp(-c_5\beta^2)$. Summing over roots with $|c_i|^2\le1$ costs at most $4n/C=\exp(O(\beta))$. This proves the same high probability conclusion in the selected law, with room to spare.

## 6. From the loops to the claimed coefficient

Write $D$ for the cost of a single assignment in §1, $g_y=|b_y|$. At a successful site telescope along each loop using (6) and
$|b_y-\operatorname{Ad}_H b_y|=2|\operatorname{Im}H\times b_y|$.
The squared loop error is bounded by its length times the sum of the squared link errors along it. Each link occurs for at most $O(L)$ translated starting sites since the paths consist of a fixed number of segments of length $40L$. Consequently
$$
           \sum_{\rm successful}g_y^2
                      \le C_6\beta L^2 m^2 D\le C_7 m^4 D.
$$
By the scalar cube Poincaré inequality and $|g_y-g_z|\le |b_y-\operatorname{Ad}_{V_k} b_z|$, $\sum_{B_m}|g-\bar g|^2\le C_8m^4 D$. The positive fraction gives $m^{-4}\sum_{B_m}g^2\le C_9 D$. Use the [unit radial flux](WILSON_GAUGE_CAPACITY_FLOOR.md#3-a-discrete-unit-flux), supported in $B_m$, whose weighted squared norm is $(\log m)/(2\pi^2)+O(1)$ and whose sink has maximum density $O(m^{-4})$. Pair it against $g$ with $g_0=1$. This gives
$$
                1\le\left(C_{10}+
                       \sqrt{\frac{\log m}{2\pi^2}+O(1)}\right)\sqrt D .
$$
This event works for every assignment. Infimize and use $\log m=\log(\sqrt\beta L)+O(1)$ to get (2).

The theorem concerns the unsigned cost for the output links of the given map. It does not bound arbitrary signed derivative pairings, scale-dependent nonlocal corrections, or maps outside the regularity range (1).
