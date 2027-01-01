# Rare Wilson signals in boxes of links

[Full box volume bound](WILSON_DENSE_BOXES.md) · [Least-action extension](WILSON_BOX_EXTENSION.md) · [Sparse links](WILSON_SPARSE_LINKS.md) · [Scattered graphs](WILSON_SCATTERED_LINKS.md) · [Elementary squares](WILSON_HOLONOMY_TAILS.md) · [Two periods](WILSON_SLAB_PERIODS.md)

A box can contain many intersecting loops. We estimate the joint density of **all** its independent loop coordinates, even far into the tails. Together with total variation decay this bounds the correlation of arbitrary square-integrable readings relative to their own standard deviations. In particular a reading may select an event of vanishingly small probability.

The [variable collar construction](WILSON_VARIABLE_COLLAR.md) reduces the needed enlargement to a constant multiple of the side at each fixed tolerance. The [full box result](WILSON_DENSE_BOXES.md) then gives a density cost proportional to volume in the logarithm. Sections 3, 4 and 7 below supply the marked moment, the Dirichlet integral and the squared Hellinger comparison used there.

## 1. Records and estimates

Use the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson cube of side $n\ge b$ in ticks, with $b$ sufficiently large. Use probability Haar on each positive link, and write
$$
 d(U)=1-\tfrac12\operatorname{Tr}U=\tfrac12|1-U|^2,\qquad
 X_f=b\,d(U_f)
$$
in unit quaternions. The action is $\sum_f X_f$ with one orientation per plaquette. Use minimum periodic vertex sup distance. Let
$$
 1\ll L\le\lfloor (b/2)^{1/29}\rfloor
$$
be integral. Fix $0<\beta<1/4$, choose
$$
 0<\tau<\min\{1/4,(1-4\beta)/(3-4\beta)\},\qquad
 \delta=\tau/3 ,
$$
and for $s\ge1$ take the integer $M=M(s,\delta)$ of [the extension estimate (1)](WILSON_BOX_EXTENSION.md#1-a-finite-buffer-suffices). Thus
$$
        8(s+1)\le M\le\exp(C_\delta(s+1)^3).
$$
We take $M\le L$. Constants denoted $C_\beta$ use one such fixed choice of $\tau$ and can increase from line to line.

A record consists of the raw links of $k$ translated boxes $Q_s=[-s,s]^4$ in lattice coordinates. Require their concentric enlargements $Q_M$ to be pairwise at distance at least three. Any function of any subcollection of those links is allowed. For two records $X,Y$ of $k_1,k_2\ge1$ boxes suppose the cores of one record are at distance at least $4L$ from the cores of the other, with the enlarged boxes of the union still at distance at least three. Let $R$ be the joint law and $P$ the product of the two marginals. Then
$$
 \boxed{\displaystyle
 I(X;Y)\le \log(1+\chi^2(R\|P)),\qquad
 \chi^2(R\|P)\le
 e^{C_\beta (k_1+k_2)M^{10}}
 \left(\frac{\min(k_1,k_2)}{L}\right)^{2\beta}.}                  \tag{1}
$$
Here $\chi^2(R\|P)=\int(dR/dP-1)^2dP$ and the information uses natural logs. The absolute correlation coefficient of any two readings is at most $\sqrt{\chi^2(R\|P)}$.

Place a real reading $F$ of a record of $k$ boxes in a slab of width $w$ ticks, with $n-2w\ge16L$. Only the links used by $F$ have to be in the slab. Discard unused boxes. Put $m_n=\mathbb E_n F$ and assume $0<\operatorname{Var}_n F<\infty$. For the [touching reflected measure](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling) with signed tick energies $E_i-E_j$, we obtain
$$
 \boxed{\displaystyle
 \frac{\nu_{F-m_n}(E\le\theta)}{\operatorname{Var}_n F}
 \le \min\left\{1,\
      e^{8L\theta+C_\beta kM^{10}}\left(\frac{k}{L}\right)^\beta
     \right\},\qquad\theta\ge0.}                                  \tag{2}
$$
The estimate includes transitions between states at arbitrarily high absolute energy. Section 6 gives the growth conditions and the consequence for *any* arrangement of a fixed number of links.

## 2. Coordinates and the density estimate

Fix a rooted spanning tree in each $Q_s$. It leaves
$$
          r=4(2s)(2s+1)^3-(2s+1)^4+1
$$
off-tree edges, called chords. With $R_v$ the tree transport from the root to $v$, put $q_e=R_u U_e R_v^{-1}$ for each chord $e=uv$. The map from the raw links to the tree links and these $q_e$ preserves product Haar. Under a vertex gauge $U_e\mapsto g_u U_e g_v^{-1}$ the tuple is conjugated by the single root value.

Gauges equal to identity at the roots leave the tuples fixed. Independently averaging all other core vertex gauges makes the tree transports independent Haar, hence also the tree links by triangular change of variables. The Wilson law is invariant under this averaging, which works jointly on any disjoint list of cores. Thus conditional on the tuples the tree links are independent Haar. In particular the joint-to-product likelihood ratio for the raw records depends only on the tuples. There is no requirement that the readings be gauge invariant.

Use $A(q)$ from [the extension estimate](WILSON_BOX_EXTENSION.md), the minimum of $\sum_{f\subset Q_M}d(U_f)$ over the whole enlarged box with free boundary and prescribed core tuple. This is a continuous function invariant under simultaneous conjugation. Use the particular tree of each core in taking this minimum. For $k$ boxes set
$$
  \mathcal A=b\sum_{j=1}^k A(q^{(j)}),\qquad
  d\sigma=\bigotimes_{j,e} b^{3/2}dq^{(j)}_e ,
$$
where each $dq$ is probability Haar. The scaled reference $\sigma$ need not have mass one. The tuple density $p_k$ relative to it satisfies
$$
 \boxed{\displaystyle
 e^{-C_\tau kM^{10}}e^{-(1+\tau)\mathcal A}
 \le p_k\le e^{C_\tau kM^{10}}e^{-(1-\tau)\mathcal A}.}           \tag{3}
$$

For use below, [the filling estimate (2)](WILSON_BOX_EXTENSION.md#1-a-finite-buffer-suffices) gives $\sum_e |1-q_e|^2\le C(s+1)^p A(q)$ for an absolute power $p$. Hence for every fixed $c>0$,
$$
 \int e^{-c\mathcal A}\,d\sigma
     \le \exp\{C_c k(s+1)^4\log(2+s)\}.                           \tag{4}
$$
Indeed each one-link scaled integral is at most $C_c(s+1)^{3p/2}$. At principal angle $t\in[0,\pi]$ the Haar radial density is $(2/\pi)\sin^2 t$ and $|1-q|\ge2t/\pi$.

## 3. Upper density

For a deterministic set of faces $\mathscr F$ and any fixed $0<a<1$ we use
$$
     \mathbb E \exp\left(a\sum_{f\in\mathscr F}X_f\right)
                   \le \exp(C_a|\mathscr F|).                     \tag{5}
$$
This is [the marked integral (4)](WILSON_HOLONOMY_TAILS.md#3-upper-density-and-the-marked-integral) with the same argument for each fixed $a$. Mark all unit four-cells containing any selected face, paying $a/4$ times the sum of all face prices in each marked cell. Every selected face occurs four times. All remaining Wilson coefficients are at least $(1-a)b$. Along each axis the two static end multipliers of a strip agree and the crossing operator is positive. Schatten Hölder followed by strip repetition in all four directions costs at most the marked fraction of $\log[Z((1-a)b)/Z(b)]$, which is $O_a(n^4)$ by the [tree-cap and open-chain estimates](WILSON_MARKED_RECTANGLES.md#2-moment-on-a-rectangular-torus). There are at most $4|\mathscr F|$ marked cells.

Take $\mathscr F$ to be all faces of the enlarged boxes and $a=1-\tau$. Tilt by the exponential in (5) and normalize. The conditional law of a single chord given every other link now has density proportional to $\exp(h\cdot U)$ with $|h|\le6b$. A cap of angular radius $b^{-1/2}$ at a maximum gives an upper bound $C b^{3/2}$ for the normalized density against Haar. Condition first on every link except the chords. Reveal the chords one at a time. Given all nonchords and the previous chords, the next law is a mixture of its full conditional laws and retains this bound. This accounts for faces containing multiple chords.

All tree transports are fixed in this conditioning. The joint tuple density under the tilt relative to $\sigma$ is therefore at most $C^{kr}$. In undoing the tilt, $\sum_{f\in\mathscr F}X_f\ge\mathcal A$ pointwise and the normalizing factor costs at most $\exp(C_\tau kM^4)$ by (5). This proves the upper estimate in (3).

## 4. Lower density

Write an enlarged box as $[0,l]^4$, $l=2M$. An interior edge has all three transverse coordinates strictly interior. Freeze every edge outside these interior sets. Every face touching an interior edge is in that same box, so the conditional interiors are independent. We use **all** faces of each box in its conditional integral, including the constant boundary terms. The counts of interior vertices, interior edges and free edges after gauge fixing are
$$
      V=(l-1)^4,\qquad E=4l(l-1)^3,\qquad
      D=E-V=(3l+1)(l-1)^3 .
$$
A forest with one path from each strict interior vertex to a boundary root and no joins between boundary vertices uses $V$ edges. Given its edge values, the gauge making them identity with fixed boundary is determined. The other $D$ interior edges undergo Haar-preserving left and right multiplications. The action in the new variables is independent of the original forest values, so those values integrate with product Haar and factor one.

**Normalizer at arbitrary fixed boundary.** In each interior transverse column use the vertical edges from level $0$ through level $l-1$ as the forest, omitting the last edge from $l-1$ to $l$. For each free transverse edge at level $t=1,\ldots,l-1$ retain its plaquette with the corresponding edge at level $t-1$. The two vertical sides are forest edges or frozen. There are $3l(l-1)^3$ such faces. For each of the $(l-1)^3$ remaining vertical edges in the top strip at spatial vertex $x$, retain the top-strip face to $x-e_1$. The other vertical edge there is at smaller $x_1$ or frozen.

Drop the costs of all other faces. Integrate the last vertical edges in decreasing $x_1$, then the transverse edges in decreasing level. At each step the variable appears once in one remaining face. The resulting factor is $\int e^{-b d(U)}dU\le C b^{-3/2}$ by the radial estimate used for (4). Thus each Dirichlet normalizer is at most
$$
                         C^D b^{-3D/2}.                            \tag{6}
$$

**A boundary event.** By (5) and Jensen the expected sum of all boundary face prices $X_f$ is at most $C kM^3$. With exterior probability at least $1/2$ the sum is at most $2C kM^3$. On this event, a gauge on the boundary vertices gives
$$
             b\sum_{\text{boundary edges}}|1-U_e|^2
                              \le C k M^{10}.                     \tag{7}
$$
Here and throughout the boundary is the cubical complex of facets. To verify (7), choose at each boundary vertex $v$ one coordinate at an extreme, zero or $l$. Use a monotone path from the origin to $v$, doing this coordinate first and then the others in fixed order. It stays on the boundary. Use its transport as the vertex gauge. For a boundary edge, both endpoints share an extreme coordinate transverse to that edge. If both paths use this coordinate first, inserting the edge costs at most $4l$ adjacent square swaps on that facet.

Changing the chosen extreme coordinate at a vertex costs $O(l^2)$ boundary swaps. If a coordinate is zero, all monotone paths lie in that lower facet and arbitrary reordering works. Otherwise the two chosen coordinates are both $l$. Bring the second full run immediately after the first with the first coordinate fixed at $l$, and order the remainder identically in the two paths. Interchange the two full runs in their coordinate plane with the other coordinates zero. All swaps stay on the boundary. Each swap changes transport by at most the largest boundary face chord. Thus in one box the squared chord of any gauged boundary link is at most $C l^4\sum_{f\subset\partial Q_M}|1-U_f|^2$. Sum over $O(l^3)$ boundary edges per box to obtain (7). The gauge extends by identity on strict interior vertices. It preserves the conditional integral by change of variables and leaves all core links unchanged.

**Prescribing the exact chords.** For the numerator choose a different forest. Wire the boundary vertices to one vertex and extend the core tree to a spanning tree of this graph of interior edges. The graph is connected and the other core edges would create cycles, so no core chord is selected. Undo the wiring to obtain the required forest.

For any original forest values, let $g$ be the value at the core root of the gauge setting the forest to identity. In this gauge, to realize a raw tuple $q$ we need the $r$ core chord links to be $gq_e g^{-1}$. This prescription has unit Haar Jacobian. To locate a center for the other $D-r$ integrations, take the [compact realization](WILSON_BOX_EXTENSION.md#1-a-finite-buffer-suffices) of $q$ with cost at most $(1+\delta)A(q)$ and identity boundary. Set its forest to identity with boundary gauge fixed, writing $h$ for its resulting gauge value at the core root. Conjugate that entire reference field by $gh^{-1}$. Its forest and boundary are still identity, its price is unchanged, and its core chords now have the exact required values. The subsequent replacement by the actual boundary data in (7) uses no further change to any core edge.

Keep the prescribed chord values fixed. Integrate the other $D-r$ links per box in angular balls of radius $b^{-1/2}$ about their reference centers. For every face, the chord between the actual and reference products is bounded by the sum of the four corresponding edge errors, by bi-invariance. Each edge enters at most six faces. Using (7) and $D\le CM^4$ gives
$$
 b\sum_{f\in\mathscr F}|U_f-U_f^{\rm ref}|^2\le C kM^{10}.
$$
Apply $|x+y|^2\le(1+\delta)|x|^2+(1+1/\delta)|y|^2$. On these balls,
$$
 \sum_{f\in\mathscr F} X_f
        \le (1+\delta)^2\mathcal A+C_\tau kM^{10}
        \le (1+\tau)\mathcal A+C_\tau kM^{10}.
$$
The product Haar volume for those integrations is at least $(c b^{-3/2})^{k(D-r)}$. Divide by the product of (6). This leaves $b^{3kr/2}$ against probability Haar on the tuples, absorbed in $\sigma$. The argument bounds the density integral pointwise for each tuple and forest assignment, so no measurable selection of minimizing fields is needed. Average over the forest values and the good exterior event of probability at least $1/2$. This proves the lower estimate in (3).

## 5. From densities to signed energy

Use the two records of §1. In the scaled references write $p_X,p_Y$ for their tuple densities and $p_{XY}$ for the joint tuple density. Put
$$
 K=k_1+k_2,\qquad U=\mathcal A_X+\mathcal A_Y,\qquad
 \Delta=|p_{XY}-p_Xp_Y|.
$$
The [sparse-link estimate (2)](WILSON_SPARSE_LINKS.md#1-estimate) with either record as the observed set gives
$$
 T=\int\Delta\,d\sigma\le
         C(s+1)^3\sqrt{\min(k_1,k_2)/L}.                           \tag{8}
$$
Indeed each component has at most $C(s+1)^4$ edges and side at most $2s$. The mean hypothesis holds by [the direct estimate (13)](WILSON_MEAN_DIRECT.md) and the conditions on $n,b,L$. Here total variation uses tests bounded in modulus by one.

Let $\alpha=4\beta$. By our choice of $\tau$,
$$
           \epsilon=(2-\alpha)(1-\tau)-(1+\tau)>0 .
$$
Use (3) on $\Delta^{2-\alpha}$ and on the denominator. The tree variables cancel as explained in §2. Hölder and (4) now give
$$
 \begin{aligned}
 \chi^2(R\|P)
   &=\int\frac{\Delta^2}{p_Xp_Y}\,d\sigma\\
   &\le e^{C_\tau KM^{10}}\int\Delta^\alpha e^{-\epsilon U}\,d\sigma\\
   &\le e^{C_\tau KM^{10}} T^\alpha
         \left(\int e^{-\epsilon U/(1-\alpha)}d\sigma\right)^{1-\alpha}
    \le e^{C_\beta KM^{10}}T^\alpha .
 \end{aligned}                                                     \tag{9}
$$
Absorb the polynomial in $s$ from (8) into the exponential. Jensen applied to the log likelihood under $R$ proves the information inequality. Cauchy–Schwarz under $P$ against a product of centered unit-variance readings proves the correlation bound. Both (1) and the correlation bound pass to subrecords, since projection averages the likelihood under the product law.

For (2) take the reflected copy across a free gap of $j=8L$ ticks. The other gap $n-2w-j$ is at least $8L$. Each used $Q_s$ meets the reading's support, so its vertices are within $2s$ of that support, and those of $Q_M$ within $2M$. Hence the core records are at least $8L-4s\ge4L$ apart and the enlarged records at least $8L-4M\ge4L$ apart. Reflection can invert normal links and preserves the raw law. By (1) the absolute reflected covariance is bounded by
$$
                 e^{C_\beta kM^{10}}(k/L)^\beta\operatorname{Var}_n F .
$$

For clarity, in Perron-normalized transfer units let $\lambda_i=e^{-E_i}$ denote the positive eigenvalues and $A$ the slab insertion for $F-m_n$. With the long gap on the column index, [the touching trace](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling) has weights $\lambda_j^{n-2w}|A_{ij}|^2/\sum_l\lambda_l^n$ for positive columns. Its total is at most $\operatorname{Var}_n F$ by Cauchy–Schwarz. Opening the first gap by $8L$ multiplies positive-pair weights by $(\lambda_i/\lambda_j)^{8L}$ and kills any null rows, which only contribute at positive infinite energy. The new reflected covariance is consequently the nonnegative integral
$$
                    \int_{\mathbb R} e^{-8LE}\,d\nu_{F-m_n}(E).
$$
These formulas extend from bounded readings by truncation in ordinary $L^2$. The touching and separated quadratic forms are continuous there by ordinary Cauchy–Schwarz, so their weighted arrays of insertion entries converge in their respective squared norms and agree entrywise on positive pairs. Bound the exponential below by $e^{-8L\theta}$ on $E\le\theta$ to obtain (2).

There is also a [two-period test](WILSON_SLAB_PERIODS.md#1-what-to-measure) for the **padded** mark. Add $4L$ unused ticks next to the touching cut, making the slab width $w+4L$. Denote its touching centered covariance by $C_t^*$ at time period $t$, using the same spatial torus. With ordinary partition functions $Z_t$ and means $m_t$,
$$
 0\le C_n^*-\frac{Z_{2n}}{Z_n^2}
        [C_{2n}^*+(m_{2n}-m_n)^2]
 \le e^{C_\beta kM^{10}}(k/L)^\beta\operatorname{Var}_n F .        \tag{10}
$$
The first inequality follows from [the column identity (3)](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling), and the second from the bound just proved on $C_n^*$ itself. Both periods give finite second moments since at fixed $n,b$ their slab densities relative to Haar are bounded above and below. Formula (2) uses the original slab without padding.

## 6. Growth and arbitrary finite clusters

Take $L=\lfloor (b/2)^{1/29}\rfloor$, $n\theta=O(1)$ and $n-2w\ge16L$. For each fixed $\beta<1/4$ as in §1, the conditions
$$
             (s+1)^3=o(\log\log b),\qquad
             1\le k\le(\log b)^{1-\eta}
                 \quad\text{for some fixed }\eta>0
$$
give $M=(\log b)^{o(1)}$, so $M\le L$ eventually and $C_\beta kM^{10}=o(\log b)$. With the separation in §1 the variance fraction in (2) is bounded by $b^{-\beta/29+o(1)}$. For a family satisfying the separation eventually for **each** fixed $\beta<1/4$, this gives
$$
     \frac{\nu_{F-m_n}(E\le\theta)}{\operatorname{Var}_n F}
                         \le b^{-1/116+o(1)} .                     \tag{11}
$$
Indeed take the upper limit of the logarithm divided by $\log b$ first, then let $\beta$ increase to $1/4$. No uniform control in $\tau\downarrow0$ is needed. For instance a minimum distance between distinct box centers of at least $(\log b)^a$ for any fixed $a>0$ suffices. A single box has no separation condition. For bounded $s$ and separation at every fixed tolerance the same conclusion holds for $k=o(\log b)$.

For any **fixed** number $N$ of arbitrary links, (11) holds without restrictions on their relative positions within the slab. To see this, begin with at most $N$ unit-radius boxes, each centered at one endpoint of its link. At a given common radius $s_j$ use $M_j=M(s_j,\delta)$. If two enlargements are closer than three, their centers are at distance at most $2M_j+3$. Merge those two cores into one centered at the first center, using radius
$$
                     s_{j+1}=s_j+2M_j+3 .
$$
Increase the radii of the remaining cores to the same value. The new record contains every original link. Repeat until the separation holds or one box remains. At most $N-1$ mergers occur. For each fixed $\beta,N$ all radii in this construction are bounded independently of locations and $b$, and eventually every enlargement fits with $M_j\le L$. Project to the original links as in §5. This also covers any fixed number of clusters of uniformly bounded size, including intersecting loops. For two such records at distance at least $8L$, separate coverings give (1) with constants depending on their sizes and $\beta$.

These estimates exclude a positive limiting fraction of low signed spectral mass for the specified readings. The number of links in a general fixed physical region can grow much faster than allowed here. A uniform mass gap for the Wilson theory would require control beyond these records.


## 7. A stronger comparison in squared Hellinger distance

Write $H^2(P,Q)=\int(\sqrt p-\sqrt q)^2$ in any common dominating measure. The proof of [sparse links (2)](WILSON_SPARSE_LINKS.md#1-estimate) gives the stronger estimate
$$
 \mathbb E H^2(\mathcal L(U_S\mid\mathcal E),\mathcal L(U_S))
                   \le C P_S/L,\qquad
 P_S=\sum_i m_i(1+s_i)^2 ,                                        \tag{12}
$$
where $m_i$ is the number of edges in component $i$, $s_i$ its least containing side in ticks, and the exterior information $\mathcal E$ uses links at distance at least $4L$ from $S$. In particular $P_S\le Ck(s+1)^6$ for the cores here. We give the change to that proof, including the costs of failures.

Squared Hellinger distance is at most two and at most the total variation in (8). It is convex under common mixtures and contracts under probability kernels, by Cauchy–Schwarz on the affinity $\int\sqrt{pq}$. Its square root is a distance by the triangle inequality in $L^2$. We can assume $P_S\le cL$ for a small absolute $c$, and write $m=\sum_i m_i$. Use the suitable translation, the freezing of the unused links and the joint success decomposition of [sparse links §§2–4](WILSON_SPARSE_LINKS.md#2-choosing-one-packing). Its fixed reference is the product of the unshifted Gaussian outputs $B_j z_j$ followed by the gauge randomization kernel. It is independent of the frozen values.

* Failures cost at most twice their probability by convexity, averaging to $O(m/L)$.
* On joint success, replacing the chart outputs by the shifted full Gaussian outputs $B_j z_j+a_j$ costs at most the [total variation error of the change of variables](WILSON_SPARSE_LINKS.md#4-exact-group-products-in-total-variation), bounded by $C m^{5/2}L^{-3}+Cm e^{-cL^5}\le Cm/L$.
* Removing the shifts costs at most $C\sum_j|a_j|^2$ in squared Hellinger distance. Indeed translate the independent standard inputs by $T_j a_j$, with $B_jT_j=I$ and $\|T_j\|\le4$. The affinity for a standard normal and its translate by $v$ is $e^{-|v|^2/8}$ by completing the square. Weight by the joint success probability, at most each individual $\alpha_j$. The expected cost is at most $CP_S/L$ by [the shift estimate (6)](WILSON_SPARSE_LINKS.md#3-cycle-coordinates-and-the-boundary-shift).

Combine the success costs with the squared triangle inequality. Averaging conditional laws down to $\mathcal E$ and then to the unconditional law contracts the respective costs to the fixed reference. Another squared triangle inequality proves (12).

For the joint law of §5 and the product of marginals, (12) implies $H^2(R,P)\le C(s+1)^6\min(k_1,k_2)/L$ by disintegrating over either record. In (9) set $h=|\sqrt{p_{XY}}-\sqrt{p_Xp_Y}|$. Since $\Delta=h(\sqrt{p_{XY}}+\sqrt{p_Xp_Y})$, extracting $h^{2\alpha}$ from $\Delta^2$ leaves a factor bounded by
$$
 e^{C_\tau K M^{10}} e^{-(2-\alpha)(1-\tau)U}.
$$
The same Hölder argument gives
$$
 \chi^2(R\|P)
 \le e^{C_\beta K M^{10}}
              \left(\frac{\min(k_1,k_2)}{L}\right)^{4\beta}.        \tag{13}
$$
Thus already with the original boxes the power $\beta$ of $k/L$ in (2) and (10) can be replaced by $2\beta$, with a larger constant. Under the corresponding hypotheses of §6 the exponent in (11) improves to $1/58$.


## 8. Conditional laws and separation on both sides

We can improve the power once more by allowing sufficiently large fixed buffers for each $s,\tau$. Set $\zeta=\tau/4$. In addition to the compact realization used in §4, take $M$ sufficiently large for the [two-sided cutoff estimate](WILSON_BOX_EXTENSION.md) at tolerance $\zeta$. The same size bounds $8(s+1)\le M\le\exp(C_\tau(s+1)^3)$ hold after increasing the constant. Compact realizations continue to work on larger boxes by prolongation with identity, since the free minimum is nondecreasing under enlargement.

In one enlarged box write $W$ for all fixed boundary links, $H(U)=\sum_{f\subset Q_M}d(U_f)$ for the unscaled price, and
$$
                  B(W)=\min_{U:\,U|_{\partial Q_M}=W} H(U).
$$
The **additional geometric input** in this section is
$$
       A(q(U))+B(W)\le(1+\zeta)H(U)
                          \quad\text{for every }U .                \tag{14}
$$
The same tuple $q$ and enlarged box must be used for (3) and (14). The two terms are separately minimized. An upper bound on each by $H(U)$ individually would lose the needed coefficient.

### Conditional density at arbitrary boundary

Let $Z_W(t)$ be the integral over the interior edges in that box, at coefficient $t$ with all faces included. For $b$ sufficiently large depending only on $\zeta$, (6) and a lower volume bound give
$$
 \begin{aligned}
 Z_W(\zeta b)&\le (C_\zeta)^D b^{-3D/2},\\
 Z_W(b)&\ge b^{-3D/2}
          \exp\{-C_\zeta M^4-(1+\zeta)b B(W)\}.
 \end{aligned}                                                     \tag{15}
$$
For the second inequality take a minimizer for $B(W)$, set any Dirichlet forest to identity, and integrate the $D$ remaining links in angular balls of radius $b^{-1/2}$ about this field. The forest integration has factor one. There is no boundary perturbation. The squared edge errors summed over faces cost $O(M^4/b)$, giving (15) by the squared triangle estimate of §4.

Set $a=(1-\zeta)/(1+\zeta)$. Detach the factor $e^{-\zeta b H(U)}$ from the density. By (14) the remaining factor is at most
$$
                  e^{-a b A(q(U))-a b B(W)} .
$$
In the normalized law at $\zeta b$, the conditional chord bound of §3 holds at every boundary. Indeed all chords are interior, and conditioning on every other link gives the same bound $C b^{3/2}$. Revealing chords successively again gives a tuple density at most $C^r$ against the scaled reference. Using (15), $a\ge1-\tau$ and $1+\zeta-a\le3\zeta\le\tau$ proves
$$
        p(q\mid W)\le
        \exp\{C_\tau M^4-(1-\tau)bA(q)+\tau bB(W)\}.               \tag{16}
$$

For $k$ boxes, let $\mathcal E$ be any exterior information using only links at distance at least $L$ from the cores, so it uses no interior edge of any $Q_M$. Indeed each such interior edge has a vertex at distance at most $M-s<L$ from its core. Freeze all noninterior links first, multiply (16), then average down to $\mathcal E$. Writing $p_{\mathcal E}$ for the conditional tuple density, this gives
$$
 \begin{aligned}
 p_{\mathcal E}(q)&\le e^{C_\tau k M^4-(1-\tau)\mathcal A(q)}\,Y,
   &Y&=\mathbb E\left[\exp\left(\tau b\sum_j B(W_j)\right)
                                  \,\middle|\,\mathcal E\right]\ge1,\\
 \mathbb E Y^u&\le e^{C_{\tau,u} kM^4}
   &&\text{for fixed }u\ge1,\quad u\tau<1 .                       \tag{17}
 \end{aligned}
$$
The second line follows from Jensen, $B(W_j)\le H(U_j)$ for the actual realization, and (5) on the disjoint face sets. This is an averaged moment bound on the boundary factor. It does not require pointwise smallness of all boundary fields.

### Comparing with the whole exterior

Let $\alpha=4\beta$ and $\epsilon$ be as in §5. Given $\mathcal E$, the tree links are still independent Haar given the tuples, by the same gauge averaging as in §2, since the gauges there leave the exterior fixed. Write $p$ for the unconditional tuple density, $h=|\sqrt{p_{\mathcal E}}-\sqrt p|$ and $\mathcal R$ for the full raw record. Applying (12) at $\lfloor L/4\rfloor$ gives
$$
                    \mathbb E\int h^2\,d\sigma
                                \le C k(s+1)^6/L.
$$
By (3), (17) and the extraction in §7,
$$
 \mathbb E\int \frac{(p_{\mathcal E}-p)^2}{p}\,d\sigma
 \le e^{C_\tau kM^{10}}
       \mathbb E\int h^{2\alpha} e^{-\epsilon\mathcal A}
                                     Y^{2-\alpha}\,d\sigma .
$$
Apply Hölder with respect to the product of exterior law and $\sigma$. The remaining moment order is $u=(2-\alpha)/(1-\alpha)$, for which $u\tau<1$ since $\tau<(1-\alpha)/(3-\alpha)$. Thus (4) and (17) yield
$$
 \boxed{\displaystyle
 \mathbb E\,\chi^2\big(\mathcal L(\mathcal R\mid\mathcal E)
                                \,\|\,\mathcal L(\mathcal R)\big)
             \le e^{C_\beta kM^{10}}(k/L)^{4\beta}.}               \tag{18}
$$
In particular the exterior reading on the other side can be any square-integrable function of all the distant links.

### Two records

For each record of §1 take the neighborhood consisting of all links with at least one endpoint at distance at most $L$ from its cores. These two neighborhoods are disjoint, and no plaquette meets both because the core sets are at distance at least $4L$. Condition on all links outside both neighborhoods. The conditional law factors between them by the Wilson action. The conditioning information qualifies as $\mathcal E$ in (18) for both records.

Write $f_{\mathcal E}(x),g_{\mathcal E}(y)$ for the two conditional likelihoods against their unconditional marginal laws. With the common exterior averaging, the joint likelihood minus one equals
$$
           \mathbb E[(f_{\mathcal E}(x)-1)(g_{\mathcal E}(y)-1)].
$$
Cauchy–Schwarz in the exterior followed by integration against the product of marginals bounds $\chi^2(R\|P)$ by the **product** of the two left sides of (18). We obtain
$$
 \begin{aligned}
 \chi^2(R\|P)&\le e^{C_\beta(k_1+k_2)M^{10}}
                              (k_1 k_2/L^2)^{4\beta},\\
 \frac{\nu_{F-m_n}(E\le\theta)}{\operatorname{Var}_n F}
     &\le \min\left\{1,\
             e^{8L\theta+C_\beta k M^{10}}(k/L)^{4\beta}\right\}.
 \end{aligned}                                                     \tag{19}
$$
For the second line use the reflected copies and the transfer calculation of §5. The power in (10) likewise improves to $4\beta$. In particular, under §6's growth hypotheses with the buffers for (14) at each fixed tolerance, the right side for the signed band at $n\theta=O(1)$ is
$$
                           b^{-1/29+o(1)} .                       \tag{20}
$$
This also applies to any fixed number of arbitrarily located links by the same finite merging argument using the larger buffers.

The dependence of this proof on the observed graph is explicit. Equations (15)–(17) use a set of prescribed chord links with transports fixed by the other links, and the two-sided estimate (14). For (18) the further inputs are the unconditional lower density, the integrability in (4), the squared Hellinger bound for the measured graph, and the independent Haar coordinates for its forest. For a different graph one must justify these inputs with the corresponding action minimum and growth costs. The full-box estimates above count every chord in $Q_s$.

