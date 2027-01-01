# Rare plaquette holonomies in the ordinary Wilson ring

[Sparse link estimates](WILSON_SPARSE_LINKS.md) · [General cycles](WILSON_SCATTERED_LINKS.md) · [Thermal limitations](WILSON_RARE_BAND.md) · [Two periods](WILSON_SLAB_PERIODS.md) · [Finite checks](scripts/wilson_holonomy_tails.py) · [Record](data/wilson_holonomy_tails.json)

At weak coupling, a total variation bound for a sparse record controls bounded tests but may say little about tests divided by a tiny standard deviation. For well-separated elementary plaquettes, the local Wilson action supplies an additional estimate. Forcing a prescribed holonomy on a plaquette costs strictly less than the lower bound on the action of two copies of that fluctuation. The resulting joint density bound gives **maximal correlation decay**, including readings of arbitrarily rare events with their own ordinary variance normalization.

The estimate covers a growing number of separated squares, optionally joined by tree paths. It controls the whole low signed band, including transitions between arbitrarily high absolute energies. It gives no uniform exponential decay in physical time for a general spatial cut.

## 1. Statement

Use the ordinary isotropic four-dimensional periodic $SU(2)$ Wilson cube of side $n$ in ticks with probability Haar, $n\ge b$, $b$ sufficiently large. For $U$ a unit quaternion write $\vartheta(U)=\arccos(\operatorname{Tr}U/2)$ and $d(t)=1-\cos t$. The action is $\sum_f X_f$, $X_f=b\,d(\vartheta(U_f))$, one orientation per plaquette. Fix a sufficiently large integer
$$
                 1\ll L\le\lfloor (b/2)^{1/29}\rfloor .
$$
All graph distances below use minimum periodic vertex sup distance.

A record consists of the raw links of a deterministic graph. Require that there are $k$ elementary squares whose boundaries belong to the graph, pairwise at distance at least three. Deleting one prescribed edge from each of these squares must leave a forest. Thus the squares are all the independent cycles. Paths joining them can be part of the record. No edges outside the recorded graph enter the reading. In particular one can read arbitrary joint functions of all four links on each of $k$ separated squares. Prune leaves repeatedly and discard tree-only components. For each remaining connected component let $m_i$ be its number of edges and $s_i$ the least side of a translated coordinate cube containing it. Set
$$
                    P=\sum_i m_i (1+s_i)^2 .
$$
For isolated squares $P=16k$. Two graphs at distance at least $4L$, with $k_1,k_2$ squares and $P_1,P_2$ respectively, have joint record law $R$ and marginals $P_X,P_Y$. Use $\chi^2(R\|Q)=\int (dR/dQ-1)^2\,dQ$. For an absolute constant $C>1$,
$$
 \boxed{\displaystyle
 I(X;Y)\ \le\ \log(1+\chi^2(R\|P_X\otimes P_Y)),\qquad
 \chi^2(R\|P_X\otimes P_Y)
       \le C^{k_1+k_2}\left(\frac{\min(P_1,P_2)}{L}\right)^{1/4}.}       \tag{1}
$$
The information uses natural logarithms. At least one forest alone gives independence. For all square-integrable functions of these records the absolute correlation coefficient is at most the square root of the last bound, capped at one.

Place a record in a slab of width $w$ ticks with $n-2w\ge16L$. Use the ordinary touching reflected spectral measure of [the slab comparison, §2](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling), with signed tick energy $E_i-E_j$. For any real square-integrable mark $F$ of that record, with ordinary mean $m_n$ and positive ordinary variance,
$$
 \boxed{\displaystyle
 \frac{\nu_{F-m_n}(E\le\theta)}{\operatorname{Var}_n F}
   \le \min\left(1,\ e^{8L\theta} C^k(P/L)^{1/8}\right)
           \qquad(\theta\ge0).}                                      \tag{2}
$$
Here and below $C$ may be enlarged. Neither the number of levels in a spectral window nor a comparison of variances on different periods is required.

For example take isolated squares, $L=\lfloor (b/2)^{1/29}\rfloor$, $k=o(\log b)$, $k\ge1$, and $n\theta$ bounded. Then (2) is $O(b^{-1/232+o(1)})$ whenever the slab leaves the specified space. The squares can be scattered across an entire spatial slice. If tree paths join them one needs $C^k(P/L)^{1/8}\to0$ for this conclusion of vanishing. The estimate also applies with a smaller diverging $L$ subject to the separation and width conditions. The only weak-coupling approximation used here is the finite-lattice [sparse link estimate (2)](WILSON_SPARSE_LINKS.md#1-estimate) with the mean supplied by [the direct argument (13)](WILSON_MEAN_DIRECT.md). In particular no assumption on the thermal trace at a physical reference size is introduced.

## 2. The local action at a specified angle

For $0\le t\le\pi$ put
$$
 A(t)=d(t)+20d(t/5),\qquad B(t)=d(t)+20d(t/4).
$$
There are four elementary three-cubes containing a given square. Their twenty other faces are all distinct. In each such cube the principal angle of the given face is at most the sum of the other five angles. Indeed the boundary word of that face is a product of the other five holonomies or their inverses transported to a common vertex. To see this, move the boundary loop to the opposite face by the four side faces, inserting the connecting edges and their reverses. Conjugation preserves the angle, and spherical distance on the unit three-sphere is bi-invariant. This gives the angle estimate without commuting any group elements.

If nonnegative angles sum to at least $t$, first reduce them to have sum $t$. Their prices can only decrease. For any two of these reduced angles $x+y\le\pi$, so
$$
 d(x)+d(y)-2d((x+y)/2)
            =2\cos((x+y)/2)(1-\cos((x-y)/2))\ge0.
$$
Averaging the largest and smallest repeatedly converges to the constant list, since each averaging decreases the squared deviation by half the squared range. Thus the sum of the five prices is at least $5d(t/5)$. The action on the union of the four cube boundaries is at least $bA(t)$.

We will force a single prescribed product at cost approximately $bB(t)$ in §4. The key comparison is
$$
 B(t)\le\tfrac{11}{8} A(t),\qquad
 a=\tfrac{31}{32},\qquad D=\tfrac{33}{32}\tfrac{11}{8},\qquad
                     \tfrac32a-D=\tfrac9{256}>0 .                  \tag{3}
$$
In fact $d(t/4)\le(25/16)d(t/5)$ by monotonicity of $\sin x/x$ here. Also $d(t)\ge 2t^2/\pi^2\ge 10d(t/5)$ since $\pi^2<10$. Substitution proves (3), including the antipodal endpoint.

## 3. Upper density and the marked integral

For any deterministic face list $\mathcal A$ without repetitions on this ordinary cube,
$$
             \mathbb E\exp\!\left(a\sum_{f\in\mathcal A} X_f\right)
                            \le \exp(C|\mathcal A|).                \tag{4}
$$
Use the [unit-cell argument](WILSON_EXPONENTIAL_TESTS.md#2-many-exceptions-are-exponentially-unlikely) with one change. Mark **all** unit four-cells containing any selected face, once each, by the exponential of $a/4$ times the sum of all prices on the cell. There are at most $4|\mathcal A|$ marked cells. Each selected face is covered four times and every other face at most four. In particular all modified coefficients stay at least $(1-a)b$.

For clarity, along one coordinate each unit strip has identical modified static multipliers on its two ends, since a marked cell has the same tangential pattern on both. The crossing couplings yield positive single-link kernels on unit quaternions by the expansion of $e^{c\,u\cdot v}$ for $c\ge0$. Their product commutes with gauge projection. The full strip operator with these static multipliers is positive. Schatten Hölder along this direction bounds the partition by the geometric mean of those obtained by repeating each strip throughout the direction. Iterate in the four directions, always with cell marks. The final log ratio is bounded by the fraction of marked cells times $\log[Z((1-a)b)/Z(b)]$. This last log ratio is $O(n^4)$ by the [tree-cap and open-chain bounds](WILSON_MARKED_RECTANGLES.md#2-moment-on-a-rectangular-torus) with $b/2$ replaced by $(1-a)b$. The constants may depend on the fixed $a$, and $(\log b)/n$ is bounded. This proves (4).

Choose a rooted spanning forest by the deletions in §1, with the root of each cyclic component in its pruned core. In tree gauge every tree link is identity. Each of the $k$ remaining link values $q_j$ is the measured face holonomy based at the vertex of its three-edge tree path nearest the component root, conjugated by the transport to that vertex. Orient the face according to its deleted link. In detail, if $R_v$ denotes transport from the root to $v$ on the tree, the deleted link $uv$ becomes $R_u U_{uv}R_v^{-1}$, which cancels the common prefix to give the stated loop. The change from raw links to tree links and these $q_j$ preserves product Haar.

With respect to $\sigma_b^{\otimes k}$, where $\sigma_b(dq)=b^{3/2}dq$ for probability Haar $dq$, let $p(q)$ denote the density of the $k$ loop variables. Write $\mathcal A(q)=\sum_j bA(\vartheta(q_j))$. We claim
$$
             C^{-k}e^{-D\mathcal A(q)}
          \ \le\ p(q)\ \le\ C^k e^{-a\mathcal A(q)} .              \tag{5}
$$
The same constants work for the union of two records as in (1). For the upper bound, take the union of the four cube boundaries at each target face in (4). These sets are disjoint by the distance condition. By §2 the sum of the marked prices is at least $\mathcal A(q)$. Tilt the ordinary law by the exponential in (4), then normalize it. Under this new law all face coefficients are at most $b$ and nonnegative. Conditional on all links except the deleted links, those links are independent, since no face touches two. Each law is proportional to $e^{u\cdot h}$ with $|h|\le6b$. Integrating on a cap of angular radius $b^{-1/2}$ at a maximizer bounds the density by $C b^{3/2}$ against Haar. All tree transports are fixed in this conditioning. Thus the tilted density against $\sigma_b^{\otimes k}$ is at most $C^k$. Undo the tilt using $\mathcal A(q)$ and (4) to obtain the upper half of (5).


## 4. Lower density for all group elements

Freeze all links except the four boundary links of each target face. The affected faces at each square are the square itself and twenty other faces, five incident to each of its four links. The latter family differs from the twenty faces in §2. Here every one of the twenty contains exactly one unfrozen link. The affected families at different targets are disjoint and no face uses links from both. These facts use the ordinary cube, periods greater than four, and distance at least three.

Let $S_{\rm loc}$ be the sum of the affected prices, including the factors $b$. Conditional on the exterior, the unnormalized density is $e^{-S_{\rm loc}}$. Its normalizer is at most
$$
                         (C b^{-3/2})^{4k} .                      \tag{6}
$$
Retain just one of the five private faces per unfrozen link. Their product integrates separately, and $\int e^{-b d(\vartheta(u))}\,du\le C b^{-3/2}$ by the radial Haar density $2\sin^2 t/\pi$ and $d(t)\ge2t^2/\pi^2$.

The ordinary mean of $S_{\rm loc}$ is at most $Ck$ by (4) and Jensen. With exterior probability at least $1/2$ there exists a completion having $S_{\rm loc}\le C' k$, by Markov's inequality on the full law and projection to the exterior. Equivalently one can test the minimum over the compact set of completions. Fix such an exterior and one reference completion. In particular the sum of $b$ times the squared angles of **all** affected reference faces is at most $C''k$. We need only this total bound.

For a specified tuple $q$ we integrate the density after the Haar change of variables in §3. The $3k$ unfrozen tree links are the integration variables. The $k$ deleted links are solved exactly for the prescribed $q$, with unit Haar Jacobian. Process the targets in order of nondecreasing tree distance from the root to the nearest vertex of the three-edge path. The transport to this nearest vertex uses no edge of that path. Any other unfrozen tree links in the transport belong to strictly earlier targets, since their paths meet the route from the root before its final vertex. Target squares have disjoint vertices. Thus the actual product required around the next square is known up to a fixed conjugation which is already determined. Its angle is $t=\vartheta(q_j)$.

Write $t_0$ for the angle of this square in the reference completion. The distance from the reference product to the required product is at most $t+t_0$. We can realize the required product with the four oriented factors each moved from its reference value by at most $(t+t_0)/4$. Indeed take a fourth root of the product discrepancy along a shortest geodesic. Insert four copies at the beginning of the reference word, moving one copy to each position by conjugating with the reference prefix. Inversion preserves distance for any oppositely traversed edge. This construction includes discrepancy $-1$, where one can choose a fixed axis.

Integrate each of the three free links in a ball of radius $b^{-1/2}$ about this choice. The solved fourth link changes by at most $3b^{-1/2}$ from the choice, by bi-invariance and the product triangle inequality. The volume of all these choices is at least $(c b^{-3/2})^{3k}$ by successive integration, even when centers depend on earlier free links. The geodesic choice can be made Borel. No selection of the reference completion across exteriors is needed for this pointwise lower bound.

For a private face of reference angle $v$, its new angle is at most $t/4+\delta$ with $\delta=v+t_0/4+3b^{-1/2}$. The chord of the new face from identity is at most $2\sin(t/8)+\delta$, by the Lipschitz bound on $2\sin(x/2)$ for principal angles. Half its squared chord is at most
$$
              (33/32)d(t/4)+(33/2)\delta^2 .
$$
This is the inequality $(x+y)^2\le(1+1/32)x^2+33y^2$. Summing, the terms $b\delta^2$ cost $O(k)$ by the total reference bound and bounded multiplicity. The prescribed squares have their exact prices. Hence throughout the selected integration region
$$
       S_{\rm loc}\le (33/32)\sum_j b B(\vartheta(q_j))+Ck
                          \le D\mathcal A(q)+Ck .
$$
Use the integration volume and (6), then average over the good exteriors. Against ordinary Haar this gives a lower density $c^k b^{3k/2} e^{-D\mathcal A(q)}$, proving (5) in the stated reference. The estimate includes group elements far from identity.

## 5. From total variation to a variance fraction

Rooted gauge transformations which are identity at the chosen roots leave all the $q_j$ unchanged. They act transitively on the tree links with these loop coordinates fixed. Averaging the remaining vertex gauges independently gives product Haar on the tree links, independently of the $q_j$. Indeed root-to-vertex tree transports are independent Haar after the averaging and pass to link variables by successive changes of Haar coordinate. For two disjoint records the two gauge averages can be performed independently. This applies even when some intervening unrecorded Wilson links are adjacent to both records. Consequently the joint density ratio relative to the product of marginals depends only on the two loop lists. Removing the leaves first has the same effect by averaging one leaf gauge at a time. This justifies using the pruned sets for the total variation estimate.

Write $p,q$ for the two loop densities and $r$ for the joint density, in the scaled references of (5). Write $K=k_1+k_2$, $U=\mathcal A(x)+\mathcal A(y)$ and $d\sigma=d\sigma_b^{\otimes K}$. For fixed $c>0$,
$$
              \int e^{-cU}\,d\sigma\le C_c^K
$$
by the same radial bound used in (6). By [sparse links (2)](WILSON_SPARSE_LINKS.md#1-estimate) applied to either pruned record with the other as exterior, then passing to the loop lists,
$$
       \tau=\int |r-pq|\,d\sigma\le C\sqrt{\min(P_1,P_2)/L}.
$$
The sparse estimate holds since $L^{29}\le b,\ L^2\le n$ and the mean hypothesis there follows from the direct bound cited in §1. The total variation convention here uses tests bounded in modulus by one. By (3) and (5),
$$
 \begin{aligned}
 \chi^2(R\|P_X\otimes P_Y)
   &=\int\frac{|r-pq|^2}{pq}\,d\sigma\\
   &\le C^K\int |r-pq|^{1/2} e^{-(3a/2-D)U}\,d\sigma
       \le C_1^K \tau^{1/2}.
 \end{aligned}                                                     \tag{7}
$$
This is Cauchy–Schwarz after using the upper density bounds on three halves of the power of $|r-pq|$ and the lower bounds on $pq$. For $K=0$ independence holds directly. Jensen under the joint law applied to the log likelihood ratio proves the information bound in (1). Cauchy–Schwarz under the product law, against the product of two centered unit-variance readings, bounds their absolute correlation by $\sqrt{\chi^2}$. In particular (7) is uniform in the amplitudes of the readings. Small total variation alone would not justify the same assertion.

For (2) put $j=8L$. Use the reflected copy of $F$ across a free gap of $j$ ticks, with the other gap $n-2w-j\ge j$. The two vertex sets are at least $4L$ apart. Reflection preserves the graph assumptions, reverses normal links as needed, and preserves the law. The ordinary reflected pairing of the centered mark is nonnegative and equals
$$
          \int_{\mathbb R} e^{-jE}\,d\nu_{F-m_n}(E).
$$
Indeed with the long gap on the column index the matrix weights at touching are proportional to $\lambda_\ell^{n-2w}|(A_{F-m_n})_{i\ell}|^2$, and changing the gaps multiplies them by $(\lambda_i/\lambda_\ell)^j$. Here $A_{F-m_n}$ is the slab insertion in transfer units. Positive gaps remove null rows and columns. Null rows can contribute at touching only at infinite positive energy. The finite measure has total mass at most $\operatorname{Var}_n F$ by ordinary Cauchy–Schwarz at touching. These statements follow first for bounded marks and then by truncation in ordinary $L^2$, since the touching quadratic form and the positive-gap pairing are continuous there. Apply (1) to the two records and bound $e^{-jE}$ below by $e^{-j\theta}$ on $E\le\theta$. This proves (2).

A direct version for the [two-period test (1)](WILSON_SLAB_PERIODS.md#1-what-to-measure) is useful. Place $F$ in a slab of width $w+4L$ by adding $4L$ unused ticks next to the touching cut. Denote the padded reading by $F_*$ and its touching covariance at period $s$ by $C_s^*$. The mean is unchanged by translation. The two copies at period $n$ now have free gaps $8L,n-2w-8L$. With $Z_s$ the ordinary partition on the same spatial torus and time $s$, one gets
$$
 0\le C_n^*-\frac{Z_{2n}}{Z_n^2}
       \big[C_{2n}^*+(m_{2n}-m_n)^2\big]
 \le C^k(P/L)^{1/8}\operatorname{Var}_n F .                        \tag{8}
$$
Nonnegativity follows from the two-period identity and the upper bound from (1) on $C_n^*$. The same raw mark is square integrable on both finite rings because the Wilson densities are strictly positive and bounded above and below there. This estimate concerns the **padded** observable. For an unpadded one-cut reading the touching covariance equals the full variance. The suppression of the original signed band in (2) uses the small displacement directly.

## 6. Checks and limitations

The [finite program](scripts/wilson_holonomy_tails.py) and [record](data/wilson_holonomy_tails.json) check the two different twenty-face neighborhoods, periodic cell multiplicities, the tail and growth arithmetic, and exact product and tree-coordinate identities for a pair of joined squares. The checks concern finite algebra and geometry. The analytic density estimates, the sparse approximation and the transfer interpretation require separate review.

The density comparison relies on separated elementary cycles. A cluster of overlapping faces may have constrained holonomies, so a product Haar lower bound for those data cannot be inferred here. The estimate does not address arbitrary variance-normalized observations of an entire spatial cut or establish a continuum mass gap.

