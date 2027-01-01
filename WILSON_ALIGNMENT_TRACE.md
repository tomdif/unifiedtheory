# A short invariant-sector trace and the information in a displaced pair of cuts

31 December 2026 · Finite inequalities and a conditional application · [Energy quantile](WILSON_WINDOW_QUANTILE.md) · [Opposite-cut criterion](WILSON_WINDOW_FINE.md#8-a-test-on-the-ordinary-cube-that-needs-no-detector-data) · [Sparse wall construction](wilson_swarm/results/continuum-20261231T204955432517Z.md)

## 1. The two tests

Use the periodic four-dimensional pure $SU(2)$ Wilson family in [the quantile argument §1](WILSON_WINDOW_QUANTILE.md#1-result). At physical period $P$ and mesh denominator $D$, write $L=PD$, $G=(\mathbb Z/L)^3$ and $\Pi=|G|^{-1}\sum_{h\in G}V_h$ for spatial translation averaging. All time lengths have integral tick counts. The gauge-projected transfer $Q_t$ for $tD$ ticks is in Perron units. Its positive eigenvalues are $e^{-tE_j}$. Put
$$
 z(t)=\operatorname{Tr}Q_t,\qquad z_0(t)=\operatorname{Tr}Q_t\Pi,
 \qquad Z=z(P),\qquad
 \epsilon(H)=Z^{-1}\sum_{E_j>H}e^{-PE_j}.
$$
The angular brackets and all complete-cut kernels below use probability slice Haar. Keep all electric sectors. Use the coefficient of this mesh and period even on a shorter ring.

Fix $\alpha>0$, $0<\delta\le1$, $s\sim\alpha\log P$ with $sD$ even. Use two experiments.

1. On the **short ring** of period $s$, insert independent uniform translation averages at two seams, one in each open half between opposite cuts. Integrate the shifts in the unnormalized Wilson measure **before normalizing**. This defines a positive probability law. Write $q$ for the joint density of the two opposite records. Let $\Lambda(q)=\|\sqrt q\|_{\rm op}$, with pointwise square root and operator norm on the two record spaces.
2. On the **ordinary cube** use two records at lag $t$, for example $P/4$, more generally $s/2\le t<P/2$ with $P-2t\ge P^{1-o(1)}$. Write $p$ for their joint density and $\bar p$ for that after independently translating the second record by a uniform element of $G$. No seam is changed in this experiment.

The records can be complete cuts. Alternatively, in **both** experiments one can use only the wall links in §4, without the cuts, any success flags or the seam shifts. For spatially displaced grids in the second experiment include their known offsets as specified there.

On common cofinal witnesses assume
$$
 \boxed{\begin{gathered}
      -2\log\Lambda(q)\le P^{1-\delta+o(1)},\\
      \Pr_p\{\log(p/\bar p)> B\}=o(1),\qquad
               0\le B\le P^{2-\delta+o(1)} .
 \end{gathered}}                                                     \tag{1}
$$
Here and below the mesh limit is first, then the period, with arbitrarily late meshes at each of arbitrarily large retained periods. Under [the local detector and reconstruction hypotheses](WILSON_WINDOW_QUANTILE.md#2-detector-and-independent-windows) the selected mass then satisfies $m\ge3\delta/\alpha$.

One can use mutual information between the short records for the first cost, and $D_{\rm KL}(p\Vert\bar p)$ for the second, with the respective powers of $P$. For the latter use $B=(1+D_{\rm KL})\log P$, since $\mathbb E_p(\log(\bar p/p))_+\le1$. This divergence measures information about a uniformly random relative translation. The information budget for that translation in (1) is **one power of $P$ larger** than in [the opposite-cut test](WILSON_WINDOW_FINE.md#8-a-test-on-the-ordinary-cube-that-needs-no-detector-data). The price is use of the zero sector and a pair with a spare interval before the half-period. No inference between the two likelihoods at different lags is being made.

The inequalities below are finite Wilson bounds. Neither growth estimate in (1) has been established along the required trajectory.

## 2. A one-sided cap and an energy tail

First use complete cuts on the ordinary cube. Put
$$
 U=Q_t,\quad W=Q_{P-t},\quad p(x,y)=U(x,y)W(x,y)/Z,\qquad
 \bar F(x,y)=|G|^{-1}\sum_h F(x,V_h y).
$$
Here $V_h y$ denotes translation of the configuration. The Wilson kernels are strictly positive. In particular $\bar U=Q_t\Pi$, while generally $\bar p\ne\bar U\bar W/Z$.

For an arbitrary constant $M\ge1$ define $A(x,y)=\min(U(x,y),M\bar U(x,y))$ and $\omega=\Pr_p\{U>M\bar U\}$. Then
$$
 \boxed{\displaystyle
   \sqrt{\epsilon(H)}
      \le\sqrt{\omega}+
          \left(\frac{M z_0(2t)}{Z}\right)^{1/2}
                  e^{-(P/2-t)H} .}                                  \tag{2}
$$
Indeed $\|A\|_{\rm HS}^2\le M\int U\bar U=M z_0(2t)$. Let $d=P/2-t$ and $K=Q_{P/2}$. Kernel positivity gives $0\le (U-A)Q_d\le K$ pointwise, so
$$
 \|K-AQ_d\|_{\rm HS}^2
 \le\langle K,(U-A)Q_d\rangle_{\rm HS}
 =\int (U-A)W\le Z\omega .
$$
Multiply the two terms of $K=(K-AQ_d)+AQ_d$ on the **right** by the projection onto energies above $H$. The norm of the projected $K$ is $\sqrt{Z\epsilon(H)}$ in Hilbert–Schmidt norm. The first term is contractively projected, while the free factor $Q_d$ next to the projection in the second term costs at most $e^{-dH}$ in operator norm. This proves (2) without attributing an operator order to the pointwise cap.

For $M=e^{B+c}$, $c>0$, there is the bound
$$
             \omega\le \Pr_p\{\log(p/\bar p)>B\}+ e^{-c}.            \tag{3}
$$
Indeed $\int \bar p\, U/\bar U=1$ by averaging the invariant factor $\bar p/\bar U$ against $U$. Consequently the cap event has $\bar p$-probability at most $1/M$. Use $p\le e^B\bar p$ away from the exceptional set. This is where the unknown-shift likelihood replaces the unnormalized transfer ratio.

By monotonicity $z_0(2t)\le z_0(s)$. For example take $c=\log P$ and
$$
       H=\frac{B+3\log P+\log z_0(s)}{P-2t}.                       \tag{4}
$$
Then the second term of (2) is at most $P^{-1}$ since $Z\ge1$. If $\log z_0(s)\le P^{1-\delta+o(1)}$ and the long-ring test holds, (4) is at most $P^{1-\delta+o(1)}$ and $\epsilon(H)=o(1)$. This is precisely [the quantile input (1)](WILSON_WINDOW_QUANTILE.md#1-result).

## 3. The short invariant trace

For the two complete cuts in the short experiment the two connecting kernels are $Q_{s/2}\Pi$ and its transpose. Hence their joint law $q_*$ satisfies
$$
      q_*(x,y)=\frac{(Q_{s/2}\Pi)(x,y)^2}{z_0(s)},\qquad
      \Lambda(q_*)=z_0(s)^{-1/2}.                                    \tag{5}
$$
In fact $\Pi$ is an orthogonal projection commuting with the transfer and the unique positive Perron vector is spatially invariant. Summing the nonnegative integrals of the two twisted paths and then dividing by their sum implements the required weighting. Averaging separately normalized twisted laws with equal weights would give another law.

For a probability density $a$, $\Lambda(a)$ is the supremum of the affinity $\int\sqrt{a\,b_1 b_2}$ over all product densities. This follows by taking nonnegative unit vectors in the variational formula. Thus independent channels on the two variables can only increase $\Lambda$, by Cauchy–Schwarz on the fibers. Also
$$
  |\Lambda(a)-\Lambda(a')|\le\sqrt{2\,\mathrm{TV}(a,a')},\qquad
  \Lambda(a)\ge \exp[-I_a/2]
$$
where $\mathrm{TV}$ is the supremum over events and $I_a$ is mutual information. The first bound follows from the Hilbert–Schmidt distance of the square roots. The second uses the product of the marginals and Jensen's inequality under $a$. Common dominating measures may always be used.

In particular if separate channels on the two short records recover the joint cut law to variation error $\eta$, then
$$
          z_0(s)\ \le\ (\Lambda(q)-\sqrt{2\eta})^{-2}
          \qquad\text{when }\Lambda(q)>\sqrt{2\eta}.                \tag{6}
$$
This is the operator-norm case of the [coarse-pressure comparison](WILSON_COARSE_PRESSURE.md#2-which-comparison-bounds-the-pressure-from-above) applied to the positive invariant sector. With the first line of (1), arbitrarily small $\eta$ at each fixed $P$ suffices in the ordered limits. For instance one may require $\sqrt{2\eta}\le\Lambda(q)/2$, adding at most $\log4$ to the log bound.

## 4. Using just the wall links at any positive coefficient

Here the geometry and small error come from the [two-copy exchange in §8 of the continuum report](wilson_swarm/results/continuum-20261231T204955432517Z.md), also reviewed [in the wall argument §2](WILSON_WINDOW_WALL.md#2-the-input-from-the-records-and-the-bounded-detector). We give details of the changes needed for projected seams and for the unknown shift. They avoid imposing a growth law on the coefficient.

Put $r=\log\log L$, $R=\lfloor r^{.1}\rfloor$ and $h=\lceil\log L\,\exp(r^{.9})\rceil$. Partition each spatial axis into intervals of lengths between $R/3$ and $R$. At each of the two cuts keep **one strip on each side**, with a blank tick between the cut and each strip. A strip has $h$ crossings. Record the spatial links tangent to box walls on all its planes and the temporal links at wall vertices. The two strips together form a record. They are a vanishing fraction of the links in the corresponding strips of full spatial volume, and their physical widths tend to zero. At fixed $P$ the four strips are disjoint on sufficiently late meshes. Place short-ring seams in the free gaps away from the strips.

In either experiment, independent reconstruction of each central cut from its own record, using its conditional distribution in that experiment, recovers the two-cut joint law with variation error
$$
                      \eta=O_N(L^{-N})\quad\text{for every fixed }N. \tag{7}
$$
The conditional is for the single local record, without conditioning on the far record. To see the requisite uniformity, recall the two estimates used in the exchange.

* In the ordinary law of either time length a given box strip costs at most $C hR^3$ in action except on an event of probability at most $\varepsilon_*=e^{-c hR^3}$. This is [the joint Laplace bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) at $u=1/4$, applied to $O(hR^3)$ faces. One includes all the relevant spatial end faces.
* In the box, integrate out the free temporal links at a crossing. For fixed wall data call either spatial end array cheap if its cost is at most $C_1R^3$. Call the crossing feasible if some cheap ends admit a temporal filling of cost at most $C_1R^3$. The [crossing comparison of the continuum report §8](wilson_swarm/results/continuum-20261231T204955432517Z.md) gives a nonnegative product minorant on the two cheap sets when feasible. Its ratio to the integrated kinetic kernel there is at least $\exp(-C_2R^8)$ uniformly in the Wilson coefficient $b$. For $b\le C_3R^5$ the entire crossing has cost at most $C bR^3$. For larger $b$ the comparison uses boundary-fixed axial alignment to each end of a feasible trial. The cap lower bound for the temporal integral and the spanning-forest upper bound carry the same $b^{-3/2}$ per free vertex. This local comparison is unchanged in any strip avoiding a seam.

For **the short projected law**, the first estimate needs an adjustment. If an event on an interval of length $u<s/2$ misses the seams and has ordinary short-ring probability $\varepsilon_*$ or less, let $J$ be its insertion kernel, pointwise between $0$ and $Q_u$. The projected probability is
$$
 \frac{\operatorname{Tr}J Q_{s-u}\Pi}{z_0(s)}
 \le \frac{\|J Q_{s/2-u}\|_{\rm HS}}{\sqrt{z_0(s)}}
 \le\sqrt{\frac{z(s)}{z_0(s)}\varepsilon_*}
 \le\sqrt{|G|\varepsilon_*}.                                        \tag{8}
$$
Both seams collapse to the same projection in the free exterior. The second bound uses $0\le JQ_{s/2-u}\le Q_{s/2}$ pointwise as in §2. The last uses $z_0(s)\ge z(s)/|G|$ from the nonnegative twisted integral for each translation, retaining just the identity. This polynomial loss preserves every inverse-power estimate. The event can include the two end planes by padding one tick on each side.

For one central cut draw two independent conditional copies of the whole experiment given its wall record. In the short experiment the seam variables belong to the exterior and are integrated in this conditional law. Each copy separately has the original marginal on averaging the walls. Put independent flags on the integrated crossings with the minorant-to-kernel ratio as success probability. The actual temporal links witness feasibility on cheap crossings. Except for the cost errors above, at least half the crossings in every box and strip are simultaneously cheap and feasible by increasing $C_1$. The statement used after temporal integration depends only on the arrays and walls. The chance of a missing simultaneous flag in any box or strip is therefore at most
$$
      C L^3\left(\sqrt{L^3\varepsilon_*}
                    +\exp[-c h\exp(-C_2R^8)]\right).
$$
This is smaller than every inverse power of $L$, since $R^8\le r^{.8}$.

On success swap the two interiors up to the first simultaneous product flag in each box, counted from the center on each side. The two factors at the successful crossing split, earlier flags travel in pairs, walls stay fixed and seams are untouched. This is a measure-preserving involution on the entire success event. The cost restriction was used only to bound its complement. It exchanges the central cuts while leaving the exterior fixed. Thus the observed joint law of center, walls and exterior differs by at most the indicated error from redrawing the center independently of the exterior given its walls. Apply this to the two centers in turn, using contraction of variation by the first channel, to obtain (7).

### The translation in the long experiment

The wall grid need not be translation invariant. Choose independent uniform offsets in $G$ for the two grids and include each offset with that record. Translating a record translates both the offset and the measured links. Use a separate channel for each cut obtained at offset zero and transported with its grid. By ordinary translation invariance these are the right conditional laws and commute with translating a record and its output. Equation (7) holds uniformly for the two fixed offsets before averaging.

Write $p_*$ for the full long-cut law and $K$ for the product of these two reconstruction channels. Then
$$
          \mathrm{TV}(pK,p_*)\le\eta,\qquad
          \mathrm{TV}(\bar p K,\bar p_*)\le\eta .
$$
Consequently for the complete-cut cap event $F=\{U>e^{B+c}\bar U\}$,
$$
 \begin{aligned}
 \omega=p_*(F)
    &\le\eta+pK(F)\\
    &\le\eta+\Pr_p\{\log(p/\bar p)>B\}+e^B\bar p K(F)\\
    &\le(1+e^B)\eta+\Pr_p\{\log(p/\bar p)>B\}+e^{-c}.                 \tag{9}
 \end{aligned}
$$
The final step uses $\bar p_*(F)\le e^{-B-c}$ as in §2. For each fixed $P$ the bound in (1) on $B$ is independent of how late the mesh is taken. Thus the extra term disappears in the stipulated order. No continuity of relative entropy in total variation is needed.

Equations (6)–(9) now give the same conclusion as the complete-cut proof. One may use deterministic grids in the short experiment.

## 5. What remains

These comparisons concern different quantities. The short law counts the **absolute** zero momentum sector. The long test controls the predictability of a **relative** translation under the original ordinary law. The elementary bound $\log(p/\bar p)\le3\log L$ is useless in the first limit even with the larger budget. Also, the local separation error (7) controls neither the affinity of the two observed short records nor the long record likelihood. Both estimates in (1) require additional physical control. In particular a small reconstruction error alone does not bound the heat trace or establish a mass gap.
