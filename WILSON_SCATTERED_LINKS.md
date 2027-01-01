# Variance bounds for Wilson readings at arbitrary locations

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Full box estimate](WILSON_DENSE_BOXES.md) · [Box densities](WILSON_BOX_SIGNALS.md) · [Least-action extension](WILSON_BOX_EXTENSION.md) · [Boundary gauge](WILSON_BOUNDARY_GAUGE.md) · [Sparse links](WILSON_SPARSE_LINKS.md) · [Finite checks](scripts/wilson_box_extension.py) · [Lean estimates](UnifiedTheory/Audit/WilsonBoxExtension.lean)

The aim is a bound relative to **the reading's own variance**, even for indicators of arbitrarily rare events. We can let the number of observed links grow without imposing separation within the observation. We count the independent cycles of the observed graph, use nested cubes around whole components and keep the link coordinates on different loops in the same cube. The estimates below are analytic arguments for review.

## 1. Statement

Use the ordinary periodic isotropic $SU(2)$ Wilson measure at coupling $b$ on a four-dimensional cube of period $n\ge b$, with probability Haar links and action
$$
 b\sum_f d(U_f),\qquad d(V)=1-\tfrac12\operatorname{Tr}V=\tfrac12|1-V|^2
$$
in unit quaternions. Let $b$ be large and $1\ll L\le\lfloor(b/2)^{1/29}\rfloor$ integral. All distances between links use minimum periodic sup distance between endpoints.

Let $F$ be any real square-integrable function of a deterministic set of $m$ positive links in a time slab of width $w$, with $0<\operatorname{Var}_n F<\infty$ and $n-2w\ge16L$. Reversed links may be read by inversion. Repeatedly remove leaves and isolated vertices from the observed graph. Denote the remaining edge set by $S$, the number of independent cycles by $r$ (edges minus vertices plus components), and the largest of the least containing cube side lengths of its components by $s$ in ticks. There is no restriction on distances **between** components. A forest alone has zero centered reflected mass at separated copies, as explained below.

Fix $0<\alpha<1$. There is a constant $C_\alpha$ such that, for $r\ge1$ and
$$
          (s+8)\exp(C_\alpha r)\le L/10,
$$
the [touching reflected measure on the ordinary ring](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling) obeys, for $\theta\ge0$,
$$
 \boxed{\displaystyle
 \frac{\nu_{F-\mathbb E_nF}(E\le\theta)}{\operatorname{Var}_n F}
 \le \min\!\left\{1,\ L^{-\alpha}
      \exp\!\left[8L\theta+(s+8)^4\exp(C_\alpha r)\right]\right\}.} \tag{1}
$$
Here $E$ is the **signed** tick energy difference, including downward and zero transitions. No bound on the absolute energies of the two states is required. The constant in the size hypothesis can be increased to use the same constant in both places.

Take maximal $L$ and $L\theta=O(1)$, which includes $n\theta=O(1)$. Each of the following is sufficient for an upper bound $b^{-1/29+o(1)}$ in (1).

* $m=o(\log\log b)$, with all locations arbitrary in the slab.
* $r=o(\log\log b)$ and $s+8\le(\log b)^{1/4-\eta}$ for any fixed $0<\eta<1/4$.
* $r$ bounded and $s=o((\log b)^{1/4})$.

Indeed $r\le m$ and $s\le m$ in the first case. In each case the added exponent is $o(\log b)$ for every fixed $\alpha$. Take the upper limit of the log ratio divided by $\log b$, then let $\alpha\uparrow1$. Equivalently every fixed loss in $1/29$ is allowed. These are unconditional finite-lattice estimates given the analytic lemmas linked here. They do not control a generating family on fixed physical supports.

## 2. Which coordinates count

In each connected component of the original graph choose a rooted spanning tree, putting the root in the surviving graph whenever nonempty. A pruned branch is entirely in this tree. If $T_v$ is the tree transport to $v$, the $r$ chord coordinates are $q_e=T_xU_eT_y^{-1}$ for the other edges $e=xy$. These coordinates use only $S$. The change from raw links to tree links and chords preserves product Haar.

Averaging independent vertex gauges off the roots makes the tree transports independent Haar at fixed $q$, hence also the tree links. This works jointly on separated copies. Consequently their joint-to-product likelihood ratio depends only on the two tuples, even for readings using all the pruned edges. For the conditional comparison in §6 we use just $S$, and condition only on links far from $S$. No averaging at a vertex incident to a conditioned link is needed. For a forest the two separated records are independent, so the positive reflected measure vanishes at finite signed energies. A contact term at $+\infty$ from null rows need not vanish.

Write $m_*=|S|$. Each surviving component has a cycle, so there are at most $r$ of them, and $m_*\le4r(s+1)^4$. In particular
$$
 P_S=\sum_i m_i(1+s_i)^2\le 4r(s+1)^6
$$
in the [sparse-link estimate](WILSON_SPARSE_LINKS.md#1-estimate). Here $m_i$ and $s_i$ count the links and minimum side in component $i$.

## 3. A deterministic family of cubes

Use integer cubes $Q_R$ of radius $R$ with centers at vertices. Fix $\tau$ and $\zeta$ with
$$
 0<\tau<\min\{1/4,(1-\alpha)/(3-\alpha)\},\qquad \zeta=\tau/4.
$$
Begin with one cube of radius $s+8$ at each surviving root. Merge any pair of cubes at distance at most three, replacing them by a cube centered at the first center of radius $R_1+2R_2+3$. This contains both cubes. Continue until all distances exceed three. Use deterministic order throughout.

Make two successive groups of $N=\lceil C_\zeta r\rceil+r$ rounds each. A round multiplies every current radius by eight and then repeats the merging procedure. Discard from consideration as shell choices any rounds in which a merger occurred. There are at most $r-1$ mergers in all. Each group has at least $\lceil C_\zeta r\rceil$ usable rounds. For a usable round with incoming cubes $Q_{R_i}$ the expanded cubes $Q_{8R_i}$ have pairwise distance greater than three.

After both groups write $k$ for the number of final cubes, $M$ for their maximum radius and $\mathcal D$ for their union. A merger increases the sum of radii by at most a factor of three. Thus, for suitably large constants,
$$
      k\le r,\qquad M\le r(s+8)8^{2N}3^r
                            \le (s+8)e^{C'_\zeta r}\le L/10.       \tag{2}
$$
Every operation lifts locally to the integer lattice by this bound and $n\ge b$. Every center remains one of the original roots, so no interior edge of $\mathcal D$ is at distance $L$ from $S$. The final cubes have no shared plaquette interactions between their interiors.

Write $H$ for the unscaled action on all faces of $\mathcal D$, including outer boundary faces. In a usable round consider the sums
$$
      e_{i,t}=\sum_{f\subset\partial Q_t^{(i)}}|1-U_f|^2,\qquad
                        2R_i\le t\le3R_i .
$$
The sets of faces are disjoint across all candidate shells and usable rounds. Within a round this follows from separation and the distinct radii. Every earlier expanded cube is contained in an incoming cube at each subsequent round, and every later shell lies outside all its incoming cubes. In **either** group and for **any** field, there is therefore a usable round and one radius $t_i$ per incoming cube with
$$
                 \sum_i t_i e_{i,t_i}
                   \le \frac{6H}{\lceil C_\zeta r\rceil}.           \tag{3}
$$
Choose a round by averaging the total squared face chords. In it choose each $t_i$ minimizing $t e_{i,t}$, using $\sum_{t=2R_i}^{3R_i}1/t\ge1/3$. The cubes and their ancestry are fixed before observing the field. Only the choice of shells depends on the field.

## 4. Separating the constraints and joining trials

Let $A(q)$ be the minimum of $H$ at fixed observed chords, with free boundary, and $B(W)$ the minimum with the outer boundary links fixed at $W$ and no chord constraint. Both refer to the **same final cubes**. They exist by compactness. The free minimum is continuous since, after fixing all other edges, every prescribed chord solves for its own edge by multiplication on the two sides. Two elementary bounds are
$$
 A(q)\le12r,\qquad \sum_e|1-q_e|^2\le C(1+m_*)^5 A(q).           \tag{4}
$$
For the first, take only the chords nonidentity. Each touches at most six faces of cost at most two. For the second, each based loop has length at most $2m_*+1$ and stays in one final cube. Sort its steps by axis, preserving their order within each axis, as in [the filling argument](WILSON_BOX_EXTENSION.md#1-a-finite-buffer-suffices). The sorted word cancels, all intermediate vertices stay in the coordinate hull and at most $(2m_*+1)^2$ swaps occur. Each swap costs at most $\sqrt{2A(q)}$ in a minimizing field.

We need both of the following facts.
$$
 \begin{aligned}
    A(q(U))+B(W(U))&\le(1+\zeta)H(U) &&\text{for every field},\\
    J(q,W)&\le(1+\zeta)(A(q)+B(W)) &&\text{if }B(W)\le r .
 \end{aligned}                                                     \tag{5}
$$
Here $J(q,W)=\min\{H(U): q(U)=q,\ W(U)=W\}$ imposes **both** constraints.

For $H\le 12r/\zeta$, choose the shells of (3) in the first group. Take $C_\zeta$ large enough that each $x_i=t_i e_{i,t_i}$ is below one and below the [boundary gauge threshold](WILSON_BOUNDARY_GAUGE.md). Apply the [outward and inward extensions](WILSON_BOX_EXTENSION.md#5-fixing-the-outer-boundary-as-well) separately. The outward trial retains all observed links in $S$ and is identity from radius $2t_i\le6R_i$ outwards around each center, also in the remaining space. The inward trial retains the exterior and the given outer boundary, and is identity inside radius $\lceil t_i/2\rceil$ at each center. All gauges can be identity at the observed vertices and the final boundary. The sum of the two costs is at most
$$
          H+C\sum_i(x_i+x_i^2)\le(1+\zeta)H .
$$
The error includes the duplicated shell faces. This proves the first line of (5) in the small case. For $H>12r/\zeta$, (4) and $B(W)\le H$ suffice.

For the second line apply the outward construction to a minimizer for $A$ in the first group, and the inward one to a minimizer for $B$ in the second group. Both qualify for the small case. Each separate trial costs at most $1+\zeta$ times its own starting price. Every first trial patch ends by radius $6R_i$ inside its expanded cube $Q_{8R_i}$. This expanded cube lies inside a second round's incoming cube $Q_{R'_j}$, throughout which the inward trial is identity because $\lceil t'_j/2\rceil\ge R'_j$. Thus the two trials have a margin of at least two ticks between their nonidentity edges. Their union attains both constraints and costs the sum of their prices. This is why we used two groups.

## 5. Density estimates with several roots in one cube

Use $d\sigma=\prod_{e}b^{3/2}dq_e$ with probability Haar on each chord. Denote the density by $p$, or $p_{\mathcal E}$ conditionally on arbitrary exterior information from links at distance at least $L$ from $S$. Set $\mathcal A=bA$ and $D_0=kM^4$. We claim
$$
 \begin{aligned}
 p(q)&\ge e^{-C_\tau D_0-(1+\tau)\mathcal A},\\
 p_{\mathcal E}(q)&\le e^{C_\tau D_0-(1-\tau)\mathcal A}Y,\qquad
   Y=\mathbb E[e^{\tau b B(W)}\mid\mathcal E]\ge1,\qquad
   \mathbb E Y^u\le e^{C_{\tau,u}D_0}\quad (u\ge1,\ u\tau<1).
 \end{aligned}                                                     \tag{6}
$$
All polynomial counting losses below fit in $C_\tau D_0$. Indeed $r\le m_*\le4r(s+1)^4$, and $M\ge8^{2N}(s+8)$, so $r\log(2+m_*)\le C D_0$. By (4) and the radial Haar integral, for fixed $c>0$,
$$
                 \int e^{-c\mathcal A}\,d\sigma
                 \le \exp[C_c r\log(2+m_*)].                     \tag{7}
$$

**Upper bound.** Freeze all links except the interior ones in the final cubes. The conditional density there is proportional to $e^{-bH}$. Let $D=\sum_j(3l_j+1)(l_j-1)^3$ with $l_j$ the final side lengths. This counts interior links left after setting a spanning forest rooted at the boundary to identity. By [the Dirichlet integration and normalizer bounds (6), (15)](WILSON_BOX_SIGNALS.md),
$$
   Z_W(\zeta b)\le b^{-3D/2}e^{C_\zeta D_0},\qquad
   Z_W(b)\ge b^{-3D/2}e^{-C_\zeta D_0-(1+\zeta)bB(W)}.
$$
Use the first line of (5) on the factor $e^{-(1-\zeta)bH}$, leaving the law at $\zeta b$. In this law the conditional density of each chord link given all other links is at most $Cb^{3/2}$ against Haar by a cap at its maximum. Reveal all nonchords first. Given them, each chord coordinate is a left and right translate of its own link. The bound survives averaging over as yet unrevealed chord links. Thus the tuple costs at most $C^r$ against $\sigma$ even if several chords share a face. With $a=(1-\zeta)/(1+\zeta)$, the resulting coefficients obey $a\ge1-\tau$ and $1+\zeta-a\le\tau$. Averaging down to $\mathcal E$ proves the upper density. Jensen, $B(W)\le H$ and [the marked moment (5)](WILSON_BOX_SIGNALS.md#3-upper-density) on the $O(D_0)$ faces prove the moment claim. In particular $p\le e^{C_\tau D_0-(1-\tau)\mathcal A}$.

**Lower bound.** The marked moment also gives $\mathbb E[bB(W)]\le C D_0$, so with probability at least $1/2$ we have $bB(W)\le2C D_0$. On this event $B(W)\le r$ for large $b$ by $k\le r$, $M\le L$ and $L^4/b\to0$. For each $W$ here and each $q$, use the second line of (5) to choose a trial $U^0$ of cost at most $(1+\zeta)A(q)+C D_0/b$ with exactly this boundary and tuple.

Wire together the boundary vertices within each final cube and extend the measured spanning trees of $S$ to a spanning tree of the wired graph. The measured trees form an interior forest, and every measured chord already closes a cycle. Unwire the boundary. In the resulting forest gauge write
$$
                 U_{xy}=g_x^{-1}V_{xy}g_y
$$
with $g$ identity on the boundary, $V$ identity on the forest. Product Haar is product Haar in the interior $g$'s and the $D$ other interior edges of $V$ by successive changes from the roots outwards. The action is independent of $g$. In particular, **distinct measured roots have independent integration variables**, including when they are in the same final cube.

Use $g^0,V^0$ for the trial in this gauge. For fixed $g$ the measured chords in $V$ must be $g_v q_e g_v^{-1}$, where $v$ is the measured component root. Solving for them has unit Haar Jacobian. Restrict each of those root gauges to an angular cap of radius $\lambda=c_\tau(1+m_*)^{-3}$ about $g_v^0$, at cost at most $C_\tau r\log(2+m_*)$ in negative log volume. Integrate all other gauges freely. Subtracting the identity before conjugating gives
$$
 \sum_{\mathrm{chords}}|V_e-V^0_e|^2
   \le4\lambda^2\sum_e |1-q_e|^2
   \le C\lambda^2(1+m_*)^5 A(q).
$$
The remaining $D-r$ free edges can vary in angular balls of radius $b^{-1/2}$ about $V^0$, of product volume at least $(c b^{-3/2})^{D-r}$. The squared face errors sum to at most a constant times the squared edge errors, by the product triangle inequality and six incidences per edge. Thus
$$
 H(V)\le (1+\zeta)H(V^0)
             +C_\zeta\left[\lambda^2(1+m_*)^5 A(q)+D_0/b\right]
       \le (1+\tau)A(q)+C_\tau D_0/b .
$$
Here $(1+\zeta)^2<1+\tau$ leaves room to choose $c_\tau$ small. Divide the density integral by $Z_W(b)\le b^{-3D/2}e^{C D_0}$ from the Dirichlet upper bound. The remaining $b^{3r/2}$ is absorbed by $\sigma$. The bound is pointwise in $q,W$ on the chosen event, so it needs no measurable selection of trial fields. Average over that event to obtain (6). The precision of the root caps is independent of $b$ for a fixed graph. Requiring precision $b^{-1/2}$ there would lose a power of $b$.

## 6. Comparing the two sides

For $h=|\sqrt{p_{\mathcal E}}-\sqrt p|$, [the squared Hellinger estimate (12)](WILSON_BOX_SIGNALS.md#7-a-stronger-comparison-in-squared-hellinger-distance) applied to $S$ at $\lfloor L/4\rfloor$, followed by projection to the tuples, gives
$$
                   \mathbb E\int h^2\,d\sigma\le C P_S/L .
$$
The [direct mean bound](WILSON_MEAN_DIRECT.md) supplies its hypothesis. Set $\epsilon=(2-\alpha)(1-\tau)-(1+\tau)>0$ and $u=(2-\alpha)/(1-\alpha)$, so $u\tau<1$. In $(p_{\mathcal E}-p)^2=h^2(\sqrt{p_{\mathcal E}}+\sqrt p)^2$ retain $h^{2\alpha}$ and bound each remaining factor with (6). Hölder on exterior law times $\sigma$, then (6)–(7), yield
$$
 \begin{aligned}
 \mathbb E\int\frac{(p_{\mathcal E}-p)^2}{p}\,d\sigma
 &\le e^{C_\tau D_0}\mathbb E\int h^{2\alpha}
                     e^{-\epsilon\mathcal A}Y^{2-\alpha}\,d\sigma\\
 &\le e^{C_\alpha D_0}(P_S/L)^\alpha .
 \end{aligned}                                                     \tag{8}
$$

Reflect the reading with a first free gap of $8L$, leaving at least $8L$ in the other gap. Condition on all links outside both neighborhoods of the two surviving graphs, each neighborhood containing the links with an endpoint within $L$ of its graph. The two interiors are conditionally independent since no face meets both. Apply (8) on each side with this same exterior information. If $f,g$ are the two conditional likelihoods against the unconditional marginals, the joint likelihood minus one is $\mathbb E[(f-1)(g-1)]$. Squaring and using Cauchy–Schwarz in the exterior bounds the joint $\chi^2$ against the product by the product of the two bounds (8). By §2 the bound is unchanged on restoring all tree links.

Taking the square root bounds the absolute covariance divided by the ordinary variance. By the [transfer calculation](WILSON_BOX_SIGNALS.md#5-from-densities-to-signed-energy) the covariance is $\int e^{-8LE}\,d\nu_{F-\mathbb E_n F}(E)$, with null rows killed by the positive gap. Truncation in ordinary $L^2$ suffices for unbounded readings. On $E\le\theta$ the exponential is at least $e^{-8L\theta}$. The full touching mass is at most the ordinary variance. Inserting (2) and absorbing $P_S^\alpha$ and the factor $k$ in the constants proves (1).

This excludes a nonvanishing low signed fraction in the stated classes. It leaves open observables involving many independent cycles, as well as sequences whose renormalized reflected norm survives even while the fraction of ordinary variance tends to zero.
