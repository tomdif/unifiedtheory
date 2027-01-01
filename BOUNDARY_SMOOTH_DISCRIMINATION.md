# Can identical boundaries hide different smooth interiors?

18 December 2026 · UnifiedTheory research note · [Boundary measurements](BOUNDARY_SMOOTH_SPECTRUM.md) · [Lean](UnifiedTheory/Audit/BoundarySmoothDiscrimination.lean)

**A fixed pair of histories and a fixed size of experiment give different answers.** Here is a conditional argument for the smooth structures forced by the four-sphere work. It uses the whole distribution of the unlabeled chronological order, including all correlations between events. It also gives a limitation on every algorithm that reads only a prescribed number of such events.

| What is held fixed | Result in the class specified below |
|---|---|
| One ordinary history and one exotic history | Some finite order pattern has different probabilities. Repeated observations or a growing sample separate the pair. The proof does not identify the first pattern. |
| Any finite sampling budget $K$ chosen first | One can choose an ordinary and an exotic interior with the same boundary collars, equal total volume and **exactly the same distribution of all sampled orders through size $K$**. Their metrics may depend on $K$. |
| A smooth Riemannian filling and its full spatial boundary heat response | The full response determines the filling up to isometry. A single decay rate can give a one-sided exclusion. Ordinary metrics can reproduce every negative rate in the example. |

These are proposed mathematical deductions. The continuum arguments have not been formally verified or independently refereed. The finite lemmas checked in Lean, the exact combinatorial checks and the numerical controls have different scopes, listed in §7. No numerical mesh or causal sample of an exotic four-sphere is used.

## 1 · Two interiors and the same observers

Use a compact four-dimensional cylinder $C_0=S^3\times[0,1]$ and replace one interior ball by a punctured homotopy sphere to obtain $C_X=C_0\#X$. Equivalently take two small coordinate balls out of $X$, both inside a third coordinate ball. Use identical parametrized round product collars on the two ends. Capping restores $S^4$ or $X$. A homeomorphism relative to the collars follows by using the topological ball in place of the puncture, as in the [smooth-sector comparison](SMOOTH_SECTORS.md). Boundary observers are given the same geometry. They are never handed the name of the filling.

### Input from the four-sphere program

The [independent Lean comparison](https://math.mit.edu/~drew/exotic4sphere/) addresses existence of exotic four-spheres. For the causal argument take the stronger nonembedding statement of [OpenAI, *Exotic four-spheres detected by Khovanov homology*, Theorem 1.1(2–3)](https://github.com/openai/math/blob/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf) as an input. Let $Z$ be one of those spheres and $X=Z\#S$ for any oriented smooth homotopy sphere $S$, including the standard one. The statement we need is

$$
 B_X=X\setminus\operatorname{int}D^4
 \quad\text{admits no smooth embedding in standard }S^4.
$$

This is a claim about the compact puncture. It remains useful even when the actual observation discards finitely many interior points. The [companion note](BOUNDARY_SMOOTH_SPECTRUM.md) explains the separate Yamabe input and how to obtain a family satisfying both hypotheses. No inference here applies to every exotic smoothing merely from its existence.

**Persistence of the obstruction.** The interior of $C_X$ contains a copy of $B_X$ outside the third ball above. For any finite subset of that interior, move the points into the open complement of the copy using a compactly supported diffeomorphism. Apply the inverse diffeomorphism to the copy. This gives a compact copy avoiding all the specified points. One can move the points successively along paths avoiding the others, by flows in coordinate balls. See also [finite transitivity, Theorem 43.20](https://www.mat.univie.ac.at/~michor/apbookh-ams.pdf#page=478). Consequently no open part of the exotic interior obtained by deleting finitely many points can embed smoothly in the ordinary interior, which itself embeds in standard $S^4$.

### Observation model

Take strict chronology $x\ll y$ on the regular interior, with a smooth time function whose differential is timelike there. Omit the boundary and finitely many critical points from the observed spacetime. The compactification has two spacelike boundary levels, 0 and 1. Chronology here means timelike paths wholly in the regular interior. No extra order relation is assigned through an excised point.

Observe $n$ independent points from a nonatomic probability measure of full support there, for example normalized proper four-volume. Retain the unlabeled strict transitive order. In particular, the observer has neither locations nor a birth sequence that secretly orders spacelike pairs. Write $P_n(M)$ for this law. The positive result holds for arbitrary such measures. For the exact finite matching construction we actually use uniform sampling per unit proper volume.

The ordinary comparison can be any smooth temporal product with no holes and the stated collars. More generally we allow the finite Morse degeneracies in §3, with a generic choice of the amount by which the light cones open near them. The exotic history can have any smooth temporal metric on the regular part with finitely many points excised from the interior. It need not obey the genericity restriction in §3.

### Why matching handle counts is a serious control

In this example capping a Morse clock supplies only a minimum and a maximum. The same four-sphere theorem forces interior indices 1 and 3. Yet an ordinary cylinder admits clocks with the same counts of **all** indices. The relative homology of $(C_X,S^3_{\rm in})$ vanishes. In the [relative handle chain complex over a field](https://math.uchicago.edu/~shmuel/tom-readings/ranicki-intro#page=48), put $r_j=\operatorname{rank}\partial_j$ and $r_0=r_5=0$. Exactness gives $c_j=r_j+r_{j+1}$. In disjoint ordinary flow boxes create $r_j$ cancelling pairs of indices $(j-1,j)$ for each $j=1,\dots,4$ by the [local birth model](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/gaykirby1.pdf#page=10). The local quadratic clock and cone model can be identical at corresponding critical points, after subtracting the local critical value. This matches counts and local germs. It makes no claim that the attaching maps, critical values or global histories coincide.

## 2 · How a dense order recovers regular regions

A direct appeal to global order reconstruction would leave a gap. [Braun, Theorem 1.4](https://arxiv.org/pdf/2507.01907#page=4) assumes causal continuity and future chronocompleteness. An index-1 [Morse spacetime](https://arxiv.org/pdf/gr-qc/9910034) can be causally discontinuous. We need only local reconstruction on diamonds that stay away from missing points. The use of a dense set is related to [Martin and Panangaden's reconstruction of globally hyperbolic spacetimes](https://www.cs.mcgill.ca/~prakash/Pubs/dom_gr_review.pdf#page=8).

Assume a chronology isomorphism $f$ between countable dense probe sets in spacetime $M$ and spacetime $N$. For probes $a\ll b$ write $D_M(a,b)=I^+(a)\cap I^-(b)$. Its probes are carried exactly onto the probes of $D_N(fa,fb)$. Suppose both open diamonds have compact closure inside their respective regular spacetimes. They are causally convex.

**Local extension.** For any $x$ in the first diamond take probes tending to $x$. A subsequence of their images has a limit $y$ in the compact closure on the other side. Every probe $i\ll x$ inside the first diamond satisfies $fi\ll y$. Indeed insert another probe $j$ with $i\ll j\ll x$. Eventually the probes approaching $x$ are after $j$. In the target, causal curves from $fj$ to their images stay in the compact closure. A limit gives $fj\le y$ allowing equality. The strict first segment gives $fi\ll y$. For the compact limit step, parametrize by the temporal function. On a regular compact set the background speed per unit of this time is bounded by compactness of normalized future causal vectors. Equicontinuity and the closed causal cones give the causal limit. The reverse argument works for probes after $x$. Taking a probe on each side shows $y$ is inside the open diamond.

Thus all two-sided probe brackets of $x$ hold at $y$. The same argument in reverse gives a point $z$ satisfying all the brackets of $y$. Every bracket of $x$ then contains $z$, forcing $z=x$ because probe diamonds form a neighborhood basis in a strongly causal spacetime. Reversing roles also gives uniqueness of $y$. A probe between any strictly related points transfers that relation in either direction. We get an actual chronology isomorphism on open diamonds extending $f$. The [smooth conformal reconstruction theorem](https://arxiv.org/pdf/2507.01907#page=2) for distinguishing spacetimes now applies in dimension four.

These extensions agree on overlaps by density and continuity. Their inverses agree on target overlaps for the same reason. Hence they glue to a smooth conformal **embedding** on the union of all such source diamonds. This last injectivity check matters for a compact nonembedding obstruction.

If the target is an ordinary smooth compact slab with the two time boundaries removed, every target probe diamond has compact regular closure, since it is bounded away from both time boundaries. Every source point has a small relatively compact probe diamond. This already contradicts the persistence of $B_X$ when the source is the exotic history.

## 3 · Ordinary clocks with matching critical points

We now allow the ordinary target to have excised Morse points too. The purpose is to prevent a discriminator from succeeding merely because one side contains a local singularity. We prove a sufficient condition on the target. We do not assume that all singular Lorentz metrics satisfy it.

**Model near a removed point.** Choose disjoint Euclidean Morse charts with
$v=f-f(s)=\rho^2-r^2$, $r=|x|$, $\rho=|y|$, $x\in\mathbb R^j$, $y\in\mathbb R^{4-j}$. In the charts use the [standard Morse construction](https://arxiv.org/pdf/gr-qc/9910034#page=2)
$$
 g_c=|df|_h^2h-(1+c^2)df^2,\qquad c>0 ,
$$
where $h$ is Euclidean there. Outside choose a fixed temporal geometry or a nested family with wider cones as $c$ increases. One realization replaces $1+c^2$ by $2+(c^2-1)\chi$, with a smooth cutoff $\chi$ equal to one on smaller charts and zero away from them. Use $h=df^2+d\Omega_3^2$ in the end collars. Positive conformal rescalings do not affect this argument.

For $0<j<4$ put $u=2r\rho$. The metric is
$$
 du^2-c^2dv^2+4(r^2+\rho^2)
     (r^2d\omega_-^2+\rho^2d\omega_+^2).
$$
In particular $|du/dv|\le c$ along causal curves, also across the axes by the Lipschitz estimate. The radial identity $u^2+v^2=(r^2+\rho^2)^2$ controls exit from a chart.

**Which cone widths are covered.** Fix a countable dense set $H$ avoiding all critical levels. For each $a,b\in H$ and each deleted point $s$, the set of $c$ for which $s$ belongs to the compactified closure of $D_c(a,b)$ is upward closed. Exclude its positive finite infimum if any. This removes at most countably many widths. At a remaining width, every such approach to $s$ also occurs at some strictly smaller $d<c$ for those same endpoints. This is a genericity statement in the specified one-parameter family. When there are no deleted points there is no restriction.

**Finitely many possible approaches.** For each pair of connected components of the incoming and outgoing unit direction spheres, fix one representative direction on each and a sequence of points with those directions, $v=0$ and $u=c\tau/2$, for $\tau=2^{-n}$ small. There are two sequences at index 1, one at index 2 and two at index 3. For extrema there are none.

Suppose $s\in\overline{D_c(a,b)}$ with $a,b\in H$. Use timelike paths for the narrower width $d$ from $a$ to $b$ through points approaching $s$. The endpoint times strictly straddle $f(s)$. For sufficiently small fixed $\delta>0$, the portions from $v=-\delta$ to $v=\delta$ around such points stay in the chart once the points are sufficiently close. This follows from the speed bound and radial identity, or directly from the radial time at an extremum. A minimum or maximum is therefore impossible. At both end sections $u\le d\delta+o(1)<c\delta$. Fix one such path.

In the wider cones connect the incoming section to the incoming axis $u=0$ at $v=-\epsilon$, with a straight segment at fixed angles. Choose $0<\epsilon<\delta$ so the slope is strictly below $c$. Do the reverse on the outgoing side. On either axis the angular speed allowed per unit of $|\log|v||$ is $c/2$, so there is unlimited angular travel before reaching the missing point. Rotate within each available component to its fixed representative, finishing at nonzero $|v|$. For every sufficiently small $\tau$ we can now connect
$$
 (-\tau,0)\ \longrightarrow\ (0,c\tau/2)\ \longrightarrow\ (\tau,0)
$$
in $(v,u)$ coordinates at the two fixed angles. Both straight pieces are strictly timelike and avoid the origin. The outer parts of the old path remain timelike in the wider cones. Hence the original open diamond contains a whole tail of one fixed sequence. No curve through the deleted point was used.

**Counting exceptions.** A source point is bad if no source probe diamond about it has both closures compact in the regular interiors. Take any finite list of distinct bad points and choose disjoint relatively compact source probe diamonds around them, each containing a smaller probe diamond around its point. The corresponding outer target diamonds are disjoint. Otherwise their open intersection would contain a probe. Every inner target diamond approaches some deleted point because time bounds keep it away from both boundary collars. Between its endpoints and the outer endpoints insert two elements of $H$. The resulting intermediate diamond still approaches the deleted point, and the preceding argument supplies a sequence tail in the outer target diamond.

Two disjoint diamonds cannot contain tails of the same sequence. Therefore, for $c_j$ critical points of index $j$ in the target,
$$
 \#\{\text{bad source points}\}\le 2c_1+c_2+2c_3.
$$
This holds for every finite list and hence for the whole exceptional set. Section 2 now embeds the regular exotic interior minus at most finitely many more points into the standard interior, contradicting §1. This is the part of the proof that allows local Morse counts and cone germs to match.

## 4 · What the difference means statistically

**Fixed-pair result.** Under §§1–3, a countable dense probe order in one history cannot be isomorphic to a countable dense probe order in the other. Suppose all finite unlabeled laws were equal. The labeled laws would agree by exchangeability, since each labeling in an isomorphism class has the same probability. Consistency would then give the same law on countable adjacency arrays. Condition the two infinite samples on the common array to couple them. This uses regular conditional probabilities on standard Borel spaces. Almost surely both samples are dense by full support and a countable basis, and have distinct points by nonatomicity. The index correspondence contradicts the preceding nonembedding. Thus there is a finite induced order $H$ on $k$ vertices with probabilities $p<q$ after orienting the test.

Let $U_n$ be the fraction of $k$-subsets inducing $H$. This statistic is label-free and has expectation $p$ or $q$. Replacing one sampled point affects at most $k/n$ of the subsets. With $\Delta=q-p$, the midpoint rule has error on either candidate at most
$$
 \exp[-n\Delta^2/(2k^2)]
$$
by bounded differences. An adversary changing $b$ unordered pair relations can change $U_n$ by at most $b k(k-1)/(n(n-1))$. If that is at most $\Delta/4$, the corresponding bound is $\exp[-n\Delta^2/(8k^2)]$. In particular the total variation distance tends to one and separation survives $o(n^2)$ edited pairs. A common relabeling is immaterial. This is a result for each **fixed** pair. It gives no explicit $k$ or gap for the four-sphere example.

A comparison of two growing datasets can avoid knowing $H$ in advance. Enumerate finite order types and compare empirical motif frequencies in the distance $\sum_{j\ge1}2^{-j}|\hat p_j-\hat q_j|$, omitting motifs larger than the data. Each fixed term converges almost surely by the concentration estimate. The geometric tail gives convergence of the sum. Its limit is positive for this pair. This compares distributions, and a positive distance alone cannot assign the difference to the smoothing.

## 5 · Exact matching through any prescribed finite order

**Finite-budget result.** Fix any integer $K\ge1$. There exist ordinary and exotic histories of the type above with identical product collars and equal total proper volume, for which
$$
 P_j(C_0,g_0)=P_j(C_X,g_X) \quad\text{for every }1\le j\le K .
$$
Here the notation denotes the laws on the regular parts. The two metrics depend on $K$. The same construction can retain matched local clock models. It allows very large interior distortions and imposes no Einstein equation or uniform bounds on geometry. It works for the specified smoothings because they can share a regular product subslab. It does not use the existence of a numerical exotic triangulation.

### 5.1 · Independent controls for connected orders

For an unnormalized finite volume measure $\mu$ put
$$
 F_H(\mu)=\int 1_{\{\text{induced order is isomorphic to }H\}}\,d\mu^{\otimes h},
 \qquad h=|H|.
$$
Call $H$ connected when its undirected comparability graph is connected. Include the singleton, which records total mass. Matching the connected values through $K$ matches all values. To see this, convert to a fixed labeled order by dividing by the number of distinct labelings. For a disconnected labeled order, multiply the masses of its induced connected components. The product prescribes within-component relations and leaves cross relations free. Subtract each possible nonempty cross-relation completion. Every such completion has fewer components, giving induction. Finally divide by the common mass to the appropriate power. This is related to [connected graph count independence](https://lovasz.web.elte.hu/bookxx/hombook-almost.final.pdf#page=86). We give the geometric realization and derivative here for strict orders.

### 5.2 · Realizing a finite comparability pattern in ordinary space

Reserve a regular interval common to both histories, away from the marked collars and all critical levels. Use a static metric $-dt^2+h$ there. Every finite list of finite connected order types can be realized, with repetitions, by small open sets of events in this interval. Different designated copies are causally unrelated throughout these sets.

For one order of size $m$ choose distinct equally spaced times $t_i$ in a linear extension, with spacing $\ell$. Make an undirected edge for every comparable pair, of length $|t_j-t_i|-\delta$ with $0<\delta<\ell/(2m)$. Comparable vertices can be joined in less than the available time. Between incomparable vertices a shortest graph path must backtrack in time by at least one step, since a monotone path would imply comparability by transitivity. Its unshortened length is at least $|t_j-t_i|+2\ell$. A simple path loses at most $(m-1)\delta$. This gives strict slack in both directions.

Here is a way to turn the graph prescription into a smooth spatial metric without assuming that a thickened graph preserves distances. Embed each finite graph in a separate ball in $S^3$, with disjoint edge interiors. For every vertex $v$, assign a scalar function on vertices by graph distance to $v$ within its graph. Use a constant on the other graphs. On each edge interpolate all functions by the same smooth nondecreasing parameter $\sigma$ from 0 to 1, flat near both ends. Its coefficient in each function has absolute value at most the edge length $L_e$. Let these functions be constant near vertices and constant transversely on small edge tubes. Add a scalar function constant on each graph with differences greater than the slab duration between graphs. Extend smoothly to $S^3$ using cutoffs.

On the edge tubes use the metric $\eta^2 h_0+L_e^2\,d\sigma^2$ for a smooth background $h_0$ and small $\eta>0$. It agrees with $\eta^2 h_0$ near the vertices. Every chosen function has differential of norm at most one there. Off a smaller neighborhood of the graphs, a sufficiently large multiple of $h_0$ gives the same bound. Patch in the overlap by a partition of unity, using the equivalent convex condition $h\ge dF\otimes dF$ for each function $F$. Keep the prescribed metric along the graphs. Graph edges then have lengths at most $L_e+O(\eta)$, while the functions certify lower bounds on distances even for paths leaving the tubes. Taking $\eta$ small retains all strict comparisons. Time monotonicity forbids bypassing this slab through the rest of the history. Smoothly join back to the outer geometry before and after the interval.

Choose small disjoint spacetime neighborhoods of the vertices and a smooth probability bump in each. Every cross-site comparison remains fixed throughout the chosen neighborhoods. No assumption on chronology **inside** a single bump will be needed. Repeated copies of a type use isometric smaller graph neighborhoods and identical bump shapes. This can be arranged by copying the local metrics exactly before patching, with each bump contained in a smaller causally convex patch. Thus the laws of repeated draws at one site are identical across its copies.

### 5.3 · A triangular derivative, including repeated draws

For each connected type $H$ of size $h\le K$, install $2^{h-1}$ copies indexed by $b=(b_2,\ldots,b_h)\in\{1,2\}^{h-1}$. In each copy assign weights

$$
 w_1=1+\sigma_b t_H,\qquad w_i=b_i\ (i\ge2),\qquad
 \sigma_b=(-1)^{\#\{i:b_i=1\}} .
$$

Let $\mu(t)$ be the sum of all weighted bumps. Near $t=0$ all these weights are positive. Since distinct copies have no comparabilities, a connected pattern drawn from $\mu(t)$ occurs inside one copy. For a monomial with site multiplicities $r,e_2,\ldots,e_h$, differentiation in $t_H$ at zero and summation over the copies gives the exact factor
$$
 r\sum_b \sigma_b\prod_{i=2}^h b_i^{e_i}
 =r\prod_{i=2}^h(2^{e_i}-1).
$$

At total degree at most $h$, this vanishes unless every exponent is one. In that case the pattern must be $H$ and all $h!$ assignments of draws to sites work. Consequently the Jacobian of connected pattern masses, in increasing order of size, is lower triangular with diagonal $h!$. This proof is insensitive to correlations between points in one bump, since the corresponding coefficients cancel at the required degrees.

### 5.4 · Putting back both full interiors

Let $\nu_0,\nu_X$ be the actual finite proper-volume measures of the two complete regular histories before adjusting any bump weights. Both have the common static constructions in §5.2. For every connected type through size $K$ set
$$
 G_H(t,e)=F_H(\mu(t)+e\nu_0)-F_H(\mu(0)+e\nu_X).
$$
Each $\mu$ in this expression lives in the appropriate copy of the common construction. This is a polynomial in the weights and $e$, even though $e=0$ is only an auxiliary measure without full support. At $(0,0)$ it vanishes. Its derivative in $t$ is the invertible matrix above. The ordinary finite-dimensional implicit function theorem produces $t(e)\to0$ with every $G_H(t(e),e)=0$ for all sufficiently small positive $e$.

Divide both measures by $e$. They now equal the original background measures plus smooth nonnegative densities inside the common regular interval. Their total masses agree by the singleton equation. Realize them **as actual proper volumes**. On each spacetime, if the required density relative to the original volume is $D$, take $\tilde g=D^{1/2}g$. In four dimensions this multiplies volume by $D$ and preserves chronology. Here $D=1$ outside the chosen sites, including all critical charts and collars. The new measures have full support and all connected masses still match by homogeneity. Section 5.1 completes the result. Choosing the cone width in §3 before making the conformal changes preserves all its causal conclusions.

For equal priors every classifier using only an order of size $K$ now has success probability exactly $1/2$, even randomized. The same holds for arbitrarily many **independent** samples of that size if no cross-comparisons are recorded. Merging them into one larger order gives a different experiment. The argument concerns all order-only statistics, including attempts to reconstruct a clock, dimension or local field from the same input. It does not assert that a fixed pair remains indistinguishable at all ranks.

**An easier approximate construction.** Put a different central region between common past and future slabs, including on its two sides shared light-travel buffers longer than $\pi$ on the unit sphere. Require at least one timelike route across the center, which can be reserved away from the surgery. Then every point in the exterior past slab is before every point in the exterior future slab. Within-slab relations coincide as well. By smooth conformal rescaling make the entire middle including the buffers have the same arbitrarily small volume fraction $\epsilon$ in each history. Use thin transition layers and tune the remaining positive density. This leaves the observed collars fixed. Coupling samples outside this middle gives
$$
 \|P_n-Q_n\|_{\rm TV}\le1-(1-\epsilon)^n\le n\epsilon.
$$
At $n=65536$ and $\epsilon=10^{-8}$ this limits equal-prior accuracy to about $50.033\%$. This simpler estimate does not yield exact equality. The construction above does.

## 6 · Checkable controls

**Exact cancellation.** The [pattern program](scripts/boundary_smooth_patterns.py) enumerates forward transitive orders, quotients by vertex permutations and checks the shortest-path construction in §5.2 using integer lengths. It sums signed derivatives directly over all copies and checks the product formula separately. For a concrete matrix below the diagonal it uses incomparable same-site draws. Entries there can vary in the continuous construction.

| Vertices | All unlabeled orders | Connected | Copies per connected type |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 2 | 2 | 1 | 2 |
| 3 | 5 | 3 | 4 |
| 4 | 16 | 10 | 8 |
| 5 | 63 | 44 | 16 |

The [integer check](data/boundary_smooth_patterns.json) covered 12,484 site multiplicity cases, 59 parameters, 799 copies and 3,881 sites. Every entry on or above the size diagonal had the required value. The determinant is $2\cdot 6^3\cdot24^{10}\cdot120^{44}$. This validates the combinatorics. It does not triangulate $X$ or compute the unknown implicit weights for an exotic metric.

**Can the next order actually reveal a difference?** For a control with a known answer, take two *ordinary* Lorentzian cylinders $[0,1]\times S^3$. Their light cones agree everywhere. Choose three identical normalized smooth spatial bumps of radius $R=0.005$ about equilateral sites on a great circle. Their angular separation $2\pi/3$ exceeds $2+2R$. At time $t$ use spatial density relative to uniform measure
$$
 1-\beta h(t)+\beta h(t)\sum_i w_i b_i(x),\qquad \beta=0.999.
$$
Here $h$ is zero on the outer 0.001 at either end, one on $[0.002,0.998]$, with symmetric smooth ramps between. Each time slice integrates to one. The spacetime metric is the standard cylinder metric multiplied by the square root of this density, so these are uniform proper-volume samples. Take
$$
 w_A=(1/2,1/2,0),\qquad w_B=(2/3,1/6,1/6).
$$

Both have second power sum $1/2$. Thus at any fixed two times their comparison probabilities agree. A pair of bump points from different sites is never comparable. With one uniform point the comparison is independent of the site. The third power sums are $1/4$ and $11/36$, giving a difference $1/18$. For a three-event chain every pair must be comparable. Terms with at most two bump draws still agree, and three bump draws must share a site. Thus
$$
 \frac{[\beta(0.996-4R)]^3}{18}
 \le p_B(\mathrm{chain}_3)-p_A(\mathrm{chain}_3)
 \le \frac{[\beta(0.997)]^3}{18}.
$$
The lower bound uses all three times on the plateau with adjacent gaps exceeding the bump diameter $2R$. Sorting and shifting removes two such gaps. The upper bound uses the integrated bump mass.

For a rule fixed before simulation, put $m=\beta(0.997)$, $s=\beta(0.996-4R)$. The chain frequency is at most $1-m^3+m^3/4<0.259$ under A and at least $11s^3/36>0.283$ under B. Use threshold 0.27. Count chains from the shuffled order by summing strict past size times strict future size over middle events, then divide by $\binom n3$.

| Ordinary control | Mean comparable pairs | Mean three-event chains | Between-run SD of chain fraction | Correct decisions |
|---|---:|---:|---:|---:|
| A | 49.256% | 24.161% | 0.094 percentage points | 12/12 |
| B | 49.384% | 29.664% | 0.609 percentage points | 12/12 |

Each trial used 4,096 events. These are sample averages. The probability bounds above concern population values. In particular the small empirical pair difference is sampling variation. This successful classification demonstrates sensitivity to a volume profile on the standard smoothing. It is **not** a measured classification rate for exotic spheres. [Code](scripts/boundary_smooth_orders.py) · [Data](data/boundary_smooth_orders.json)

There is an elementary family of such controls with the first difference at any chosen order $k+1$, $k\ge2$. Partition $0,\dots,2^{k+1}-1$ by parity of the binary digit sum, shift by one and normalize each part by its common sum. The signed generating polynomial $x\prod_{i=0}^{k}(1-x^{2^i})$ has a zero of exact order $k+1$ at one. Applying $x\,d/dx$ repeatedly gives equality of power sums through $k$ and inequality at $k+1$. Put the $2^k$ sites in each model on the same equally spaced circle. Choose a short enough time span $T$ that different sites are separated by more than $kT+2R$, and make $R$ small enough that $k$ gaps exceeding $2R$ fit on the plateau. Even a connected pattern with uniform intermediate points cannot link two distinct bump sites, by the triangle inequality along the comparability path. The contribution of $j$ bump draws to any connected pattern of size at most $k+1$ is proportional to the $j$th power sum for $j>0$. Section 5.1 handles disconnected patterns. A chain of size $k+1$ has a strictly positive all-bump coefficient, proving the first difference. Integer identities were checked through $k=10$.

## 7 · What was proved, what remains open

The [Lean module](UnifiedTheory/Audit/BoundarySmoothDiscrimination.lean) compiled on Lean 4.28.0 with mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Its [17 checks](scripts/CheckBoundarySmoothDiscrimination.lean) used at most `propext`, `Classical.choice` and `Quot.sound`. The checks split into four groups.

* `extend_probes` proves the two-sided extension from bracketing witnesses, density, transitivity and separation. Producing these witnesses by compactness is a paper argument.
* `matched_counts`, `reach_axis`, `marker_packing` and `finite_exceptions` check the discrete counts, slope slack and finite-exception step. Existence of the local timelike paths is a paper argument.
* `factor_column` and `select_squarefree` check the full signed sum over all copies at arbitrary finite size and the cancellation of every lower-degree monomial. The geometric embedding, measure construction and implicit function argument are on paper.
* The other results check error margins, decision probabilities, the spectral inequalities and auxiliary implications stated in the [companion](BOUNDARY_SMOOTH_SPECTRUM.md). Lean does not certify the preprints or the Python simulations.

To reproduce the numerical and symbolic checks, run the following from the project root. Python 3.9.6, NumPy 1.26.4 and SciPy 1.13.1 were used.

```sh
python3 -B scripts/boundary_smooth_patterns.py
python3 -B scripts/boundary_smooth_orders.py
python3 -B scripts/boundary_smooth_spectrum.py
lake build UnifiedTheory.Audit.BoundarySmoothDiscrimination
lake env lean scripts/CheckBoundarySmoothDiscrimination.lean
```

**Consequence for our theory.** The [intrinsic generator](INTRINSIC_LIGHT_CONE.md) reads only the seed order. At a matched rank it has the same output distribution on the two inputs, including any additional independent randomness. Passing the input through an order-only Born rule cannot recover a difference absent from its law. Actual further observations with cross-comparisons can reveal a difference. The present proof supplies neither the first separating pattern for a specific exotic metric nor a physical weighting of the two interiors. A useful next restriction is a common dynamical equation or quantitative geometric bounds on the allowed metrics. The unrestricted finite matching construction makes clear why that is a substantive physical assumption.
