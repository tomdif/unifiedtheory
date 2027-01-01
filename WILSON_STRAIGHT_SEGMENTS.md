# Which parts of a joint Wilson reading can survive a transfer step?

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Single rectangles](WILSON_RECTANGLE_SPAN.md) · [Four-rectangle recovery](WILSON_RECTANGLE_ALGEBRA.md) · [Lean](UnifiedTheory/Audit/WilsonStraightSegments.lean) · [Finite checks](scripts/wilson_straight_segments.py) · [Record](data/wilson_straight_segments.json)

In the ordinary isotropic $SU(2)$ Wilson model, an arbitrary sum of joint readings of **up to three large rectangle traces at a time** has exponentially small one-step prediction relative to its own centered variance. The rectangles may overlap, and the sum may involve all positions, sizes and orientations. The number three concerns the number of loops in each summand. Each function of the three traces can be nonlinear.

Four large rectangles can encode a small rectangle. The proof below explains how this happens and why terms involving three loops cannot use the same mechanism. The result is a finite-regulator theorem. There is no pressure hypothesis.

## 1. The bound and what it measures

Take a periodic spatial cut of the stationary cylinder ($D=3$), or an ordinary periodic spacetime torus ($D=4$). The spatial cut uses [the physical transfer](WILSON_CUT_ROTATIONS.md#1-statement). Write $\mu$ for the cut law or the spacetime law, $b>0$ for the Wilson coefficient, $n_j$ for periods in ticks, $V=\prod_j n_j$, $M=DV$ for the number of positive links. Put
$$
 \lambda=\frac{1}{6D(4b+1)},\qquad
 \Psi=\sum_{j=1}^D (V/n_j)e^{-\lambda n_j},\qquad
 \mathcal B(k,R)=\exp\!\left[-\lambda R+
            (48b+10+2\log(5M))k+3\Psi\right].                   \tag{1}
$$
Assume $n_j\ge3D$ and $\lambda n_j\ge7$ throughout. On the cut let $T=P$ be the one-step physical prediction operator. On the torus let $T$ denote conditional expectation given **all links off the union** of the edges available to the original reading.

Use axis-aligned rectangles with every side at least $L$ ticks and strictly less than its coordinate half-period. Suppose $G$ is the ordinary centered version of a finite sum of functions, each of up to three rectangle half traces. More generally each summand may be gauge invariant in the holonomies based at their corners. Take square-integrable summands. Then
$$
 \boxed{\displaystyle
    \|TG\|_2^2\le\min(1,\mathcal B(24,L))\,\|G\|_2^2 .}           \tag{2}
$$
For a spatial cut with physical tick $a$, the projection to energy at most $E_*$ has squared norm at most $e^{2aE_*}\mathcal B(24,L)\|G\|_2^2$. The proof uses no estimates on the coefficients of an expansion of $G$ in loop readings. The assertion passes to the closed linear span at fixed cutoff.

In a fixed positive physical volume with $\log(1/a)/b\to\gamma\in(0,\infty)$, $\Psi\to0$ and $\log M=O(b)$. With $L\ge\ell/a$ for fixed $\ell>0$, (2) is $\exp[-\Omega(1/(ab))]$ as a fraction of the ordinary variance. Suppression faster than any power of $a$ also holds for $L/b^2\to\infty$. The [single-rectangle estimate](WILSON_RECTANGLE_SPAN.md) has better constants for sums of separate readings.

## 2. Two commuting decompositions

All projections in this section are defined in product Haar. They need not be orthogonal in the physical law. At finite regulator the two laws have strictly positive continuous densities relative to one another.

* For every link use its Haar average and the identity minus that average. Expanding the product gives orthogonal components indexed by subsets $A$ of links. A component on $A$ uses just those links and is separately Haar centered in each. Write $H_{\ge R}$ for the projection to $|A|\ge R$.
* For each pair $j=(v,i)$ of a site and an axis average over a change of frame on the **two collinear links** there. Multiply the incoming link on the right by $u$ and the outgoing link on the left by $u^{-1}$, with $u$ Haar. Call this averaging projection $Q_j$. It preserves the product on a path passing straight through. All $Q_j$ commute, because shared links are acted on at opposite ends. They commute with the link projections by Haar invariance, and preserve gauge invariance by conjugating the averaging variable.

Write $F_S$ for the component of a reading $F$ obtained by applying $I-Q_j$ at the indices in $S$ and $Q_j$ elsewhere. Say $F$ has at most $k$ active indices if $F_S=0$ when $|S|>k$. The locations may vary across the sum. A function of $q$ rectangle holonomies based at corners has at most $8q$ active indices, since only the two directions at each of the $4q$ corners can be active. Taking linear combinations preserves this upper bound.

We prove the general estimate
$$
 \boxed{\displaystyle
        \|T H_{\ge R}F\|_2^2\le\mathcal B(k,R)\,\|F\|_2^2 .}       \tag{3}
$$
It bounds the error made **after prediction** by discarding the part with at least $R$ active links. It does not assume that the input norm of the part discarded is controlled by the physical norm of $F$.

### Controlling the sum over frame indices

For any particular two-link change of frame the physical density ratio is bounded by $e^{24b}$. A link occurs in six plaquettes and changing one plaquette costs at most $2b$ in the exponent. On a spatial cut apply the same argument conditional on the two neighboring cuts using [their middle density](WILSON_PATH_SIGN.md#1-the-orbit-and-the-conditional-law), then integrate. Haar preservation and Jensen give $\|Q_j\|_{2\to2,\mu}\le e^{12b}$.

Put $D_U=\prod_{j\in U}(I-Q_j)$. Then $D_UF=\sum_{S\supseteq U}F_S$. Inverting by the alternating subset sum gives
$$
 F_S=\sum_{U\supseteq S,\ |U|\le k}(-1)^{|U|-|S|}D_U F .
$$
Each term $D_UF$ participates $2^{|U|}$ times. Consequently
$$
  \sum_S\|F_S\|_2
    \le\sum_{r=0}^{\min(k,M)}\binom{M}{r}(4e^{12b})^r\|F\|_2
    \le(5M e^{12b})^k\|F\|_2 .                                  \tag{4}
$$
For the last step use $\binom{M}{r}\le M^r$ and dominate the resulting sum by $(1+4M e^{12b})^k$. This estimate accounts for cancellations between different terms in the original reading.

## 3. The conditional law of straight segments

Fix $S$. On each coordinate circle divide the links into segments at the indices of $S$ on that line. If there are none, take a single full circuit with an arbitrary starting point. Invariance at the internal sites shows that $F_S$ depends only on the segment products. Indeed successive internal changes of frame can make all factors but the last equal to the identity. The invariant subspace for measurable functions follows by averaging, or by the product Haar change to prefixes and final product. A line without indices may also require invariance under conjugation, which we can allow.

There are at most $k$ segments on lines containing indices. All other segments have a full period as length. The products have independent Haar laws under fine product Haar. Averaging any one link in a segment is the same as averaging its whole product on this subspace. Thus $H_{\ge R}$ acts here by retaining precisely the product Haar components whose **sum of active segment lengths** is at least $R$. A segment missing even one link from the original permitted edge set can be omitted, since the frame averages introduce no dependence on a missing link.

Call a segment of length $l$ short if $\lambda l<7$. There are at most $k$ such segments. The sum of their scaled lengths $\lambda l$ is at most $7k$. Denote the target conditioning data by $Y$, the previous cut or the torus exterior. The joint density $p$ of the retained segment products given $Y$ is taken relative to their product Haar measure.

**Short segments.** A single-link conditional density with all other variables fixed lies between $e^{-12b}$ and $e^{12b}$ by the six-plaquette calculation. In the cylinder we may reveal both neighboring cuts. Revealing all factors except one on a segment yields the same bounds for the product by Haar invariance. Conditioning down and multiplying the successive conditional densities, the joint short density $p_s$ given $Y$ lies between $e^{-12bk}$ and $e^{12bk}$.

**A simultaneous choice of private links.** We need a positive proportion of any long straight interval, including on adjacent parallel lines. Put $q=3D$ and number directions from zero. On a circle of length $n$ take a map to $\mathbb Z/q$ whose successive increments are one for $n-r$ steps and two for the last $r$ steps, $0\le r<q$, $n+r=0\bmod q$. Start it at zero. Add the maps of all coordinates at a vertex modulo $q$. Select the positive link in direction $j$ if this sum at its initial vertex is $3j$ modulo $q$.

No plaquette contains two selected links. Parallel initials on a face differ by a step of one or two, and the sums at perpendicular initials on that face differ by at most two modulo $q$. Distinct direction labels have cyclic distance at least three. Every straight interval of length $l$ contains at least $l/q-3$ selected links. Removing the exceptional steps loses fewer than $q$ positions, and the remaining interval consists of at most two stretches of unit increments, each losing at most one match to rounding. Keep the selected links of the long segments only.

**Long segments.** Given every link except these selected ones, the random links have independent quaternion exponential tilts of strengths at most $6b$. On the cylinder first fix the two adjacent cuts. This conditioning retains $Y$ and all short products. The law of the long products is conditionally a product with factors $1+h_i$, separately Haar centered in the correction, with
$$
 \|h_i\|_\infty\le\delta(\beta_i),\qquad
 \beta_i\le e^{-(l_i/q-3)/(4b+1)}\le e^{3-2\lambda l_i},\qquad
 \delta(x)=\frac{1+x}{(1-x)^3}-1 .
$$
This is [the tilted Haar convolution bound](WILSON_GRAPH_EXCLUSION.md#2-the-actual-conditional-products), with intervening fixed multipliers allowed. Since $\lambda l_i\ge7$ and $\delta(x)\le22x$ for $0\le x\le1/2$, we have
$$
                       \|h_i\|_\infty\le d_i=e^{-\lambda l_i}.     \tag{5}
$$
Conditioned only on $Y$ and the short products, the long density is a mixture of these products. Its lower bound is $\prod_i(1-d_i)$. As $\sum_i d_i\le k+\Psi$ and $d_i\le1/2$, this gives
$$
                  p^{-1}\le \exp[12bk+2k+2\Psi] .                \tag{6}
$$

## 4. A weighted Haar sum and the actual norm

For fixed short products, expand each long product density into orthogonal Haar components. The component on a subset $U$ of long slots has squared norm at most $\prod_{i\in U}d_i^2$. If the full active length reaches $R$, the sum over its long slots must satisfy $\sum_{i\in U}\lambda l_i\ge\lambda R-7k$. Therefore the squared Haar norm on the necessary long subsets is at most
$$
 e^{7k-\lambda R}\prod_i(1+e^{\lambda l_i}d_i^2)
      \le e^{8k+\Psi-\lambda R}.
$$
Convexity gives this also for the conditional mixture. Integration over short variables introduces a factor of at most $\int p_s^2\le e^{12bk}$. Projecting onto total length at least $R$ can only reduce this bound, since that subspace is contained in the indicated long-slot subspace. Thus
$$
                  \|H_{\ge R}p\|_{\rm Haar}^2
                    \le e^{(12b+8)k+\Psi-\lambda R}.              \tag{7}
$$
For the conditional pairing move the Haar projection onto the density. Using (6)–(7) and Cauchy–Schwarz gives
$$
 \begin{aligned}
   |\mathbb E[H_{\ge R}F_S\mid Y]|^2
    &\le \mathbb E[|F_S|^2\mid Y]\int |H_{\ge R}p|^2/p\\
    &\le \mathbb E[|F_S|^2\mid Y]\,
                    e^{(24b+10)k+3\Psi-\lambda R}.
 \end{aligned}
$$
Integrate, sum by the triangle inequality and apply (4) to get (3). For a **single** function of prescribed segment products with at most $k$ cuts of coordinate circles in total, the argument starts in §3 and the exponent $(24b+10)k+3\Psi-\lambda R$ suffices.

## 5. Why three rectangles are excluded and four are different

Consider one gauge-invariant summand and one nonzero Haar component on a nonempty link set $A$ with $|A|<L$. The link projections preserve gauge invariance and invariance under separate changes of frame at all straight-through positions of the original loops. At any such position either both collinear links in that direction are in $A$ or neither is. Indeed, if exactly one is present the frame average integrates that link in Haar and kills the component.

Draw the occupied links of $A$, joining consecutive collinear links through any site which is **not** a corner of one of the original rectangles. At a crossing without a corner, the two lines are continued separately. Stop at all original corner sites. The component depends only on the resulting straight products by the argument in §3. A line with no stop would require an entire period, excluded by $|A|<L$.

The resulting graph on corner sites has the following properties.

1. It has no vertex of degree one. A gauge rotation there would average the only incident segment to zero, by its Haar centering. All crossings at an original corner have been split there.
2. It has no self edge, double edge or triangle. Two distinct straight paths between the same endpoints must use the two complementary intervals of a coordinate circle. A closed path of three straight pieces without full winding would have to be collinear, and cannot close with distinct, link-disjoint pieces. Winding would cost at least one period.
3. Each connected component has diameter below $L$ in the periodic lattice distance, since all its links together number less than $L$. Two different corners of the same original rectangle have distance at least $L$. Hence a connected component has at most one corner site per original rectangle, even if some corners of different rectangles coincide.

A finite nonempty graph of minimum degree at least two contains a cycle. By property 2 that needs at least four distinct vertices. Thus for at most three rectangles there is no such $A$. This geometric argument only uses a condition on the distribution of possible turn sites. It applies equally when every set of diameter less than $L$ contains at most three such sites.

For the entire sum this gives $G=c+H_{\ge L}G$ with $c$ a Haar constant. Since $G$ is centered in $\mu$, $TG$ is the ordinary centered version of $TH_{\ge L}G$. Subtracting this mean decreases the norm. Equation (3) with $k=24$ proves (2), including when the individual Haar constants are large.

**Exactly four rectangles per term.** Every connected component with $0<|A|<L$ is then a four-cycle. A chord would give a triangle. Its four straight pieces must form a coordinate rectangle, since winding is impossible and closure requires two pairs of opposite displacements. There are at most four components as there are at most sixteen corner sites. Their total perimeter is below $L$. Gauge invariance at their separate vertices reduces the reading to a joint function of their individual half traces, by fixing a spanning tree on each cycle. Crossings in the interiors of the segments do not identify their frames, since the reading already factors through the straight products. This describes a necessary form of the surviving term. It does not assert that all such joint functions occur.

More precisely, let $G_{<R}$ denote the ordinary centered version of $(I-H_{\ge R})G$ for $R\le L$. For any sum of four-rectangle readings,
$$
 \|T(G-G_{<R})\|_2^2\le\mathcal B(32,R)\|G\|_2^2 .                \tag{8}
$$
The nonconstant terms of $G_{<R}$ involve only the short cycles just described. On the physical sequence one may take $R=\lceil b^3\rceil$ for fixed macroscopic minimum side. Even then the error vanishes faster than any power of the tick. The [four-trace construction](WILSON_RECTANGLE_ALGEBRA.md) exhibits the smallest such cycle, an elementary plaquette, and rules out a corresponding superpolynomial bound on the full one-step norm.

## 6. What remains for a physical gap

For arbitrary $k$, (3) localizes the remaining problem to the part on fewer than $R$ links. For fixed physical volume and logarithmic running it suffices to use $R\gg(k+1)b^2$ for superpolynomial accuracy after prediction. In particular in the subspace with no such short-link part, $k=o(1/(ab^2))$ permits a threshold of fixed physical path length. The short part can contain sums over the whole cut and correlations between distant sites. Also its ordinary norm can exceed that of the original reading. A bound on one local plaquette cannot be applied to an arbitrary sum by ignoring these effects.

This is a suppression rate in path length. The unresolved gap requires a common positive decay rate in **physical time** for a sufficiently rich family. The [finite checks](scripts/wilson_straight_segments.py) test the geometry, the two commuting decompositions and the weighted subset estimate. The [Lean audit](UnifiedTheory/Audit/WilsonStraightSegments.lean) covers subset cancellation, the weighted product bound and scalar estimates. The analytic and graph arguments require mathematical review.

## 7. A norm bound when only very short and very long components occur

The same argument controls cancellation between distant ranges of the Haar decomposition. Let $\mathcal U_s$ be the closed linear span, in the **physical** law, of functions each using at most $s$ fine links. For the projection onto this space,
$$
 \boxed{\displaystyle
   \|\operatorname{Proj}_{\mathcal U_s}^{\mu} H_{\ge R}F\|_2
                \le\sqrt{\mathcal B(k+3s,R)}\,\|F\|_2 .}          \tag{9}
$$
Here one can use all the original links on the cut or the torus, without an exterior record. This assertion requires no spatial reflection sign.

To test against a function $g$ of $s$ specified links, isolate each of those links as a segment by adding cuts at its two endpoints on its own line. For each component $F_S$ there are now at most $k+2s$ cuts. Its finer segment description still represents $H_{\ge R}$ by weighted length. All the specified links are short. Use the unconditional segment density $p$ in (6)–(7), replacing $k$ by $k+2s$. Move the Haar projection onto $pg$. The long density estimate is unchanged at each fixed short configuration. The short factor is now
$$
      \int p_s^2 |g|^2\,d\mathrm{Haar}_{\rm short}
                              \le e^{12b(k+2s)}\|g\|_\mu^2 .
$$
The same Cauchy–Schwarz bound and (4) give
$|\langle g,H_{\ge R}F\rangle_\mu|\le\sqrt{\mathcal B(k+2s,R)}\|g\|_\mu\|F\|_\mu$.

For a general $g\in\mathcal U_s$ expand it by the single-link Haar projections, now in the role of the $Q_j$ of §2. Each single-link averaging operator has physical norm at most $e^{6b}$ by the six-plaquette comparison. The resulting components of $g$ use at most $s$ links apiece, and the sum of their physical norms is at most $(5M e^{6b})^s\|g\|_\mu$ by the same inversion as (4). This factor is absorbed by increasing $k+2s$ to $k+3s$ in the squared bound. Duality proves (9).

If the only Haar components of $F$ have size at most $s$ or at least $R>s$, it follows that
$$
     \|(I-H_{\ge R})F\|_\mu\le
         (1+\sqrt{\mathcal B(k+3s,R)})\|F\|_\mu .                 \tag{10}
$$
Indeed the short part belongs to $\mathcal U_s$, so apply that physical projection to $F-H_{\ge R}F$. Centering the short part can only improve the norm. The separation of the two size ranges is important.

### Sums of the four-trace plaquette constructions

Consider any linear combination of $R_{ts}=64T_{00}T_{10}T_{01}T_{11}$ from [the recovery formula](WILSON_RECTANGLE_ALGEBRA.md#2-one-product-of-scalar-traces-after-a-single-step), allowing different elementary targets, coordinate planes, anchors and coefficients. Take the same length restrictions there and $L>4$. In each summand the corners fall into four groups separated by at least $L$ in the periodic metric. They have respectively one site at the anchor, two along each of the two far ends, and four around the target. The only group with enough vertices for a short active cycle is the target. Thus the only possible nonempty support of size below $L$ is its four links. The Haar projection onto those links is exactly $W$ by the independent path integrations in (3) of the recovery formula.

Write $G$ for the ordinary centered sum and $B$ for the corresponding centered sum of target plaquettes with identical coefficients. Even when terms with different anchors nearly cancel,
$$
 \boxed{\displaystyle
   \|B\|_\mu\le(1+\sqrt{\mathcal B(44,L)})\|G\|_\mu,\qquad
   \|P(G-B)\|_\mu\le\sqrt{\mathcal B(32,L)}\|G\|_\mu .}           \tag{11}
$$
This uses (10) with $s=4$ and (8). For any physical band up to $E_*$ the norm error after spectral projection is at most $e^{aE_*}\sqrt{\mathcal B(32,L)}\|G\|_\mu$. This reduces a collective four-trace signal to the same question for an ordinary linear plaquette sum. The [separated grid argument](WILSON_ODD_GRID.md) handles one class of these sums.
