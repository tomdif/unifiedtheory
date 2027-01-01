# Extending a Wilson boundary field at arbitrary curvature

[Small-curvature gauge](WILSON_BOUNDARY_GAUGE.md) · [Fixed-width construction](WILSON_BOX_EXTENSION.md) · [All links in boxes](WILSON_DENSE_BOXES.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. Estimate

Let $S=\partial Q_R$ be the lattice boundary of $[-R,R]^4$, $R\ge16$ integral. Use unit quaternions and count geometric edges and elementary squares once. Put
$$
        E=\sum_{f\subset S}|1-U_f|^2 .
$$
There is a gauge on $S$ in which the boundary field has both of the following extensions.

* Outwards, on $R\le|v|_\infty\le2R$, it agrees on $S$ and is identity at the outer boundary.
* Inwards, on $\lceil R/2\rceil\le|v|_\infty\le R$, it agrees on $S$ and is identity at the inner boundary.

Each extension has
$$
                    \sum_f |1-V_f|^2\le C R E                     \tag{1}
$$
on its annulus, including $S$, with an absolute $C$ and **no smallness restriction on $RE$**. The same gauge is used for either extension. A pre-existing field on the retained side is gauged only at the shell vertices. It keeps its plaquette prices, and links strictly away from $S$ are unchanged. The identity side prolongs by identity.

The key is to vary the distance through which we carry a given boundary link. Where curvature is large we use a thinner layer. The proof uses [the three-dimensional box and transition estimates](WILSON_BOUNDARY_GAUGE.md) on small patches and a separate finite-dimensional argument to join them.

## 2. The weighted gauge estimate

We construct a function $1\le h\le R/8$ on vertices of $S$, Lipschitz with constant at most one in ambient sup distance. Write $h_e$ for its value at either chosen endpoint. There is a vertex gauge $g$ such that
$$
      \sum_{e\subset S}\left(h_e |1-U_e^g|^4
                       +h_e^{-1}|1-U_e^g|^2\right)\le C R E.       \tag{2}
$$
Changing endpoint only costs an absolute factor.

For $RE\le\eta_*/2$, the [boundary estimate (1)](WILSON_BOUNDARY_GAUGE.md) gives
$\sum|1-U_e^g|^4\le C R E^2$ and $\sum|1-U_e^g|^2\le C R^2 E$ by Cauchy–Schwarz. Take $h=R/8$ and use bounded $RE$. We henceforth assume $RE>\eta_*/2$. Thus a fixed additive constant is allowed on the right of (2).

Fix $A=1000$, $T=R/(10A)$ and an absolute $\eta>0$ to be chosen small. If $T<2$, take $h=1$ and the identity gauge. The number of links is absolutely bounded, so (2) holds in this case. Otherwise let
$$
 F(x,t)=\sum_{f\subset S:\,\operatorname{dist}_\infty(x,f)\le At}
                   |1-U_f|^2,\qquad
 h(x)=\max\{1,\ \sup\{0<t\le T:t F(x,t)\le\eta\}\}.
$$
Distance to a face means minimum distance to its vertices. Decreasing any admissible $t$ at $x$ by $|x-y|_\infty/A$ gives an admissible radius at $y$ if positive. Thus $h$ is $1/A$-Lipschitz. For $h(x)>1$, $h(x)/2$ is admissible, whether or not the supremum is attained. When $2h(x)\le T$, $2h(x)$ is inadmissible.

Choose a maximal set of centers $x_i\in S$ with
$$
          |x_i-x_j|_\infty\ge(h_i+h_j)/8,\qquad h_i=h(x_i).
$$
Let $B_i$ be the vertices of $S$ within distance $h_i$ of $x_i$. The half-radius balls cover $S$ by maximality and the Lipschitz bound. If $B_i,B_j$ meet then
$$
 \frac{A-1}{A+1}\le h_i/h_j\le \frac{A+1}{A-1}.
$$
The same comparability up to a factor two holds if their fivefold enlargements meet. At this comparable scale the separation of centers gives a uniform bound on the number meeting any one enlargement, by packing disjoint sup balls in ambient dimension four. In particular the immediate neighbor lists $J_i=\{j:B_j\cap B_i\ne\varnothing\}$ have uniformly bounded size, and so do the lists of $j$ with $J_j\cap J_i\ne\varnothing$.

**Counting centers.** There are at most $C_A$ centers with $h_i>T/2$, by packing. For the rest split into dyadic classes $a\le h_i<2a$. Each witness at radius $2h_i$ has $F(x_i,2h_i)>\eta/(4a)$. Any one face occurs in at most $C_A$ witnesses in this class by the same packing argument at radius $4Aa+1$. The class has at most $C_A a E/\eta$ centers. Summing the geometric progression up to $T$ gives
$$
                  \#\{i\}\le C_{A,\eta}(1+RE)\le C' RE.          \tag{3}
$$
The overlap constants above are independent of $\eta$.

## 3. Local gauges and their transitions

For $h_i\ge2$ take a product of four integer intervals of the same length $\ell_i=2\lceil 6h_i\rceil$ inside $Q_R$, containing the clipped coordinate intervals of radius $\lceil 6h_i\rceil$ around $x_i$. Its intersection with $S$ consists of between one and four complete three-dimensional facets of this smaller cube, all incident at a common corner. No axis can reach both ends of $Q_R$. Call this patch $P_i$. It contains the fivefold enlargement of $B_i$ on $S$.

The energy $E_i$ of its squares is at most $2\eta/h_i$ by admissibility at $h_i/2$, since $\ell_i\le13h_i$. The proof of [facet assembly](WILSON_BOUNDARY_GAUGE.md#4-assembly-on-the-four-cube-boundary) applies to just these incident facets. List them as the first facets in the order there after coordinate reflections. At each attachment the intersection consists of one, two or three sides with a common corner. After choosing $\eta$ sufficiently small, $\ell_i E_i\le26\eta$ meets the required smallness. We obtain a local gauge $g_i$ with
$$
       \|1-U^{g_i}\|_{4,P_i}\le C h_i^{1/4}\sqrt{E_i}
                             \le C\sqrt\eta\, h_i^{-1/4}.         \tag{4}
$$
For $h_i<2$ use the identity gauge on all of $S$.

If $h_i>4$ and $j\in J_i$, both gauges are defined on the whole of $B_i$, since $B_i$ lies in the fivefold enlargement of $B_j$. On each edge $xy$ there,
$$
 |(g_j g_i^{-1})(x)-(g_j g_i^{-1})(y)|
                 \le |1-U^{g_j}_{xy}|+|1-U^{g_i}_{xy}|.
$$
On each of the incident facets, $B_i$ cuts out a three-dimensional rectangle with sides between $\lfloor h_i\rfloor$ and $2\lfloor h_i\rfloor$. These rectangles have a common point because their defining extreme coordinates can be imposed simultaneously. By [the oscillation estimate (2)](WILSON_BOUNDARY_GAUGE.md#1-grid-estimates) with $d=3,p=4$, and (4),
$$
       \operatorname{osc}_{B_i}(g_j g_i^{-1})\le C\sqrt\eta .      \tag{5}
$$
This uses whole rectangles, even if the overlap of the original balls is very small.

## 4. Joining all patches at once

Set $\psi_j(x)=(1-|x-x_j|_\infty/h_j)_+$ and $w_j=\psi_j/\sum_l\psi_l$. The denominator is at least $1/2$. On $B_i$ only $j\in J_i$ contribute, and
$$
           \sum_j|w_j(x)-w_j(y)|\le C|x-y|_\infty/h_i .
$$
Take independent quaternions $z_j$ uniform in the solid **four-dimensional** Euclidean unit ball, and put
$$
                   G(x)=\sum_j w_j(x) z_j g_j(x).
$$
Terms of zero weight are omitted. We prove that a choice exists with $|G(x)|\ge\delta$ everywhere, for an absolute $\delta>0$.

At any fixed $x$, some weight is at least an absolute constant by bounded overlap. Conditioning on all other $z_j$ shows that $\mathbb P(|G(x)|<2\delta)\le C\delta^4$. Right multiplication by a unit quaternion preserves the volume of the ball. Now on $B_i$ with $h_i>4$, multiply $G$ on the right by $g_i(x)^{-1}$. By (5) the difference of these products at $x,y$ has norm at most
$$
                 C|x-y|_\infty/h_i+C\sqrt\eta .
$$
The same bound holds for the difference in norms of $G$. On the at most four incident three-dimensional rectangles take a net of mesh $c\delta h_i$, with $c$ a sufficiently small absolute constant. At most $C\delta^{-3}$ vertices suffice by subdivision, taking every vertex if the mesh is below one. For $h_i\le4$ take every vertex directly. When $C\sqrt\eta\le\delta/2$, failure of $|G|\ge\delta$ anywhere on $B_i$ implies $|G|<2\delta$ at a net vertex. Thus each failure event has probability at most $C\delta$.

Each event depends only on the variables indexed by $J_i$. Join two event indices if their lists intersect. The degree has an absolute bound $D$ independent of $\delta,\eta$. Take $p=1/(2D+2)$, choose $\delta$ so $C\delta\le p(1-p)^D$, then choose $\eta$ small enough for all the preceding estimates. The probability that no event occurs is positive. Indeed, induct on the size of a set of other failures conditioned to be absent. For one event, first condition only on absence of the nonneighbors in that set. This leaves its probability unchanged by independence. Conditioning also on absence of the neighbors costs at most $(1-p)^{-D}$ by multiplying successive conditional success probabilities using the induction hypothesis. Thus its conditional failure probability is at most $p$, including the base case with no conditioning. The same product argument ensures positivity at each stage. This proves the assertion for the finite family.

Fix such a choice and take $g=G/|G|$. The normalization is $2/\delta$-Lipschitz on these values and commutes with right multiplication by a unit quaternion. On edges of $B_i$ with $h_i>4$ we have
$$
 |1-U^g_{xy}|\le C_\delta
       \left(h_i^{-1}+\sum_{j\in J_i}|1-U^{g_j}_{xy}|\right).
$$
This follows by subtracting $G(y)$ from $G(x)U_{xy}$. By (4), bounded overlap and the $O(h_i^3)$ edges, the sum of fourth powers is at most $C/h_i$ on $B_i$. Cauchy–Schwarz bounds the sum of squares by $Ch_i$. For $h_i\le4$ both bounds hold by $|1-U^g|\le2$ and the bounded number of edges. Every edge lies in some $B_i$. Indeed one endpoint lies within $h_i/2$, which suffices for $h_i\ge2$, and at smaller scale that endpoint equals the center by integrality. As $h_e$ is comparable to $h_i$ there, (3) proves (2).

## 5. Carrying the boundary links through a variable distance

Use the projection and paths of [the fixed-width construction](WILSON_BOX_EXTENSION.md#3-pulling-the-boundary-field-through-an-annulus) on both annuli. In detail, round $\pi(v)=Rv/|v|_\infty$ to nearest integers with ties towards $+\infty$. Adjacent vertices have images sharing a saturated coordinate and differing by at most two per coordinate. Use the axis-order path in the common facet, reversing on reversal, and write $P_e$ for its product of gauged links. The path can be empty. The projected word of a face can be filled by a bounded number of boundary squares in the coordinate hull of its images, as in [the inward construction](WILSON_BOX_EXTENSION.md#5-fixing-the-outer-boundary-as-well). This hull has side lengths at most four and never touches opposite facets.

For each geometric edge $e=vw$ let $d_e$ be the maximum of $\big||v|_\infty-R\big|$ and $\big||w|_\infty-R\big|$. Choose a starting endpoint $v$ once, put $H_e=h(\pi(v))$ and set
$$
                  a_e=(1-d_e/H_e)_+,\qquad V_e=P_e^{a_e}.
$$
Use a shortest geodesic, fixing the inverse on reversal, including at $-1$. On $S$ this gives the original gauged field. On the far boundary it gives identity since $h\le R/8$.

Consider a face with at least one $a_e>0$. On it all $H_e$ and all heights on the projected hull in $S$ differ by at most an absolute constant, hence are comparable to a single $H\ge1$. The depths differ by at most one. The cutoff inequality
$$
       |(1-d/u)_+-(1-d'/u')_+|
                       \le (|d-d'|+|u-u'|)/\min(u,u')
$$
for $d,d'\ge0$, $u,u'>0$ gives variation at most $C/H$ even at zero weights. The [ordered product expansion](WILSON_BOX_EXTENSION.md#4-turning-the-field-off) then yields
$$
  |1-V_f|^2\le C\left(|1-P_f|^2+
       \sum_{e\subset f}\left[|1-P_e|^4+H^{-2}|1-P_e|^2\right]\right).
$$
The first term is bounded by a constant times the sum of squared face chords in its filling, and each edge term similarly by the corresponding path sum. Faces with all weights zero cost nothing.

For a boundary edge or square with local height $h_0$, all active faces charging it have depth at most $C h_0$ because at least one edge has $d_e<H_e$. At any fixed integer radius in either annulus, the projection has bounded multiplicity per image vertex, since each preimage coordinate ranges over an interval of length at most two. Every contributing face has a vertex projecting within bounded distance of the charged cell. Thus total multiplicity, including charges from zero sides of active faces, is at most $C h_0$. Summing gives
$$
 \sum_f |1-V_f|^2\le C\left[
        R E + \sum_{e\subset S}
         \left(h_e|1-U_e^g|^4+h_e^{-1}|1-U_e^g|^2\right)\right].
$$
Use (2) to finish (1). In particular the [two-sided shell comparison](WILSON_BOX_EXTENSION.md#5-fixing-the-outer-boundary-as-well) can now use an error $C R E$ for **all** shell energies. The number of dyadic ranges needed for any fixed relative error is independent of the number of prescribed links.

The [finite checks](scripts/wilson_box_extension.py) include both radial directions, faces with some zero weights and the open-box chord counts. The [record](data/wilson_box_extension.json) distinguishes the sampled variable-width cases from the exhaustive small fixed-width cases. The [Lean estimates](UnifiedTheory/Audit/WilsonBoxExtension.lean) include the cutoff inequality for arbitrary positive heights. The gauge existence proof and the full extension estimate are analytic work for review.
