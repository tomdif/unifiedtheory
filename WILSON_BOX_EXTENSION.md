# Localizing the least action of prescribed Wilson links

[Boundary gauge](WILSON_BOUNDARY_GAUGE.md) · [Probability and spectral application](WILSON_BOX_SIGNALS.md) · [Scattered graphs](WILSON_SCATTERED_LINKS.md) · [Geometric checks](scripts/wilson_box_extension.py) · [Lean estimates](UnifiedTheory/Audit/WilsonBoxExtension.lean) · [Record](data/wilson_box_extension.json)

The [variable-width construction](WILSON_VARIABLE_COLLAR.md) improves the bound on the radius to a constant multiple of the core side at each fixed tolerance. It uses the projection, filling and ordered product estimates of §§3–5 below. See [the two simultaneous constraints](WILSON_DENSE_BOXES.md#2-the-geometric-input-and-its-consequences) for the improved extension theorem.

## 1. A finite buffer suffices

Use the nearest-neighbor cubical complex $Q_r=[-r,r]^4\cap\mathbb Z^4$, including all its plaquettes. Its boundary consists of the cells contained in a facet. Write $U_e\in SU(2)$ as a unit quaternion, with $U_{\bar e}=U_e^{-1}$, and write $U_f$ for an ordered plaquette product. For a set of plaquettes put
$$
   I(U)=\sum_f(1-\operatorname{Re} U_f)=\tfrac12\sum_f|1-U_f|^2.
$$
There is no factor of $b$ in $I$. Choose a root and a spanning tree of the full graph of $Q_s$ for an integer $s\ge1$. The coordinates $q=(q_j)$ are the links off that tree in the gauge where the tree is identity, using identity gauge at the root. For $M>s$ set
$$
       A(q)=\min\{I_{Q_M}(U): U\text{ has coordinates }q
                                       \text{ on }Q_s\}.
$$
There is no boundary constraint at $M$. Every list occurs, the minimum exists by compactness, and $A$ is unchanged under simultaneous conjugation. One can fix the original tree to identity before minimizing, so the minimum also depends continuously on the list.

**Extension estimate.** For every fixed $\delta>0$ one can choose an integer $M$ independent of $q$ with
$$
     8(s+1)\le M\le \exp(C_\delta (s+1)^3)
$$
such that every list has a realization with all links outside $Q_{M-2}$ equal to identity and
$$
              I_{Q_M}(U)\le(1+\delta) A(q).                        \tag{1}
$$
In fact we can leave all original links of a minimizer on $Q_s$ unchanged. Also, with absolute $C$ and a fixed finite power $p$,
$$
        \sum_j |1-q_j|^2\le C(s+1)^p A(q).                         \tag{2}
$$
To see (2), write a chord in tree gauge as a based loop of length at most $2|Q_s|+1$ where $|Q_s|$ counts vertices. Reorder the steps by coordinate using adjacent swaps in distinct directions. Intermediate paths stay in the box since the order of the steps within each axis is preserved. The sorted loop cancels by inverse pairs. Each swap costs at most the chord length of a plaquette by bi-invariance. The square of the number of swaps times $2A(q)$ bounds $|1-q_j|^2$, and there are at most $4|Q_s|$ chords. This proof permits a nonoptimal polynomial.

We give the proof of (1) from the [small-curvature boundary estimate](WILSON_BOUNDARY_GAUGE.md). Its key feature is that the relative error can be chosen arbitrarily small even for a prescribed, very atypical link configuration.

## 2. Selecting a shell

For a minimizing $U$, the contribution of faces entirely inside $Q_s$ is determined by $q$. Compare with this same interior and identity on every edge not contained in $Q_s$. Only $O((s+1)^3)$ additional plaquettes can cost anything, each at most two. Thus
$$
         I_{Q_M\setminus Q_s}(U)
                   \le\min\{ A(q),C_0(s+1)^3\},                   \tag{3}
$$
where this difference includes every face not wholly in $Q_s$. For $s+2\le R\le\lfloor(M-3)/2\rfloor$ let
$$
          e_R=\sum_{f\subset\partial Q_R}|1-U_f|^2.
$$
These shells have disjoint face sets. If $J$ is the sum of $1/R$ over the displayed radii there is a radius with
$$
       R e_R\le 2\min\{A(q), C_0(s+1)^3\}/J .                     \tag{4}
$$
By making $J\ge C_1(\delta)(s+1)^3$ we can force $R e_R$ below any prescribed absolute constant and at the same time below any fixed positive multiple of $A(q)$. For example take $M=2\lceil(s+2)\exp(C_1(\delta)(s+1)^3)\rceil+7$ and use the integral lower bound for the harmonic sum. This gives the asserted growth after increasing $C_\delta$.

Apply the boundary gauge at this radius. In that gauge
$$
          \sum_{e\subset\partial Q_R}|1-U_e|^4\le C R e_R^2,\qquad
          \sum_{e\subset\partial Q_R}|1-U_e|^2\le C R^2 e_R .      \tag{5}
$$
The second inequality follows by Cauchy–Schwarz and the $O(R^3)$ edges. Extend this gauge into $Q_R$ by identity on all strictly interior vertices. This preserves the prescribed links. Rough changes of vertex frames in the interior have zero cost because the plaquette actions are gauge invariant.

## 3. Pulling the boundary field through an annulus

For integer vertices $R\le |v|_\infty\le2R$ use the projection
$$
                \pi(v)=\operatorname{round}(R v/|v|_\infty)
$$
coordinatewise, with ties towards $+\infty$. On the inner boundary it is the identity. Neighbors have images sharing a saturated coordinate of the same sign. At the same radius some unchanged coordinate attains it, and at different radii the moving coordinate attains it at both ends. Before rounding every coordinate changes by at most one, also in the latter case by comparing the two radial divisors. Thus the projected endpoints differ by at most one in each coordinate. Join them in axis order within the boundary, using a path of at most four edges, and use the reversed path for the inverse. Denote its product by $P_e$.

Each annular plaquette gives a boundary word of length at most sixteen. The coordinate hull of its four projected vertices has side lengths at most two, and all the chosen paths lie in this hull. For each axis reaching a saturated coordinate, select that endpoint of the interval, and for other axes select either endpoint. The two opposite saturations cannot both occur on an axis since $R\ge3$. Move one coordinate at a time towards the selected vertex by unit clamping operations. Every saturated coordinate is preserved, so all intermediate paths stay on the boundary. An edge sweeps one boundary square or a degenerate cell in each step. This contracts the word with at most $8\cdot16$ squares counting repetitions. The triangle inequality bounds the chord of each word by the sum of the chords of these squares.

At a fixed radius $j\in[R,2R]$ an image vertex has bounded multiplicity, since each preimage coordinate lies in an interval of length $j/R\le2$. For a fixed boundary edge or face the images of vertices of every contributing cell lie within a bounded coordinate distance. Hence each boundary edge or filling square is used at most $CR$ times over the whole annulus. With $P_f$ the pulled plaquette product, these facts give
$$
  \sum_f |1-P_f|^2\le C R e_R,\qquad
  \sum_e |1-P_e|^p\le C R\sum_{e\subset\partial Q_R}|1-U_e|^p
                              \quad(p=2,4).                        \tag{6}
$$
The sums on the left use the annulus only. Every plaquette in $Q_{2R}$ not contained in $Q_R$ has all vertices of radius at least $R$ because its coordinate ranges have length at most one. Every edge of such a face also belonging to $Q_R$ lies on its boundary.

## 4. Turning the field off

For $e=uv$ put $s_e=2-\max(|u|_\infty,|v|_\infty)/R$. On the annulus set $V_e=P_e^{s_e}$ along a shortest geodesic from identity, choosing one orientation first and using its inverse on reversal. Any consistent choice at $-1$ is allowed. The values agree with $U$ on the inner boundary and are identity on the outer one.

For a quaternion $P$ and $0\le a\le1$,
$$
       |P^a-1-a(P-1)|\le C|P-1|^2.
$$
Indeed for principal angle $t$ the geodesic has second derivative of norm $t^2$ and $t\le(\pi/2)|1-P|$. Also $|P^a-1|\le|P-1|$. On a plaquette choose one of its $s_e$ as $a$. All other parameters differ from this by at most $1/R$. Expanding the two ordered products to linear order, with every higher-order term bounded by $C\sum_{e\in f}|1-P_e|^2$, gives
$$
 |1-V_f|
 \le |1-P_f|+C\sum_{e\in f}\left(|1-P_e|^2+R^{-1}|1-P_e|\right).
$$
Only four factors occur, so this estimate needs no commutativity. Squaring, summing and applying (5)–(6) gives
$$
    \sum_{f}|1-V_f|^2
         \le C\big[R e_R+(R e_R)^2\big].                         \tag{7}
$$
Keep the gauged field on $Q_R$ and use identity outside $Q_{2R}$. There is no action cost beyond the outer boundary. The retained field costs at most $A(q)$. Choose the constant in (4) to ensure the smallness for (5), $R e_R\le1$, and that half the right side of (7) is at most $\delta A(q)$. This proves (1), including $A(q)=0$.

The [finite checks](scripts/wilson_box_extension.py) exercise the discrete geometry. They are independent of the proof for arbitrary radius. The gauge and extension arguments are analytical work for review. The [probability application](WILSON_BOX_SIGNALS.md) uses (1) to compare densities at all values of the core variables.

## 5. Fixing the outer boundary as well

Fix the links $W$ on $\partial Q_M$. Let $B(W)$ be the minimum of $I_{Q_M}$ with this boundary and with no condition on the core. Include the faces of $\partial Q_M$ in this minimum. For every $\zeta>0$ we may choose $M$ in §1 large enough, still at most $\exp(C_{\delta,\zeta}(s+1)^3)$, that **every** field with core $q$, boundary $W$ and total price $H=I_{Q_M}$ satisfies
$$
                         A(q)+B(W)\le(1+\zeta)H.                  \tag{8}
$$
In fact the following proof works for all sufficiently large $M$ subject to the indicated lower bound on a harmonic sum. All the minima refer to that same $M$.

Write $H_s=I_{Q_s}$. Using the actual interior and identity outside gives $A(q)\le H_s+C(s+1)^3$. Replacing all links in $Q_s$ by identity while leaving the other links unchanged gives $B(W)\le H-H_s+C(s+1)^3$. The crossing faces in either comparison are confined to a one-tick layer. This proves (8) when $H\ge 2C(s+1)^3/\zeta$.

Otherwise sum the shell energies of the **actual** field over $s+8\le R\le\lfloor(M-3)/2\rfloor$. If $J$ is now the harmonic sum on this range, one shell has $R e_R\le 2H/J$. Taking $J\ge C'_\zeta(s+1)^3$ ensures both the smallness in (5) and $R e_R\le c\zeta H$ with arbitrarily small absolute $c$. Gauge that shell, keeping the transformations at all core and exterior vertices equal to identity.

Keep the inside with the outward extension of §§3–4 as a trial for $A(q)$. Similarly keep the outside with an **inward** extension as a trial for $B(W)$. For the latter use the same radial projection on $\lceil R/2\rceil\le |v|_\infty\le R$, now with edge parameter
$$
           s_{uv}=\frac{\min(|u|_\infty,|v|_\infty)-\lceil R/2\rceil}
                              {R-\lceil R/2\rceil}.
$$
This agrees on $\partial Q_R$ and vanishes on the inner boundary. Each projected coordinate of neighbors differs by at most two after rounding. They still share a saturated coordinate, and the hull of a projected face has side lengths at most four. No hull meets opposite faces since $R\ge9$. Thus the paths, fillings and preimage counts in (6) have the same orders with larger absolute constants. The taper changes by at most $3/R$ across a square. The proof of (7) applies without further changes.

Every face of the original box is retained in at most one trial except faces on $\partial Q_R$, counted twice. Indeed any face with a vertex strictly inside $Q_R$ lies in $Q_R$, and a face in $Q_R$ all of whose vertices are on the boundary lies in a facet. The duplicate cost is $e_R/2$. The two new annular costs and this duplicate together are at most $C[R e_R+(R e_R)^2]$. This proves (8) upon choosing the constants, including the case $H=0$. In particular this proof does not assert that the actual interior up to the selected radius already costs $A(q)$.

## 6. A smaller buffer for sparsely prescribed cycles

More generally fix a connected subgraph of $Q_s$ with $r\ge1$ chords in its own rooted tree coordinates. Prescribe only those $r$ coordinates. The conclusions (1), (2) and (8) hold for the corresponding free minimum, and it suffices to take
$$
                M=\left\lceil C(s+8)\exp(C_{\delta,\zeta}r)\right\rceil
                                                                    \tag{9}
$$
with constants sufficiently large. The filling argument for (2) still works in $Q_s$, regardless of which links are prescribed. For (1) there is a trial with only the $r$ chord links nonidentity, all tree links identity. Each link occurs in at most six faces of price at most two. Thus $A(q)\le12r$, and (4) is replaced by $R e_R\le2A(q)/J$. For (8), if $H\ge 12r/\zeta$, use $B(W)\le H$ and $A(q)\le12r$. Otherwise the same two-sided shell comparison works with $J\ge C_{\delta,\zeta}r$. The trial for (1) leaves the original core of its minimizer unchanged, even though only the chord coordinates were constrained. For a tree alone the free minimum is zero, and its links have product Haar law by vertex gauge symmetry.

In particular the radius cost in (9) depends exponentially on the number of cycles and only linearly on the size of the enclosing box. One may increase $M$ for a collection of boxes, recomputing each minimum for the chosen common $M$.
