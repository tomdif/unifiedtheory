# Local loop coordinates on the wall complex and its box exteriors

27 December 2026 (New York) · Finite argument for review · [Cells](WILSON_CELL_WALL_REDUCTION.md) · [Gauge calculation](WILSON_WALL_GAUGE.md) · [Loop test](WILSON_WALL_LOOP_TEST.md)

## 1. The graphs

Use the wall graph $W$ of the one bounded cube and the static outer boundary $Z$. For each box update let $W_i=W\setminus M_i$. Use the cubical subcomplex for these graphs, keeping the unit faces in the walls and, for $W_i$, outside the open box $B_i^\circ$. The following facts hold on all $m+2$ graphs, $m=n^4$.

* Each is connected. Every vertex belongs to at least one complete elementary three-cube in that complex.
* Every closed sign assignment on the edges is vertex sign gauge. Here closed means product $+1$ on every elementary square in the complex.

For $Z$ the cubical space is a subdivided three-sphere. For $W$ add the four-dimensional cells cut out by the full grid of planes, obtaining the contractible cube $C$. For $W_i$ add just the four-cells outside the open update to obtain $C\setminus B_i^\circ$. This last space retracts to the outer boundary by extending rays from the center of $B_i$ until they hit $\partial C$. The whole homotopy stays outside the open update even when the two boundaries share some faces. Adding the four-cells along their three-spheres changes neither connectedness nor first cohomology, by the relative cellular complex for the attachments. Thus the square cocycles are coboundaries over $\mathbb F_2$. Every wall point outside the open update is contained in a retained three-face. Indeed choose a coordinate in a wall plane and allow the other three to vary, restricting to the outward side in one other coordinate if that is needed to remain outside the update. If that outward side is itself at an outer endpoint of $C$, one can use the outer three-face there. The grid cells have positive integer sides, so at a vertex one can choose an elementary three-cube. These arguments include vertices where multiple walls intersect.

## 2. Measurements

Choose deterministically at each vertex of each graph three based plaquettes $P_1^x,P_2^x,P_3^x$ from one such elementary three-cube, using the three pairs of its directions at $x$. For each graph measure
$$
       a(U_p),\qquad a(P_j^xP_k^x),\qquad
               a(P_j^x U_{xy} P_k^y U_{xy}^{-1})
$$
on all its elementary plaquettes, on $j<k$ at each vertex, and for $1\le j,k\le3$ at each positive edge. Here $a$ is half-trace. Each is a closed walk of length at most **ten**. Use the union of the lists, retaining the graph labels. Include the $Z$ list in every other record. The unrounded variables use $O_{n,L}(D^3)$ numbers at fixed $n,L$. Round each number down to a multiple of $\Delta=D^{-64}$, $D$ the ticks per physical unit. No choice of a gauge is needed to form these measurements.

Say a configuration is good on a graph if every elementary plaquette has $|a(U_p)|\ge\zeta=D^{-8}$ and at every vertex the matrix $V_x$ with columns the three imaginary plaquette vectors has least singular value at least $\zeta$. The probability of a failure on **any** graph under the original law is at most
$$
                   C_{n,L}(1+b)^{3/2}D^3\zeta .                    \tag{1}
$$
To prove this condition on all fine links but one. The conditional Haar density of that link is proportional to an exponential of a linear functional on the unit three-sphere with norm at most $6b$. Its maximum is at most $C(1+b)^{3/2}$ by integrating over a cap of radius $(1+6b)^{-1/2}$ about a maximizing pole. A single real coordinate of a Haar unit quaternion has a bounded density, also after arbitrary fixed orthogonal changes. The plaquette test follows immediately. If the least singular value is below $\zeta$, a column is within $\sqrt3\zeta$ of the span of the others by using a unit witness and choosing its largest coefficient. Condition on a private opposite link of that column's plaquette, absent from both others. Use one imaginary coordinate orthogonal to their span. The same scalar estimate applies. Sum over graph incidences. In particular (1) is $o(1)$ for $b=O(\log D)$ along the true fine family.

## 3. Distance of good configurations in one bin

If two good configurations on one graph have the same rounded list, a vertex gauge makes them agree to within
$$
                     v=C\Delta\zeta^{-4}                            \tag{2}
$$
per edge in chord distance. This is the graph version of [the spatial reconstruction](WILSON_SPATIAL_LOOP_READINGS.md#2-a-deterministic-reconstruction-on-the-quotient), with the sign gauges now all trivial on orbits.

Indeed the readings determine the Gram entries of $G_x=V_x^tV_x$ and the transported products $C_e=V_x^t\operatorname{Ad}(U_e)V_y$ to $O(\Delta)$ by the quaternion scalar product identity. The matrix $G_x^{-1/2}$ has norm at most $\zeta^{-1}$ and changes by at most $C\Delta\zeta^{-3}$. The latter follows by integrating the resolvent difference with density $t^{-1/2}/\pi$ over $t>0$. Thus
$$
            O_x=V_x G_x^{-1/2},\qquad
            M_e=G_x^{-1/2} C_e G_y^{-1/2}
                     =O_x^t\operatorname{Ad}(U_e) O_y
$$
give transported matrices differing by $O(\Delta\zeta^{-4})$. Each $O_x$ is orthogonal. Passing to the proper frame $\det(O_x)O_x$ changes $M_e$ to $\det(M_e)M_e$, which remains close by the same bound. Lift these frames to unit quaternions. The rotation comparison implies linkwise closeness up to signs by the double cover. On each plaquette the errors in the scalar product after choosing those signs are at most $4v$. Since $4v+\Delta<\zeta$ eventually, the two plaquette scalars have the same sign before that correction and the correction has product $+1$. By §1 the edge signs are vertex gauge. This proves (2). With exact measurements the same reasoning gives equality of generic orbits.

## 4. Aligning several graphs to the same boundary

In a bin of the rounded $Z$ list choose any good representative boundary $z_*$ if one exists. For each good $z$ in the bin, choose a gauge on $Z$ bringing it within $2v$ per edge of $z_*$. This can be done measurably, for example by taking the first successful element of a countable dense list with strict tolerance $2v$. Extend this gauge by identity on all other vertices.

After this alignment, if two good configurations agree on the rounded record of $W$ or $W_i$ including $Z$, they can be compared by a gauge **identity on $Z$** to accuracy
$$
                              C v/\zeta                             \tag{3}
$$
per link. To see this, first apply (2) on the larger graph. Its comparing gauge $g$ changes the already aligned boundary by at most $5v$ per edge. In particular at a boundary vertex $\|(\operatorname{Ad}g_x-1)V_x\|\le C v$ using the boundary plaquettes. So $g_x$ is within $C v/\zeta$ of a sign. Adjacent boundary signs coincide, since otherwise the transformed unit edge differs from the original by $2-O(v/\zeta)$, contradicting the boundary bound. The boundary is connected, so multiply by one constant sign on all vertices to make every boundary value close to one. Replace those boundary values by one, paying $O(v/\zeta)$ per edge. This proves (3) without a loss growing with the number of vertices. It allows an arbitrary choice of gauge for the unmeasured interior, exactly the invariance available after the interior projection.
