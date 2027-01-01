# APE2 with neighboring reversed targets forces noncentral curvature

25 December 2026 AST · Proof for review · [One reversal at penalty four](WILSON_APE2_GLOBAL.md) · [Actual integral for the single reversal](WILSON_APE2_RESPONSE.md) · [Consequence for the conditional gap](WILSON_APE2_ORIENTATIONS.md) · [Exact replay](scripts/wilson_ape2_defects.py) · [Record](data/wilson_ape2_defects.json)

## 1. Conclusion

Take $SU(2)$ on the four-dimensional fine grid with Wilson action and the polar seven-path kernel of [Route B, Wave 27](mass_gap_swarm_20261221/route_b_affinity/verify_wave27.py). A coarse link from $x$ to $x+2\hat\mu$, $x$ all even, uses
$$
 M_f=(4S_f+\sum_{j} O_{fj})/10,\qquad B_f=M_f/|M_f|,
$$
where $S$ is the straight double and $O_j$ uses the signed transverse unit step $j$, the double and the reverse step. Here $1/4$ is the relative weight of **each** staple to the straight double. The normalized weights are $(0.4,0.1,\ldots,0.1)$. Use $S$ at a zero, a null set by analyticity. This convention matters. The weights $(0.75,1/24,\ldots,1/24)$ in the auxiliary calculation of [Mechanism Hunt 5, M2](mass_gap_swarm_20261221/route_e_redteam/MECHANISM_HUNT5_FORENSIC_TWO_HALF_AND_7_MECHANISMS.md) concern another map.

For a central coarse target $V_f=\pm1$ write
$$
 E=\sum_p(1-\Re U_p),\quad P=\sum_f(1-\Re(V_f^{-1}B_f)),\quad
                      S_\alpha=E+\alpha P .                        \tag{1}
$$
The conditional fine measure is proportional to $e^{-b S_\alpha}$ in product Haar at bare $b$. All penalties $\alpha$ below are fixed independently of $b$.

**Two reversals suffice at $\alpha=4$.** Give two outward perpendicular links at the same coarse vertex target $-1$, all others $+1$. The identity has a negative Hessian direction. A rational finite perturbation has
$$
        E<1.707703,\qquad P<3.512719,\qquad
        S_4<15.759<16,\qquad \min_f |M_f|>0.9789 .                  \tag{2}
$$
This is compatible with the single and widely separated reversal theorem. The distinction affects both uniform saddle estimates and [proposed worst-case conditional inequalities](mass_gap_swarm_20261221/route_e_redteam/MECHANISM_HUNT5B_TWO_SURVIVING_PATHS_AND_155_156.md).

**For every $\alpha>0$** there is a finite set $F$ of reversed coarse links at one vertex with a local competitor of cost strictly below the price $T$ in the table. The first coordinate is denoted by 1 in the table and by 0 in the replay. Negative directions specify the oriented link out of the origin, equivalently the reversed positive link.

| Penalty | Reversals $F$ | $T$ |
|---|---|---:|
| $0<\alpha\le2$ | $1,2,3,4$ | $8\alpha$ |
| $2<\alpha\le10/3$ | $1,2,3$ | $6\alpha$ |
| $10/3<\alpha\le5$ | $1,2$ | $4\alpha$ |
| $5<\alpha\le6$ | $1,-1$ | $4\alpha$ |
| $6<\alpha\le10$ | $1$ | $2\alpha$ |
| $10<\alpha$ | $1$ | $20$ |

The competition takes place on a fixed patch, on the cover or on any torus large enough to contain the patch without wrapping. All trial means are nonzero and the fine fields equal the identity outside the patch.

We will prove the following additional fact. Use a fixed cubical neighborhood of the origin (fine vertex radius 160 suffices). Count all elementary fine squares contained in it and all coarse pins whose seven paths are inside it, with signs prescribed by the table. Write $S_{\rm loc}$ for that price. For each $t<T$ there is $\eta>0$ such that any field with $S_{\rm loc}\le t$ has
$$
                  \max_{p\ \mathrm{in\ the\ cube}}|\Im U_p|\ge\eta    \tag{3}
$$
or, only in the first row, admits a strict local improvement on an interior link as in §5. The latter exception has conditional probability $O(e^{-c b})$ uniformly in exterior data, after decreasing $\eta$ if necessary. In particular the two-defect experiment in [the next proof](WILSON_APE2_ORIENTATIONS.md) can use physical plaquettes to detect relative orientation even at large penalties.

## 2. Competitors at low and intermediate penalties

In the first row take a pure gauge $U_{xy}=g_xg_y^{-1}$. Set $g_0=\mathbf n$ for a fixed unit imaginary quaternion, $g_{2\hat1}=(195-28\mathbf n)/197$, with all other gauges one. Each transport between retained sites equals its gauge difference. The four reversed links and four remaining edges incident to zero would cost eight at $g_{2\hat1}=1$. The change on the first link is $-28/197$, and seven other edges cost $2/197$ each. Thus $P=8-14/197$ at zero Wilson cost.

For the next four rows use a one-color fine field $U_e=\exp(\tau\mathbf n t_e)$ with integer $t$ of finite support. Let $D$ be fine curl and $L$ take the weighted oriented sums on the seven paths. Then
$$
 S_\alpha=2\alpha |F|+
   \tfrac{\tau^2}2\left(\|Dt\|^2+\alpha\|Lt\|^2-
                             2\alpha\sum_{f\in F}(Lt)_f^2\right)
                   +O_\alpha(\tau^4).                               \tag{4}
$$
Indeed the angle derivative of the polar mean at the identity is its imaginary derivative. Each price is even in $\tau$. Use the integer trial of [the one-reversal response](scripts/wilson_ape2_response.py#L16) and add its images taking direction 1 into the members of $F$ by axis transposition or reflection about the origin. Orient the images as one-forms, changing sign for a reversed edge.

| $F$ | $100\|Dt\|^2$ | $100(2\sum_F(Lt)_f^2-\|Lt\|^2)$ | Ratio |
|---|---:|---:|---:|
| $1$ | 3639552804000 | 629574773620 | 5.780970 |
| $1,2$ | 6397896713000 | 2077008534824 | 3.080342 |
| $1,2,3$ | 8275031727000 | 4858130030412 | 1.703337 |
| $1,-1$ | 5422445841600 | 1126777017128 | 4.812350 |

The ratio is below the indicated penalties. For the perpendicular pair at four the ratio of $2\alpha\sum_F(Lt)_f^2$ to $\|Dt\|^2+\alpha\|Lt\|^2$ is $1184233672536/1104644613107>1.072$. To check (2), take the Cayley field
$$
                  U_e=\frac{800000+3t_e\mathbf n}{800000-3t_e\mathbf n}.
$$
The replay enumerates all incident faces and pin paths, computes the products by integer pairs and rounds each cost up in units $10^{-14}$. The three-reversal Cayley trial also has $S_{2.5}<14.4$ compared with 15 at the identity.

## 3. A 45-link construction of zero pin price

Use only links in direction 1 in the two longitudinal layers from fine coordinate 0 to 2, and a common complex circle. At transverse position zero take the first of these links equal to $-1$ and the next one equal to one. Write
$$
       c=91/100,\qquad d=2c^2-1,\qquad z=\sqrt{1-d^2}.
$$
In the transverse **coarse** lattice use the positive set of signed steps $A=\{2,-2,4\}$ and the negative set $B=\{3,-3,-4\}$. For each $p\in A,q\in B$ on different axes, use the four edges of the square
$$
               0,\ p,\ p+q,\ q,\ 0.
$$
Give their midpoints the successive increments $w,-w,w,-w$, where $w=2$ for a pair involving axis 4 and $w=1$ otherwise. Sum the increments over squares. They are scalar assignments without edge orientations. Thus the incident sum at every vertex is zero. There are six midpoints with absolute value 4, eight with 2 and eight with 1. The six at 4 are precisely the neighbors of the origin in fine transverse coordinates.

At each of these 22 midpoint positions (now in fine coordinates), with signed value $j$, put on **each** of the two longitudinal links the phase with angle $\tfrac12\arcsin(jz/4)$. All other fine links are identity. Consider the longitudinal coarse pins in these layers. The six offset doubles give the incident contributions, so every imaginary sum vanishes. At the origin the mean is
$$
                    (-4+6d)/10=-157/25000 .
$$
At other vertices the straight path is positive and all offset real parts are positive. Other longitudinal layers are unchanged. Transverse coarse pins can see a changed longitudinal link only as a connector at a retained vertex. Only the central negative link is such a connector, affecting at most one path per transverse pin with weight $1/10$. This proves $P=0$ exactly.

No two occupied midpoint columns are nearest neighbors since each has precisely one odd transverse coordinate. Their interactions with the central negative link must still be counted. At a nearest column its one central neighbor in each layer costs $1+c$ and $1-c$ respectively. Its five remaining neighbors in each layer cost $1-c$ each. Each other modified column has six ordinary neighbors per layer. Hence
$$
    E=12+60(1-c)+96\sum_{j=1,2}
                   \left(1-\sqrt{\frac{1+\sqrt{1-j^2 z^2/16}}2}\right)
       <\frac{61323}{3125}=19.62336 .                              \tag{5}
$$
The two outer square roots exceed $0.99550$ and $0.98134$ respectively by squaring positive rationals. Together (4) and (5) suffice through arbitrarily large fixed $\alpha$. At 20 and 50, (5) is below the identity costs 40 and 100. The construction does not locate an exact minimizer.

## 4. What central plaquettes would imply

First suppose every fine square in the indicated large cube has holonomy in $\{1,-1\}$. A negative square costs two, so there are at most eleven for $S_{\rm loc}<T$ and at most nine outside the opposite-pair row. Use the following elementary local description.

### 4.1 Small closed sets of dual squares

In interior elementary three-cubes, negative plaquettes have even parity. One proof compares two orders of interchanging the three coordinate steps in a transport from one corner to its opposite. Each exchange costs its plaquette sign without any conjugation effect. Thus the dual negative squares have even incidence at every interior dual edge. Join squares sharing a full dual edge. Any component meeting the inner fine cube of radius 100 is closed, since even a chain of eleven cannot reach the boundary. Work on the cover.

A nonempty finite connected closed set of at most eleven unit squares is either the boundary of one elementary three-cube (six) or the symmetric difference of the boundaries of two elementary three-cubes sharing one face (ten). Here are details.

* Project modulo two onto any coordinate plane, keeping the squares with those two directions. This is a finite cycle in the plane, hence zero. Collapsed faces have their projected boundary cancel in pairs. At every projected position the number of contributing faces is even. The total size is therefore even.
* A square needs four different neighbors at its four edges. Thus the minimum nonzero size is at least six. For each direction used, a slice perpendicular to it at half-integer position, if nonempty, is a finite even graph of unit edges. It has at least four edges. A direction which occurs in just four faces has exactly one such slice, an elementary square. The four faces are the sides of a unit three-cube. Toggle its six faces modulo two, reducing the size by at least two. In particular a set of size six with such a direction must be a cube boundary.
* If only three axes occur, the component lies in a three-plane. There must be all three face orientations, by the slice argument since a line has no nonempty finite cycle. At least one orientation occurs exactly twice by parity and the size bound. Those two opposite faces project to the same square. Toggle the boundary of the straight column between them. No face of the chosen orientation remains, so the remainder is empty by the same slice argument. The column has length one or two since its boundary has $4l+2$ faces.
* In four active directions some direction occurs just four times. Indeed all counts are even by the projection argument, and their sum is at most 20. Toggle as above. A nonempty remainder of at most eight faces consists of one component. To classify size eight first, the remainder then has at most six faces. Two distinct elementary cubes share at most one face, so the symmetric difference of two boundaries could not have size eight. This leaves, at size ten, a single cube boundary after the toggle, with exactly one shared face before cancellation.

There is at most one component reaching the core. In original variables the dual three-cubes correspond to fine links. Multiplying one or two such links by $-1$ makes the field flat in the inner cube. In the two-link case they are sides of a common elementary plaquette. Within this simply connected region the corrected field is a pure gauge by contracting coordinate paths. Call its induced transports between retained sites $H_f$.

The seven paths of a given pin are pairwise edge-disjoint. With only one sign change, at most weight $0.4$ sees the change, so $B_f=H_f$ on the central coarse patch. With two sign changes this is still true except possibly if one link belongs to the straight path and the other to one of its offsets, making the mean zero. There are at most two exceptional pins, since a fine link belongs to at most one coarse straight double. For the two opposite reversed links they cannot both be exceptional. Belonging to the two straight doubles would require distinct collinear segments with the same transverse position. No two such segments lie in a common elementary square. The argument allows arbitrary unit directions at zero means.

### 4.2 Flat transports and the cost of a set of signs

For up to three perpendicular reversals or the opposite pair, take the free graph on the $3^4$ coarse vertices with coordinates in $\{-1,0,1\}$ about the origin. Put $q_e=1-\Re H_e$ on its edges. Since $H_e$ is pure gauge, $2q_e$ is the squared chord between two vertex quaternions. For any scalar data $v$ on the graph,
$$
    \sum_{e\in F}|d_e v|^2\le\lambda_F\sum_e|d_e v|^2,
          \qquad \lambda_F<1/2 .                                    \tag{6}
$$
Indeed with $L$ the free graph Laplacian this constant is the largest eigenvalue of $(d_e L^+ d_{e'}^*)_{e,e'\in F}$ by restricting off constants. For one, two and three positive perpendicular axes it is respectively
$$
            1051/3780,\qquad4343/11340,\qquad5533/11340 ,
$$
and for the opposite pair $10/27$. To reproduce the fractions take tensor products of $(1,1,1),(-1,0,1),(1,-2,1)$, with one-axis eigenvalues $0,1,3$ and squared norms $3,2,6$. For each nonconstant product add the outer product of its edge differences divided by its eigenvalue and squared norm. The perpendicular matrix has constant diagonal and positive constant off diagonal. For opposite edges use the diagonal plus the absolute off-diagonal entry.

Summing (6) over quaternion components yields
$$
          P_{\rm graph}=2|F|+\sum q_e-2\sum_{F} q_e\ge 2|F|          \tag{7}
$$
if there are no exceptional pins. This contradicts $S_{\rm loc}<T$ in the corresponding rows. In the remaining opposite-pair case there are ten negative squares, costing 20, and at least one reversed edge $e$ is nonexceptional. At least four of the six edge-disjoint three-step detours for $e$ contain no exceptional pin. The other reversal is in none of the detours. For each such detour the chord triangle inequality gives $q_e\le3\sum_{\rm detour}q_f$. Therefore $P_{\rm loc}\ge2-q_e+4q_e/3\ge2$. For these penalties $20+2\alpha>4\alpha$, another contradiction.

## 5. Four reversals at small penalty

Only the first row remains. There are at most seven negative fine squares, so on the inner patch $B_f=H_f$. For each $i=1,2,3,4$ take the coarse square at zero in directions $i$ and $-(i+1)$, cyclically in four axes. These loops are edge-disjoint, and each has negative target product. On each loop the product of the four relative errors is $-1$, since targets are central and $H$ is flat. Thus the four chords sum to at least two and the total price per loop is at least $1/2$. This implies $P_{\rm loc}\ge2$. A negative fine component reaching the inner cube would cost 12 and give $12+2\alpha\ge8\alpha$. It follows that the original field itself is flat there.

To see that the restricted flat configuration cannot minimize even locally, gauge the flat fine links to identity in the interior, transporting the targets too. Put $s_{z,\mu}=\Im\widetilde V_{z,\mu}$ in this frame. Its length is the old $|\Im B_{z,\mu}|$ since the original target was central. Consider the first displaced longitudinal segment at fine base $2z+\hat\nu$, in direction $\mu\ne\nu$. It touches no retained site. It belongs to just two paths in the seven-path construction, namely the offset in each of the parallel pins at $z$ and $z+\hat\nu$, with the same orientation. At flatness the Wilson derivative vanishes, and the first derivative of the normalized average in that direction has coefficient $1/10$ on each. Stationarity of all such segments would imply
$$
                         s_{z,\mu}+s_{z+\hat\nu,\mu}=0 .            \tag{8}
$$
For any of the sixteen loop edges this propagates its score length on a transverse region of $56^3$ coarse sites. Use transverse coordinates $-27,\ldots,28$ at fixed longitudinal base coordinate. All paths and incident plaquettes are well inside the flat patch. Each such site contributes at least $|\Im\widetilde V|^2/2$ to the pin price. If $P_{\rm loc}<8$, every one of those scores has length below $1/100$ by (8). Round each $B_f$ on the loops to the nearer sign. Each change has chord at most $\sqrt2/100$, so the product on any loop stays one since the four changes sum to less than two in chord. At least one rounded sign per loop mismatches its target. Thus the original pin prices on the loops sum to at least eight minus the sum of squared scores on the sixteen edges. If $s_*$ is the largest length, the rest of its transverse patch contributes at least $(56^3-16)s_*^2/2$, more than the possible deficit $16s_*^2$ when $s_*>0$. For $s_*=0$ the four loops alone cost eight. This proves the strict improvement alternative for the whole first row.

## 6. Uniformity near central configurations

For a fixed $t<T$ consider the compact set of local configurations including a unit output variable for each pin, with $M=|M|B$ even at zero. Impose $S_{\rm loc}\le t$. When (7) or the two-exception argument rules out all-central plaquettes, the minimum of $\max|\Im U_p|$ on this set is strictly positive if the set is nonempty. In the first row, every all-central point in the set has the interior variation just found. The terms changed by that variation are continuous in a product neighborhood, since the affected polar means there were unit at flatness. Shrink the move and the neighborhood as needed. In each such neighborhood the current values on one link cost at least a fixed amount more than **every** value in some open set of alternatives on that link for the same neighboring data. This statement is in the original fine variables, whether or not a frame was used to find the move.

Cover the compact all-central subset by finitely many of these neighborhoods. Outside their union compactness gives (3). In any one neighborhood condition on all but the specified link. Comparing the conditional numerator to the integral on the open alternative set bounds the probability of that neighborhood by $C e^{-c b}$. All other terms cancel. The moves and affected terms are interior to the fixed patch, hence constants are independent of the exterior and the periods. This proves the claim following (3).

### Checks

Run the following from the workspace root with standard Python libraries.

~~~sh
python3 -B scripts/wilson_ape2_defects.py
~~~

The [program](scripts/wilson_ape2_defects.py) enumerates the incidences of the four trials and of the 45-link configuration, checks the signed costs, the vanishing of the pin price in §3, the integer Hessian inequalities, and the free graph fractions. It uses the earlier trial integers without its optimization routine. The local geometric and probabilistic arguments are separate.
