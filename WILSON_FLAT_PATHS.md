# An exponential cluster tail for the two-slice Wilson flat-site test

24 December 2026 AST · Proof for review · [Exact and interval checks](scripts/wilson_flat_paths.py) · [Record](data/wilson_flat_paths.json) · [Island spectral comparison](WILSON_ISLAND_SURFACE.md)

## 1. The event and the result

Take the four-dimensional periodic $SU(2)$ Wilson probability with normalized Haar on links and plaquette weights $\exp(b_p\chi(P_p))$, $\chi(U)=\mathrm{Tr}(U)/2$. All $0\le b_p\le B$. On the **entire temporal seam** between slices 0 and 1 all $b_p\le G\le B$. This includes the interpolating law with strength $g$ there and ordinary coefficient $b$ elsewhere, as well as a second weakened seam. Time extent is at least four. Spatial sides are equal to $N$, and the result is uniform in $N$.

For every elementary spatial square $p$, write $P_0(p),P_1(p)$ for its two plaquettes. A site is marked when every one of the **twelve** spatial squares containing that site satisfies
$$
                     \chi(P_0(p))\,\chi(P_1(p))\ge 1-\delta .         \tag{1}
$$
This is exactly the $SU(2)$ seam-holonomy site test in [Gemini Route F's Wave 44 implementation](mass_gap_swarm_20261221/route_f_formal_comp/_wave44_seam_percolation_kernel.c#L571-L629). For the action $q\mapsto P_0 q P_1^{-1}$ on quaternions the real trace divided by four is the product in (1). We do not use the single-sheet test or the event on the six faces of a cube.

**Theorem for review.** Let $\mathcal C(x)$ be the connected component of marked sites containing $x$, with size zero if $x$ is unmarked. For either row, there are $c,C>0$ independent of both extents and the allowed couplings such that
$$
                   \Pr(|\mathcal C(x)|\ge m)\le C e^{-c m}.          \tag{2}
$$

| $B$ | $G$ | Allowed $\delta$ | Upper bound on the ordered face test |
|---:|---:|---:|---:|
| $2.30$ | $0.94$ | $\le0.32$ | $0.760160740672$ |
| $2.30$ | $2.30$ | $\le0.29$ | $0.761733142325$ |

Both values in the last column are below $q=381/500=0.762$. They apply to the particular ordered family of faces constructed below. We do **not** claim domination by independent site percolation, a bound for arbitrary conditioned sets of plaquettes, or an estimate on blocked actions. A small empirical site fraction alone would not prove (2).

The proof has three steps. One can leave three incident staples of a fresh link variable partly free while testing a sequence of spatial faces. The resulting cap bound is strong enough when the number of ways to grow an induced path is charged against its diagonal contacts. Finally a fixed large block converts the induced-path estimate into a volume tail. Its constants are not optimized for simulation.

## 2. A spherical estimate for a product of fresh links

Use the round unit sphere model $SU(2)=S^3$. Suppose $k$ links occur along a path, with fixed orthogonal translations, inversions and fixed links absorbed in the path variables. Conditional on everything else assume their log density has the form
$$
 \sum_{j=1}^k h_j\cdot V_j + a\,w\cdot V,\qquad
         V=V_1\cdots V_k,\quad |h_j|\le5A,\quad |w|=1,\quad 0\le a\le A.
$$
Then for any fixed unit $e$, the variable $e\cdot V$ is stochastically bounded above by $\cos\Theta$ where
$$
 \Pr(\Theta\in d\theta)\propto
       \sin^2\theta\, e^{-s\theta^2/2}d\theta,\qquad
               s=A(1+5/k),\quad 0\le\theta\le\pi.                \tag{3}
$$

Here is a direct proof. Disintegrate product Haar by the successive products $p_j=V_1\cdots V_j$ with $p_k=V$. Conditional on $V$ under this reference measure the intermediate $p_j$ are independent Haar. Along a unit-speed geodesic $V(t)=e^{tZ}V$ move $p_j$ to $e^{jtZ/k}p_j$. This preserves the conditional Haar reference between fibers. Each link becomes $p_{j-1}^{-1}e^{tZ/k}p_j$, a geodesic of speed $1/k$. Each linear field term thus has second derivative bounded below by $-|h_j|/k^2$ and the last term by $-A$. For the density $\rho$ of $V$ the second derivative of $\log\rho$ along the geodesic is the mean second derivative plus a nonnegative variance. It is at least $-s$.

Now average $\rho$ on geodesic spheres about $e$, over directions with the uniform angular measure, and call this mean $M(\theta)$. Again $(\log M)''\ge-s$ by the same variance identity, and $M'(0)=0$. Hence $M(\theta)e^{s\theta^2/2}$ is nondecreasing. The actual radial law has nondecreasing likelihood ratio relative to (3). It assigns no more mass to any interval starting at zero. This proves the claim, including for a direction specified by links held fixed in this conditioning.

## 3. An ordered test for faces parallel to an axis

Work first in a lifted spatial box with room for one layer beyond the faces used. Choose a spatial axis $i$. Take **any subset** of spatial faces parallel to $i$ and order them by increasing upper $i$-coordinate, breaking ties arbitrarily. In each face the upper transverse edge is the pivot. Each such edge is the pivot of just one possible face. The following argument also works for groups of such tests in disjoint boxes with disjoint one-layer neighborhoods, with different axes allowed in each group.

For the current face let $X_t=|\chi(P_t)|$ on sheet $t=0,1$. In one of the sheets let $U$ be the pivot link. Condition on all other links. Its law on $S^3$ is proportional to $e^{H\cdot U}$, with $H$ the sum of six weighted staples, and $X_t=|e\cdot U|$ for some unit $e$ fixed by the conditioning. At fixed $\kappa=|H|$ this absolute projection is stochastically at most $|\cos\phi|$ with
$$
       \Pr_\kappa(d\phi)=
            \frac{\kappa}{\pi I_1(\kappa)}\,e^{\kappa\cos\phi}
                           \sin^2\phi\,d\phi,\quad 0\le\phi\le\pi. \tag{4}
$$
At zero use the continuous limit. Indeed on symmetric sets the density can be replaced by $\cosh(H\cdot U)$. Of all sets of a given Haar measure, the one taking the largest values of that density maximizes its integral. This places the two caps on the field axis. The resulting absolute projection increases stochastically with $\kappa$, since $\cosh(\kappa' x)/\cosh(\kappa x)$ is nondecreasing on $0\le x\le1$ when $\kappa'\ge\kappa$.

### The links left free

Keep the condition of passing any earlier tests and any condition on the other sheet's current plaquette. They involve neither $U$ nor the following auxiliary links.

| Staple | Links left free in its three-edge path | $k$ | $A$ in (3) |
|---|---|---:|---:|
| Temporal, across the chosen seam | Two temporal links, with the opposite spatial link held fixed | 2 | $G$ |
| Temporal, on the other side of this sheet | All three | 3 | $B$ |
| Spatial, continuing upward in direction $i$ | All three | 3 | $B$ |

To check the last row, if the pivot is at height $n$, the two axial links start at $n$ and the opposite transverse edge is at $n+1$. All previously tested faces end at height $\le n$. Among faces ending at $n$, the only one using this upper transverse edge is the current face. In the second row the opposite edge is on a sheet outside $\{0,1\}$. No temporal link is used in (1).

For each row, condition on **all** links outside its free set, now including $U$. Any two distinct links of one plaquette belong to no other common plaquette on these nondegenerate lattices. Every other plaquette touching the free set thus contributes to a linear field on a single free link. At most five such terms occur for each of them. For the two seam-temporal links, all five are on this same seam, so the bound is $5G$. The orientation of the staple can be incorporated by changes of variables preserving the sphere metric and Haar measure. The law of its unit direction therefore satisfies (3). Other staples contributing to the field of $U$ use none of that row's free links. This argument does not require the three rows to be independent in the gauge law.

### The scalar comparison

Start at $K_0=3B$, accounting for the three remaining staples. For $j=1,2,3$ take $(A_j,k_j)=(G,2),(B,3),(B,3)$ in that order and draw independent angles from (3). Define
$$
 K_j=\sqrt{K_{j-1}^2+A_j^2+2K_{j-1}A_j(\cos\Theta_j)_+}.           \tag{5}
$$
Then the increasing-function averages of $|H|$ are bounded above by those of $K_3$ under the earlier tests and any condition on the other sheet's current plaquette. Indeed expose the rows **in reverse order**. Given everything else, take the direction of the partial sum of the other staples as $e$ in (3), using any direction if the sum is zero. Replacing a negative cosine by zero can only raise the length. On nonnegative cosines the square root in (5) is increasing in each argument. Integrate this row using its conditional bound. The new function is increasing in the remaining length, so continue by the same conditional argument under the original law. The directions and conditional fields may depend on the held variables. The bound at each step is uniform in them.

Let $\xi$ have the law of the absolute projection in (4) mixed over the upper comparison $K_3$. First condition the pivot as in (4), then apply (5) under the earlier events. This proves $X_t\preceq\xi$ even after conditioning on $X_{1-t}$, in stochastic order. Consequently, with $\xi'$ an independent copy,
$$
 \Pr\big(\chi(P_0)\chi(P_1)\ge 1-\delta\mid
       \text{earlier tests}\big)
       \le\Pr(\xi\,\xi'\ge1-\delta).                                \tag{6}
$$
For example first replace $X_0$ conditionally on $X_1$, then use monotonicity in $X_1$. This is where the **product** of the two readings in (1) matters. Simply requiring two separate caps of width $\delta$ would throw away much of the estimate.


## 4. Certification of (6)

The [script](scripts/wilson_flat_paths.py) uses exactly the following upper sums.

1. In (3) use 512 equal intervals of $[0,\pi/2]$, with the other half assigned cosine zero. Round each cumulative probability at the right endpoint **up** to a multiple of $2^{-64}$. Place the resulting mass increments at the left endpoints, rounding their cosines up on a $2^{-42}$ grid. This decreases angles in stochastic order. For $z=t\sqrt{s/2}$ the primitive starting at zero is
$$
  \frac12\sqrt{\frac{\pi}{2s}}
       \left[\operatorname{erf}(z)-e^{-2/s}
             \operatorname{Re}\operatorname{erf}\big(z-i\sqrt{2/s}\big)\right].
$$
2. Push the masses forward by (5), rounding each length up to a multiple of $1/1000$ by integer square root. Masses and comparisons through these three steps use integer arithmetic. The largest possible length is at most 14.
3. Fold (4) to $[0,\pi/2]$. With $m_\kappa$ the resulting mixing probabilities from step 2 the density is
$$
  \sin^2\phi\sum_\kappa m_\kappa
               \frac{2\kappa}{\pi I_1(\kappa)}\cosh(\kappa\cos\phi).
$$
Keep powers through 118 in the hyperbolic cosine. Since $I_1(\kappa)\ge\kappa/2$, the omitted total mass is at most $2\cdot14^{120}/120!<10^{-50}$, by a geometric sum. To compute the tail probability $T(x)$ for $\xi\ge x$ of this positive truncated measure let $\alpha=\arccos x,\ C_j=\int_0^\alpha\cos^{2j}\phi\,d\phi$. Starting at $C_0=\alpha$ use
$$
  \int_0^\alpha\sin^2\phi\cos^{2j}\phi\,d\phi =
      C_j-C_{j+1}=\frac{C_j-\sin\alpha\cos^{2j+1}\alpha}{2j+2}.
$$
4. Set $c=1-\delta$. On 3,072 equal cells of $[c,1]$ sum
$$
             [T(x_i)-T(x_{i+1})]\,T(c/x_{i+1}).
$$
This uses the more permissive endpoint for the second variable. Add twice the omitted mass to cover both factors. All transcendental operations and all real sums use outward-rounded Arb enclosures. Running with 192 and 320 bits gave identical [recorded upper bounds](data/wilson_flat_paths.json).

## 5. Counting the faces of a path

A shortest path of marked vertices between its endpoints is induced. It has no repeated sites and nonconsecutive vertices are never nearest neighbors. Consider an induced path of $m\ge2$ sites in the lifted cubic lattice. Let $D$ count unit squares with precisely two opposite vertices on the path. The number $F$ of distinct unit squares meeting the path is
$$
                            F=8m+4-D .                            \tag{7}
$$
Indeed the incidence count is $12m$. Each of the $m-1$ path edges accounts for four corrections, and each diagonal-only square accounts for one more. Squares containing three sites have two path edges and require exactly two corrections. A full square cannot be an induced path.

Each square belongs to the lists for two of the three possible axes. Choose an axis that retains at least $2F/3$ faces and apply (6) in the order of §3. Thus
$$
      \Pr(\text{all sites of this path are marked})
                      \le q^{(16m+8-2D)/3}.                      \tag{8}
$$
This bound multiplies for any collection of specified paths in the separated boxes of §3, by ordering the groups and then the faces. No assertion of independence of the boxes is needed.

### Charging the diagonal contacts to branching

At the current endpoint of a prefix with at least one step, let $b$ be the number of possible induced continuations among the five nonbacktracking directions. Let $B'=5-b$. A diagonal-only square with its later vertex here gives a pair of perpendicular blocked directions. Both intermediate sites touch an older vertex and neither is the preceding vertex. The two directions determine the square uniquely. Among the five directions there are two opposite pairs and one singleton, so the number of diagonal contacts here is at most
$$
             d(b)=\binom{5-b}{2}-\max(0,2-b).
$$
An earlier diagonal-only square cannot gain a third vertex later, since either intermediate site would then touch both earlier vertices. The bound is therefore valid using prefix information only. At a terminal vertex $d(0)=8$, so its net exponent $16-2d(0)$ is nonnegative.

Give a prefix weight one if its latest step continued straight (also at the first step), and $w=81/100$ if it turned. After a turn, the direction that would close a unit square is blocked, so $b\le4$. There is at most one straight child. For either incoming weight $w_{\rm in}$ and every possible $b\ge1$ the exact rational checks in the script give
$$
   \left(\frac{1+(b-1)w}{w_{\rm in}}\right)^3 q^{16-2d(b)}
                       <(999/1000)^3 .                          \tag{9}
$$
In fact the largest unweighted branching price occurs for five nonbacktracking choices with no contacts. Keeping the turn weight allows a strict contraction also there.

Sum over the tree of induced paths. At each internal endpoint multiply by the factor in (8) for the contacts charged there, sum the child weights and use (9). At the last vertex the factor is at most one, so discard it at the cost of dividing by the minimum weight $w$. There are at most six initial steps. For length $l\ge1$ in edges the probability of an induced marked path starting at a specified site in the box is therefore at most
$$
                   (6/w)(999/1000)^{l-1}.                        \tag{10}
$$
The same product estimate holds for several boxes with prescribed starting sites. In the [incidence replay](data/wilson_flat_paths.json), reduction by signed coordinate permutations left 13,856 representatives of 649,086 induced paths of length nine. All obeyed (7) and the endpoint contact bound. The separate link checks tested 1,196 earlier-face positions for the two sheets and transverse directions.

## 6. From path length to component volume

Here is the step needed for the island application. A diameter tail alone would only give a stretched exponential in the number of sites.

Fix an integer $l\ge4$ large enough as specified below. For $N\ge20l$ divide each cyclic coordinate into intervals of lengths between $l$ and $2l$, and take the Cartesian product blocks. Enlarge each block by $l+2$ sites in each direction and keep the first $l$ sites of padding for the path. The enlarged blocks are liftable with slack. Use a graph on the blocks joining those whose enlarged sets meet. Its maximum degree plus one is bounded by $D_0=11^3$ since every intervening interval has length at least $l$. From any $r$ blocks we can therefore choose at least $r/D_0$ with disjoint enlarged sets.

If a component has more than $(5l)^3$ sites, then for every block it hits it contains an induced path of length $l$ starting in that block. Indeed its size exceeds the size of the enlarged block, so take the first $l$ steps of a shortest path to a site outside. Conversely, for any prescribed $r$ blocks the probability that all have such paths is at most
$$
     \left[(2l)^3(6/w)(999/1000)^{l-1}\right]^{r/D_0}             \tag{11}
$$
when the bracket is less than one. Select the separated subfamily deterministically, sum over starting sites and use the product estimate in (10).

The blocks hit by a component form a connected set of blocks. The number of connected sets of $r$ blocks through one fixed block is at most $6^{2(r-1)}$, by traversing a spanning tree in depth-first order. Choose $l$ once so that 36 times the bracket in (11) to the power $1/D_0$ is below $1/2$. A component of size $\ge m>(5l)^3$ hits at least $\lceil m/(2l)^3\rceil$ blocks. A union bound over a connected subset of this size containing the root proves (2). For small $m$ and for $N<20l$ enlarge the prefactor by a fixed constant. This includes wrapping clusters. The proof also works directly on the infinite lattice for the same local conditional Wilson laws.

## 7. Scope

This gives the exponential-tail input to a version of [Route D's Wave 51 island sum](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE51_SEA_ISLAND_96_AND_ECOVER_CEILINGS.md) with these marked sites. See [the surface estimate](WILSON_ISLAND_SURFACE.md) for why any positive tail rate can be useful. The estimate does not show that the unmarked complement has a sufficiently small covariant adjacency norm. In particular a trace defect of a single orthogonal holonomy need not act on every direction. Nor does a finite mean of inverse island gaps give an unweighted volume-uniform Poincaré inequality. The comparison for interacting islands, the exterior conditional mean, and the weak-coupling continuum problem require additional arguments.


[The Lean file](UnifiedTheory/Audit/WilsonFlatPaths.lean) and [axiom check](scripts/CheckWilsonFlatPaths.lean) cover 24 finite estimates shared by the four notes on paths, island boundaries, low modes and directional marks. The probability, geometry and spectral arguments remain analytic.
