# Exactly integrating out the four-dimensional cells in the box test

27 December 2026 (New York) · Finite Wilson calculation and conditional implication for review · [Box constants](WILSON_LOCAL_CUBE_CRITERION.md) · [Gauge reduction](WILSON_WALL_GAUGE.md) · [Loop test](WILSON_WALL_LOOP_TEST.md)

## 1. A grid of three-dimensional walls

Work on the original nearest-plaquette $SU(2)$ Wilson torus. Use any $n,L$ from [the bounded-region criterion](WILSON_LOCAL_CUBE_CRITERION.md), $D$ fine ticks per physical unit and $d=LD$. Choose $r=\lfloor3d/4\rfloor$, $d$ sufficiently large, and $V=\{0,\ldots,n-1\}^4$. The closed update cubes $B_i$ have tick centers $di$ and radii $r$. Use the following convention. Resample a fine unoriented link if its **midpoint lies strictly inside** $B_i$. Tangential links on its boundary stay fixed. This includes the inward links at a face. The outer cube is
$$
          C=[-r,(n-1)d+r]^4 .
$$
Use an unwrapped patch, as is possible eventually at fixed $n,L$. Work with all links in the cubical complex of $C$. Denote the outer boundary links by $Z$. Every interior midpoint lies strictly inside some $B_i$, since the intervals overlap strictly in each direction. Exactly $Z$ is left fixed by all updates.

In every direction insert the planes at the $2n$ coordinates $ad\pm r$ for $a=0,\ldots,n-1$, in increasing order. Use the **full sections** in $C$. Write $W$ for the set of all fine links contained in these planes, counted only once, including $Z$. This leaves $(2n-1)^4$ rectangular cells. A link off the walls has its midpoint in the interior of a unique such cell, even if an endpoint is on a wall. Let $I_c$ be this set of links for cell $c$. The entire list of $W$ links has size $O_{L,n}(D^3)$. The update of box $i$ refreshes whole lists $I_c$ in that box, together with those wall links whose midpoints are strictly inside the box. Call that last set $M_i$.

The full Wilson test uses the law on $C$ induced by the original torus. Its conditional distribution given $Z$ is the ordinary Wilson product inside with these boundary values. This is exact since a unit plaquette containing a link with interior midpoint lies in the corresponding closed cube. No plaquette couples an interior midpoint to a link strictly outside. This remains true of each smaller cell and each update cube; it follows in each coordinate from the integer endpoints of the planes. Exterior plaquettes may affect the law of $Z$.

## 2. Conditional product and wall projections

Let $P_i$ condition on the links of $C$ not resampled by box $i$, $D_i=1-P_i$, $K=\sum_{i\in V}D_i$. Use $P_W$ for conditional expectation given $W$. Given $W$ the laws on the $I_c$ are independent. Each is obtained from its own interior plaquettes and the wall links on that cell's boundary. Indeed every plaquette either lies in the walls or has all its nonwall links in just one cell.

In particular $P_i$ preserves the subspace of functions of $W$. On that subspace it is exactly the conditional expectation on $W\setminus M_i$ in the **wall marginal**. To see this, conditioning also supplies the lists $I_c$ of the cells outside the update. Their conditional laws given $W$ read only $W\setminus M_i$, so they give no further information. Thus $P_W$ commutes with all $P_i$ by self-adjointness.

For clarity the wall density at given $Z$ can be written, up to normalization, as
$$
      \prod_{p\subset W} e^{-b(1-a(U_p))}
      \prod_c
       \int \prod_{p\text{ assigned to }c} e^{-b(1-a(U_p))}
                                       \,dU_{I_c},
          \qquad a(U)=\tfrac12\operatorname{Tr}U .
$$
Use each plaquette once, assigning those off the walls to the indicated cell. Boundary-only terms are constant on conditioning. Each cell integral is over probability Haar. The interaction after integration need not be a plaquette action.

## 3. Every possible violation below rate one survives on the walls

The projection $1-P_W$ has the form bound
$$
                               K\ge 1-P_W .                         \tag{1}
$$
Indeed in each term of $\langle h,Kh\rangle$ further condition on every wall link, so only the complete lists $I_c$ inside the update are resampled. This can only lower the energy. In the independent conditional product over cells, decompose by the commuting cell averages and their complements. Every term with a nonempty list of active cells is counted at least once because those cells are covered. Integrate with respect to $W$ to prove (1).

Write $J=\sum_{i\in V}(1-\mathbb E[\,\cdot\,\mid W\setminus M_i])$ on the marginal. For every $0<\gamma\le1$, exactly at each finite size,
$$
 \boxed{\displaystyle
     \sup_{|h|\le1}
        \big\{\gamma\langle h,Kh\rangle-\|Kh\|^2\big\}
       =
     \sup_{|f(W)|\le1}
        \big\{\gamma\langle f,Jf\rangle-\|Jf\|^2\big\}.}            \tag{2}
$$
The reducing subspace perpendicular to wall functions has $K\ge1$ by (1), so its contribution to the deficit is nonpositive. Projecting to $P_W h$ respects the sup bound. The opposite inequality follows by choosing a wall reading. No upper cutoff, Gaussian estimate or hypothesis on the distribution of a fixed boundary is used.

In addition, nonneighboring updates on the wall marginal commute exactly, by restriction from the true Wilson law. The test can therefore be used with all the thresholds in [the bounded-region proof](WILSON_LOCAL_CUBE_CRITERION.md). To verify applicability, substitute any global fine reading using the true exterior kernel given $Z$ and an independent seed. None of the inside updates changes $Z$. Translation gives the same inequalities throughout the long grid. Changing to midpoint positions and rounding $r$ alters the support bounds in [the propagation proof](WILSON_BOX_PROPAGATION.md) by at most a bounded number of fine ticks. The boxes still contain each physical radius-$L/8$ cube assigned to its nearest center, and boxes at maximum index distance two or more have no plaquette in common. Ordered Poisson paths and the Fourier estimates are unchanged.

Thus only a law on $O_{L,n}(D^3)$ links is needed for the quantitative test at each fine mesh. Its true outer marginal remains part of the test.
