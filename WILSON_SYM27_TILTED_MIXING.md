# Local changes of a compact integral with small measurable interactions

23 December 2026 · Proof for review · [Untilted marginal comparison](WILSON_SYM27_LOCAL_SAMPLING.md) · [Compact reference](WILSON_SYM27_COMPACT_REFERENCE.md)

## 1. The two sensitivities

Consider the finite-dimensional law (1)–(2) of the marginal comparison. Use one site for a cell, grouping its bounded number of coordinates. Denote its regular potential by $P$ and its product single-coordinate weights by $\chi$. Each vector has diameter at most $C\sqrt b$. The four-dimensional torus has periods $m_\nu$ at least $b$ and periodic maximum distance $d$. The distance
$$
 d_*(u,v)=\max_\nu\min\{d_\nu(u,v),\lfloor m_\nu/4\rfloor\}
$$
is also a metric with uniform polynomial growth. Here $d_\nu$ is circular distance on one axis. We can use either metric below. In this note the choice is $d_*$. In particular interpolation using an ordinary Hessian row bound remains valid.

At any sites fix arbitrary vector values, always using the conditional law with their $\chi$ factors removed. Call the law on the remaining variables $\mu$. Allow further data at each site, including the pin status, its value, and an arbitrary record. Take a tilt
$$
 D=\sum_B D_B,\qquad
 \sup_u\sum_{B\ni u} (1+|B|) e^{a\,\operatorname{diam}_* B}\|D_B\|_\infty
                   \le \epsilon,\qquad \epsilon\le e^{-\eta b},       \tag{1}
$$
where $\eta>0$ is fixed, $a>0$ is sufficiently small, and every summand reads only vectors and data on a nonempty $B$. Repeated sets are allowed. Use bounded jointly measurable versions everywhere, including at pinned values. Define
$$
                         A=\log\mu(e^D).
$$
A change at $u$ can fix or release its vectors, change the fixed values, change a data record, or change the activity of terms containing $u$ by varying a switch there. Both settings use the same regular potential before pinning. In a square of changes at $u,v$, the four versions must arise by the two independent local data choices. Thus a term missing one site sees no change from that site. Use common majorants in (1). Product data may be auxiliary, for example a switch per site that activates a term when its support has been included.

**Claim.** For all sufficiently large $b$, uniformly on finite tori and under any additional pins, the corresponding differences obey
$$
 \begin{split}
        |\partial_u A|&\le C b^p e^{C a\sqrt b}\epsilon,\\
        |\partial_v\partial_u A|
                    &\le C b^p e^{-a d_*(u,v)}\qquad (u\ne v).          \tag{2}
 \end{split}
$$
Here $\partial$ denotes a finite difference. Powers denoted by $p$ can be enlarged by fixed amounts. The first bound gives a small price even for a choice forcing a very unlikely value. The second controls the distance between **two changed sites**. Estimating each site separately from the midpoint could halve the rate. No derivative of $D_B$ is required.

## 2. A block comparison in weighted Hamming distance

Write $\mu^D$ for the normalized tilted law. The proof works also with a common convex combination of regular potentials having the same conditional bounds, and with a common convex combination of tilts. Let $L=\lfloor\sqrt b\rfloor$, $N_L=(2L+1)^4$, and $M$ be the number of sites. At a uniformly chosen center update all unpinned coordinates in the radius-$L$ box according to the full conditional distribution. We use the maximum norm for these boxes. For a function $f$ define
$$
    [f]_w=\max_i\operatorname{osc}_i(f)/w_i,\qquad
       |\log w_i-\log w_l|\le a d_*(i,l).
$$
The oscillation takes the supremum when only site $i$ varies. Telescoping over sites bounds a change by $[f]_w$ times the weighted number of differing sites. The update $K$ satisfies
$$
                   [Kf]_w\le(1-N_L/(2M))[f]_w.                       \tag{3}
$$

To prove this, start two inputs differing at one unpinned site $j$. For all $N_L$ centers whose box includes $j$ use the same updated values. For each other center let $Q$ be the box and $q=d_*(j,Q)>0$. First omit the tilt. The restriction of the updated values to distances at least $r$ from $j$ has total variation distance at most
$$
                        \min(1,C b N_L e^{-c r})
$$
between the two kernels, by (6)–(7) of the marginal comparison. This holds under all shared pins. These bounds can be used simultaneously in one coupling. Indeed, order the coordinates in nonincreasing distance. Match the common submeasure on the whole list identically, then the common submeasure of the residual marginals with the last coordinate dropped, then continue dropping one at a time. At each step lift the matched marginal with the two residual conditional laws. Remaining marginals on that prefix are singular. Each prefix is therefore matched with the maximum possible mass. The same construction works with ties grouped into shells.

The expected new disagreements in $Q$, weighted by $w_i/w_j$, are consequently bounded by
$$
             C\sum_{r\ge q}(1+r)^3 e^{a r}
                             \min(1,C b N_L e^{-c r}).               \tag{4}
$$
Fix $K_0$ large using $c$ and then take $a$ small using $K_0$. For $q\le K_0\log b$ this is $O(b^{1/4})$, by splitting the sum at $K_0\log b$. For $q>K_0\log b$ it is $O(b^{-4})$ after these choices. There are $O(L^3\log b)$ centers of the first kind outside the box about $j$, and $O(L^4)$ with $q\le L$ in total. Box distances here are below the cap for large $b$.

For $q\le L$ the tilt changes either box kernel in total variation by at most $C N_L\epsilon$. Couple each tilted kernel to its own reference and use the triangle inequality. The additional weighted cost is at most $C N_L^2\epsilon e^{3aL}$ per box. For $q>L$ compare the two tilted box kernels directly. The oscillation over the box of the difference of conditional energies is at most
$$
       C b N_L e^{-c_1 q}
                    +4\sum_{B\ni j:\ B\cap Q\ne\varnothing}\|D_B\|_\infty .
$$
The first term uses the mixed Hessian and the coordinate diameters, and the second follows by cancellation. Total variation is bounded by a constant times this oscillation, using the trivial bound one for large oscillations. Charge $N_L e^{a(q+2L)}$ for a failed match. The first terms summed over centers are exponentially small in $L$ if $3a<c_1$. In the second terms a given $B$ can hit at most $|B|N_L$ boxes. The total extra cost is at most $C N_L^2 e^{2aL}\epsilon$. The sum of all costs from new disagreements is $o(N_L)$ because $L^3(\log b)b^{1/4}=o(L^4)$. This proves (3), including for arbitrary deleted sites.

## 3. Changing data

For two such update kernels on the same varying set with invariant laws $\pi,\pi'$ we have
$$
   |\pi f-\pi'f|\le(2M/N_L)[f]_w\,
                      \sup_{[g]_w\le1}\|(K-K')g\|_\infty .            \tag{5}
$$
In fact telescope $\pi'K^n f-\pi'f$ and use (3). The oscillation of $K^n f$ tends to zero on each finite system and $\pi K^n f=\pi f$. There is no volume factor in the resulting bounds after summing the changed block kernels with the $1/M$ averaging weight.

For a changed **fixed** value at $v$, use $w_i=e^{a d_*(i,v)}$. Boxes containing $v$ now keep it fixed but have identical varying sets. For the other coordinates of these boxes use (4) starting at zero, and add the tilt cost as before. There are $N_L$ such boxes. For all boxes omitting $v$, (4) and the estimates following it apply with $j=v$. If arbitrary terms containing $v$ are also changed, on boxes at distance $\le L$ the same two comparisons to the reference suffice. On farther boxes the common bound on those terms gives the very same summed estimate. Thus
$$
     |\pi f-\pi'f|\le C b^p
            \sup_i e^{-a d_*(i,v)}\operatorname{osc}_i(f).             \tag{6}
$$
For $f$ defined on all sites include its direct change at the fixed site in the right side. If a vector at $v$ is free in one system, condition on its value there, compare at every value, then average. This also gives (6) for two free systems with a switch at $v$. A change of the function itself is added separately. Without requiring any data agreement, for the same pins and potential compare the tilted and untilted laws using $w_i=e^{-a d_*(i,u)}$. The box at $z$ costs at most $C N_L^2\epsilon e^{a L} w_z$ by coupling to the reference. Since $\sum_z w_z$ is bounded independently of the periods,
$$
       |\mu^D f-\mu f|\le C b^p e^{a L}\epsilon
                    \sup_i e^{a d_*(i,u)}\operatorname{osc}_i(f).      \tag{7}
$$
In (6)–(7) the observable may be just bounded and measurable. For an interpolated $P$ constructed by fixing two possible values at a third site and averaging the restricted potentials, the proof of (6) still works. Its regular potential on all other sites, including $v$ before fixing it, has the same bounds.

## 4. From observations to a relative normalizer

First compare two versions at $u$ with $u$ fixed in both. Interpolate the two restricted regular potentials and the two tilts linearly on the complement of $u$. Use $Q=P_1-P_0$ for the endpoint difference after fixing $u$ and $H=D_1-D_0$ there. The log change in $A$ is exactly
$$
           \int_0^1 [\,\mu_s^{D_s} H
                   -(\mu_s^{D_s} Q-\mu_s Q)\,]\,ds.                  \tag{8}
$$
All site factors at $u$ have canceled. Each other site's oscillation of $Q$ is at most $C b e^{-c_1 d_*(i,u)}$ by integrating the mixed Hessian. Also $\|H\|_\infty\le 2\epsilon$, with oscillations bounded by $4\epsilon e^{-a d_*(i,u)}$. Apply (7) to $Q$. This proves the first estimate of (2) at fixed $u$. If data alone change with $u$ free, just interpolate the tilt.

Now change the data and pin setting at $v$. In (8) view $Q$ as the same function with the value at $v$ still an argument. For $H$ its additional explicit data dependence changes the function by at most $4\epsilon e^{-a d_*(u,v)}$. Use (6) on each of the three means. In its right side, for example,
$$
  e^{-a d_*(i,v)}e^{-a d_*(i,u)}\le e^{-a d_*(u,v)} .
$$
This proves the mixed bound when $u$ stays fixed. It also proves the version for a pure data change at $u$ when free, by using just the first mean.

Finally decompose a release at $u$ into the pure change of data and a release with the same tilt formula, treating its pin flag as a separate input to that formula. For the latter operation let $A_y$ denote the value fixing $u$ at $y$. Relative to the setting $y_0$ before release the change is
$$
                \log\int \exp(A_y-A_{y_0})\,p_0(dy),                  \tag{9}
$$
where $p_0$ is the **untilted** site marginal with $u$ free. The first bound follows at once. The mixed bound for the exponent was just proved. The additional log cost for changing $p_0$ is at most $C b e^{-c d_*(u,v)}$ by (7) of the [untilted marginal argument](WILSON_SYM27_LOCAL_SAMPLING.md#3-from-an-oscillation-to-a-density-ratio), also for a release at $v$ by mixing. Choose $a<c$. This proves (2). All normalizations involving a fixed coordinate can be evaluated from the complement integral even for a prescribed version at a single point of zero marginal probability.

For changes on disjoint sets $S,T$ one obtains a first cost proportional to $|S|$ and a mixed cost at most $C b^p |S||T| e^{-a d_*(S,T)}$ by telescoping, provided the intermediate data are defined with the same bounds. One way to arrange this for local records is to store the whole record of a finite object at every site it occupies. Arbitrary partially filled records can be handled by a bounded extension of each individual summand on its own support. The intermediate records need no probability interpretation.

