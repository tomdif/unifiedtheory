# Sampling the whole positive spectrum in one box

27 December 2026 (New York) · Conditional proof for review · [One event near a specified energy](WILSON_THRESHOLD_DENSITY.md) · [Recurrence coefficients](WILSON_JACOBI_LIMIT.md)

## 1. Which gap is determined

Write $\mathcal H$ for the closed span of the strict unselected OS words, including the vacuum. Put
$$
       g=\inf\big(\sigma(H|_{\mathcal H})\cap(0,\infty)\big)
$$
with the empty infimum $+\infty$. There may be multiple stationary vectors. The selected Wightman theory has gap at least $g$ under the [continuation, phase and reconstruction hypotheses](WILSON_SELECTED_HOLE.md). This follows by applying the open-interval result for every $0<m<g$. The case $g=0$ gives no positive lower bound.

Take any nonempty bounded open box strictly inside positive time. Under the [quadrant](WILSON_QUADRANT_CORE.md) and [one-energy](WILSON_ONE_ENERGY_GAP.md) assumptions there is a countable list of strict point words $A_j$ in that box for which
$$
      \bigcup_j\{E>0:\rho_{A_j}(E)>0\}=(g,\infty).                  \tag{1}
$$
Here and below all positive-energy densities take the continuous versions. Take rational positions in the box and real spanning labels at each degree. Orthogonality to this list implies orthogonality to its linear span at arbitrary ordered point placements there, by continuity, so the list is total by [analyticity in the positions](WILSON_QUADRANT_CORE.md#2-why-open-sets-of-placements-are-total), with the vacuum included. Likewise at a given energy a common zero for the list implies a common zero for the box by the density seminorm, analyticity of the word vectors and the position formula for their rotation derivatives. The common-zero proof then excludes $(0,E]$ on those words, hence throughout $\mathcal H$ by totality. This is impossible for $E>g$. At $0<E\le g$ there is no density by (local) absolute continuity and continuity. This proves (1), including at a positive finite threshold. In particular the unselected positive spectrum in this space fills $[g,\infty)$ if $0<g<\infty$, and every compact positive interval above the edge is covered by finitely many of these open sets.

## 2. A pure continuum moment sequence from ordered smearings

Use a countable family $B_j$ of smooth compactly supported strict smears, including narrow mollifications of every point word of §1 with supports still in the box. Their vectors approach the corresponding point words in the three rotation graph norms, by integration of the point placements and their generator images in norm. Thus (1) holds with $B_j$ as well. At any fixed positive physical spacing $\ell$ set
$$
     s_n=\sum_{j\ge1}\frac{2^{-j}}{1+\|B_j\|^2}
                    \langle B_j,e^{-n\ell H} B_j\rangle ,
                         \qquad n\ge0.                              \tag{2}
$$
The unselected spectral theorem represents these as moments on $[0,1]$ in $x=e^{-\ell E}$. For finite $g$ this measure has positive density almost everywhere in $(0,e^{-\ell g})$, bounded below on every compact subinterval by a finite subsum. It has no support in $(e^{-\ell g},1)$ and may have an atom at one. It has no other singular part since this is a countable sum of the energy distributions of vectors in the rotation domains. There is no mass at zero in $x$.

For integer physical $\ell$, (2) uses only the limiting ordinary Wilson correlations of smooth joint tests, with the original labels. At a finite cutoff normalize each nonzero term by one plus its current diagonal pairing at zero. One can truncate after $J$ readings, take the ordered limits for each fixed list and send $J\to\infty$. The limiting tail is at most $2^{-J}$ in every moment. One can also realize all the moments as ordered limits of a single cutoff prescription by clipping each normalized nonnegative lattice term to $[0,1]$ and using a growing finite prefix. At each **fixed** $n,j$ the clip is harmless in the limit. Set unavailable terms to zero in the short initial range of periods or meshes. Arbitrary clipping need not preserve positivity at finite cutoff, so use the limiting moments in the spectral argument. This construction requires the ordered smearing input. The next constructions instead use bounded events.

## 3. An average of ordinary local event probabilities

Assume the additional grid, separated-bound and projection inputs of [the one-event result](WILSON_THRESHOLD_DENSITY.md). Make a countable list $\mathcal A_j$ of event recipes as follows. Leave room in the box for a private link and work in a smaller interior box for the fields. Include all rational words from §1 there, their real and imaginary parts, and their sampling approximations at every sufficiently high fixed intermediate level, with the fixed normalizations and private link of the one-event construction. One can simply include all levels and insert a null event at any level for which the required support, margins or sup bound fail. Every particular word eventually meets them. The list can be fixed independently of $M$ and $g$.

Use a shared independent random **index** $j$ with law $2^{-j}$ for the two tests. Equivalently just form the average
$$
        d_n=\sum_{j\ge1}2^{-j}\Pr(\Theta\mathcal A_j,
                                      \tau_{n\ell}\mathcal A_j)      \tag{3}
$$
on each ordinary tuned four-cube. Here $\ell$ is a positive integer. All terms are between zero and one and the tail is uniformly small. Use any common ordered limiting moments of (3). The same moment argument as [for the projection](WILSON_THRESHOLD_DENSITY.md#2-the-spectral-measure-in-the-projected-subspace) gives a measure on $[0,1]$. It **dominates a measure with density locally bounded below by positive constants on** $(0,e^{-\ell g})$ when $g<\infty$. Indeed for each $M>g$ use (1) and §3 of that proof, starting directly with the nonzero unselected word. This gives a fixed recipe on the list with the minorization on a neighborhood of $M$, uniformly in the limiting procedure. Use finite subcovers and the positive index weights on compact intervals. The $x$-density has the additional factor $1/(\ell x)$.

The average in (3) is over the **same** index in both insertions. Drawing the two indices independently need not preserve this lower bound. The limiting law can have extra spectrum. We do not assume that all Hilbert-space limits of arbitrary cutoff observables are generated by the unselected primary words.

## 4. Almost every member of a one-parameter family of single events

Here fix a common ordered ultralimit first. Before adding the private randomizer, let $F_j$ denote the real readings of §3 scaled to $[-1,1]$, all inside the smaller box. At each cutoff form
$$
         F(z)=\sum_{j\ge1} 2^{-j} z^j F_j,
      \qquad A(z)=\{U\le(1+F(z))/2\},\qquad 0<z<1,                  \tag{4}
$$
where $U$ is the one private uniform variable from a raw link. The series is absolutely uniformly convergent. Use the whole convergent series or any growing truncation for the real reading. In the latter case the limiting projections agree by the uniform tail bound. We claim that for Lebesgue-almost every $z\in(0,1)$ the limiting moment measure of **this one event** has strictly positive density almost everywhere in $(0,e^{-\ell g})$ for finite $g$.

In the ordered ultralimit write $D_j=\mathcal P F_j$. By [the angular bound](WILSON_LOCAL_PROJECTION.md) these vectors have uniformly bounded norms in the intersection of the three rotation domains equipped with the sum of graph norms. For example use (5) of [the quadrant proof](WILSON_QUADRANT_CORE.md#4-the-energy-inequality-on-a-larger-domain) with fixed $L$. The same is true of the vacuum. The series $D(z)=\sum_j 2^{-j}z^jD_j$ is holomorphic in that intersection for $|z|<2$. The private-link identity gives $\mathcal P\mathbf1_{A(z)}=(\Omega+D(z))/2$ for real $0<z<1$.

At every $E>g$ the positive semidefinite form of mixed densities at $E$ is continuous in the graph norms. Complete the quotient by its null space and write $d_E$ for the map to that Hilbert space, so $\|d_E v\|^2=\rho_v(E)$. Some $d_E D_j$ is nonzero by §§1 and 3, even with the chosen ultralimit. The function $d_E D(z)$ cannot vanish identically, by power series uniqueness. Testing against a vector with one nonzero scalar coefficient shows that its zeros in $(0,1)$ are a null set. The function $(E,z)\mapsto \rho_{D(z)}(E)$ on the real product is measurable, in fact continuous, by the density bound on compact energy intervals and graph norm continuity. Fubini on countably many compact intervals now gives the claim for the projected measure. Apply (5) of [the projection comparison](WILSON_THRESHOLD_DENSITY.md#2-the-spectral-measure-in-the-projected-subspace) for the full limiting measure. This argument gives no estimate of the density from finitely many terms of the series. The null set of parameters may depend on the chosen ordered ultralimit.

This also works in the continuum without any event or sampling inputs. Use $D_j=B_j/(1+\|B_j\|+\sum_i\|K_i B_j\|)$ in the same series. For almost every real $z$ the energy law then has the positivity and support conclusions of §2, with strict positivity almost everywhere in place of the uniform lower bound on compact intervals. For either construction a stationary component is allowed throughout.

