# A gap test only on the fully invariant sector of spatial cubes

26 December 2026 · Proof for review · [Finite symmetry bound](WILSON_INVARIANT_MULTIPLICITY.md) · [Long time periods](WILSON_LONG_TIME_COLUMNS.md) · [Counts in individual cells](WILSON_LOCAL_ENERGY_SHORTAGE.md)

## 1. The test

Use the four-dimensional isotropic $SU(2)$ Wilson theory on periodic spatial cubes of side $P$ with $D$ ticks per physical unit as in the second link. Use the original positive transfer, and define
$$
       E_i=-D\log(\lambda_i/\lambda_0).
$$
Let $\mathcal V$ be the simultaneous invariants of **all** spatial translations, all three electric center flips and all signed coordinate permutations of the three spatial axes. Let
$$
       N_{P,D}(G)=\#\{i\text{ in }\mathcal V:E_i<G\}
$$
with multiplicities, including the vacuum. Fix the bare trajectory and any sequence of integer $P\to\infty$. Assume the one-reference pressure bound and the original transfer and local spectral arguments of the second link.

Suppose for some $G>0$ and integer $R<\infty$, at every sufficiently large $P$ on this sequence and all sufficiently fine grids there,
$$
                         N_{P,D}(G)\le R .                           \tag{1}
$$
Then in **every** corresponding ordered local limit with time period $T=P^5$, for every bounded local positive-time reading $F$, the spectral measure satisfies
$$
 \boxed{\displaystyle
     \operatorname{supp}\nu_F\ \subset\
        \{(0,\mathbf0)\}\ \cup\
        \{(E,\mathbf p): E\ge\sqrt{|\mathbf p|^2+(G/4)^2}\}.}        \tag{2}
$$
The same statement holds almost surely in the invariant components on a common countable family. This includes readings changing with the cutoff inside a fixed physical box. We use dyadic refinement or grids divisible eventually by any needed fixed power of two to choose units below. The proof works also for the long periods specified in §4 of the second link. One may use a further sequence of widths or compatible grids if the asserted local limit uses that sequence.

Thus one may have an arbitrary fixed finite number of exceptional fully symmetric levels, and **no lower gap hypothesis at nonzero momentum**. At $R=1$ the input is a lower bound on the first excitation in the trivial representation alone. For comparison, no all-volume claim about the unprojected finite periodic spectrum follows here. We obtain an exclusion for the positive-energy support of limiting local measurements. This distinction matters, for instance for slowly tunnelling global sectors.

## 2. Proof

Rescaling physical units can put $G<\pi$ without changing the assertion. Indeed with $n$ a fixed power of two replace $(D,P,T)$ by $(D/n,nP,nT)$. Energies and physical momenta in the new units are divided by $n$, and the long-period and reference hypotheses are preserved. All the arguments for the spatial cells can be made in these units, pulling back the resulting statement to the original ones.

Fix
$$
             0<v<G/2,\qquad 0<\epsilon<G/2-v .
$$
By [the finite bound (1)](WILSON_INVARIANT_MULTIPLICITY.md#1-a-finite-symmetry-estimate), for every actual momentum there are at most a fixed number $C$ of states at logarithmic energy through $v+\epsilon$. For example choose $2(v+\epsilon)<g<G$ and take
$$
                    C=\left\lceil\frac{384 R}{1-2(v+\epsilon)/g}
                         \right\rceil .
$$
For large $D$, $D(1-e^{-G/D})>g$ so the required count in linear energy holds. The bound is simultaneous in all the momenta, even those that might diverge as the physical box grows.

Consider the column of a state $j$ with $E_j\le\epsilon$. For a specified principal momentum **difference** cell $q$ there is just one possible actual momentum of $i$ modulo the spatial lattice periods. The transition energies in $u<E_i-E_j<v$, $0<u<v$, use only states through $v+\epsilon$. Their number in that cell is therefore at most $C$. This uses the exact principal cell, prior to combining any aliases. By [the long-time estimate (5)](WILSON_LONG_TIME_COLUMNS.md#4-why-a-long-clock-helps) the probability of these columns tends to one. In particular for any $0<\alpha<\beta<v$, the fraction of cells with at most $C$ such transition energies in $\alpha<|k|<\beta$ equals one with probability tending to one.

Apply [the exact-count result (4)–(5)](WILSON_LOCAL_ENERGY_SHORTAGE.md#2-exact-counts-as-a-special-consequence) with $M=C$. It applies in the long periods by [the column extension](WILSON_LONG_TIME_COLUMNS.md#3-local-limits-and-the-column-argument). It excludes positive-energy invariant masses below $\frac12\sqrt{v^2-\beta^2}$ in the limiting measure. The reason the threshold does not deteriorate with $C$ is that a lighter mass would force, through separated products on that same invariant component, weight in more than $C$ disjoint energy intervals above the two-particle threshold at almost every momentum in a small annulus. The strong convergence of individual column profiles is essential in passing this information back to the discrete cells.

Use countably many choices with $\beta\downarrow0$ and $v\uparrow G/2$. The support cone at zero follows from [the first cone](WILSON_LONG_TIME_COLUMNS.md#2-geometry-for-the-first-cone). This proves (2). In particular for any fixed $0<l<h<G/4$ and a fixed physical support bound, the ordered upper limit of the maximum over readings $|F|\le1$ of their weight in $[l,h]$ is zero, by the closed-band argument of the shortage proof.

## 3. A finite test using projected partition functions

There is a version of the missing input using only the original Euclidean integrals, with **no** Perron normalization to determine. Take $T=P^5$ and let $b_i$ be the nonincreasing list of the positive eigenvalues of the raw transfer raised to $TD$ ticks in $\mathcal V$, indexed from zero. Write $e_m$ for the elementary symmetric function of this list with $e_0=1$, and $p_m=\sum b_i^m$. Set
$$
                   L_R=\frac{e_{R+1}}{e_R p_1}.                    \tag{3}
$$
Take zero if there are fewer than $R+1$ positive eigenvalues. The needed $e_m$ are determined by
$$
           m e_m=\sum_{j=1}^m(-1)^{j-1}e_{m-j}p_j .
$$
The $p_j$ are the projected partition functions at the $R+1$ clocks $T,2T,\ldots,(R+1)T$. They are finite group averages of the ordinary Wilson integral with the corresponding symmetry in the time closing. All raw per-tick normalizations cancel. In particular $L_1=(1-p_2/p_1^2)/2$. For positive lists these are nonnegative quantities even when the alternating evaluation needs high precision.

With $E_R^{\rm inv}$ the energy of the state with index $R$ in the invariant list, interpreted as infinity if missing,
$$
        \liminf_{\rm ordered}\left(-\frac{\log L_R}{T}\right)
             =\liminf_{\rm ordered}E_R^{\rm inv}.                  \tag{4}
$$
Indeed
$$
                \frac{b_R}{R+1}\le\frac{e_{R+1}}{e_R}
                                        \le\sum_{i\ge R} b_i .
$$
For the first bound each $R$-subset can be extended by at least one of the first $R+1$ indices, and each enlarged set is counted at most $R+1$ times. For the second bound assign a largest index to each enlarged set. For a fixed sufficiently long reference time $t_0$ use (2) of the long-period proof to get $1\le p_1/b_0\le e^{C P^3}$ and $\sum_{i\ge R} b_i/b_0\le e^{C P^3-(T-t_0) E_R^{\rm inv}}$. Consequently
$$
 (1-t_0/T)E_R^{\rm inv}-C P^3/T
        \le -T^{-1}\log L_R
        \le E_R^{\rm inv}+[C P^3+\log(R+1)]/T .                     \tag{5}
$$
This proves (4) also at infinite lower limit. It yields (2) with any positive $G$ strictly below the left side of (4), hence at that lower limit itself if finite. At fixed $P$ these projected clocks are positive spectral sums. Accuracy of only order $o(1)$ in (3) would be insufficient for an exponential estimate.

## 4. What is still needed

A positive lower bound in (4) for the refining Wilson law is open here. In contraposition, if a chosen long-box local limit sees arbitrarily small positive invariant masses, then the invariant count below **every** fixed positive energy must become unbounded along that extraction. In fact it must tend to infinity, since any bounded subsequence would give (2) in the same limit.

In a reconstruction with dense vectors from such readings, (2) gives the gap above the entire zero-energy space by continuity of spectral projections. The usual vacuum statement also needs a suitable irreducible or clustering state. In the absence of such a reconstruction the result is stated only for the limiting box spectra. There is no claim of nontriviality, uniqueness, identification with another continuum construction or a proof for every compact simple group.

