# Low eigenvalues of the Wilson seam connection Laplacian

24 December 2026 AST · Proof for review · [Gemini Route D, Observation W50-1D](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE50_FRUSTRATED_SEAM_AND_COUPLED_ECOVER.md) · [Two-sheet site test](WILSON_FLAT_PATHS.md) · [Surface estimate](WILSON_ISLAND_SURFACE.md)

## 1. Statement

Use the $SU(2)$ Wilson probability on a periodic lattice with two consecutive spatial slices 0 and 1 of side $N\ge4$, time extent at least four, and all plaquette coefficients between 0 and a fixed $B<\infty$. This includes a seam of any strength in the same interval. Put $V=N^3$. In real quaternion coordinates let
$$
 O_{xy}q=U_{0,xy}\,q\,U_{1,xy}^{-1},\qquad
 T f(x)=\sum_{y\sim x} O_{xy}f(y),\qquad \mathcal H=6I-T.
$$
Use the transpose on the reverse edge. The energy is $\sum_{\{x,y\}}|f(x)-O_{xy}f(y)|^2$, counting each edge once. Also allow the Dirichlet restriction $\mathcal H_\Omega$ to the complement of the sites marked by [the twelve-plaquette trace test](WILSON_FLAT_PATHS.md#1-the-event-and-the-result) for any fixed $\delta<1$. The restriction is the principal submatrix with diagonal still six. Equivalently extend by zero. The uncut case is $\Omega$ equal to all sites.

**Theorem for review.** Set $n(E)=\min(V,E^{-3/2})$. For some $c,C,E_0>0$, both cases obey, for $0<E<E_0$,
$$
 e^{-C n(E)\log(1/E)}
 \ \le\ \mathbb E\left[\frac{\#\{\text{eigenvalues of }\mathcal H_\Omega\le E\}}{4V}\right]
 \ \le\ e^{-c n(E)\log(1/E)}.                                    \tag{1}
$$
The constants can depend on $B,\delta$. Further, with probability tending to one,
$$
  c'\left(\frac{\log\log V}{\log V}\right)^{2/3}
   \le \lambda_{\min}(\mathcal H_\Omega)
   \le C'\left(\frac{\log\log V}{\log V}\right)^{2/3}.               \tag{2}
$$
Use $+\infty$ for the minimum of the empty spectrum. These are finite-volume estimates with no independence or bulk mixing assumption. In particular for fixed finite coupling the proposed $O((\log V)^{-2/3})$ typical upper bound on the minimum in W50-1D misses a divergent factor. An alignment accurate to order $\sqrt E$ costs a power of $E$ per fresh link. Constant tolerance is insufficient.

This also separates two issues in the gap argument. The top adjacency norm on the unmarked sites still tends to six. On the other hand every fixed inverse spectral moment per unit volume is bounded in expectation for all sufficiently large $N$. Neither conclusion by itself implies a nonlinear spin gap or a positive lower bound on reconstructed Yang–Mills energies. In particular none of the constants below are asserted to be uniform as $B\to\infty$.

## 2. The only probability input

Under any conditioning on the other links a single link has density between $e^{-12B}$ and $e^{12B}$ with respect to normalized Haar, since it occurs in six plaquettes. Both comparisons remain valid for a conditional mixture, including if we leave other links unexposed. A chord ball of radius $0<r<1$ on the unit three-sphere has Haar mass between $c_0r^3$ and $C_0r^3$ by integrating $(2/\pi)\sin^2\theta$ to $2\arcsin(r/2)$. A maximal $r$-separated set therefore gives an $r$-net of cardinality at most $C_1 r^{-3}$ by disjoint half-balls. For any fixed pair of unit vectors $p,q$ and any given sheet-one link, the condition
$$
                       |p-O_{xy}q|\le r                            \tag{3}
$$
on the corresponding sheet-zero link is exactly such a ball, by quaternion isometry. Each family of tests on distinct edges thus has upper bound $(C_B r^3)^k$ and lower bound $(c_B r^3)^k$ for $k$ specified edges, even conditionally on links outside them, provided the targets are specified without reading the tested links. Apply the one-link bound successively.

## 3. The upper tail bound

Put $l=\lfloor E^{-1/2}/20\rfloor$ and take $E_0$ sufficiently small that $l\ge30$. If $N\ge l$, split each cyclic coordinate into intervals of lengths between $l$ and $2l$ and delete bonds across the cuts, including the seam of a cyclic coordinate if it forms just one interval. If $N<l$, keep the whole torus intact as one block. Energy only decreases. In the Dirichlet case first compare the count with that of the full operator by min–max. In either case it suffices to bound the normalized expected count for the resulting disjoint blocks, with each block volume $m$ comparable to $n(E)$.

Suppose a block has a lowest eigenvalue $\le E$, with corresponding field $f$ normalized by $\sum |f|^2=m$. The scalar field $h=|f|$ has ordinary edge energy at most $mE$ by the reverse triangle inequality. On a path with $a$ vertices the first positive graph eigenvalue is $4\sin^2(\pi/(2a))\ge4/a^2$, from the cosine basis $\cos(\pi k(j+1/2)/a)$, $0\le j,k<a$. Sum the three coordinate operators. For a smaller uncut torus simply drop wrap edges in this scalar comparison. We obtain
$$
             m^{-1}\sum(h-\bar h)^2\le l^2 E\le1/400 .
$$
Consequently $\bar h\ge\sqrt{399/400}>0.99$, and fewer than $m/90$ sites have $h<1/2$. At most $6m/90$ edges touch these sites and at most $m/10$ edges have squared covariant difference $>10E$. At least $3m-3m/l$ edges were present in the cut block, or $3m$ in the uncut case. Thus at least $5m/2$ edges have both endpoints of length $\ge1/2$ and squared difference $\le10E$.

On each good edge normalize the endpoints to unit vectors. The identity
$$
    |a p-b q|^2=(a-b)^2+ab|p-q|^2,\qquad |p|=|q|=1,
$$
shows that their difference after transport is at most $\sqrt{40E}$. Approximate all normalized directions by a fixed $\sqrt E$-net, using arbitrary choices on small sites. The new difference is at most $9\sqrt E$. Although the original choices may have depended on every link, we can now sum over fixed assignments. For each assignment sum over the possible sets of at least $5m/2$ good edges and apply (3). This bounds the probability of any such low mode in the block by
$$
 (C_1 E^{-3/2})^m 2^{3m}(C_B E^{3/2})^{5m/2}
                                \le (C'_B E^{9/4})^m .            \tag{4}
$$
Shrink $E_0$ so that the single-edge upper bound is below one. Since the count on this event is at most $4m$, summing (4) over the blocks proves the upper bound in (1).

## 4. The lower tail bound, also outside the trace-marked set

Take $r=\lceil 8 E^{-1/2}\rceil$. For $N\ge r+2$ one can pack at least $c V/r^3$ cubes of side $r$ separated by at least one empty layer, leaving a one-site guard at the cyclic cut. For instance in each direction take $\lfloor N/(r+2)\rfloor$ intervals with one spare site at either end of each group. In each cube use the product of the three scalar Dirichlet sine waves, positive on the cube and zero outside. Its Dirichlet quotient is
$$
     12\sin^2\left(\frac{\pi}{2(r+1)}\right)
                           \le 3\pi^2/(r+1)^2 < E/2 .
$$
Multiply by the constant real unit quaternion. For each edge internal to the cube require the two spatial links within $\sqrt E/4$ of each other. The excess over the scalar energy is at most $(E/16)\sum_{\rm internal} f(x)f(y)\le(3E/16)\sum_x f(x)^2$, using the nonnegative scalar sine function $f$. Hence the total quotient is below $E$.

To ensure the whole support is unmarked, first require the sheet-one field within a fixed small chord tolerance of the following reference on the cube. First-axis and third-axis links are one. Second-axis links alternate between one and a fixed unit imaginary quaternion with the first coordinate. Every internal $12$ plaquette has scalar part zero. Every site, including at corners, belongs to at least one such internal square. Choose the fixed tolerance so $|\chi(P_1)|<1-\delta$ there, using the sum of the four link errors. This forces failure of the mark regardless of the sheet-zero plaquette, including for every threshold in the [path theorem](WILSON_FLAT_PATHS.md). No specified link lies outside the cube.

By §2 the conditional probability of this entire cube event given the outside is at least $\exp[-C r^3\log(1/E)]$. Successful test fields on distinct cubes have disjoint supports without connecting edges. Their span has maximum Rayleigh quotient at most $E$. The expected count is thus at least the sum of the success probabilities. If $N<r+2$, use the whole torus, the constant scalar function, alignment also on wrap edges, and the reference on the nonwrapping box. Internal nonwrapping squares still cover all sites, also for odd $N$. This gives probability at least $\exp[-C V\log(1/E)]$. In both regimes the count normalization and packing factors are absorbed by increasing $C$ in (1).

## 5. The typical minimum

For the lower bound on the minimum, apply Markov to the upper count in (1) at $E=A(\log\log V/\log V)^{2/3}$. For fixed $A>0$,
$$
              E^{-3/2}\log(1/E)
                   =\big((2/3)A^{-3/2}+o(1)\big)\log V.
$$
A sufficiently small $A$ gives failure probability tending to zero even after multiplication by $4V$. For the opposite inequality take $A$ sufficiently large that the individual cube probability in §4 is at least $V^{-1/2}$. At least $c V/r^3$ cubes are available. Their failed tests have joint probability at most $(1-V^{-1/2})^{\lfloor cV/r^3\rfloor}$ by successive conditioning, since the cube lower bound is uniform given the outside. This proves (2). The same bounds are valid with spatially dependent coefficients in the stated ranges.

To check inverse moments of order $p>0$, integrate the upper bound in (1) against $p E^{-p-1}dE$. For $E\ge V^{-2/3}$ the infinite-volume majorant $e^{-c E^{-3/2}\log(1/E)}$ is integrable with this weight near zero. Below $V^{-2/3}$ use $E^{cV}$ and take $N$ large enough that $cV>p+1$. The contribution from $E\ge E_0$ is bounded by $E_0^{-p}$. In particular a large operator norm of the inverse and a bounded normalized trace of its powers are compatible here.


[The Lean file](UnifiedTheory/Audit/WilsonFlatPaths.lean) and [axiom check](scripts/CheckWilsonFlatPaths.lean) cover 24 finite estimates shared by the four notes on paths, island boundaries, low modes and directional marks. The probability, geometry and spectral arguments remain analytic.
