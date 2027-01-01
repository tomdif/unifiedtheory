# A volume of invariant levels from a light vacuum signal

26 December 2026 · Proof for review under the reference and interpolation hypotheses · [Open-row estimates](WILSON_STATIONARY_ISOLATION.md) · [Earlier cube test](WILSON_INVARIANT_CUBE_TEST.md) · [Thermal count](WILSON_PROJECTED_PRESSURE_DENSITY.md#4-the-count-consequence)

## 1. Counting in the trivial representation

Use the finite-spacing Perron vacuum on the periodic spatial cube of side $P$, with the assumptions of the first link. Use logarithmic energies $E_i$ in physical units relative to this vacuum. Write $\mathcal V$ for invariance under **all** spatial translations, the full cubic group and the eight electric flips on the physical gauge-invariant space. Let $N_{\mathcal V}(a)$ count these states strictly below $a$, with multiplicities and including the vacuum. The time direction is infinite at each mesh. Take the mesh limit at each $P$ before sending $P$ to infinity.

Suppose a real bounded local positive-time reading sees strictly positive spectral weight at $0<E<m$ along such an extraction, with supports in a fixed physical box. Then, for every fixed **even** $n\ge2$ and $v>m$,
$$
 \boxed{\displaystyle
           \liminf_D N_{\mathcal V}(nv)\ \ge\ c_{n,v} P^{3(n-1)}}
                                                                    \tag{1}
$$
for all sufficiently large $P$ on the extraction, with $c_{n,v}>0$. A signal means a positive lower bound in a closed band inside the displayed interval, allowing a smaller band margin along a subsequence. In particular the case $n=2$ implies the following test.

**If the invariant count below $G$ is subextensive, every such limiting local measure has no positive energy below $G/2$.** Here subextensive means that $\limsup_D N_{\mathcal V}(G)=o(P^3)$ on the spatial sequence in use. This includes a fixed number of exceptional levels. There is no gap hypothesis on any nontrivial representation. For general fixed even $n$, the sufficient count bound is $o(P^{3(n-1)})$ and the guaranteed threshold is $G/n$. All the tests use the fully invariant states of the **original** transfer.

In comparison to a single momentum count, the proof projects the products directly onto $\mathcal V$. It uses sparsity of the possible alignments of two tuples to pay for that projection only once. In particular no factor two for taking an absolute value of a state is needed. The result makes no identification of the Perron limit with the periodic four-cube limit.

## 2. A family of product vectors

Choose $q=12(n+1)$ and replace the reading $F$, rescaled to modulus at most one, by
$$
                 G=2^{-q}(1-U_0^2)^qF .
$$
All translations in that difference are in physical time. On the vacuum spectral measure it inserts $2^{-2q}(1-e^{-2E})^{2q}$, so the signal survives. We may take $F$ locally gauge invariant by gauge averaging within its support. Insertions strictly in positive time with free padding have the same reflected pairings after this average by independent gauge integration. Moving a boundary insertion one tick inward costs a factor tending to one at bounded energies. On any fixed local support a center seam can be moved away by gauge transformation. The same holds simultaneously for any fixed number of such supports at large $P$, since their projections on each circle miss a common cut. Thus the electric flips act trivially on the padded product vectors below. Complex readings reduce to real and imaginary parts by the spectral projection norm inequality.

Put $V=P^3$ and $\Lambda=(\mathbb Z/P\mathbb Z)^3$ for the group of **whole physical unit** translations. Use $N=V^n$ ordered tuples $\mathbf x\in\Lambda^n$. The full spatial shift group $H$ includes all $(PD)^3$ mesh translations. For the insertion $A_{\mathbf x}$ of $\prod_i \tau_{x_i} G$ in one common padded slab, set $w_{\mathbf x}=A_{\mathbf x}\Omega$ and let $\Pi$ project onto $\mathcal V$. The orientation convention is the one in which $\langle w_{\mathbf x}, Q^{tD}w_{\mathbf y}\rangle$ is the reflected pairing with delay $t$. Write $w=A\Omega$ for just one $G$.

Use the maximum metric on the period-$P$ spatial torus, and $R=P^{1/6}$. Call a tuple good if it satisfies both requirements below.

* Distinct entries have distance greater than $10R$, with repeated entries excluded.
* For a signed permutation matrix $g$ and a permutation $\sigma$ of the $n$ indices, require
$$
 \max_{i}\|(x_i-x_1)-g(x_{\sigma(i)}-x_{\sigma(1)})\|_\infty>4R
                                                                    \tag{2}
$$
unless $(g,\sigma)=(I,\mathrm{id})$ or, for $n=2$, $(g,\sigma)=(-I,(12))$.

The fraction discarded is $O_n(R/P)$. Indeed any nonexceptional system in (2) has at least one nonzero integer linear form on these coordinates. To be identically zero the unordered pair of variables in every difference must be preserved, forcing identity for $n\ge3$ and just the two exceptions for $n=2$. Fix all variables except one with a nonzero coefficient. A congruence within $4R$ has at most $C R$ choices of that coordinate, since the coefficient has modulus at most two. This also covers the separation condition by a union bound. There is no divisibility restriction on $P$.

Use good tuples for the Gram matrices
$$
 B_t(\mathbf x,\mathbf y)=
   \langle w_{\mathbf x}, Q^{tD}\Pi w_{\mathbf y}\rangle
  =\frac1{48}\sum_g\frac1{|H|}\sum_{h\in H}
          \langle w_{\mathbf x}, Q^{tD}U(h)U(g)w_{\mathbf y}\rangle .
                                                                    \tag{3}
$$
Here $U(g)$ also acts on the orientations of the individual marks. The matrices are positive semidefinite. Only fixed nonnegative integer delays are needed, including zero.

## 3. The diagonal sum after projection

For each fixed $t$ we claim that
$$
 \liminf_D\operatorname{tr} B_t\ \ge\
            (c_n e^{-tnm}-o_{P;t}(1))\,N/V,                         \tag{4}
$$
with $c_n>0$ independent of $t$. Consider the $2n$ spatial centers $x_i$ and $h+g x_i$ in a diagonal entry. If every center has a neighbor within $R$, the two internally separated sets must be matched bijectively within $R$. By (2) either $g=I$ with $\|h\|\le R$ or $n=2$, $g=-I$ with $\|h-x_1-x_2\|\le R$. All other entries of the shift sum have an isolated mark. By [the open-row bound (2)](WILSON_STATIONARY_ISOLATION.md#1-a-bound-for-one-distant-insertion) their total contribution after averaging, per tuple, has modulus at most $C_{n,t}R^{-q}=o(V^{-1})$ in mesh upper limit. The times of the two lists span a bounded interval at each fixed delay.

For $g=I$ and $\|h\|\le R$ restore the bad tuples temporarily. The change in the normalized average per tuple is at most
$$
                  C_n(R/P)(R^3/V)=o(V^{-1})                         \tag{5}
$$
because $R^4/P\to0$. In the full average over ordered tuples the expectation is
$$
 \mathbb E_\Omega
 \left[\left(\frac1V\sum_{x\in\Lambda}
             (\tau_x\theta G)(\tau_{x+h}U_0^tG)\right)^n\right]
          \ \ge\ \langle w,Q^{tD}U(h)w\rangle^n .                  \tag{6}
$$
The stationary path law is positive, the variables are real and $n$ is even. The spatial average of the right side over the fixed small cube of shifts in [the resolution estimate (5)](WILSON_STATIONARY_ISOLATION.md#4-a-spatial-resolution-independent-of-the-eventual-delay) gives at least $c_n V^{-1}e^{-tnm}$ in mesh lower limit. The other shifts in the radius $R$ region contribute nonnegatively to the restored average.

For the second exception change variables to $h'=h-x_1-x_2$, separately for each tuple. The two displaced marks are now at $x_2+h',x_1+h'$ and both carry the reflected spatial orientation $-I$. Restore all tuples at the cost (5). The analog of (6) with spatial inversion on the second copy is an expectation of a real square for each $h'$. Its sign suffices, even for an inversion-odd reading. This proves (4), including the point group average.

## 4. Cost of aligning two different tuples

At delay zero we have
$$
 \limsup_D\operatorname{tr} B_0\le C_n N/V,\qquad
 \limsup_D\operatorname{tr}(B_0^2)\le C_n N/V .                    \tag{7}
$$
For a given pair of good tuples, point group element $g$ and permutation $\sigma$, write
$$
 l_\sigma(h)=\max_i\|x_i-h-g y_{\sigma(i)}\|_\infty,\quad
 a_\sigma=\max_i\|(x_i-x_1)-g(y_{\sigma(i)}-y_{\sigma(1)})\|_\infty .
$$
Among the $2n$ centers in the entry of (3), let $d$ be the largest distance of an individual center to its nearest other center. For $d<R$ there is a matching with $l_\sigma(h)\le d$ by separation within the two lists. Thus (2) of the isolation note bounds the absolute summand in (3), up to its uniform mesh-limit convention, by
$$
     C_n\left(R^{-q}+
               \sum_\sigma(1+l_\sigma(h))^{-q}\right).
$$
Since $l_\sigma(h)\ge a_\sigma/2$ and $l_\sigma(h)\ge\|x_1-h-g y_{\sigma(1)}\|_\infty$, use half the exponent on each. The normalized sum of the second decay over $h$ is at most $C_q/V$ by summability in three dimensions, uniformly in the mesh. Hence
$$
  |B_0(\mathbf x,\mathbf y)|\ \le\
      C_n\left(R^{-q}+\frac1V\sum_{g,\sigma}(1+a_\sigma)^{-q/2}\right)
                                                                    \tag{8}
$$
in mesh upper limit. Here $a_\sigma$ in a summand uses its $g$. This gives the diagonal bound. For each $\mathbf x,g,\sigma$ there are at most $V(2j+1)^{3(n-1)}$ tuples $\mathbf y$ with $a_\sigma\le j$, by choosing one anchoring point and then the $n-1$ offsets. Thus $\sum_{\mathbf y}(1+a_\sigma)^{-q}\le C_n V$. Squaring (8), using the fixed finite number of group elements and permutations, and summing gives $C_n(N^2R^{-2q}+N/V)$. Our choice $q=12(n+1)$ gives $N^2 R^{-2q}=o(N/V)$. This proves (7). Both (4) and (7) concern a matrix with **all** the translations averaged in its entries.

## 5. From the matrix to actual states

In (3) keep only final energies $E_i<nv$, and denote the result by $B_t^{<}$. In the positive order,
$$
          0\le B_t^{<}\le B_0,\qquad
          0\le B_t-B_t^{<}\le e^{-tnv}B_0 .
$$
Choose one fixed $t$ so large that $C_n e^{-tnv}<c_n e^{-tnm}/4$, using $v>m$ and $C_n$ from (7). Then take $P$ large as required by (4). The retained trace is bounded below by a positive constant times $N/V$ and the trace of its square is bounded above by another constant times $N/V$ in the indicated limits. At every mesh,
$$
        N_{\mathcal V}(nv)\ge \operatorname{rank} B_t^{<}
                    \ge\frac{(\operatorname{tr} B_t^{<})^2}
                             {\operatorname{tr}((B_t^{<})^2)} .
$$
This proves (1). No gap or symmetry assumption on the species seen by the original reading was used. The positive local threshold concerns the spectral support above **all** zero energy. It supplies a Hilbert-space gap if such local vectors are dense in a limiting reconstruction, with vacuum selection and nontriviality separate requirements.

## 6. A clock version

On each spatial sequence of the theorem let $R_P\ge1$ be integral with $R_P=o(P^{3(n-1)})$. At clock $T=P^5$ compute $L_{R_P}$ as in [the elementary test (3)](WILSON_INVARIANT_CUBE_TEST.md#3-a-finite-test-using-projected-partition-functions). Its bounds (5) apply unchanged because $\log(R_P+1)=O_n(\log P)$. If
$$
                  \liminf_{\rm ordered} -T^{-1}\log L_{R_P}\ge G
$$
then for every $G'<G$ the invariant count below $G'$ is eventually at most $R_P$ in the ordered limits. Therefore every positive energy of the **stationary vacuum measurements** is at least $G/n$. The clock here is used to test the count on the spatial box. The measurements remain in the actual Perron state. A Wilson estimate on the displayed elementary ratio, or on the count in §1, remains necessary for this route.


## Finite checks

The [independent replay](scripts/wilson_orbit_ranks.py) and [record](data/wilson_orbit_ranks.json) include 108 finite positive chains for the slab bounds, 2,184 Fourier masks in thermal return tests, 41,856 tests of the exceptional alignment systems, 7,278 checks of the swapped-center formula, 1,800 placements with seams and four direct counts of projected Walsh products on spatial cubes. The [Lean file](UnifiedTheory/Audit/WilsonOrbitRanks.lean) and [axiom check](scripts/CheckWilsonOrbitRanks.lean) cover 18 scalar and finite-sum deductions. The tests do not establish the Wilson interpolation estimates, the count hypothesis, or a continuum gap.
