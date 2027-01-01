# Open Wilson charts up to a stretched exponential distance

29 December 2026 · Proposed proof for review · [Bounded tail estimate](WILSON_BOUNDED_CURL_TAILS.md) · [Price application](WILSON_STRETCHED_PRICE_PREDICTION.md)

## 1. Statement and schedule

Use a periodic Gibbs state on $\mathbb Z^4$ for four-dimensional isotropic $SU(2)$ Wilson as in [the polynomial chart result](WILSON_POLYNOMIAL_WILSON_CHARTS.md#1-claim). Write
$$
 B=\sqrt b,\quad g=B^{-1},\qquad \delta=10^{-5},\quad t_B=B^\delta,
 \quad S=\exp(t_B),\quad N=\lceil B^{4\delta}\rceil,\quad \xi=1/128.
$$
For sufficiently large $B$ we claim that on any open cube of side $2\le L\le S^{3/2}$ a rooted Coulomb section with scaled logs $a$ and canonical primitive exists with
$$
 \boxed{\displaystyle
    \mathbb P\!\left(\text{failure of }\
      \|a\|_\infty+\|T_{\rm op}^*a\|_\infty\le B^{\xi/2}
      \text{ in a rooted section}\right)\le e^{-t_B^3/4}.}           \tag{1}
$$
Also for $r=2^s\ge1$ and faces with at least a sufficiently large fixed multiple of $r$ in margin, the chart with smooth cutoff satisfies
$$
 \boxed{\displaystyle
  \mathbb P\{ r^2|(d M_s a)_f|\ge z\}
        \le C e^{-c z^{2/3}}+ e^{-t_B^3/6},
                     \qquad 1\le z\le B^{1/5}.}                      \tag{2}
$$
One may take cutoffs equal to one under the bound of (1), supported where both sup norms are at most $B^{1/10}$ and zero off the chart. All fixed moments of the normalized curl are bounded uniformly. On these cutoffs $r^2|d M_s a|$ is deterministically at most $C B^{1/10}$ by the absolute second difference sum of $M_s$ applied to the primitive. Thus the whole tail needed for the moment estimate is covered.

Take $L_0=256$, $L_j=L_0 B^{j\xi}$ and stop at the first $J$ with $L_J\ge S^{3/2}$. For $0\le j\le J$ write $p_j$ for the supremum of the failure probability in (1) over sides through $L_j$, positions and periodic states at this fixed coupling. We prove with absolute constants independent of $j$ that
$$
          p_0\le e^{-t_B^3},\qquad
          p_{j+1}\le e^{C t_B}p_j+e^{-t_B^3/3}.                      \tag{3}
$$
Since $J\le C t_B/\log B$ for large $B$, the total possible amplification has logarithm at most $C' t_B^2$, and (3) proves (1). The starting bound follows by [the fixed-size chart argument](WILSON_EXTENDING_THE_CHARTS.md#1-statement-and-initial-size). In detail it suffices for all plaquette chords on a bounded cube to be at most $c g B^{\xi/2}$ with a sufficiently small constant. The one-face exponential bound from [the mirror doubling inequality](WILSON_BULK_COVARIANCE.md#2-moments-the-local-limit-and-a-uniform-lower-comparison) gives exceptional probability $C B^C e^{-c' B^\xi}$ for the finitely many faces. Here even a polynomial bound on the exponential moment suffices, by the elementary bounded-box argument cited above. Since $\xi>3\delta$ this gives the first inequality.

## 2. Rough cube and supports

To bound $p_{j+1}$ take a target cube of side at most $L_{j+1}$. Form a working cube about it with side
$$
                      L\asymp C_1(N+1)^2 H,\qquad H=L_j B^{5\xi}.
$$
The fixed $C_1$ supplies the margins in [the growing-order iteration](WILSON_UNIFORM_JOINT_ITERATION.md#1-setup), as well as room for the deterministic recovery and reflection neighborhoods. The bound on the range is $C(N+1)H$ per matrix by [the order estimate (1)](WILSON_QUANTITATIVE_JOINT_FLOW.md#1-quantitative-claim), so the stated power suffices. Since $j<J$, $L\le S^3$ for sufficiently large $B$, uniformly in $j$. We will use $\log(2L)\le C t_B$ throughout.

In [the coarse joining construction](WILSON_COARSE_FRAMES.md#1-cover-and-inputs) choose the local length $s_0=\lfloor L_j/16\rfloor$. Its cubes fit under $L_j$. The number of coarse centers per axis is $M\le C B^{5\xi+8\delta}$. Except with probability at most $C M^4 p_j$, all local sections have unscaled size at most $g B^{\xi/2}$. The required $M^2\log^3(2L) g B^{\xi/2}$ tends to zero uniformly. By [the final joining bounds](WILSON_COARSE_FRAMES.md#4-consequence), the working scaled norms sum to at most
$$
       C M^2\log^2(2L) B^{\xi/2}\le B^{11\xi},
            \qquad 10\xi+18\delta+\xi/2<11\xi .                      \tag{4}
$$
Use a smooth working cutoff $\chi$ equal to one under (4) and supported where each norm is at most $B^{23\xi/2}$. These choices are within the range of the growing-order estimate since $23\xi/2<1/10$. For example use the product of one-dimensional cutoffs in the squared entries of the norms at each site with these inner and outer thresholds. The uniqueness and local differential follow from the [primitive argument](WILSON_PRIMITIVE_GAUGE.md#2-uniqueness-without-diameter-times-the-link-norm) and the [chart inverse](WILSON_LARGE_FRAME_DERIVATIVE.md#2-inverse-kernels) since $g B^{1/10}\log(2L)\to0$. Only differentiation in the linear chart variables is needed. We have $q=\mathbb P(\chi<1)\le C M^4 p_j$.

## 3. Tail on the working chart

For $r\le C_2 L_{j+1}$ with any of the required fixed $C_2$ we have
$$
              B^{23\xi/2}(r/H)^3\le C B^{-\xi/2}.
$$
Hence [the bounded oscillation tail (1)](WILSON_BOUNDED_CURL_TAILS.md) applies on $\chi=1$ for every required displacement of size $O(r)$. For the six-vector use the [local readings (3)](WILSON_COLOR_GRAM_REFLECTION.md#3-a-wilson-reading-with-the-required-symmetry) about one vertex and all its reflected locations. Each has its own cube of a fixed sufficiently large multiple of $r$ and its own symmetric cutoff. By [restriction of the working chart](WILSON_SMOOTH_CURL_COMPARISON.md#3-obtaining-all-smaller-charts-from-a-large-chart), on $\chi=1$ the local charts have scaled sizes at most $C\log^2(2L) B^{23\xi/2}\le B^{12\xi}$. Choose the local cutoffs equal to one up to this latter bound and supported by $B^{1/10}$ for each norm. We use the uniqueness of the section to make the reading a function of the local cube alone.

The [two-frame estimate](WILSON_SMOOTH_CURL_COMPARISON.md#1-estimate) changes each vector to the working frame up to a common rotation with error at most $C B^{-1+24\xi}$. As in the polynomial argument the rotation can use the central vertex for all four incident faces in all orientations. Thus the alignment errors in [the bounded Gram argument](WILSON_REFLECTED_SHELL_TAILS.md#1-an-estimate-with-an-additive-exceptional-probability) have tails bounded for $1\le z\le B^{1/5}$ by
$$
          C e^{-c z^2} + C e^{-t_B^3/2} + e^{C t_B}p_j .
$$
Use the working oscillations for a fixed number of components, enlarging constants at bounded $z$, and charge the entire complement $\chi<1$. Apply the Gram argument and transfer back to the working frame, removing the incident averages by the bounded oscillation tail once more. This yields
$$
 \mathbb P\big\{\chi=1,\ r^2|(d M_s a_{\rm work})_f|\ge z\big\}
    \le C e^{-c z^{2/3}}+C e^{-t_B^3/2}+e^{C t_B}p_j                 \tag{5}
$$
for $r=2^s\le C_2 L_{j+1}$, $1\le z\le B^{1/5}$ in the needed interior. Constants are uniform since the reflection geometry uses a fixed multiple of $r$, independent of $N$. The larger margins involving $N$ belong only to the common working cube.

## 4. Return to the target cube

Use (5) with $z=E=B^{\xi/4}$ for the dyadic lengths through the next dyadic above the target side and all required faces of its enlarged collar. There are at most $e^{C t_B}$ such tests. In particular $\xi/6>3\delta$, so $e^{-c E^{2/3}}$ absorbs that count and still gives an error smaller than $e^{-t_B^3}$. On the joint event apply [the primitive recovery bound (2)](WILSON_RECOVERING_PRIMITIVES.md#1-statement) with $A$ at most $2 B^{23\xi/2}$ and $E$ as above. Its smallness conditions hold, including $g\log^{10}(2L)(E+g A^2)\to0$. Its output cost is bounded by
$$
            C\log^6(2L)(B^{\xi/4}+4 B^{-1+23\xi})\le B^{\xi/2}
$$
since $6\delta<\xi/4$. Charging also $\chi<1$ proves the second inequality of (3). All lower thresholds on $B$ used here are independent of the step. This proves (1).

To obtain (2), compare the reading on a target to (5) on the common event that both charts exist with their stated bounds. The transition estimate applies at the indicated margins and changes a norm by $o(1)$ uniformly. Use (3)–(5) with $p_j\le e^{-t_B^3/4}$ and charge both complements. The bound holds also for bounded target sides by applying the first enlargement step to such a cube. This gives (2) with room in the exceptional exponent. As in the polynomial proof all statements concern a periodic infinite-volume Gibbs state. No assumption on a mass gap at the initial or enlarged sizes was needed.

