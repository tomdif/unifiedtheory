# Short holonomies along long segments in the joined chart

29 December 2026 · Proof for review · [Chart](WILSON_CHART_ASSEMBLY.md) · [Link tests](WILSON_LONG_PATCH_MOMENTS.md)

## 1. Result

Use the [large-chart scales (1)](WILSON_CHART_ASSEMBLY.md#1-size-and-assertion), $B=\sqrt b$, $g=1/B$, $\ell=\log(2B)$, $s=\lfloor B^{1-\delta/4}\rfloor$, $M=1+\lceil(L-1)/s\rceil$. Work with a deterministic word of length $n\le C L$ along a bounded number of coordinate segments, with bounded shifts and bounded multiplicity in their fixed-width tubes. Allow negative occurrences and normalized noiseless midpoint factors as in [the short path calculation](WILSON_QUIET_PATHS.md#1-product-estimate). All links involved are in the chart. We consider the product $U(\mathcal P)$ in the representative. For closed words this gives a gauge-invariant statement about the original field. We obtain
$$
 \boxed{\displaystyle
       U(\mathcal P)-1=O_{p,\ell}\!\left(
                       g\begin{cases}
                          \sqrt n,&1\le n\le s,\\
                          n/\sqrt s,&s\le n\le C L.
                        \end{cases}\right)}                         \tag{1}
$$
Here and below $O_{p,\ell}$ permits fixed logarithmic powers in each fixed moment. For $n\asymp L$ the bound is at most $C_p\ell^C B^{-7\delta/8}$ in (1) of the chart setting. The result also holds for adjoint rotations. In particular for a closed word of ordinary links of length $n\ge s$,
$$
     0\le\mathbb E(1-\operatorname{Re}U(\mathcal P))
                      \le C\ell^C\,n^2/(b s).
$$
Use the unit chord identity. This controls departures from identity on these lengths. It gives no lower bound on an asymptotic string tension.

## 2. Linear sums on a small cube

First take one original local cube $Q$ of side $12s+1$ and any bounded deterministic multipliers $v_l$ on $N\le C s$ links in the indicated tubes. Multiple occurrences have bounded multiplicity. Then for its Coulomb section
$$
                      \sum_l v_l a_l^Q=O_{p,\ell}(\sqrt N).          \tag{2}
$$
The links may reach its walls. Use [the wall formula (3)](WILSON_SMOOTHED_PATCH_BOUNDS.md#2-adjoints-for-potentials-up-to-the-walls), now with its estimates (1) proved. Every individual log entry is an adjoint plus $O_{p,\ell}(1/s)$, and its velocity at $e$ has bound $C_p K_2(l,e)$ in any fixed moment by §3 there since $gs$ is small.

Insert the adjoint on the first factor of an even moment of one component of the sum. The residual costs $C_p\ell^C N/s$. The differentiated partner has total coefficient bounded by
$$
 C_p\ell^C\sum_{l,k\ {\rm tested}}\sum_e K_2(l,e)
       \big(K_4(k,e)+g K_3(k,e)+g K_3(o,e)\big)
                         \le C'_p\ell^{C'}(N+gN^2).
$$
Indeed use $K_2*K_4\le C\ell K_2$ and bounded $K_2*K_3$. The $K_2$ kernel over a finite number of lines of bounded thickness has bounded absolute sum about any fixed center. The derivative of the small log vanishes outside its domain. All coefficients in these estimates can be put in the required higher moment before summing by Hölder. The moment inequality proves (2) because $N\le C s\le C/g$.

## 3. Transfer and multiplication

For a contiguous part of the word of length $n'\le s$ the first-order linear sum in the large chart has norm $O_{p,\ell}(\sqrt{n'})$. Indeed all its occurrences lie in a box of side $O(s)$ with the same bounded tube multiplicity, so choose a bounded number of the local active cubes. Use the log comparison of [§2 of the large-frame tests](WILSON_LONG_PATCH_MOMENTS.md#2-the-two-estimates-involving-links) on each deterministic piece. The absolute cost in the linear sum is $O_{p,\ell}(n' B^\epsilon M/s)$ by the variation and remaining mismatch of the relative gauges. This is bounded by $C_p\ell^C\sqrt{n'}$ since
$$
              B^\epsilon M/\sqrt s\le C B^{-5\delta/8+\epsilon}.
$$
The main terms use (2), factoring out a constant rotation per piece. The same holds for the half coefficients of the alternatives in a midpoint. For a word described by straight segments this argument applies after dividing at the finitely many segment breaks if needed.

For $n\le s$, write the individual factors in the large representative as $Q_j=1+g b_j+R_j$, where $b_j$ is the linear combination of its local logs, $\|R_j\|_p\le C_p g^2$ and $\|Q_j-1\|_p\le C_p g$. This follows from a local Taylor expansion, including the smooth midpoint normalization. Set $P_k=Q_1\cdots Q_k$ and $A_k=\sum_{j=1}^k b_j$. With $P_0=1$ one has the exact ordered identities
$$
  P_n-1=g\sum_{j=1}^n P_{j-1}b_j+\sum_{j=1}^n P_{j-1}R_j,\quad
  \sum_{j=1}^n P_{j-1}b_j=P_{n-1}A_n-\sum_{j<n}(P_j-P_{j-1})A_j.
$$
They use no commutation of quaternion factors. By the linear bound on $A_j$ the total cost is $O_{p,\ell}(g\sqrt n+g^2 n^{3/2}+g^2 n)=O_{p,\ell}(g\sqrt n)$ since $gn\le C$. For $n\ge s$ cut into at most $1+n/s$ consecutive blocks and telescope the unit products to obtain (1). On exceptional events use a bounded convention and the negligible probabilities. This proof gives uniform estimates for deterministic words in the specified class, without a simultaneous supremum over random paths.

