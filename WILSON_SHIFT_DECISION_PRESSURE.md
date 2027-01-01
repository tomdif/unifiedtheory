# A shift decision on two sparse unpinned strips

28 December 2026 · Conditional proof for review · [One-translation test](WILSON_CYCLIC_SHIFT_CRITERION.md) · [Complete-slice approximation V17](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md) · [Label precision](WILSON_SLAB_PATCH_DISCRETIZATION.md)

## 1. The open probability estimate

Take the hypotheses of [the summable test (1)](WILSON_CYCLIC_SHIFT_CRITERION.md#1-a-single-three-dimensional-shift) and use
$$
 P=P_j=2^j P_0,\qquad k=\lceil(3/4)\log_2 j\rceil,\quad
 q=2^k,\qquad t=P/q^4,\qquad v=(P/q,P/q^2,P/q^3).
$$
Use a fixed admissible integer $P_0$ large enough for the reference conditions, so $t$ is an even integer and $v$ is integral for large $j$. The cube in **space** has side $P$. The time period lies between $P/(16j^3)$ and $P/j^3$. Use the same Wilson coefficient on this auxiliary rectangle as throughout the comparison.

Assume the sampling history, aligned spatial translation invariance of its joint law and the local posterior estimates V14 and V17 on these rectangles with the fixed level-zero calendar. On the actual level-zero output $Y$ read only the two complete strips of radius $r=C_A\log(2P)$ about times $0,t/2$. Include all links based there and enlarge by one layer if needed. Write $U,V$ for the two records. They can be the true continuous records or the finite labels in §3.

Choose a fair independent bit $B$. Present the pair
$$
                         (U,\tau_{Bv}V)
$$
where $\tau$ translates a record in space. A sufficient **open** bound for a positive selected physical gap is, for any fixed finite $A>0$ and sufficiently large $C_A$,
$$
   \boxed{\quad
        \inf_{\widehat B}\Pr(\widehat B(U,\tau_{Bv}V)\ne B)
                                      \ \ge P^{-A} .\quad}         \tag{1}
$$
Use every sufficiently large $j$, with the error bound in the upper mesh limit at each $j$ on the common extraction. Equivalently it suffices to achieve (1) up to a fixed positive factor on a subsequence of meshes for each such $j$. The infimum is over all measurable decisions. No pin or modified action is used.

This is one number per scale. If $\pi$ is the true finite probability table of the two strip label lists, the optimal error is exactly
$$
  e(\pi)=\frac12\sum_{u,w}\min\{\pi(u,w),\pi(u,\tau_{-v}w)\}.
$$
The two scenarios have the same single-strip marginals. Global dependence invariant under separate spatial shifts is invisible to the experiment. Even success probability tending to one is consistent with (1). The estimate excludes success with error smaller than the prescribed inverse power.

## 2. From complete cuts to strips

Let $\mu$ be the joint law of the two opposite complete **fine** spatial cuts. Let $\mu'$ shift just the second by the fine representative of $v$. The density of $\mu$ is $K_{s/2}^2/z(s)$ where $s$ is the temporal period in ticks. The positive kernel gives the exact identity
$$
      \chi_j=\int\sqrt{d\mu\,d\mu'}
                     \ge 1-\|\mu-\mu'\|_{\rm TV}.                   \tag{2}
$$
Indeed the integral is the normalized trace of the translated transfer by composition. The sign of the shift in this identity is immaterial. The right side is twice the optimal error for the fine experiment.

Let $\nu$ be the joint law of the **continuous** strips, and $\nu'$ its second-strip shift. There are two separate channels $K_1,K_2$ reading those strips, with $K=K_1\otimes K_2$, such that
$$
 \|\mu-\nu K\|_{\rm TV},\quad
       \|\mu'-\nu' K\|_{\rm TV}\ \le\ \epsilon,\qquad
                              \epsilon\le P^{-A-2} .                \tag{3}
$$
A common pair of channels is essential. Here are details.

Apply V14 backwards as in V17 to the two cuts, with a buffer a small multiple of $r$ at level zero. The inputs at each step lie in whole spatial strips, and the enlarged radii sum to at most $r$. At that step the available separation is at least $t/2-2r$ in physical units. The large $P$ assumption gives room for all projection halos. The count of sites at resolution $D_i$ is bounded by $C(P D_i)^4$ since no period exceeds $P$. The same summation as in [the fixed-level argument §2](WILSON_FIXED_LEVEL_HEAT.md#2-from-inputs-to-fine-cuts) gives an error at most $C(1+P)^4 e^{-c r}$ after reducing $c$ if needed. Increase $C_A$ to make it at most $\epsilon/3$.

Keep the two true strip inputs in this joint comparison. At each replacement the joint TV estimate with its immediate coarser input is unchanged on retaining the earlier history by the Markov property. Thus we have first approximated the true joint law of the two strip inputs and two cut outputs. By marginalization, replacing either separate channel by the true conditional law of its own cut given its own strip costs at most $\epsilon/3$ on average. This proves the first half of (3) with those true channels. Since the **joint history law** is invariant under the aligned spatial translation, the true conditional kernel for the second strip is equivariant almost surely. One may average over this finite cyclic group to choose an equivariant version. Shifting this strip and its cut now gives the second half of (3). This reasoning never assumes equivariance of a sampler implemented by an ordered list of updates.

Consequently by contraction of TV under $K$,
$$
         \chi_j\ge 1-\|\nu-\nu'\|_{\rm TV}-2\epsilon
                     =2e(\nu)-2\epsilon .                          \tag{4}
$$
Here $e$ denotes the optimal error. A direct version on the fine cuts only needs (2), with no posterior input. For (1) in the continuous version we get $\ell_j\le A\log P+O(1)$. Since $q^4\ge j^3$, the sum in [the cyclic shift criterion (1)](WILSON_CYCLIC_SHIFT_CRITERION.md#1-a-single-three-dimensional-shift) is finite.

## 3. Finite labels

Use the same partition on translates of each link. There are $p=O_A(P^3\log P)$ recorded links. By the fixed last-noise score bound of [the discretization argument §3](WILSON_SLAB_PATCH_DISCRETIZATION.md#3-uniformity-with-respect-to-refinement), require per-link cell diameter $d$ with $C b_1 p d\le\log 2$, where $b_1$ is fixed by the calendar. Discard Haar-null cells. This permits inverse-polynomial precision. On each product cell the actual strip density with respect to product Haar is within a factor two of its cell average. This holds also after the shift because it permutes the link coordinates and their partitions.

The law with the cell-averaged density is obtained by redrawing each link independently from Haar within its label. The same kernel regenerates the shifted label table. Its decision error equals the label error by direct integration of the minimum on each cell. Applying the factor-two lower bound to both of the actual densities gives $e(\nu)\ge e(\pi)/2$. Thus (4) still gives $\ell_j\le A\log P+O(1)$ from the label version of (1).

The label table can be extremely large. No lower bound of type (1) on the actual Wilson law follows from the local halo and score estimates. They justify the reduction, including its quantitative tolerances.
