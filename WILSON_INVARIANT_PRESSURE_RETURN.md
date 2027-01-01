# A pressure return with direct tests only in the invariant sector

28 December 2026 · Conditional theorem for review · [Cylinder](WILSON_STATIONARY_CYLINDER_INFORMATION.md) · [Adaptive clocks](WILSON_ADAPTIVE_FOLDED_CLOCKS.md) · [Thermal rows](WILSON_THERMAL_ROW_CONCENTRATION.md) · [Cluster criterion](WILSON_INVARIANT_CLUSTER_CRITERION.md)

## 1. Inputs and list

Use the [rectangular Wilson setup](WILSON_INVARIANT_TUBES.md#1-statement) with ordinary compact pressure bounds at every fixed positive ratio, common coefficient at each mesh, positive transfers, symmetries and compatible momentum markings. Assume the uniform hypotheses of [the single-cube repair](WILSON_SIMULTANEOUS_CUBE_REPAIR.md#1-statement-and-inputs) on the actual periodic cube of physical side $r\in16\mathbb N$, $64\le r\le Q^2$, with the same fine coefficient and $D_N$ ticks per physical unit. All gap tests below are on the [compatible rounded meshes](WILSON_INVARIANT_TUBES.md#2-lattice-projections-and-the-complex-variable). Use $Q$ sufficiently large for the uniform data, $c_*>0$ sufficiently small, and
$$
 P=1+Y(1/8;1,1,1)\le c_* Q^4/(1+\log Q)^5,\quad
 R=2^{2\lceil32\log_2 Q\rceil},\quad S=R^4,\quad B=4S.
$$
Units are the width $r$ for lengths and its inverse for energies. Write $G_I$ as in [the recursion](WILSON_ADAPTIVE_FOLDED_CLOCKS.md#1-a-finite-recursion). Test $G_I(s)\ge Q$ at the union of

1. $s=1$ and [the invariant grid](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) through $11B$ with a sufficiently small fixed $\beta$, for example $\beta=10^{-7}$ or smaller,
2. $s=2t$ for all powers of two $4R\le t\le 2^{\lceil QB\rceil}$,
3. $s=2S+i(2S/N_3)$ for $0\le i\le N_3$, where $N_3=2^{\lfloor\log_2(2QS/8192)\rfloor}$.

There are $O(QB)$ tests, with exponential maximum aspect. The bound at 1 is used only in the cluster step. The invariant sector contains just the states of electric character zero and momentum zero even under the three coordinate site reflections and exchange of $u,v$, omitting one Perron state for the gap. In particular no estimate is tested on the entire zero-momentum sector.

## 2. Two applications with large log errors

Use the [stationary reflection bound](WILSON_STATIONARY_REFLECTION_FLOOR.md#3-changing-the-clock-and-the-tick-counts). For $t\ge\max(2l,s)$ the neutral $K$ there in the convention of the clock recursion satisfies
$$
       |\log K(t,s)-t h(s)|
          \le C[1+r^4+P(l+\log s)+s h(l/2)]^{1.03}.               \tag{1}
$$
For the upper bound drop the projection and the reflection and use the ordinary trace at clock $s$. The lower bound uses the actual history inputs only on the single cube. The same lower bound holds without the neutral projection. For each $Q$ all shapes are fixed before taking mesh limits. All uses of the recursion require only finite simultaneous extractions.

First use $U=R,\ l=\sqrt R$ and $N=2^{\lfloor 0.30\log_2 R\rfloor}$ in the [clock recursion](WILSON_ADAPTIVE_FOLDED_CLOCKS.md). Take $t_-=4R,\ t_+=2^{\lceil R^{0.26}\rceil}$. Since $s h(s)\le P/4$, the bracket in (1) on $[R,2R]$ is $O(R^{1/8}+R^{1/16+1/2})$. Thus $L=R^{0.61}$ suffices. We have $\Delta\ge R^{0.70}$, $t_-d_0\le P$ and $h(2t)\le P/(8t)$. These give both starting conditions. The last-drop bound, with $N\ge R^{0.30}/2$, yields
$$
                       h(2R)\le e^{-R^{0.24}}.                     \tag{2}
$$

Now take $U=S,\ l=4R$ and $N=2^{\lfloor0.60\log_2 S\rfloor}$ with $t_-=4S,\ t_+=2^{\lceil S^{0.56}\rceil}$. For $S\le s\le4S$ we have $s h(l/2)\le4S e^{-R^{0.24}}$. The remaining bracket is $O(S^{1/32}+S^{1/64+1/4})$. Thus (1) holds with $L=S^{0.32}$, including the unprojected lower estimate. Again $\Delta\ge S^{0.40}$ and $t_-d_0\le P$. The same recursion gives
$$
                       h(2S)\le e^{-S^{0.55}}.                     \tag{3}
$$
The gain in (2) paid for a shorter cylinder in comparison with this second spatial length. The gain in (3) allows the initial clock in the next calculation to be much longer than the scale set by its reflection loss.

## 3. Constant log error

Use $U=2S$, $N=N_3$, and powers of two from $t_-=2^{\lceil\sqrt S/\log 2\rceil}$ to $t_+=2^{\lceil QB\rceil}$. On the listed points of $[2S,4S]$, (1) with $l=4R$ provides the unprojected bound (4) of [thermal row concentration](WILSON_THERMAL_ROW_CONCENTRATION.md#2-making-the-log-error-constant) at $4\lceil e^{S^{0.40}}\rceil$. Also $Y(s;1,1,s)\le 2P+(P/2)\log(4S)\le S^{0.1}$. The tests in item 3 therefore yield $L=5$ for the recursion at every listed clock. Now $8192\le Q\Delta<16384$ and
$$
             t_- d_0\le2\exp(\sqrt S-S^{0.55})=o(1).
$$
The doubling list in item 2 includes every needed clock after doubling. Since $N_3\ge QB/32768$ the bound (3) of the recursion gives
$$
                  \boxed{B h(B)\le \exp(-10^{-6} Q B).}            \tag{4}
$$
Indeed the first decay exponent costs $(\log 2)N_3$ up to logarithmic losses, the second at least $(\log2)QB$ up to the same losses. The leading signs and exchange multiplicities in the time trace need not be separated to exponential precision.

## 4. Returning to the width

Use [the invariant determinant comparison](WILSON_INVARIANT_TUBES.md#3-a-bound-independent-of-the-denominator) and [the pressure part of the return](WILSON_ODD_FOLD_TUBES.md#4-returning-to-finite-aspect). In detail, use $g=\beta Q$, $M=1+16P/g^2$ and the [root-potential tolerance](WILSON_ROOT_POTENTIAL.md). At a crossing $s_c\in[1/4,B]$ the isolated real gap is at least $g$ over the next $10B$ by item 1. On $gB\le x\le2gB$ we have $h(s_c+x/g)/g\le e^{-gB/4}$ by (4) and monotonicity. The root estimate would force $g/8\le C\sqrt M(1+\log M)^{5/2}$, impossible for $c_*$ sufficiently small depending on $\beta$ and for large $Q$. Hence already at $1/4$ the pressure is below or at the tolerance. [Vacuum isolation](WILSON_VACUUM_TAIL.md) and the ordinary comparison then give
$$
         p_3(1/2,1,1)\le(32/9)h(1/2)\le e^{-c Q}                   \tag{5}
$$
for a fixed $c>0$. This step uses only the pressure conclusion of the earlier proof. The [multiplicity argument](WILSON_FINITE_MULTIPLICITY_RETURN.md) replaces its use of a separate all-parity gap. The input tests and a common Wilson trajectory satisfying all analytic requirements remain open.

