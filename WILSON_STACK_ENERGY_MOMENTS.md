# Exponential moments of scaled deviations on arbitrary cell lists

27 December 2026 · Proof for review · [Wilson Laplace inequality](WILSON_FACE_LAPLACE_ORDER.md) · [Reference matrix](WILSON_PATCHED_PRECISION.md) · [Fixed-range exchange](WILSON_FIXED_RANGE_EXCHANGE.md)

## 1. Keeping the spatial sum in the moment inequality

Use the full sampled [isotropic stack](WILSON_AVERAGED_STACK.md), with spacing ratio $N=2^J$, and any deterministic set $F$ of fixed free links. Put $I=F^c$ on the simultaneous section. Estimates include averaging over the actual data $D=(V,U_F)$. In particular, under that averaging one conditional copy is exactly a full original sample. Use the scaled principal logs $X$ at the canonical lift of $V$. Write $P$ for a polynomial in $N$ independent of the volume, of $b$ and of the chosen sets.

Index the original positive face prices and all the pin prices by $a$. Let
$$
          q_a=b(1-\operatorname{Re}U_f)\quad\text{or}\quad b p_h .
$$
By the [simultaneous Laplace estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound) and integration of the observations in reverse order there is an absolute $C$ such that, for arbitrary deterministic coefficients,
$$
       \mathbb E\exp\!\left(\sum_a \theta_a q_a\right)
           \le \exp\!\left(C\sum_a\theta_a\right),
                   \qquad 0\le\theta_a\le1/4.                        \tag{1}
$$
For the face part use $-\log(1-2u)\le4u$ on this interval. No separation of the marked prices is required.

The list of all $|X_e|$ and $\sqrt b |1-V_f|$ is dominated coordinatewise by $L(\sqrt{q_a})_a$ for a nonnegative **deterministic** matrix $L$ with absolute row and column sums bounded by a polynomial. Indeed use the [local chord comparisons](WILSON_PINNED_ENERGY.md#2-reference-and-local-comparison) and the link-to-lift version in [the marks proof](WILSON_UNRESTRICTED_MARKS.md#4-a-local-implication-in-free-coordinates). Each step uses a bounded number of incidences in either direction, hence $C^{2J+2}$ suffices up to an absolute factor. The log/chord conversion does not depend on the chart point. This is an inequality for arbitrary fields.

## 2. Fixing the range independently of the bare coefficient

We replace the degree proportional to $\log b$ in [the change of variables (3)](WILSON_PATCHED_PRECISION.md#3-a-strictly-local-forward-map). Use the same positive matrix $B$, with eligible prices and exceptional diagonals, for any realized output, and the same principal submatrix $B_I$. Let $M\ge M_0$ be a sufficiently large polynomial in $N$, initially dominating the spectral bounds in (2) there, their reciprocals, the per-site counts, fixed interaction radii and $\eta^{-1}$ in its eligibility test. We choose $M$ before $b$. Take
$$
   D_0\in[\|B_I\|_{\rm op},M]\ \text{a deterministic spectral bound},
   \quad m=\lceil M^4\rceil,\quad
   T=D_0^{-1/2}\sum_{j=0}^m \frac{\binom{2j}{j}}{4^j}
                          (I-B_I/D_0)^j,\quad X_I=T Z.
$$
One can first fix $D_0$ as a polynomial from the spectral estimates and keep it fixed when $M$ is increased. Write $E=T B_I T-I$. Every forward and coefficient read of [the density decomposition](WILSON_PATCHED_PRECISION.md#4-exact-decomposition-of-the-density) lies in a ball of integer radius $l\le M^5$ for a sufficiently large $M_0$, since the fixed stencils have absolute radius.

The matrices $T,T^{-1}$ have **entrywise deterministic absolute envelopes** with polynomial row and column sums independent of $m$ for this range of choices. Moreover the row and column sums for an envelope of $E$ are at most $M^{-300}$. Indeed a power of index $j$ has entries bounded by $(1-1/P)^j$ and range $C(j+1)$ for a polynomial $P$ independent of $M$. There are at most $P'(1+j)^4$ entries in any row or column of this range. Sum to infinity for the envelope of $T$. The spectral remainder in $E$ is at most $P'(1-1/P)^m$ and $E$ has range $C(2m+1)$. This proves the stated bound on its envelope after increasing $M$ to dominate $P,P'$. The formula $T^{-1}=(I+E)^{-1}T B_I$ with absolute envelopes and the geometric series proves the claim about the inverse. All these bounds hold when the index list changes, by extending matrices with zero in the missing rows and columns where appropriate.

## 3. One exponential inequality including the transformed variables

For each final cell $x$ write
$$
 S_x=\sum_{e\text{ in }x}|X_e|^2+
               \sum_{f\text{ final in }x} b |1-V_f|^2+
               \sum_{i\text{ in }x}|Z_i|^2.                          \tag{2}
$$
The $X$ list includes both pinned and free links. The $Z$ list includes only the remaining real coordinates. Increase the polynomial $M$ above, if necessary. Then for **all** sets of final cells $A$,
$$
                    \boxed{\displaystyle
       \mathbb E\exp\left(\frac1M\sum_{x\in A} S_x\right)
                                     \le \exp(|A|).}                 \tag{3}
$$
The constants have no dependence on the size or location of the set. No $\log b$ occurs in the radius $l$.

For a proof, combine the envelope of $T^{-1}$ with $L$ in §1. The absolute values of all scalar entries before squaring in (2) are bounded by $H(\sqrt{q_a})_a$, where the deterministic nonnegative $H$ has row and column sums at most $P$ and there are at most $P$ entries per cell. For any selected row $i$ use
$$
             \left(\sum_a H_{ia}\sqrt{q_a}\right)^2
                        \le P\sum_a H_{ia}q_a .
$$
The resulting coefficients on $q_a$ after summation over $A$ are each at most $P^2$, and their sum at most $P^3|A|$. Apply (1) after taking $M\ge 4P^2+C P^3$. This choice is consistent since the envelopes just used were bounded uniformly as the degree increases. In particular every fixed moment of a single $S_x$ has a polynomial bound. The exponential control of sums, including sums chosen near an exchange region of many sites, will also control the density of intermediates in [the raw interpolation](WILSON_RAW_BRIDGE_COSTS.md).

