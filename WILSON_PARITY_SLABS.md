# Testing two interlaced families of slabs on the actual coarse field

27 December 2026 (New York) · Conditional argument for review · [Finite list of geometries](WILSON_FINITE_CLOCKS.md) · [Original-cut alternating projections](WILSON_CONSTANT_SWEEP.md) · [Sampling input](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#4-removing-many-levels)

## 1. Two alternatives using no conditional coarse updates

Use the single spatial shape and common reference assumptions of [the short-period theorem](WILSON_CURVATURE_BARRIER.md). Use its finite list or any sufficient family of the specified geometries. We will prove the stronger $10^{-20}$ bound at the symmetric cubes as well. A separate sign bound there may be used instead.

On a ring of $s$ fine ticks, use $r$ cuts at $\lfloor is/r\rfloor$, $0\le i<r$, with $8\mid r$. Use either the actual fine cuts directly or the following coarser version with the history assumptions in §4. At a permitted intermediate mesh, take the full spatial slabs of time half-width one eighth of the separation between cuts, with centers at the fractions $i/r$ of the period. Use the **actual** marginal from the Wilson law at this mesh, including its dependence across all the slabs. Write $E$ for the list of even slabs and $O$ for the list of odd ones. There are two separate sufficient tests.

* With **384** cuts, for all readings $F(E),G(O)$ of absolute value at most one, require
$$
      |\operatorname{Cov}(F,G)|
                   \le\tfrac14(\operatorname{Var} F+\operatorname{Var} G)
                                                   +10^{-21}.      \tag{1}
$$
* With **4096** cuts it suffices to use events. For every event $A$ on $E$ and $B$ on $O$, put $m=\Pr(A)+\Pr(B)$. Require
$$
             \Pr(A\mathbin{\triangle}B)
                        \ge\tfrac13\min(m,2-m)-10^{-23}.           \tag{2}
$$

It suffices to use the invariant classes when the projections and channels preserve the required symmetries. In particular gauge-invariant tests on the ordinary fine cuts suffice in the version without channels. Condition (2) says that both sides cannot read the same nontrivial bit with too little disagreement. It allows complete agreement on an event of sufficiently small probability. Both alternatives are **open** for the required family. Neither locality of a blocked action nor reflection positivity for that action is used.

## 2. A variance comparison with an additive error

Suppose on the fine lists that
$$
        |\operatorname{Cov}(F,G)|\le
            \frac b2(\operatorname{Var}F+\operatorname{Var}G)+\delta
                  \quad (|F|,|G|\le1),\qquad 0<b<1 .               \tag{3}
$$
Start a bounded test $F$ on one parity and replace it by $G$, its conditional mean on the other parity. This preserves its mean and sup bound. The new variance $q'$ is the covariance of the old and new readings. Thus for old variance $q$,
$$
    q'\le\frac b{2-b}q+\frac{2\delta}{2-b},\qquad
    q_k\le\left(\frac b{2-b}\right)^k+\frac{\delta}{1-b}.           \tag{4}
$$
This iteration is on the **original** field. Its exact conditional expectation is used even when (3) is obtained by a comparison to coarser data.

Take the two opposite tests on indices $\{0,r/4\}$ and $\{r/2,3r/4\}$. These are even lists and occur at the exact requested ticks. Apply the first $k=r/8-1$ alternating integrations to both tests. At each step the updated sites of the two supports are disjoint, so the pairing is unchanged. Indeed the original nearest-neighbor ring makes the updated parity a product conditionally on the other parity, and the supports expand by only one index per step. Their initial distance is $r/4$. This argument covers rounded spacings of the original cuts since integration of a gap of any positive length just gives its bridge kernel. By (4) and Cauchy–Schwarz,
$$
         D_s\le\left(\frac b{2-b}\right)^{r/8-1}
                                      +\frac{\delta}{1-b}.         \tag{5}
$$

For (1) take $b=1/2$. We can allow $\delta=2\cdot10^{-21}$ in the fine comparison. Then (5) is at most $3^{-47}+4\cdot10^{-21}<10^{-20}$.

## 3. Agreement of two events

Here is the derivation of (3) from (2), valid on either pair of lists. Write $h=1/3$, $\eta=10^{-23}$ for the two constants in (2). Take a random vertex $U$ in the disjoint union of the two observation spaces by first drawing the joint sample, then choosing its even or odd observation with probability one half. Let $V$ be the other observation. These vertices have the same law. For a subset $C$ of this union, (2) says
$$
    \Pr(\mathbf1_C(U)\ne\mathbf1_C(V))
             \ge 2h\min(\Pr(U\in C),1-\Pr(U\in C))-\eta .
$$
For $q$ on the union use the centered $F$ on the first part and centered $G$ on the second. We have $|q|\le2$. Choose a median $m_0$ of $q$ and take either $u=(q-m_0)_+$ or $u=(m_0-q)_+$. Integrate the last inequality over superlevels of $u^2$ between 0 and 16. Every positive superlevel has mass at most one half. With $B=\mathbb E u(U)^2$ and $A=\mathbb E(u(U)-u(V))^2$, we obtain
$$
     2hB-16\eta\le\mathbb E|u(U)^2-u(V)^2|\le2\sqrt{AB}.
$$
This implies $A\ge h^2 B-16h\eta$ by $2h\sqrt{AB}\le A+h^2B$. Adding the two bounds and using the opposite monotonicities of the two parts gives
$$
      \mathbb E(q(U)-q(V))^2\ge h^2\mathbb E q(U)^2-32h\eta .
$$
Here $\mathbb E(q-m_0)^2\ge\mathbb E q^2$ since $q$ has mean zero. The left side is the sum of the two variances minus twice the covariance. The second moment on the right is half the sum of variances. Allow either sign of $G$. Thus (3) holds with $b=1-h^2/2=17/18$ and $\delta=16h\eta$. Even allowing $\delta=10^{-22}$ on the fine lists, we have
$$
            D_s\le(17/19)^{511}+18\cdot10^{-22}<10^{-20}.
$$

## 4. Precisely what is needed from the inverse sampling

For a coarse test assume the true law of the fine cut lists is within TV $\tau\le10^{-24}$ of the output of a product of two private channels from $(E,O)$, one channel per parity. A product over all $r$ strips also works. For a bounded test on each output, use its conditional mean on the corresponding input. The covariance for the channel law equals that of these two means. The variances of the means are no larger than their output variances. Thus (3) holds on the channel law with no loss. Passing to the exact fine law changes the covariance and each variance by at most $6\tau$ for functions bounded by one. One may increase $\delta$ by $12\tau$ in (3), within both allowances above.

For clarity, the following is a sufficient history input. Choose the calendar and clock divisibility as in [the finite-list argument §3](WILSON_FINITE_CLOCKS.md#3-the-last-index-and-a-lattice-of-permitted-clocks). Assume actual common-coefficient histories on the rectangles down to $h$, obeying V14 including tags with uniform constants and the reverse Markov sampling of [V17](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#4-removing-many-levels). Use $D_h=1$ at level zero or, for the earlier grids, take a resolution with $\log D_h=O(\log P_j)$ on the segment in use. Assume $j_0$ is large enough for the error just stated. No independent tuning of these histories is allowed.

Indeed the strip separation in ticks of level $h$ is $S=w D_h/r$, at least $P_j D_h/(256jr)$ on the time window. At step $i>h$ take a V14 radius $\lfloor c S\sqrt{D_{i-1}/D_h}\rfloor$ with small absolute $c$. The total enlargement in units of level $h$ is at most $S/8$ including rounding, by geometric growth of the calendar. The regular grid centers on the finest mesh can be shifted by less than one tick for the floors in §1. For $u=D_{i-1}/D_h$ the error, as in [the intermediate-level calculation §2](WILSON_CUBE_DYNAMICS.md#2-precise-history-inputs-and-the-costs-of-moving-the-stopping-level), is at most
$$
    C(1+P_jD_h u)^C
          \exp[-c' S u^{1/4}/(1+\log(P_jD_h))^{80}] .
$$
Use V14 for the two separated unions. The number $r$ is fixed. The error sums to less than $10^{-24}$ on a sufficiently late tail with the specified uniform data. Replace kernels from the finest stage toward $h$ so the input marginal at each replacement is still the actual one. Different histories must meet the hypothesis for every required size, including the first part of the finite list. This proof requires the sampling assumptions on the designated segments. It does not assert their availability on arbitrary fractional or rectangular periods.

With these inputs, either (1) or (2) suffices for [the finite stopping rule](WILSON_FINITE_CLOCKS.md#1-specify-all-tests-in-advance). One can also use fine lists for some periods and coarse lists for others.
