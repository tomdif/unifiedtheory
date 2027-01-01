# A selected Wilson response estimate through radius $b^{0.821}$

30 December 2026 (New York) · Research argument for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Local force](WILSON_LOCAL_CHART_FORCE.md) · [Overlapping cubes](WILSON_TILED_SHELL_ROTATION.md)

## 1. Statement and assumptions

Consider the ordinary four-dimensional $SU(2)$ Wilson torus with half-trace coefficient $b=B^2\to\infty$, $V$ sites and $Q_i$ the residual after one conditional link average. Let $|h|\le1$ be real and gauge invariant. Use the [zero-floor quadratic ball](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion) with summed response $D$, summed energy $W$ and radius $R$ in ticks. Put $E=\sum_i\|Q_i h\|_2^2>0$. We use the same hypotheses as the [previous outer estimate](WILSON_SELECTED_SHELL_SYMMETRY.md#1-result-on-the-selected-law),
$$
 \begin{gathered}
   t_B=B^{1/100000},\quad R\ge \exp(200000 t_B),\qquad
     \min_\mu L_\mu>4R+8,\quad \min_\mu L_\mu\ge\exp(t_B^3),\\
   \log(16V/E)=O(b),\qquad
   q=R^2\|\sum_i Q_i h\|^2/E\longrightarrow0,\qquad
                                        2D/W\le1+o(1).
 \end{gathered}
$$
For midpoint distance $r_{ij}$ let $N_R$ be the ordered sum of $\min(r_{ij}^2,R^2)\|Q_j Q_i h\|^2$ excluding equal, cofacial and consecutive collinear links. Put $\Delta=q/2+2(2D/W-1)$. For $0\le\gamma\le3/10$ the proposed result is
$$
 \boxed{\displaystyle
       \liminf \frac b{\log b}(\Delta-\gamma N_R/E)
                    \ \ge\ \frac{14(1-\gamma)}{15\pi^2}.}            \tag{1}
$$
On the common assumptions this is $7/6$ times the previous $4/5$ coefficient, and $7/5$ times the [inner symmetric coefficient](WILSON_SYMMETRIC_COLOR_CHARGE.md), with the common factor $(1-\gamma)/\pi^2$ removed. The change comes from a longer interval with no unknown selected probability in its coefficient.

For the normalized conditional colors $c_i=P_i(\xi_i h)/\sqrt C$ with $C=\sum_i\|P_i(\xi_i h)\|^2\sim E$, use the [cumulative statistics](WILSON_SELECTED_MIXED_COST.md#1-a-bound-on-the-original-reading)
$$
 U_d(A)=\frac b{\log b}\sum_{A\le r_{ij}<b^d}r_{ij}^2\|Q_j c_i\|^2,
 \qquad J_d(A)=\frac b{E\log b}\sum_{A\le r_{ij}<b^d}r_{ij}^2\|Q_jQ_i h\|^2 .
$$
For fixed $A\ge2$ and $1/2<d\le821/1000$ we obtain
$$
 \boxed{\displaystyle
    \liminf J_d(A)\ge\liminf U_d(A)\ge
                \frac{2+(1280/513)(d-1/2)}{3\pi^2}.}                \tag{2}
$$
No upper rate beyond the qualitative critical hypotheses is required in (1)–(2). All statements depend on the preceding analytic arguments, particularly [finite-volume chart control](WILSON_FINITE_WILSON_CHARTS.md), [critical stress](WILSON_CRITICAL_STRESS_TENSOR.md), [the weak-fiber test](WILSON_WEAK_FIBER_TESTS.md) and [selected chart distance](WILSON_SELECTED_CHART_DISTANCE.md). Those inputs and the new steps remain subject to review.

## 2. What changes at the earlier obstruction

The [old force error](WILSON_SELECTED_MIXED_COST.md#5-what-would-need-to-improve) at radius $n$ contained $n s^2 t^2$ from absolute summation of a quadratic product, together with $nt/s$ from the omitted low frequencies. Optimizing these two errors restricted the radius even in the limit of nearly ideal chart bounds.

The [local calculation](WILSON_LOCAL_CHART_FORCE.md) instead puts a second truncated Green identity into one factor of each quadratic term. A primitive moves a difference to one of the two kernels. The leading derivative of the other factor is parallel to the differentiated color and cancels in a cross product. The raw adjoint is then tested on the product with the selected density's square root. Local chart errors controlled in counting second norm are kept separate from the smaller uniform bound on the comparison field.

The [overlapping-cube argument](WILSON_TILED_SHELL_ROTATION.md) applies this estimate on actual links wherever the tile cutoff is active. On the remaining centers it bounds the loss by a deterministic count. Its scalar pairing (2) holds for $M\le B^{1.642}$, with $s\asymp B^{.655}$. At these parameters the former quadratic bound could grow like $B^{.972}$. The new errors all have negative exponents. The use of the conditional force and derivatives on the actual links is essential. The comparison field can be picked separately on every cube.

## 3. Proof of the estimates

For (2) work on any subsequence with $U_d(A)$ bounded above. Use the [outer weights and upper estimate for $P$](WILSON_SELECTED_MIXED_COST.md#4-adding-the-interval-above-the-square-root-radius) with $a=1/2$, $a<v<d$, $m$ fixed and large. In particular
$$
 P=\sum_i\sum_{j\in F_i}\omega_{ij}\|Q_j c_i\|^2
 \le(1+o_m(1))\sum_{b^{1/2}<r_{ij}<b^d}r_{ij}^2\|Q_j c_i\|^2
                                    +o_m((\log b)/b).
$$
Only $4M+2<b^d$, the cost bound on $[A,b^d)$ and qualitative stability are needed here. The [retained square (3)](WILSON_SELECTED_SHELL_SYMMETRY.md#2-the-retained-square) gives (1) of the overlapping-cube argument, including $G=O_m(\log b)$. Denote the tail annulus length in logarithmic radius by $L=\log(M/(2b^a))=(v-a)\log b+O(1)$.

Apply [the radial identity on overlapping cubes](WILSON_TILED_SHELL_ROTATION.md#1-the-identity-to-prove). Its kernel uses only the original direction-independent contractions $A_n$, even though the cancellation inside the proof uses local Coulomb frames. The shell face average used in [the conditional projection (6)–(7)](WILSON_SELECTED_SHELL_SYMMETRY.md#4-the-radial-pairing) continues to hold. Indeed on the cutoff support the sum of the incident face chords on each shell is $O(n^4 t_0+n^3\eta)$ by comparison with $W^n$, and the lost mass is $o(1)$. The rest of that projection uses the same $O(\log b)$ frame derivatives and the same uniform conditional bounds. It follows that
$$
       8+o_m(1)=\sqrt6\langle Z,K\rangle ,
       \qquad Z_{ij}=b^{-1/2}P_j[(T_j f_i)\xi_j^\top] ,
$$
where $T_j=D_j^* k_j^{-1}D_j$ is the [variable-mobility operator](WILSON_VARIABLE_LINK_SMOOTHING.md#1-estimate-on-the-full-wilson-law).

Under exchange and transpose the raw conditional moment of $c_i$ is symmetric. The [retained-square inequality (4)](WILSON_SELECTED_SHELL_SYMMETRY.md#3-which-part-of-the-gradient-is-constrained) gives costs $2\tau-1$ and $2\tau$ on the two parts of $Z$, with $\tau=9/10$. The [direction sum (8)](WILSON_SELECTED_SHELL_SYMMETRY.md#5-a-directional-bound-without-a-common-frame) places at most $5/8$ of the budget $(16\pi^2+o(1))/L$ on the symmetric part of $K$. Applying the same two-space Cauchy–Schwarz gives
$$
      64+o_m(1)\le (1+C/m+o_m(1))\,6 bP\,\frac{16\pi^2}{L}\,
                                                \frac{513}{640}.
$$
Take the lower limit, $m\to\infty$ and $v\uparrow d$. Add the resulting outer bound to [the disjoint inner interval (4)](WILSON_SELECTED_MIXED_COST.md#3-using-a-bounded-subsequence-of-the-statistic-itself). The inner endpoints can be taken to zero and $1/2$ respectively. This proves the bound on $U_d(A)$, hence also $J_d(A)$ by conditional Bessel. At $d=.821$ the coefficient without $1/\pi^2$ is
$$
             \frac{2+(1280/513)(.821-.5)}3
                        =\frac{11974}{12825}>\frac{14}{15}.
$$
Apply the [overlap comparison](WILSON_SEPARATED_CHARGE_COST.md#4-an-explicit-correction-to-the-critical-response) on $A\le r_{ij}<b^{.821}$, which is $o(R)$ in radius. Its multiplier is at least $1-\gamma-O(A^{-2})-o(1)$ and the scaled additive error tends to zero. Send $A\to\infty$ to obtain (1).

More generally, if $(b/\log b)(\Delta-\gamma N_R/E)$ is bounded above on a subsequence, the [quantitative rows](WILSON_QUANTITATIVE_MOMENT_ROWS.md#1-the-error-that-controls-all-three-rows) give $N_R/E=O((\log b)/b)$. Then the same proof with any $1/2\le a<d\le .821$ gives the bound $(1280/513)(d-a)/(3\pi^2)$ on the lower limit of the scaled sums over $b^a<r_{ij}<b^d$, for the normalized colors and the mixed differences. The rate is used here to remove the part below $b^a$ by the extra weight multiplier.

## 4. Scope

The lower correction on the original scale is proportional to $(\log b)/b$. Its limit is zero. The [critical-mode alternative](WILSON_CRITICAL_MODE_EXCLUSION.md#1-the-open-inputs) needs a nonvanishing obstruction to such readings and also requires separate physical and reconstruction inputs. The [shrinking-ball argument](WILSON_SHRINKING_BALL.md) gives a way to use this order at fixed physical speed, conditional on a new local inequality. This argument does not establish the continuum mass gap.

[Finite checks](scripts/wilson_tiled_force_checks.py) · [Recorded results](data/wilson_tiled_force_checks.json) · [Lean deductions](UnifiedTheory/Audit/WilsonTiledForceBounds.lean) · [Axiom queries](scripts/CheckWilsonTiledForceBounds.lean) · [Replay](scripts/check_wilson_invariant_return.py)

The checks cover finite algebra, the force expansion under independent vertex rotations, weighted integration by parts in a small example, and the exponents and coefficients. They do not formalize the analytic estimates in this proof.
