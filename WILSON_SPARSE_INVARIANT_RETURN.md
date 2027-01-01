# Fewer invariant tests using a signed determinant

28 December 2026 · Conditional argument for review · [Cluster conclusion](WILSON_INVARIANT_CLUSTER_CRITERION.md) · [Signed determinant](WILSON_SIGNED_VACUUM_DETERMINANT.md) · [Stationary bound](WILSON_STATIONARY_REFLECTION_FLOOR.md)

## 1. A different list at one width

Keep the rectangular, single-cube, coefficient, mesh, $r,Q,P$ and smallness hypotheses of [the invariant pressure return](WILSON_INVARIANT_PRESSURE_RETURN.md#1-inputs-and-list), replacing its list of energy tests by the following one. Use
$$
 \begin{split}
 U&=2^{2\lceil32\log_2 Q\rceil},\qquad B=4U,\qquad
             s_i=(12+i)B/16\quad (0\le i\le4),\\
 Y_*&=1+\max_i Y(s_i;1,1,s_i),\quad b=16,\qquad N=6b^3,\\
 T&=\lceil B^4 e^{4Y_*}\rceil,\qquad D=2^{\lfloor\log_2 Q\rfloor}.
 \end{split}                                                        \tag{1}
$$
An upper bound on $Y_*$ through $1+2P+(P/2)\log B$ may replace its value. Let $J$ be the first index with $4U D^J\ge T U^2$.

Test $G_I(s)\ge Q$ only at

* $1$, the five $s_i$, and [the invariant grid](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) through $11B$ for a sufficiently small fixed $\beta$,
* $s=8U D^j$, $0\le j\le J$,
* $s=2kT$, $1\le k\le N$.

The [ordinary cluster and conditional continuum conclusions](WILSON_INVARIANT_CLUSTER_CRITERION.md#1-conditional-conclusion) still follow. The maximum tested aspect is at most $C Q U^2 B^4 e^{4Y_*}$. The count is $O(1+\log Q+P/Q+Y_*/\log Q)$, with $P/Q$ removable using the pressure crossing. Thus it is $O(1+P+\log Q)$ even using just the ordinary square upper bound. If $Y_*\le C_0\log Q$, all tested aspects are polynomial in $Q$. Such a thermal bound is an optional further hypothesis, not a consequence claimed here. The constants in this existence argument are large. No tested shape has a prescribed practical lattice size.

## 2. Calibration and odd energies

Use the cylinder length $l=\sqrt U$ in the [stationary comparison](WILSON_STATIONARY_REFLECTION_FLOOR.md#3-changing-the-clock-and-the-tick-counts). On $U\le s\le4U$ its bracket is $O(U^{1/8}+U^{1/2+1/16})$. Hence at all fixed compatible $t\ge4U$ the reflected log differs from $t h(s)$ by at most $L=U^{0.61}$, by the ordinary square bound for the upper side. The same lower bound applies without the neutral projection.

In the [adaptive clock calculation](WILSON_ADAPTIVE_FOLDED_CLOCKS.md) on $[U,2U]$ take $n_0=2^{\lfloor0.30\log_2 U\rfloor}$ equal steps and the list of clocks $4U D^j$. The only change is that if the chosen clock $t$ is below the cap, then $Dt d_{i-1}>Q\Delta/32$. The same $td_i\le4L$ gives $d_i\le d_{i-1}/2$, since $Q\Delta\ge 1024 D L$ for large $Q$. The starting condition follows from $4U d_0\le P$. With $t_+\ge T U^2$,
$$
         T h(2U)\le2n_0[2^{1-n_0}T d_0+8 L/U^2]=o(1).             \tag{2}
$$
Indeed $\log T=O(P\log B+\log B)=o(U^{0.30})$. This ensures that the earlier folded sums at $s=B/2$ have affordable cost for every clock $kT$.

At the five spatial sections take the auxiliary time $4V$ with $V=\lceil e^{U^{0.70}}\rceil$. No energy is tested at a spatial length set by $V$. Apply [the row bounds (1)–(3)](WILSON_THERMAL_ROW_CONCENTRATION.md#1-controlling-the-norm-of-a-row) at $k'=2nV$ ticks. The invariant gap gives $n\Delta_I\ge Q/2$ eventually. The unprojected reflected trace in Perron units has liminf at least $e^{-L}$, while $z_{k'/2},z_{k'}\le e^{2Y_*}$ for sufficiently fine meshes. Thus $O_{k'}\ge e^{-U^{0.65}}$, and all neutral energies with zero momentum and negative $R_y$ parity have lower limit at least
$$
                             e^{-U^{0.75}}.                         \tag{3}
$$
Only this separation from zero is needed at the five points. Its reciprocal can greatly exceed $T$.

## 3. Five spatial lengths at the shorter clocks

Every moving state at a listed $s_i$ has limiting energy at least
$$
                       d=(64B e^{2Y_*})^{-1}.                     \tag{4}
$$
Indeed for a nonzero lifted label with limiting cost below $d$, [radial harmonics](WILSON_MOMENTUM_RETURN.md#4-creating-many-labeled-states-from-one) of orders up to $\lceil2e^{Y_*}\rceil$ give distinct labels with limiting energies at most $9/(64B)$. Their trace at $s_i$ exceeds $e^{Y_*}$, a contradiction. At each fixed parameter choice the integer lift and finite list are used before refinement. At zero momentum and electric character the [count at threshold 1](WILSON_INVARIANT_CLUSTER_CRITERION.md#1-conditional-conclusion) is at most $b$ since $G_I(s_i)\ge Q$.

Use simultaneous subsequences and the [two readings](WILSON_TWO_LENGTH_FOLD.md#2-two-readings-with-different-restrictions) of $K(kT,s_i)$. In time keep the neutral zero-momentum levels through $d/2$ in the limiting list. They give
$$
     M_i(k)=e^{kT h(s_i)}\sum_j\sigma_{ij}e^{-kT E_{ij}},
     \qquad \sigma_{ij}=\pm1 .
$$
One vacuum is present with positive sign. After dividing by $e^{kT h(s_i)}$, the omitted absolute sum is at most $\exp(Y_*-(T-B)d/2)\le e^{-QB}$, using the earlier clock $s_i$ and $T d\ge B^3 e^{2Y_*}/64$. At fixed energy thresholds one can also use a slightly smaller cutoff avoiding ties. No low signed term is removed because of cancellation.

Read each $kT$ along the fold. By [the exchange decomposition](WILSON_EXCHANGE_CLOCKS.md#3-keeping-a-single-additional-folded-level) and $G_I(2kT)\ge Q$, apart from the vacuum there is at most one additional folded level through $Q/10$ in the endpoint sector, counting multiplicity. Indeed the only other parity there is exchange odd. Two independent such low states would give the modulus contradiction in that argument. Keep these terms, giving a sum $v_i(k)$ of at most two geometric sequences in $i$ with coefficients independent of $i$. As $h(2kT)=o(Q)$, all discarded slopes are at most $-Q/24$ with slack. Bound their absolute sum at $s_i$ by propagating from $B/2$ and using (2):
$$
          \exp\{kT h(B/2)+2P+(P/2)\log B-QB/96\}
                                         \le e^{-QB/110}.          \tag{5}
$$
The earlier sum bounds all coefficients at the first sampled point, permitting further extraction. The time and folded errors therefore give
$|M_i(k)-v_i(k)|\le e^{kT h(s_i)}e^{-QB/120}$ for all the specified $k$.

## 4. Separating the possible cancellations

Apply [the signed determinant](WILSON_SIGNED_VACUUM_DETERMINANT.md) with $h_i=h(s_i)$. Its $\alpha$ is at most $e^{-c_1 QB}$ for some absolute $c_1>0$, since $b$ is fixed. Any negative factor has
$$
                 1-e^{-T E_{ij}}\ge \tfrac12 e^{-U^{0.75}}
                                               >e^{-c_1 QB}
$$
by (3) for sufficiently large $Q$. Thus the first alternative is impossible. The second gives a midpoint defect at most $e^{-c_1 QB}$ from the affine interpolant on either $[s_0,s_2]$ or $[s_2,s_4]$. Convexity bounds the whole deviation by twice the midpoint defect.

For clarity, on $[B/8,8B]$ the [invariant grid comparison](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) gives a real gap at least $g=\beta Q$ in the enlarged invariant projection. Use the unconditional grid, or for the crossing grid note $h(B/8)\le2P/B$ is smaller than its tolerance times $g$ for large $Q$, independently of (2). For $|z-1.3|<0.9$ set $v=B\Re z/2$. The interval $[v,v+8B|z|/3]$ lies in $[B/8,8B]$. The [vacuum sector](WILSON_VACUUM_TAIL.md#2-a-sector-that-widens-as-the-exponent-decreases) with starting value $h(v)/g\le2P/(Bg)$ and range $gB|z|/3$ covers $Bz$ since its relative angle is bounded away from the imaginary boundary. More explicitly $|Bz-v|\le B|z|$ and $\Re(Bz-v)\ge B/5$. The continuations agree by vertical projection. Their bound is $2\sqrt{g h(v)}\le1$. A zero on the real interval already suffices by simplicity and continuation.

The rescaled affine function is $O(P/B)$ on this disk. Use the [fixed-slit estimate](WILSON_PARITY_CLOCKS.md#5-removing-the-affine-part) with the chosen interval divided by $B$. Each of $3/4,1,2$ is on that interval or has positive absolute harmonic measure of the slit. Thus for a fixed $c_2>0$,
$$
       h(2B)=5h(B)-4h(3B/4)+O(e^{-c_2 QB}).
$$
Since $h(2B)\ge0$ and $h(3B/4)\ge4h(B)/3$, we get $B h(B)\le e^{-c_3 QB}$ with a fixed $c_3>0$. The harmonic measure and $c_3$ can be fixed independently of $\beta$, increasing the threshold for $Q$ afterwards. Choose $\beta$ sufficiently small relative to this last exponent. The [root return](WILSON_INVARIANT_PRESSURE_RETURN.md#4-returning-to-the-width) and [bounded count](WILSON_FINITE_MULTIPLICITY_RETURN.md) finish the conditional implication. The ordinary log trace and invariant energy tests, uniform single-cube inputs and field reconstruction remain to be established on the physical family.

## 5. Checks

The [exact signed replay](scripts/wilson_signed_vacuum_determinant.py) and [record](data/wilson_signed_vacuum_determinant.json) include 1,728 determinant expansions with 1,680 nonzero values, 72 Newton polynomial evaluations and 1,080 sparse clock choices. [Eight Lean deductions](UnifiedTheory/Audit/WilsonSparseInvariantReturn.lean) with [axiom list](scripts/CheckWilsonSparseInvariantReturn.lean) include stride, cap, harmonic and negative-factor bounds. They do not formalize the Wilson estimates or analytic continuation.

