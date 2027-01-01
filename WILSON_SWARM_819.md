# Replaying and sharpening the proposed Wilson endpoint at 0.819

[Clock proof](WILSON_SWARM_BRIDGE.md) · [Gemini source](mass_gap_swarm_20261221/route_c_crossover/verify_b0819_certified.py) · [Witness](mass_gap_swarm_20261221/route_c_crossover/wilson_b0819_witnesses.json) · [Replay](scripts/wilson_swarm_819.py) · [Path record](data/wilson_swarm_819_path.json) · [Sector check](scripts/wilson_swarm_819_sectors.py) · [Revised record](data/wilson_swarm_819_sectors.json) · [Proposed 0.820 extension](WILSON_SWARM_820.md)

## 1. Conditional result

For the four-dimensional periodic $SU(2)$ Wilson transfer, let $U(t;\mathbf M)$ denote the excited trace in Perron units. Under the route C inputs below for $0\le b\le0.819$,
$$
 U(4;5,5,5)\le0.00279159,\qquad
 U(t;\mathbf M)\le e^{-0.104t}\quad(t\ge140,\ 5\le M_i\le2t).
$$
The [second inequality](WILSON_SWARM_BRIDGE.md) implies a gap of at least $13/125$ per tick on **all** spatial rectangles with sides at least five. For the ordinary periodic cube and a real slab reading $|F|\le1$ this gives
$$
 \nu_{F-\mathbb E_L F}(E<0.104)\le4e^{-0.104(L-2w)}
   \qquad (L\ge280,\ 0\le2w<L).
$$
All eight electric sectors are included. These are strong-coupling conclusions. The rates have no established extension to the refining continuum sequence.

| Calculation | Input upper bound on $U(4;5,5,5)$ | Lower bound per tick |
|---|---:|---:|
| Original witness target and original two-clock schedule | 0.00285300 | 0.041 |
| Replayed sectors and revised schedule | 0.00283798 | 0.089 |
| Revised sectors and revised schedule | 0.00279159 | 0.104 |

## 2. Two endpoint repairs

The December 22 source reached its mode comparison after the large matrix calculations and failed the first cell. The [isolated replay](scripts/wilson_swarm_819.py) makes two changes to a temporary copy, preserving the inequality signs and all witness values.

* The lower endpoint of the first mode cell is zero. There $I_3(x)/I_1(x)$ has continuous value zero since the leading powers are $x^3$ and $x$. Evaluating the quotient directly produces an indeterminate value.
* The last chord cell ends at exactly $4$. The expression for that endpoint through the interpolating formula can produce a ball straddling $4$. On the installed python-flint version the power operation on $1-h/4$ then returned an indeterminate value. Use the exact endpoint $4$ for this cell. The right side of the comparison there is $c_0$.

The first replay used 56 matrices of order 1536 and 448 real minors. A second run stored the costly path intervals with an enclosure check before restarting at the two repaired cells. Both native FLINT spot checks passed. The subsequent sector, propagation and generated Lean checks passed with the repaired evaluations. The [saved result](data/wilson_swarm_819_path.json) omits elapsed time. The original verifier, its witnesses and the other agents' working files were left unchanged.

Run `python3 -B scripts/wilson_swarm_819.py` to check the 4,096 mode cells and four sets of 8,192 chord cells. Use `python3 -B scripts/wilson_swarm_819.py --full --lean` for a fresh calculation in a temporary directory using the sibling mass-gap checkout. This slow replay is separate from the repository's normal Wilson checks.

## 3. What the path calculation must supply

Use the [projection, path and two-inverse comparison](WILSON_SWARM_SECTORS.md#3-sectorwise-operator-bounds). The required endpoint data, separately for each number $r$ of odd axes, are the centered trace budget $X_r$, edge budget $y_r$, admissible shift interval and losses for the two operator inequalities. The heat bound is $\gamma=0.632$ and $\mu=0.722$. The endpoint vacuum lower bound is $1.09484413$. The sector inputs are **per sector** with multiplicities $1,3,3,1$.

The path record is conditional on the length-seven return classification and reservation argument, the treatment of simultaneous loops, the short-word and length 13 through 21 corrections, the positive-convolution bounds on the edge and pair budgets, and validity of their uniform normalization throughout the coefficient interval. It uses the local pair and four-spin comparisons and the feature estimates in §4. In particular a Perron bound for the return automaton alone would not imply the stated trace budget.

The matrix verifier uses sparse and dense binary64 products with explicit residual allowances, determinant comparisons and interval spot checks. The error model for the BLAS operations, summation and conversions remains an input. Spot checks do not validate every mode. The generated Lean file verifies scalar consequences and a tail induction. Neither the group-integral estimates nor the numerical path enclosures are formalized by that check.

## 4. Tighter chords on the same path budgets

Let $J,s,J_1$ denote the first loss, shift and second loss in [the two comparisons](WILSON_SWARM_SECTORS.md#3-sectorwise-operator-bounds). Each row of the table is in units of $10^{-5}$. Use $J$ above the recorded loss, $s$ no larger than the minimum admissible shift, and $J_1$ above the previously recorded second loss minus $0.112(s-s_{\rm old})$. The subtraction is exact since $3-4\mu=0.112$. The edge operator bound becomes $v_r=y_r(1+J/\gamma)$.

| $r$ | $J$ | $s$ | $J_1$ | $p$ | $q$ | $c_0$ | $c_1$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 27330 | 70584 | 77992 | 97116 | 36581 | 4896 | 134178 |
| 1 | 33232 | 64772 | 83120 | 88215 | 38201 | 5575 | 133220 |
| 2 | 31170 | 65749 | 79109 | 91035 | 37776 | 5392 | 133479 |
| 3 | 29753 | 65159 | 76707 | 92928 | 38387 | 5659 | 133102 |

The [checker](scripts/wilson_swarm_819_sectors.py) uses rational inequalities for the new losses and Arb interval comparisons for the decreasing envelope, testing its left endpoint against the right-end quadratic on every cell. The coefficients were proposed numerically. Only the interval and rational tests enter acceptance.

Use $u=I_2(0.819)/I_1(0.819)$, $c=I_3(4\cdot0.819)/I_1(4\cdot0.819)$, $P=1+3c^3$, $R=1+3c^2$, $Q=1.12960$ and $Q_c=Q-4u^2$. As in the source, subtract the following classes from $X_r$ before applying the generic bound to the remainder.

* In the neutral sector use $375u^4Q_c$, $500u^6P$, $750u^6R$, $1500u^6R$ and $58500(u^4 Q)^2$. They correspond to single plaquettes, three types of six-loops and pairs of disjoint noncofacial plaquettes.
* For one specified odd axis use $25u^5 P$ and two classes each of size $500u^7P$. These are straight windings and two types of seven-loops.

The single-plaquette multiplier is $c_0+c_1D_*/Q_c$ for the recorded two-link bound. For the other classes the source gives bounds on the residual of the conditional expectations. Multiply each such residual by $k_m^2=((1-\gamma/4)/(1-\gamma/m))^2$ at support size $m$, then apply $x\mapsto c_0+c_1x$. The [sector code](scripts/wilson_swarm_819_sectors.py) spells out these inputs with rational numbers and rechecks the underlying mode bounds. Their applicability to the classified Wilson features remains an analytic hypothesis.

Write $T_r$ for the resulting adjusted trace. Rounding $T_r$ and $v_r$ up separately and the vacuum down, the final rational sum is bounded by
$$
 \frac{1}{1.09484413^4}\sum_{r=0}^3\binom3r T_r v_r^3
 \ \le\ \frac{279159}{10^8}.
$$
The earlier rows in the path record give $283798/10^8$ under the same directed rounding. The [new schedule](data/wilson_swarm_bridge.json) gives rates at least $0.10619416$ on clocks 140 through 1799 and $0.10452433$ after the infinite-tail allowance. Both exceed $0.104$.
