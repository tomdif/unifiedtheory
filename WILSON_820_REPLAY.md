# A tangent bound for the Wilson trace at 0.820

[Scalar replay](scripts/wilson_820_replay.py) · [Lean comparisons](UnifiedTheory/Audit/Wilson820Replay.lean) · [Record](data/wilson_820_replay.json) · [Gemini Wave 11](mass_gap_swarm_20261221/route_c_crossover/WAVE11_B0820_AND_SIGNED_BRIDGE.md) · [Earlier local audit](WILSON_SWARM_820.md)

The [subsequent continuation](WILSON_MK_STRONG.md) sharpens the starting estimate at $b=0.820$ and propagates it to $0.820263$ under the same underlying sector assumptions.

## 1. What is checked

For the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson model write $U(t;\mathbf M)$ for the excited trace in Perron units at integer time $t$. **Conditional on the route C sector inputs at $0\le b\le41/50$**, the new estimate is
$$
 U(4;5,5,5)\le 300221/10^8.
$$
Given this starting inequality at any coefficient, the spatial and time comparisons in §§4–5 give
$$
 \boxed{U(t;\mathbf M)\le e^{-gt},\qquad g=0.06266975>1/16,
 \qquad t\ge4,\quad 5\le M_i\le2t+2.}
$$
Taking $t\to\infty$ on each fixed spatial rectangle gives a gap of at least $g$ per lattice tick. On an equal-side cube of side $L\ge8$, the hypotheses of the [two-period estimate](WILSON_SLAB_PERIODS.md#4-observations-up-to-half-the-period) hold at every integer time $t\ge L/2$. For every real slab reading $|F|\le1$ of width $0\le2w<L$ this gives
$$
 \nu_{F-\mathbb E_L F}(E<g)\le4e^{-g(L-2w)}
$$
including zero and negative signed energy differences. This is a fixed-coupling result. The continuum question requires control along a trajectory going to arbitrarily large $b$.

The following intermediate runs stop at clock 1800. Section 5 extends the second calculation to clock 3600.

| Input to the clock | Fourth moment upper bound | Lower bound on $z_{1800}$ | Rate after tail reserve |
|---|---:|---:|---:|
| Gemini's five-digit sector witnesses, independently propagated | 0.00301409 | 102.32796107 | 0.05517960 |
| Tangents and full recorded sector precision | 0.00300221 | 112.76062778 | 0.06097553 |

The first row also verifies the weaker reported rate $0.055156530173$ by a different clock calculation. The original coarser sector sum recomputes to $0.00305412$ after rounding up.

The replay takes the [saved path budgets](mass_gap_swarm_20261221/route_c_crossover/wilson_b0820_certified_result.json), [local witnesses](mass_gap_swarm_20261221/route_c_crossover/wilson_b0820_witnesses.json) and [five-digit witnesses](mass_gap_swarm_20261221/route_c_crossover/wilson_b0820_tight_sectors_result.json) as inputs. The [local and path qualifications](WILSON_SWARM_820.md#4-what-the-optional-path-replay-changes) still apply. In particular the projection, walk classification, excess terms, mixed-precision enclosures, cut and pair estimates, uniform endpoint normalization and feature allocations must be valid for every twist and sector used. This short replay does not regenerate the large path determinants or certify those assumptions.

The endpoint refers to a Wilson plaquette weight. A match of its first character by a [decimated weight](WILSON_MK_INTERVAL.md#1-which-lattice-is-controlled) does not imply these assumptions on the remaining modes.

## 2. Work on the inverse eigenvalue axis

Use the [two sector comparisons and endpoint normalization](WILSON_SWARM_SECTORS.md#3-sectorwise-operator-bounds), now at $\gamma=0.630$, $\mu=0.723$. On the centered sector assume $H\ge\gamma I$ and
$$
 0\preceq D\preceq y(I+JH^{-1}),\qquad
 D\preceq y((1-s)I+J_1H^{-1}).
$$
Here $D$ is the centered compression scaled by the endpoint vacuum expression divided by the actual Perron eigenvalue. Set $N=1+J/\gamma$, $v=yN$. For a unit eigenvector $e$ of $D$ of eigenvalue $v/x>0$, we have $x\ge1$. Conjugating $D\succeq (v/x)ee^*$ by the inverse square root of either upper operator gives
$$
 \langle f(H)\rangle_e\le x,\qquad f(h)=\frac{Nh}{dh+k},
 \qquad(d,k)\in\{(1,J),(1-s,J_1)\}.
$$
One can use many supporting lines for both functions at once. Put $W(h)=(1-h/4)^2$, $w(h)=(1-h/4)_+^2$. For $\gamma\le t<4$ and $8-k/d-2t\le\gamma$, define
$$
 B=\frac{(1-t/4)(dt+k)^2}{2Nk},\qquad A=W(t)+Bf(t).
$$
Direct expansion gives
$$
 (dh+k)\big[W(h)-W(t)+B(f(h)-f(t))\big]
 =\frac{(h-t)^2}{16}\,[d(h-8+2t)+k].
$$
This is nonnegative on $[\gamma,4]$. For $h\ge4$, the line $A-Bf(h)$ is decreasing and nonpositive by its value at four. Hence $w(h)\ge A-Bf(h)$ everywhere on the spectrum. Taking expectations and using $B>0$ yields
$$
 \langle w(H)\rangle_e\ge L(x):=\max\{0,\ \max_{d,k,t}(A-Bx)\}.
$$

For each of the two choices of $d,k$ take the initial $t=(8-k/d-\gamma)/2$, verified strictly between $\gamma$ and four, and every multiple of $1/100$ strictly between this point and four. The initial tangent for $d=1$ gives equality at $x=1$ since $f(\gamma)=1$. The checker verifies $L(1)=W(\gamma)$ exactly. It forms the upper envelope by increasing slope, deleting the last line whenever its intersection with the new line is no later than the last line's own start. This deletion is valid on both sides of that start. The final active line is zero.

Choose $c_1=(1-c_0)/W(\gamma)$. At each breakpoint $x>1$ require
$$
 c_0\ge\frac{x^{-3}W(\gamma)-L(x)}{W(\gamma)-L(x)} .
$$
Take the largest required value rounded up in units $10^{-8}$. The denominators are checked positive. Convexity of $x^{-3}$ gives $x^{-3}\le c_0+c_1 L(x)$ between successive breakpoints, including the first interval from one. Monotonicity suffices on the last ray. Thus
$$
 \operatorname{Tr}D^4\le v^3\operatorname{Tr}\big(D[c_0+c_1w(H)]\big).
$$
The last step sums in a $D$ eigenbasis. No simultaneous diagonalization with $H$ is needed. For every support size $m\ge4$,
$$
 w(h)\le \left(\frac{1-\gamma/4}{1-\gamma/m}\right)^2(1-h/m)^2
 \qquad(h\ge\gamma)
$$
by the decreasing ratio on $[\gamma,4)$ and vanishing beyond. Consequently every residual estimate using this quadratic in the previous trace calculation applies here.

## 3. Sector arithmetic

The script reads $J$ and $s$ directly from the upward loss bound and downward minimum shift bound at scale $10^8$. At the old shift $s_0$ use its recorded second loss upper bound less $0.108(s-s_0)$ as $J_1$, since $3-4\mu=0.108$. The interval replay of the older five-digit witnesses checks all three rounding directions, 4,096 mode intervals and 8,192 chord intervals per sector. The tangent envelope uses exact rational comparisons.

For each row write $X$ for the trace budget and $T_i,R_i$ for the allocated feature budgets and their residual multipliers under the [route C feature estimates](mass_gap_swarm_20261221/route_c_crossover/verify_b0820_tight_sectors.py). With generic multiplier $R_*$ the effective trace upper bound is
$$
 C=c_0 X+c_1\left[R_*\left(X-\sum_i T_i\right)+\sum_i T_iR_i\right].
$$
The replay checks the positive remainder and $0<R_i<R_*$, and computes both the generic and special multipliers from the mode bounds and geometry inputs. These allocations must come from decomposing the path **majorant**. An upper bound on a feature mass alone would not authorize subtracting it from an unrelated trace estimate.

| Odd axes | Multiplicity | Points checked | $10^8 c_0$ | $10^8 C$ rounded up | $10^8 v$ rounded up |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 170 | 3873406 | 148609705 | 13041699 |
| 1 | 3 | 156 | 4788675 | 44218935 | 8413935 |
| 2 | 3 | 155 | 4499522 | 26763919 | 6309856 |
| 3 | 1 | 150 | 4662962 | 21297161 | 5521002 |

The sum of $Cv^3$ with those multiplicities divided by $1.09551078^4$ gives the new fourth-moment bound after rounding up. The same calculation with Gemini's chords exactly reproduces all eight of its trace and norm entries.

## 4. Independent clock calculation

Use the [fixed-clock initial lift](WILSON_SWARM_820.md#3-propagation-and-rounding) to side seven at time four and separately save side six. Grow to sides $8,9,11,12,14,16,17,19$, then use [the clipped rectangle schedule and infinite tail](WILSON_SWARM_BRIDGE.md#4-side-lengths-rectangles-and-the-infinite-tail) with ratio $1.62$ and offset 100 for the first row, $1.59$ and 90 for the second. The final side is 3600 at time 1800. Save each required earlier cube at the clock when its side was crossed.

For $6\le t<140$ the script uses the [earlier-trace credit](WILSON_SWARM_BRIDGE.md#3-keeping-more-of-the-earlier-trace) with this single saved clock $a$. Candidate $u$ values are rounded multiples of $t$ from $0.74$ through $0.84$ by $0.02$, clipped to $[a+1,t-1]$. Candidate inverse cutoffs are $300,1200,6000,25000$. The largest credit at the incoming lower parameter $z$ chooses the parameters and a subdivision length. This trial value is never assumed to hold on a whole interval. On each of 32 consecutive subintervals $[l,r]$, use
$$
 h_{k/t}(l)-(s/t)B_*(r)
$$
as upper bound on the outgoing cost. Here $B_*(r)$ is valid for all incoming parameters at most $r$ by the earlier-trace estimate. Beyond the last endpoint use the plain cost there. Take the maximum over the 33 bounds, capped by the plain cost at $z$. All interval endpoints use dyadic steps. The inversion checks its lower witness strictly. Both rows check 134 frozen-axis comparisons and all positions of any partially clipped side, on 84 and 80 steps respectively.

The terminal reserve $3.003/1799$ uses $z\ge15$, $\varepsilon=10^{-6}$ and the same tail estimate. The second row gives $z_{1800}/1800-3.003/1799\ge0.06097553>3/50$, and $1800(3/50)>15$ keeps the induction applicable.

## 5. Reaching every clock from four

Use the second input $300221/10^8$. After the initial lift to seven, take the next sides
$$
 8,\ 9,\ 11,\ 12,\ 14,\ 16,\ 17,\ 19,\ 21,\ 22,\ 24,\ 25,\ 27 .
$$
Thereafter take $k=\max(s+1,\min(\operatorname{round}(1.55(t+1)),t+111))$ with even ties, except for $k=7200$ on the last step to $t=3600$. For the same 134 steps of §4 use fractions $0.64,0.66,\ldots,0.94$ for $u/t$ and reciprocal cutoffs
$$
 30,\ 80,\ 200,\ 500,\ 1200,\ 3000,\ 6000,\ 12000,\ 25000,\ 60000,\ 160000,\ 500000 .
$$
The same 32 intervals and final ray bound the cost for every incoming parameter. There are 134 comparisons for frozen axes and 74 steps requiring the three partial clipping comparisons. This propagates a bound valid on each rectangle after clipping its sides to the current nominal side.

For each $4\le t<3600$, retain the current clock and independently enlarge all three sides to $2(t+1)$ by the plain comparison. A smaller target only reduces each cost, with no change for a frozen side. The minimum of the resulting parameters divided by $t$, rounded down, is $0.06350415$. This proves the finite part of the boxed estimate at the **old** time. These enlarged cubes are never used as inputs to later steps.

At side 7200 the main calculation gives
$$
 z_{3600}\ge228.61495417,\qquad
 \frac{228.61495417}{3600}-\frac{3.003}{3599}\ge g.
$$
Here $z_t$ is the lower binary parameter at side $2t$. Use [the spatial derivative estimate](WILSON_ENTROPY_EXTENSION.md#5-carrying-a-power-sum-between-integer-clocks) with $\varepsilon=10^{-6}$, $z_t\ge15$ and $c=3.003$. The checks are $e^{15-c/3600}>10^6$ and $(c/3)(1-\varepsilon)>(1+15\varepsilon)(1+\varepsilon)(1+\varepsilon^2)$. The three spatial changes spend at most $c/t$ in the parameter. Thus $z_{t+1}/(t+1)\ge z_t/t-c/t^2$. Since $3600g>15$, induction gives $z_t/t\ge g+c/(t-1)$ for $t\ge3600$. Before increasing time the parameter already exceeds $gt+c$ on sides up to $2t+2$. This proves the remaining cases. The [cut information calculation](WILSON_CUT_INFORMATION.md#10-a-smaller-starting-size-from-the-extended-clock) uses separate enlargements to $2(t+7)$.

Run `python3 -B scripts/wilson_820_replay.py` to print the deterministic record or add `--write` to regenerate it. Exact rational arithmetic and 160-bit Arb with the existing sector and bridge primitives give the same record as `--bits 256`. Both runs reuse Gemini's path budgets. The [ten Lean checks](scripts/CheckWilson820Replay.lean) cover the scalar supporting lines, inverse cubic bound, tail inductions, spatial reserve and entropy weight. The path inputs, operator comparisons and finite interval runs remain separate from those proofs.
