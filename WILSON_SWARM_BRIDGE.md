# Better lattice gaps from one Wilson trace on a $5^3$ spatial cube

[Scope](WILSON_MASS_GAP_PROGRESS.md) · [Original inputs](WILSON_SHIFTED_RESOLVENT.md) · [Revised sector inputs](WILSON_SWARM_SECTORS.md) · [Interval checks](scripts/wilson_swarm_bridge.py) · [Record](data/wilson_swarm_bridge.json)

## 1. Result and inputs

Use the ordinary four-dimensional periodic isotropic $SU(2)$ Wilson action at one coefficient $b$. Include every electric sector. Let $K_{\mathbf M}$ be the transfer divided by its largest eigenvalue on spatial sides $\mathbf M$. Write $U(t;\mathbf M)=\operatorname{Tr}K_{\mathbf M}^t-1$. Each row needs only its stated upper bound on $U(4;5,5,5)$ and the [positive integer transfer and axis exchange](WILSON_FINITE_ENTROPY.md#2-facts-at-integer-periods). The right column identifies the source of that bound. An endpoint means all $0\le b$ up to the given value under that source's hypotheses.

| Input upper bound | Gap $g$ per tick | Source |
|---:|---:|---|
| 0.00132606 | $1/2$ | [Existing comparison](WILSON_SHIFTED_RESOLVENT.md) through 0.810 |
| 0.00225415 | $1/4$ | Same through 0.813 |
| 0.00284326 | $87/1000$ | Same through 0.814 |
| 0.00272087 | $1/8$ | [Gemini route C](mass_gap_swarm_20261221/route_c_crossover/wilson_b0817_certified_result.json) through 0.817 |
| 0.00268955 | $27/200$ | [New bounds in the eight sectors](WILSON_SWARM_SECTORS.md) through 0.817 |
| 0.00283798 | $89/1000$ | [Repaired route C calculation](WILSON_SWARM_819.md) through 0.819 |
| 0.00279159 | $13/125$ | [Revised sector estimates](WILSON_SWARM_819.md#4-tighter-chords-on-the-same-path-budgets) through 0.819 |

The conclusion is
$$
 \boxed{U(t;\mathbf M)\le e^{-gt}\quad(t\ge140,\ 5\le M_i\le2t).}       \tag{1}
$$
Thus every spatial rectangle with sides at least five has gap at least $g$. Fix the rectangle and let $t$ grow. Any additional eigenvalue with energy below $g$ would contradict (1). For $L\ge280$, $0\le2w<L$ and a real slab reading $|F|\le1$, the [two-period argument](WILSON_SLAB_PERIODS.md#4-observations-up-to-half-the-period) immediately gives
$$
 \nu_{F-\mathbb E_L F}(E<g)\le4e^{-g(L-2w)}.
$$
Here $E$ is a signed energy difference. In particular negative and zero transitions are included. For the periodic infinite-volume lattice conclusion one also uses the [cylinder and longest-side argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/growth.md#12-the-periodic-vacuum-and-the-os-gap).

The first three rows use the original input records without any of the new path estimates. For 0.817 the [route C verifier](mass_gap_swarm_20261221/route_c_crossover/verify_b0817_certified.py) reproduced every field other than elapsed time and the same generated Lean file. Its Fourier assembly uses binary64 arithmetic and error allowances. The [0.819 extension](WILSON_SWARM_819.md) has its own path and feature assumptions. The path bounds and their numerical error models are additional inputs. The Lean checks cover selected scalar implications. No row bounds a sequence with $b\to\infty$.

The calculations combine the [spatial identity in Gemini Wave 7](mass_gap_swarm_20261221/route_a_pressure/WAVE7_SMALL_N_SEED.md) with the [supporting tangent in Wave 8](mass_gap_swarm_20261221/route_a_pressure/WAVE8_3CLOCK_EXTREME.md). The changes here are a stronger lower bound in (4), a two-interval estimate in (6), bounded differences between side and clock after the early steps, and a separate comparison at each requested time. This allows a long induction without postponing the start of (1).

## 2. Changing a single side

For the thermal probabilities $\pi$ at clock $t$ set
$$
 H_v(t)=-\log\sum_i\pi_i^v,\qquad Y(z)=\log(1+e^{-z}),
 \qquad h_v(z)=vY(z)-Y(vz).
$$
Use the [binary order comparison](WILSON_ENTROPY_EXTENSION.md#5-carrying-a-power-sum-between-integer-clocks). If $H_{s/t}(t)\le h_{s/t}(z)$ for $s>t$ and $z>0$, then $U(t)\le e^{-z}$. At the matching parameter $\zeta\ge z$ giving equality one has $H_{k/t}(t)\le h_{k/t}(\zeta)$ for $k\ge s$. For a point mass the upper costs vanish. If $t<t'\le s<k$ then at the unchanged spatial triple the binary bound at order $k/t'$ and time $t'$ holds with parameter $t'z/t$. Indeed subtract $(k/t')H_{t'/t}(t)$ from $H_{k/t}(t)$ and use the reversed comparison for the smaller order.

Suppose the current triple is $(s,p,q)$ with spectators $p,q$ and grow the first side to $k>s$. Permuting axes in the raw log partitions gives exactly
$$
 H_{s/t}(t;k,p,q)=H_{k/t}(t;s,p,q)-\frac{s}{t}H_{k/s}(s;t,p,q).    \tag{2}
$$
The plain comparison drops the last nonnegative cost and uses $h_{k/t}(z)$ as an upper bound. On the first ever change use $(k/4)\log(1+U(4;5,5,5))$ instead, since the normalized trace at $k$ is at least one. Invert at order $s/t$ after each change, rounding the new parameter down.

For some steps save information when a previously visited spatial **cube** has side $t$. Suppose the saved clock is $a<t-1$ and its parameter is $z_a$ for order $t/a$. Take $a<u<t<s<k$ with $p,q\in\{s,k\}$. On the rotated triple $(t,p,q)$ write $E(v)=U(v;t,p,q)$ and $D(v)=\log(1+E(v))$. Work first under $E(s)<\rho$ for $0<\rho<1$. Apply the plain comparison on the saved cube to grow two axes to $p,q$. If $h_{t/a}(z_1)\ge h_{p/a}(z_a)$, this gives
$$
 D(a)-\alpha D(t)\le B=\alpha h_{q/a}(z_1),\qquad \alpha=a/t.
$$
Start at $y=B/(1-\alpha)$ since $D(t)\le D(a)$. By log convexity of $E$ at $a,t,s$, each of the 14 updates
$$
 y\gets B+\alpha\log(1+(e^y-1)^{(s-t)/(s-a)}\rho^{(t-a)/(s-a)})
$$
still bounds $D(a)$ from above. Put $C=e^y-1$.

## 3. Keeping more of the earlier trace

For $\zeta\le z_+$ use pressure monotonicity in the second period from $t$ to $s$, and the binary comparison on the incoming triple, to obtain
$$
 D(u)-\frac usD(s)
 \ \ge\ \frac us H_{t/u}(u;s,p,q)
 \ \ge\ \frac ts[Y((u/t)z_+)-(u/t)Y(z_+)]=:B_0.                   \tag{3}
$$
For the first inequality expand the log partitions and use axis symmetry. For the second, match the cost at $u$ of order $t/u$ to a binary parameter $x$. Lift the order to $s/u$ and subtract $(s/t)H_{t/u}(u)$ to see $\zeta\ge tx/u$. If that cost is at least $(t/u-1)\log 2$, its lower bound is immediate from $h_{t/u}(0)$. The binary expression on the right of (3) is decreasing in $z_+$.

In particular $E(u)\ge S=e^{B_0}-1>0$. Keeping $D(s)$ instead of dropping it now improves this estimate. Put $d=(s-u)/(u-a)$. Log convexity on $a,u,s$ gives $E(s)\ge S(S/C)^d$. Consequently each of three successive updates
$$
       S\gets\exp\left(B_0+\frac us\log(1+S(S/C)^d)\right)-1          \tag{4}
$$
is a valid lower bound, even if a larger value eventually makes the case $E(s)<\rho$ impossible.

Set $\sigma=k/s$, $e=(k-s)/(u-a)$, $x_0=\rho^{-(u-a)/s}$, $x=C/S$, and $f(v)=v^{-d}(\sigma-v^{-e})$. For $E(s)\ge\rho$ the lower bound $H_\sigma(s)\ge h_\sigma(-\log\rho)$ follows from the largest-atom comparison. In the other case, index the excited energies by $\lambda_i$ and put $v_i=\exp((u-a)\lambda_i)>x_0$. The weights proportional to $e^{-u\lambda_i}$ have mean of $v_i$ at most $C/S$. Thus $x\le x_0$ rules this case out.

When $x>x_0$, require $f(x)>0$, $f'(x)<0$ and
$$
 \sigma d(d+1)x^e>(d+e)(d+e+1),\qquad
 f(x)+f'(x)(x_0-x)\le f(x_0).
$$
The tangent at $x$ then supports $f$ from below on $[x_0,\infty)$. Indeed $f''$ changes sign once from negative to positive, $x$ is in the convex part and the endpoint check suffices on the concave part. The weighted average of $f(v_i)$ is at least $f(x)$. Since the logarithm has derivative at least $1/(1+\rho)$ between $0$ and $E(s)$, it follows that
$$
 H_\sigma(s)\ge\frac{\sigma E(s)-E(k)}{1+\rho}
                \ge \frac{S f(x)}{1+\rho}.                         \tag{5}
$$
Write $B_*$ for the lesser of this and the large-trace bound, using the latter alone if the small-trace case is impossible. Use zero if any tangent condition is inconclusive. A rounded-down $x_0$ still works throughout.

On $z\le\zeta\le z_+$ use (5) in (2). On $\zeta>z_+$ use the plain bound starting at $z_+$. The resulting upper bound on the outgoing cost is
$$
 \max\{h_{k/t}(z)-(s/t)B_*,\,h_{k/t}(z_+)\}.                       \tag{6}
$$
The verifier takes the minimum over the plain bound and all nine choices $z_+-z\in\{1/16,1/64,1/256\}$, $\rho^{-1}\in\{1200,6000,25000\}$. It uses $u=\max(a+1,\min(t-1,\lfloor(4t+2)/5\rfloor))$. All accepted inversions explicitly check the strict inequality at the lower endpoint. In particular the code encloses $h_\sigma(-\log\rho)$ as a whole before taking a lower endpoint.

## 4. Side lengths, rectangles and the infinite tail

Start with $t=4,s=5$ and grow to the first side in the table. After each triple of changes to $k$, increase the clock by one and multiply the lower parameter by $(t+1)/t$. Now the new side is $k$. For subsequent growth choose the larger of $s+1$ and $\min(\operatorname{round}(r(t+1)),t+1+D)$, using nearest integer with even ties. At the final step to clock 1800 choose side 3600.

| Input in $10^{-8}$ | First side | $r$ | $D$ | Minimum rate on direct branches | Rate after tail allowance |
|---:|---:|---:|---:|---:|---:|
| 132606 | 7 | 1.42 | 15 | 0.50565984 | 0.50398996 |
| 225415 | 8 | 1.46 | 28 | 0.25175110 | 0.25008123 |
| 284326 | 8 | 1.55 | 68 | 0.08908291 | 0.08741303 |
| 272087 | 8 | 1.55 | 46 | 0.12754678 | 0.12587668 |
| 268955 | 8 | 1.53 | 44 | 0.13668322 | 0.13501317 |
| 283798 | 8 | 1.55 | 68 | 0.09090867 | 0.08923882 |
| 279159 | 8 | 1.55 | 60 | 0.10619416 | 0.10452433 |

At each step save the cube bounds at the old clock for all newly crossed sides $M\in(s,k]$ needed later. For $M<k$ use the plain triple of changes to $M$. For $M=k$ use the actual triple. Lift the resulting order $s/t$ to $M/t$ by binary comparison. This supplies the earlier cube required in §2. Use (6) only on the 66 steps $6\le t<72$.

For a fixed target, clip every nominal side to the corresponding target length. Plain changes still apply because an active side starts at its nominal old length and a smaller order costs less. Frozen sides require no change. For the first raw estimate, a frozen first side allows the same upper bound on the original order by monotonicity. When (6) is used, its exact spectator geometry is needed only if all target lengths are at least $k$. With one or more frozen axes, the verifier checks that two full plain changes already give a stronger parameter than the three improved changes. With partial clipping and no frozen axes, one active order has numerator at most $k-1$. Check all three positions for that numerator with the other two at $k$. This exhausts the rectangles since each plain update is monotone in the incoming bound and the growth order.

For each $140\le T<1800$ also start from the main state at $t=T-1$ and change directly to $2T$ using only the plain rule. This is a separate estimate at each clock. The constant in the penultimate column bounds the resulting parameter divided by $T$ from below. At $t=1800$ subtract $3.003/(t-1)$ from $z_t/t$. Apply the [infinite tail estimate](WILSON_ENTROPY_EXTENSION.md#5-carrying-a-power-sum-between-integer-clocks) with $z_t>15$ and $tg>15$. Each following step costs at most $3.003/t^2$ in rate, covered by the decrease of this allowance. This proves (1).

## 5. Numerical scope and a rounding check

Run `python3 -B scripts/wilson_swarm_sectors.py` and `python3 -B scripts/wilson_swarm_819_sectors.py` followed by `python3 -B scripts/wilson_swarm_bridge.py` to replay the revised arithmetic. The last script reads the fourth-moment records and verifies each requested rational gap against both lower endpoints. The lower endpoints were reproduced at both 160 and 256 bits. It does not read the rounded output of the Gemini clock program.

In the [Wave 8 implementation](mass_gap_swarm_20261221/route_a_pressure/wave8_3clock_extreme.py), rounding a lower endpoint to the nearest six decimals can round **up**. For example the original schedule for input $0.003000$ gives a lower endpoint near $0.01204374406$. This supports $0.012043$ at six decimals. The displayed $0.012044$ needs an additional estimate. The gap itself could be larger. There is a separate [shorter-ring issue](WILSON_AVERAGE_CUT.md#5-which-two-cuts-and-a-counterexample) for converting mutual information to a purity input. None of the rows here uses that conversion.
