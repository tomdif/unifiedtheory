# A single Wilson trace test for a continuous range of aspect ratios

22 December 2026 · [Interval replay](scripts/wilson_aspect_seed.py) · [Record](data/wilson_aspect_seed.json) · [Lean comparisons](UnifiedTheory/Audit/WilsonAspectSeed.lean) · [Cut information](WILSON_CUT_INFORMATION.md) · [Gemini Wave 12, Route A](mass_gap_swarm_20261221/route_a_pressure/WAVE12_RG_EXIT_AND_CONTINUUM_OS.md)

## 1. A sufficient condition at any bare coefficient

Use the ordinary isotropic periodic four-dimensional $SU(2)$ Wilson law at one coefficient $b\ge0$, with all electric sectors. In units of the Perron eigenvalue let $U(a;\mathbf M)$ be the excited trace at time $a$, and $z(a;\mathbf M)=1+U(a;\mathbf M)$. Use positive transfer, axis exchange, and the [binary comparison](WILSON_ENTROPY_EXTENSION.md#5-carrying-a-power-sum-between-integer-clocks) with the [earlier time comparison](WILSON_SWARM_BRIDGE.md#3-keeping-more-of-the-earlier-trace). Here is a conditional result, independent of the small-coupling path budgets.

Take even $n$, put $m=\lceil n/40\rceil$, and suppose $39m\le n$. This includes **every even $n\ge1522$** and every multiple of 40. At any integer $0<a\le n/2$ put $v=n/a$. The test is
$$
 \boxed{\displaystyle
       \log z(a;n,n,n)\le B(v):=\log(1+e^{-6.785/v}).}             \tag{1}
$$
It gives on every spatial rectangle
$$
 \boxed{\displaystyle
   U(T;\mathbf M)\le e^{-T/(25n)}
   \quad(T\ge n/2,\ n\le M_i\le2T),\qquad
   \gamma(\mathbf M)\ge\frac1{25n}\quad(M_i\ge n).}               \tag{2}
$$
All lattice lengths and $T$ are integers. For the gap fix the rectangle and let $T$ increase. The [signed slab estimate](WILSON_SLAB_PERIODS.md#4-observations-up-to-half-the-period) then gives for real $|F|\le1$ of width $0\le2w<L$ on a cube of side $L\ge n$
$$
    \nu_{F-\mathbb E_L F}(E<1/(25n))\le4\exp(-(L-2w)/(25n)).
$$
The bound covers the whole spatial cut. If the lattice spacing is $\ell$ and $n\ell\le R$ uniformly, the lattice rate in physical units is at least $1/(25R)$. Establishing (1) on such a refining family, constructing nontrivial continuum fields and passing to the reconstructed theory remain necessary.

The [full character recursion](WILSON_MK_INTERVAL.md#4-a-missing-comparison-involving-ordinary-integrals) gives a concrete example of how a bound on a normalized partition ratio could supply (1), with the required comparison between the two actions still open.

For $a=2s$ the [two-cut bound](WILSON_CUT_INFORMATION.md#2-a-quadratic-penalty-on-the-actual-cut-distribution) makes $F_d+\zeta\le B(v)-2d_\epsilon$ sufficient, where $d_\epsilon=-\log(1-2\epsilon^2)$. Here the time circle has length $2s$ and $F_d$ uses the law with both halves restricted. One may also use [a subset of the fitted terms](WILSON_CUT_INFORMATION.md#8-dropping-a-set-of-observations-from-the-fitted-test) with the indicated ordinary information for the other terms. The following entries are rounded down.

| $v$ | $\log z$ ceiling | $F_d+\zeta$ ceiling at $\epsilon=0.005$ | $B(v)/v^3$ |
|---:|---:|---:|---:|
| 2 | 0.033071567 | 0.032971564 | 0.004133945 |
| 2.2 | 0.044755010 | 0.044655008 | 0.004203137 |
| 2.25 | 0.047855056 | 0.047755053 | 0.004201266 |
| 2.5 | 0.064167694 | 0.064067691 | 0.004106732 |
| 3 | 0.099100000 | 0.098999997 | 0.003670370 |
| 4 | 0.168366193 | 0.168266190 | 0.002630721 |

## 2. Passing to a common time

Write $C=6.785$. By monotonicity of sequence norms, (1) gives
$$
 U(n/2)\le U(a)^{n/(2a)}\le e^{-C/2}=:u .
$$
This permits one proof for all $v\ge2$. We use the Hölder argument of Gemini's Lemma 12.1 at only two later clocks. Write $H_r(t)=r\log z(t)-\log z(rt)$, $Y(x)=\log(1+e^{-x})$, $h_r(x)=rY(x)-Y(rx)$. For $1<p<2$ and $x_j=\lambda_j^{n/2}$ on the excited states, let $A=\sum x_j^p=u^p w$ with $0\le w\le1$. Hölder gives $\sum x_j^2\ge u^2 w^{1/(p-1)}$. Therefore
$$
 H_{2/p}(pn/2)\le\frac2p\log(1+u^p w)-\log(1+u^2 w^{1/(p-1)}).
$$
The derivative of the right side with respect to $w$ is nonnegative if $2(p-1)/(p(1+u^p))\ge u^{2-p}$. In that case the value at $w=1$ gives the upper bound $h_{2/p}(pC/2)$.

Use lengths in units of $m$ for the rest of the calculation. Put $N=n/m\in[39,40]$. For $t=21,24$ take $p=2t/N$ so $21/20\le p\le16/13$. The replay checks
$$
 \frac{2(1/20)}{(16/13)(1+u)}>u^{10/13}.
$$
Thus at clock $tm$ we have the binary parameter $Ct/N$ at order $N/t$ on the original cube. The order represents the actual integer side $n$. All transfers evaluated here have integer periods.

For clarity, the [plain spatial comparison](WILSON_SWARM_BRIDGE.md#2-changing-a-single-side) enlarging one side $s$ to $k$ at clock $t$ chooses a lower parameter $z'$ with
$$
 h_{s/t}(z')\ge h_{k/t}(z).                                        \tag{3}
$$
This works for each axis. $h_r$ increases in $r$ and decreases in the positive parameter. Hence on an interval $N\in[l,r]$ start at $Ct/r$ and use order $l/t$ on the left of (3) for three changes to 40. On 256 equal intervals the resulting parameters multiplied by $40/t$ are at least $6.78172475$ and $6.78103977$, respectively. This also covers unchanged or partially enlarged axes. We may lift the final order to $40/t$. Save the side 40 cube at clock 21 and start the main calculation at clock 24, in both cases using only $6.78t/40$.

For $n/2\le T<24m$ use the raw time $n/2$ bound directly. Enlarge to at most $48m$ in each direction, using $(96/39)Y(C/2)$ for the first right side and $h_{96/39}$ thereafter. Each inversion uses order 2. The resulting parameter is at least $2.6766>20/975\ge (n/2)/(975m)$. Raising the time to $T$ by sequence norm monotonicity gives (2) since $975m\le25n$.

## 3. Propagation and sides that stop between two steps

At an incoming clock $t$ and nominal side $s$, write $z$ for the parameter with $H_{s/t}(tm)\le h_{s/t}(z)$. After changing all three spatial sides to $k$ at the same clock, increase to $t'$ with $t<t'\le s<k$. The [binary time comparison](WILSON_SWARM_BRIDGE.md#2-changing-a-single-side) multiplies the outgoing parameter by $t'/t$ at the new order $k/t'$. This follows by subtracting $(k/t')H_{t'/t}(tm)$ from $H_{k/t}(tm)$ and comparing the smaller and larger orders in opposite directions at the matching binary parameter.

Use $t'=t+1$ until $t=1388$, then $t'=\min(15000,t+\lfloor t/50\rfloor)$. Take $k$ to be $1.68t'$ rounded to nearest with even ties, except for the last step to $k=30000$. At $40\le t<390$, for the **full** cube use [the earlier-trace saving](WILSON_SWARM_BRIDGE.md#3-keeping-more-of-the-earlier-trace), with the [32 interval bounds and final ray](WILSON_820_REPLAY.md#4-independent-clock-calculation) and the parameter choices of [the extended schedule](WILSON_820_REPLAY.md#5-reaching-every-clock-from-four). The spectators are $(s,s),(s,k),(k,k)$. The earlier cube of side $t$ comes from the clock at which this side was reached or crossed. For each strictly intermediate side save a separate plain triple at the crossing clock. For $t=40$ use the time 21 estimate in §2. All cubes used for this saving are full cubes, calculated independently of the desired rectangle. Use (3) without a saving on every other step.

For an arbitrary target $M_i\ge n$, the actual sides are $\min(sm,M_i)$. The targets need not be divisible by $m$. This matters when one of the changes stops just short of $km$. A partial step can cost almost as much as three full plain changes. Rounding down the side by a whole unit of $m$ would lose these targets.

* If all targets reach $km$, use the full calculation. If the nominal step uses only (3), that calculation also works for all shorter targets.
* Otherwise, on a step with a saving use the lower bound from **three plain changes** and increase the clock as usual. At least one axis has now reached its target. At the very next step there can be at most **two** active axes, and each costs at most the corresponding full plain change. The replay compares the parameter after those two changes to the main parameter at that step, before multiplying both by the same clock ratio. The former is larger in all 350 cases, with minimum difference at least $0.001611357853$.
* This restores the main lower bound. The same argument may be used again as soon as needed. The [paired-step induction](UnifiedTheory/Audit/WilsonAspectSeed.lean) also covers two such pairs in succession. The last possible outstanding loss has been recovered by clock 391.

To cover $tm\le T<t'm$ take the smaller of the main and possible outstanding lower parameters at $t$. On a separate branch apply (3) three times to reach sides up to $2t'm$ while keeping the old clock. All 1485 resulting parameters divided by $t$ are at least $0.001259604180>1/975$. This gives the claim at $T$ by the sequence norm comparison, even if the requested sides exceed $2tm$.

At the terminal clock the main lower parameter satisfies
$$
 z_{15000}\ge18.894062709942,\qquad
 \frac{z_{15000}}{15000}-\frac{3.003}{14999}\ge0.001059390833>\frac1{975}.
$$
Now use [the infinite tail](WILSON_ENTROPY_EXTENSION.md#5-carrying-a-power-sum-between-integer-clocks) in units of $m$. The proof uses only ratios of lengths. With nominal side $2t$ and $c=3.003$ the three changes to $2(t+1)$ spend at most $c/t$ in parameter for $z_t\ge15$. The [same derivative bounds](WILSON_820_REPLAY.md#5-reaching-every-clock-from-four) hold here since $t\ge15000$. The rate loses at most $c/t^2$. Hence $z_t/t\ge1/975+c/(t-1)$ throughout the tail, with $t/975>15$. After enlarging space and before changing time, the parameter still exceeds $t/975$. Raise the time by sequence norm monotonicity for every intervening integer $T$. This proves (2).

## 4. Which aspect gives the most room per unit volume?

For comparison with Gemini's Theorem 12B, divide the ceiling by $v^3$ at fixed temporal length. The values at $2.2$ and $2.25$ already exceed the largest tabulated Wave 12 value. Their ordering also shows why the table alone cannot establish a global optimum at $9/4$. This comparison concerns the certified sufficient condition. It makes no assertion of extensivity of $I_P$ or of optimality over other proof methods.

For any fixed penalty $d\ge0$, put $x=C/v$. Then
$$
 \frac{B(v)-d}{v^3}=\frac{x^3(Y(x)-d)}{C^3},\qquad
 \frac{d}{dx}\big[x^3(Y(x)-d)\big]=
 \frac{x^2}{1+e^x}\,S_d(x),\quad S_d(x)=3(1+e^x)(Y(x)-d)-x .
$$
Since $Y(x)\le e^{-x}$, we have $S_d'(x)=3e^x(Y(x)-d)-4\le-1$. For $d=0$ and $d=2d_{0.005}$ the signs at $3$ and $C/2$ are opposite. The maximizer on $v\ge2$ is unique in each case. Interval bisection puts it in $[2.211056615093,2.211056615094]$ for the trace and $[2.215595972896,2.215595972897]$ for the fitted threshold. For integer geometries one can use a nearby rational aspect such as $11/5$.

Run `python3 -B scripts/wilson_aspect_seed.py` or add `--bits 256`. Both precisions produce the same record. The [Lean checks](scripts/CheckWilsonAspectSeed.lean) cover paired-step induction, scaling, the terminal reserve induction and scalar derivatives. The transfer inequalities and the finite interval calculations remain separate inputs. This replay uses no sampled Wilson configurations, determinant budgets or assumption about an approximate renormalization map.
