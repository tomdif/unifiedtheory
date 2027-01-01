# Using the same momentum sectors on both sides of a Wilson half shift

30 December 2026 (New York) · Proof for review · [Fractional powers](WILSON_FRACTIONAL_SHIFTS.md) · [One-step signs](WILSON_ONE_STEP_SIGN_RECORD.md) · [Middle interval](WILSON_LOOP_CONCENTRATION.md#consequence-for-the-remaining-estimate) · [Longer prefix](WILSON_BOUNDARY_RECORD_GAIN.md#7-conclusion-and-the-missing-bound) · [Probability test](WILSON_LATE_RECORD_BOUND.md#4-consequences-for-the-mass-test) · [Plaquette test](WILSON_SEAM_CONTRAST.md) · [Repetition thresholds](WILSON_REPEATED_STEPS.md#4-why-four-repeats-preserve-the-allowance) · [Checks](scripts/check_wilson_shifted_sectors.py) · [Record](data/wilson_shifted_sectors.json) · [Lean](UnifiedTheory/Audit/WilsonShiftedSectors.lean)

The [joint moment estimate](WILSON_JOINT_SHIFT_MOMENTS.md) also uses the same eigenvalues at $4N/3$. For even $N\ge8192$ it raises the first allowance to $.10330$ and gives $.41542/N$ at $.097382$.

## 1. Two sufficient bounds

On the ordinary isotropic four-dimensional Wilson lattice at one positive bare coefficient write $T_c$ for the positive gauge-projected transfer on spatial sides $c$, $\ell_c$ for its Perron root, $Q_c=T_c/\ell_c$ and $U_t(c)=\operatorname{Tr} Q_c^t-1$ including all electric sectors. Use the [finite transfer and period identities](WILSON_HALF_SHIFT_AMPLIFICATION.md#2-the-half-shifts-and-their-absolute-bounds) and the [fractional power comparison (1)](WILSON_FRACTIONAL_SHIFTS.md#2-the-trace-statement). Set $s=2N$, initially with $N\ge 2$ divisible by three, or with **any** $N\ge8192$. The following are separate implications. The gap $\gamma(c)$ is above the Perron state in units of one tick.

| Sufficient bound on $U_N(s,s,s)$ | Bound on $U_{\lfloor8N/3\rfloor}(2s,2s,2s)$ | Lower bound on $\gamma(c)$ for every $c_i\ge4N$ |
|---|---|---|
| $.097382$ | $.0388$ | $.02726/N$ |
| $.09720$ | $.0385$ | $.08376/N$ |

These estimates are for sizes starting at $4N$. The [earlier bound with input $.09590$](WILSON_FRACTIONAL_SHIFTS.md#2-the-trace-statement) also covers sides between $2N$ and $4N$ under its own divisibility condition. The gain here comes from the special ratio $s/N=2$. When a translation by $s$ is used to change clocks, the resulting spatial box is exactly the preceding box. Its different signed traces are constrained by a single common list of momentum weights.

For the [sign experiment](WILSON_ONE_STEP_SIGN_RECORD.md#1-the-shorter-experiment) with fixed physical $N/D\to P$ for $D$ ticks per unit, the respective sufficient upper limits on the **affinity deficit** are
$$
              \boxed{.04540\quad\text{or}\quad .04532 .}           \tag{1}
$$
Section 5 gives the quantifiers and the continuum assumptions. This is a change to the sufficient test. A Wilson upper bound at either number is open.

## 2. An exact difference of two sector weights

Let $c_q$ have $q$ sides $2s$ and $3-q$ sides $s$, for $0\le q\le3$. Suppress unchanged spectators. On the $q$ doubled axes the translations by $s$ are commuting involutions. An eigenvector odd on precisely the subset $A$ has relative eigenvalue $y$ for $Q_{c_q}^N$. Let $b_{q,A}$ be the sum of such $y$ excluding the Perron state. It depends only on $h=|A|$, and we write $b_{q,h}$ for this **one-subset** mass. Put
$$
       V_q=U_N(c_q)=\sum_{h=0}^q\binom qh b_{q,h},
             \qquad X_q=U_{2N}(c_q).
$$
Each eigenvalue in a subset with $h$ odd axes occurs there with multiplicity at least $2^h$. Indeed reflection reverses each momentum label independently and an odd label on a side $2s$ with $s$ even cannot be $0$ or $s$. Hence for $p\ge1$,
$$
   U_{pN}(c_q)\le
       M_{q,p}(b_q)=\sum_{h=0}^q\binom qh 2^h(b_{q,h}/2^h)^p.     \tag{2}
$$
At real exponents $U$ denotes the spectral sum only. To prove (2), each $y$ is at most $b_{q,h}/2^h$ and $y^p\le y(b_{q,h}/2^h)^{p-1}$.

At a change $q-1\to q$ single out the newly doubled axis $i$. Write $c^-=c_{q-1}$ with the shortened side in position $i$. On $c^-$ let $S_i$ be the translation by $N$ on this side of length $s$. For each subset $B$ of the other $q-1$ doubled axes let $t_B$ be the **signed** excited trace at time $2N$ on $c^-$ in sector $B$, with the sign from $S_i$. Thus
$$
       |t_B|\le b_{q-1,h}^2/2^h,\qquad h=|B|.                    \tag{3}
$$
This follows by summing $y^2$ on the preceding box. In particular the bound for each $B$ uses only the preceding mass on that same subset.

With $C=\ell_{c^-}^{2N}/\ell_{c_q}^N$, the exact identity is
$$
   \boxed{\displaystyle
       b_{q,h}-b_{q,h+1}=\mathbf1_{h=0}(C-1)+C\,t_B
                            \quad(0\le h<q).}                     \tag{4}
$$
To see this, close time $N$ by a translation by $s$ on $i$ and on any subset $J$ of the remaining doubled axes. In the time and $i$ plane the periods are $(N,s),(0,2s)$, carrying the spectator shifts on the first. Twice the first minus the second gives $(2N,0)$ modulo spectator periods. Retaining the first and using the new period changes the integer basis with determinant of absolute value one. Reading along $i$ gives time $s=2N$, the spatial side $2N=s$ in place of the former time direction, and the closing $S_i$ together with the shifts on $J$. The ratio of the Perron factors is $C$.

Multiply this identity of the two normalized readings by $(-1)^{|J\cap B|}$ and average over $J$. For a sector $A$ on the other axes the resulting coefficient is one for $A=B$ and zero otherwise, by summing each sign separately. On the new box the extra shift on $i$ subtracts the odd sector from the even sector. On the preceding box it leaves the sign of $S_i$. In each reading the Perron contribution survives precisely for $B=\varnothing$. This gives (4), including the $C-1$ term. Nothing here requires the signed excited traces to be nonnegative.

## 3. Propagating the common constraints

Pressure monotonicity and ordinary interchange of axes give
$$
      1\le C,\qquad C^2=\frac{1+X_q}{1+U_{4N}(c^-)},
                    \qquad 1+V_q\le C(1+V_{q-1})^2 .             \tag{5}
$$
Indeed the normalized infinite-time pressure is larger on the shortened spatial box, and $Z(2N,c_q)=Z(4N,c^-)$. Finally $Z(N,c_q)\le Z(N,c^-)^2$ by taking the power norm in direction $i$. In particular $C\le\sqrt{1+X_q}$. Given $V_{q-1}\le v_-$ we can start with $X_q\le V_q\le(1+v_-)^4-1$ by using $C\le\sqrt{1+V_q}$.

Keep a scalar bound $v_-$ and a finite set of nonnegative vectors $\mathcal B_-$ such that $b_{q-1}$ is bounded coordinatewise by **one convex combination** of its vectors. Start with $v_-=u$ and $\mathcal B_-=\{(u)\}$ for an input $u$ in §1. Given an upper bound $x$ on $X_q$, put
$$
               c=\sqrt{1+x},\qquad v=c(1+v_-)^2-1 .
$$
For each $m\in\mathcal B_-$ use the box of differences $d_h$ with
$$
 \begin{aligned}
        -m_0^2 &\le d_0\le c(1+m_0^2)-1,\\
        -c\,m_h^2/2^h &\le d_h\le c\,m_h^2/2^h
                                            &&(1\le h<q).
 \end{aligned}                                                     \tag{6}
$$
In the calculation $m_0\le1$ at every input, as checked below. The lower bound in the first line uses $C\ge1$ and $1-m_0^2\ge0$.

The actual vector of differences in (4) belongs to the convex hull of these boxes. To check this, write the dominating combination as $\sum_m\theta_m m$. Then $b_{q-1,h}^2\le\sum_m\theta_m m_h^2$ by Jensen. Equations (3)–(5) put each difference between the $\theta$-averages of its respective two endpoints in (6). For each coordinate use its fractional position between those two averaged endpoints as the fractional position in every individual interval. Averaging these points with the same weights gives the desired vector, including degenerate intervals by choosing either endpoint. Each box is itself the convex hull of its vertices.

For each vertex $d$ put $g_h=\sum_{i=h}^{q-1}d_i$, with $g_q=0$. Construct a new vector
$$
      m'_h=\left[g_h+
             \frac{v-\sum_{j=0}^q\binom qj g_j}{2^q}\right]_+ .     \tag{7}
$$
With $V_q$ and the actual differences this formula before the positive part recovers $b_{q,h}$, since all successive differences and the weighted sum agree. Increasing $V_q$ to $v$ increases every coordinate. The formula before clipping is affine in $d$. Replacing negative coordinates at the vertices by zero can only increase the interpolated values. Therefore the set $\mathcal B$ of these vectors has the required common convex combination property at the new corner. Independent coordinate upper bounds would lose part of this information.

By (2), monotonicity and convexity,
$$
          U_{pN}(c_q)\le\max_{m'\in\mathcal B} M_{q,p}(m')
                                   \quad(p\ge1).                     \tag{8}
$$
In particular reduce $x$ by taking the smaller of the current bound and (8) at $p=2$. Recompute (6)–(7) from the **preceding** corner with that bound. Any finite number of passes works. At the end carry $v$ and the resulting set $\mathcal B$ to the next corner. There are at most $2,8,64$ vertices respectively. The proof requires no solution of a fixed point equation.

## 4. The numerical step with outward rounding

The [integer calculation](scripts/check_wilson_shifted_sectors.py) uses units of $10^{-26}$. It updates $x$ at most 80 times at each corner. These are upper bounds rounded further upward for display.

| $u$ | $q$ | $V_q$ | $X_q$ | $U_{8N/3}(c_q)$ |
|---|---|---|---|---|
| $.097382$ | 1 | $.215358$ | $.018537$ | $.003929$ |
| | 2 | $.507219$ | $.041207$ | $.009280$ |
| | 3 | $1.419808$ | $.134636$ | $.038788$ |
| $.09720$ | 1 | $.214907$ | $.018457$ | $.003906$ |
| | 2 | $.505941$ | $.040985$ | $.009211$ |
| | 3 | $1.414494$ | $.133499$ | $.03832$ |

For clarity, the upper endpoints in (6) are rounded up and the lower endpoints down. Compute the signed sums in (7) exactly in integer units, take the positive part, then round up. A rounding of each signed summand individually in the same direction would be unsafe. The script checks every $m_0\le1$ used in (6). For rational powers the [integer root routine](scripts/check_wilson_fractional_shifts.py) checks the two integer inequalities characterizing the upward rounded answer.

If $3\mid N$ the last column already bounds the desired integer-clock trace. Otherwise let $M$ be the displayed last entry for the relevant row and $m$ the corresponding target $.0388$ or $.0385$. By monotonicity and log convexity of the excited sum,
$$
       U_{\lfloor8N/3\rfloor}(c_3)
        \le U_{8N/3-1}(c_3)
        \le 2^{3/(5N)}M^{1-3/(5N)}<m,\qquad N\ge8192 .            \tag{9}
$$
Here $V_3\le 2$. For the last inequality the script checks just the first 32 terms in the binomial expansion of $(1+(m/M-1))^{5\cdot8192}$ exceed $(2/M)^3$.

Apply [the fractional power comparison §2](WILSON_FRACTIONAL_SHIFTS.md#2-the-trace-statement) starting at $s_1=4N$, $a_1=\lfloor8N/3\rfloor$. We have $3/2\le s_1/a_1\le2$. The $.0388$ and $.0385$ rows respectively give $G=.10904903$ and $.33505968$. Dividing by $4N$ proves the bounds of §1, including
$$
         U_t(c)\le e^{-Gt/(4N)}
                  \quad(t\ge 2^{16}\cdot4N,\ 4N\le c_i\le2t).     \tag{10}
$$
The proof only needs estimates on triples starting at $4N$. There is no interpolation through sides between $2N$ and $4N$ in this first step.

## 5. What this changes for the sign test

Take the [one-step design](WILSON_ONE_STEP_SIGN_RECORD.md#1-the-shorter-experiment), or any of its extensions including the [hybrid design](WILSON_ONE_STEP_SIGN_RECORD.md#the-original-uniform-slabs). Use $4\mid N$ and the same bare coefficient as the actual reference lattice at that mesh. Let $B=1-\mathcal A(p,v)$, with $p$ the short joint and $v$ any product on the two lists. By the affinity ceiling there and by data processing for the subrecord,
$$
     (1-B-2\sqrt{\epsilon})_+^2(1+U_N(c_0))\le1,\qquad
                   \epsilon=224N^{-15}.
$$
The two strict rational comparisons are
$$
     (1-.04540)^2(1+.097382)>1,\qquad
     (1-.04532)^2(1+.09720)>1 .
$$
Thus if the mesh upper limit of $B$ is at most the indicated allowance, the corresponding trace bound in §1 holds eventually. The full-record implication needs no earlier trace bound. With the assumptions of [the larger initial interval](WILSON_LOOP_CONCENTRATION.md#1-result-and-inputs), one may instead impose either allowance on the expectation in [its equation (13)](WILSON_LOOP_CONCENTRATION.md#consequence-for-the-remaining-estimate). The initial loss is then $o(1)$, with the initial observations retained in the forecasts. The earlier $.04082$ test stays sufficient.

For a selected mass conclusion, use the [common-coefficient and reconstruction assumptions](WILSON_PAIRED_SLAB_INFORMATION.md#6-the-conditional-mass-implication) with $N/D\to P$ at one physical length $P>0$. Require the same loss allowance under refinement at each sufficiently large fixed reference period. Then take those periods large. As in that argument a bounded local insertion of fixed physical width fits with the remaining reflected time at least $2^{16}\cdot4N$, and the three reference sides are between $4N$ and twice that time for sufficiently large periods. Equation (10) bounds the excited columns there. The Perron column has no positive energies below $G/(4N)$ in tick units by §1. Equivalently one can apply the [signed spectral argument](WILSON_ENTROPY_SEED.md#signed-spectral-mass) to compact positive physical bands strictly below $G/(4P)$. With the stated selection hypotheses this gives respectively
$$
                    m_{\rm selected}\ge .02726/P
                  \quad\text{or}\quad m_{\rm selected}\ge .08376/P .
$$
These are conditional implications. No estimate on the Wilson value of $B$ at these thresholds or construction of the continuum theory follows from the changes of spatial size.

## 6. Verification

```sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_shifted_sectors.py | diff -u data/wilson_shifted_sectors.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_shifted_sectors.py --lean
```

The first command checks the first step in integer arithmetic, replays both required fractional rows at 160 and 256 bits against the saved record and checks the smaller integer tail criterion independently. In addition 27 free scalar geometries give 63 comparisons of the shifted readings and signed sector identities. The Lean run checks 232 named deductions across fourteen files, including fifteen here. These are algebraic and finite checks. The period changes, spectral argument, Wilson inputs and limiting hypotheses require mathematical review.
