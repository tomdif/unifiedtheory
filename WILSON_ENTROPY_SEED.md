# An earlier clock strengthens the one-scale Wilson gap test

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Earlier entropy comparison A40–53](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/barrier.md) · [Earlier cube thresholds A54–56](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/cubes.md) · [Interval checks](scripts/wilson_entropy_seed.py) · [Record](data/wilson_entropy_seed.json)

## 1. Results

This is an analytic argument for review. All boxes in one comparison carry the **same** bare coefficient $b\ge0$ of the ordinary periodic four-dimensional isotropic $SU(2)$ Wilson model. Include every electric sector. On the spatial cube of side $L$ in ticks, let $K_L$ be the positive transfer divided by its largest eigenvalue,
$$
   z_L(t)=\operatorname{Tr} K_L^t,\quad
   \gamma(L)=-\log\lambda_2(K_L),\qquad
   \mathcal P_n=\frac{z_{2n}(2n)}{z_{2n}(n)^2}.
$$
A missing second positive eigenvalue gives infinite gap. $\mathcal P_n$ is also the ratio of the ordinary partition at $(2n)^4$ to the square of that at $(n,2n,2n,2n)$.

For all sufficiently large integers $n$, with cutoff independent of $b$,
$$
 \boxed{\displaystyle
       \mathcal P_n\ge0.9369
          \quad\Longrightarrow\quad
       z_L(L)-1\le e^{-L/(60n)},\qquad
       \gamma(L)\ge1/(60n)\quad (L\ge2n).}                        \tag{1}
$$
The lower bound follows from the single second-eigenvalue contribution. [A40](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/barrier.md) used $0.9375$ and gave $10^{-10}/n$. The new argument measures a third time on an auxiliary rectangle. It also uses a differential lower bound on the rate of escape from the small-entropy interval.

There are two variants. For the raw four-cube integral $Z(n)$, and bulk log per site $f_\infty$, put
$$
         d_k(n)=k^4\log Z(n)-\log Z(kn),\qquad
         F(n)=\log Z(n)-n^4 f_\infty .
$$
With the same qualification on $n$ each row suffices for
$$
        z_L(L)-1\le e^{-L/(30kn)},\qquad
        \gamma(L)\ge1/(30kn)\quad (L\ge kn).                      \tag{2}
$$

| Sufficient input | $k$ | Earlier input [A56](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/cubes.md) |
|---|---:|---:|
| $d_2(n)\le0.0655439$ | 2 | $0.0648745$ |
| $F(n)\le0.0046367$ | 64 | $0.00459468$ |

Thus one sufficiently small scalar at a bounded physical size would suffice under the reconstruction assumptions in §8. For these thresholds the proof gives no effective starting tick count and no proof of smallness at such a size. The [integer induction](WILSON_FINITE_ENTROPY.md) gives explicit starting sizes for slightly stronger inputs. Smallness at a size diverging in physical units need not give a positive physical rate. A gap above several low levels is a different question, treated by the [multi-level criterion](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/three.md).

## 2. Limits, clocks and a binary comparison

For precision we give the compactness and boundary conventions used below. Suppose a conclusion fails on a sequence $n\to\infty$. Use $n$ ticks per rescaled unit, and subtract a constant per four-site so the pressure on the cube at 2 (or $k$ in (2)) is zero. Write $p$ for the limiting log partition divided by **rescaled** four-volume. All quantities below made of pressure differences are insensitive to that subtraction.

We use [the transfer extraction A42–43](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/barrier.md#2-a-limit-of-large-boxes-for-a-proof-by-contradiction). In (1) the pressure at $(1,2,2,2)$ is at most $-\log(0.9369)/16$. A spatial side may be read as time, so pressure is nonincreasing in each length and the log partition is separately convex. These statements follow respectively from the power norm inequality and Hölder. Consequently on the interior domain with at least three lengths $>2$ and the fourth $>1$ the pressures have a common upper bound. Under a bound on $d_k$ in (2) the upper bound at the unit cube applies on the larger domain with every length $>1$. A bound on $F$ gives $d_k\le k^4 F$. In each case a lower bound follows by extending all sides from the zero-pressure cube, one at a time. Indeed with one varying side the secant through $1,c$ bounds the drop from $c$ to $l\ge c$ by $(1-c/l)(p(1)-p(c))/(c-1)$, with spectators fixed and $c=2$ or $k$. Each new probe at 1 is bounded above by the original probe. This also gives continuity from above at the starting cube.

On compact interior rectangles extract locally uniform limits by secants and grid interpolation. For a fixed triple the log partition in the fourth length $l$ has the form
$$
            l\,d+\log\sum_i e^{-l E_i},\qquad
                   0=E_1\le E_2\le\cdots .                        \tag{3}
$$
Here $d$ is the leading slope after the subtraction. Indeed the finite leading slopes are bounded between a secant and the log partition divided by its time. Extract them and the ordered energies, admitting infinite energies. At any earlier admissible time the normalized sum is bounded. At later times its ordered weights are then bounded by $(C/j)^{1+\epsilon}$ on a neighborhood, giving convergence including time moments. The slope and spectrum are determined by the limiting clock function, by taking successive leading terms at infinity. This proves the convergence also for moving interior arguments, by extracting along a violating sequence. In particular the separate derivatives are continuous by secant squeezing. If $H_l$ is the Shannon entropy of the thermal probabilities, then
$$
           -\partial_{\log l}p=\frac{H_l}{\text{rescaled four-volume}} .
$$

Put
$$
 \begin{gathered}
 r=173/100,\quad a=1/r,\quad u=79/100,\quad \rho=1/25000,\\
 Y(x)=\log(1+e^{-x}),\quad v(x)=(1+e^x)^{-1},
 \quad H(x)=Y(x)+xv(x),\\
 G(x)=rY(x/r)-Y(x),\quad A(x)=v(x/r)-v(x)=-G'(x).
 \end{gathered}
$$
For a probability list $p_i$ with $-\log\sum p_i^r=G(x)<(r-1)\log 2$, use the binary list with odds $e^{-x/r}$. By [A41](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/barrier.md#1-one-dimensional-facts) the original largest atom is at least the binary largest atom, its entropy is at least $H(x/r)$, and the entropy after taking normalized $r$-th powers is at most $H(x)$. Also the total odds against a largest atom are at most $e^{-x/r}$ originally and $e^{-x}$ after powering.

We need the additional earlier-clock inequality
$$
             \log\sum_i p_i^u\ \ge\ Y(ux/r)-uY(x/r).               \tag{4}
$$
Here is the direction of the inequality. The largest atom exceeds $1/2$ by the $r$-moment. Merging the rest proves the asserted largest-atom bound. With $c=v(x/r)$, subtract the tangent at $c^{r-1}$ from the convex function $z^{(u-1)/(r-1)}$ and take its average at $z=p_i^{r-1}$ with weights $p_i$. The affine part has the same average for both lists. The residual on the largest atom alone dominates the whole binary residual by monotonicity above the tangent point. This proves (4) with zero masses omitted. The same argument with $-\log z$ and $z\log z$ gives the two entropy bounds. With $-z^{(w-1)/(r-1)}$ for $1<w<r$ it gives an **upper** bound on $\sum p_i^w$ by the binary value. All formulas extend to a point mass by limits.

## 3. The clock on a spatial cube

For a spatial side $s$ put $t=s/r$ and
$$
 q(s)=p(s,s,s,s),\qquad U(s)=p(t,s,s,s),\qquad
 R(s)=s^4[U(s)-q(s)].
$$
This $R$ is minus the log $r$-moment of the thermal probabilities at time $t$. Use $H_t,H_x$ on $(t,s,s,s)$ with clocks $t$ and any side $s$ respectively, and $H_0$ at the $s$ cube. Denote the derivative in $\log s$ by a dot. Then
$$
 \begin{aligned}
 -s^4\dot U&=r(H_t+3H_x),\qquad -s^4\dot q=4H_0,\\
 \dot R&=4R-rH_t-3rH_x+4H_0\\
       &\le D(x)-3r H_x,\quad
 D(x)=4G(x)-rH(x/r)+4H(x),\qquad R=G(x).                         \tag{5}
 \end{aligned}
$$
As long as the binary parameter exists in $(0,\infty)$ this is
$\dot x\ge(3rH_x-D(x))/A(x)$. A zero of $R$ cannot be left upwards, since $D<0$ at sufficiently large $x$ and $H_x\ge0$.

We will start at any side $s_0$ such that
$$
             \limsup_{s\downarrow s_0} R(s)\le G(x_0),
             \qquad x_0=6.7797 .                                  \tag{6}
$$
For (1), $s_0=2$. At clock 1 and spatial side 2 the purity assumption gives the order-two binary parameter $x_2\ge x_0$ because $\exp[-(2Y(x_0/2)-Y(x_0))]<0.9369$. At real clock $2/r$ the $r$-moment is the original purity divided by $(\sum p_i^{2/r})^r$. Apply the upper power comparison at $2/r$ with reference order 2. Thus the order-$r$ parameter is at least $x_2$. The pressure at the clock rounded up in ticks is no larger. For fixed $s>2$ monotonicity bounds $U(s)$ by this latter pressure, and $q(s)\to0$ as $s\downarrow2$. This proves (6) without requiring boundary convergence of the spectrum.

Take $x_c=6.7384$. The [interval certificate](scripts/wilson_entropy_seed.py) checks that the positive root $x_*$ of $D$ lies in $(6.80836404451,6.80836404452)$, and that
$$
   \frac{dD}{dG}\le1.645\quad (x_c\le x\le x_*),\qquad
   r^{1.645}[G(x_0)-G(x_*)]<G(x_c)-G(x_*).
$$
Uniqueness and the negative sign above $x_*$ follow from the decreasing quotient in §5 below. Thus (5) bounds the positive part of $R-G(x_*)$ by its initial value times $(s/s_0)^{1.645}$ up to the first exit through $G(x_c)$. No such exit occurs for $s_0<s\le r s_0$. This first interval supplies the previous size needed in the next estimate.

## 4. An earlier time forces spatial entropy

Suppose $s>r s_0$ and $R\le G(x_c)$ from just above $s_0$ through $s$. On the spatial triple with $i$ sides $s$ and $3-i$ sides $t$ write $Y_i(w)$ for the log trace in Perron units at time $wt$, and $E_i(w)=e^{Y_i(w)}-1$ for its excited sum. These indices label shapes, independently of the energy labels in (3). Put $P_i=t^4 p$ on the four-tuple with $i$ long sides $s$ and $4-i$ short sides $t$. Thus
$$
     P_i-P_{i+1}=r^{-i}\big[Y_i(1)-Y_i(r)/r\big]\ge0.
$$
The point of this arrangement is that $H_x$ is exactly the entropy of shape 2 at clock $r$.

### Upper bound at the first clock

For $i=1,2$, monotonicity bounds the pressure at time $at$ on this shape by the one on the spatial $t$ cube at that time. Subtracting the pressure on the shape at time $t$ gives
$$
 Y_i(a)-aY_i(1)\le ar^i[P_0+R(t)-P_i].
$$
Since $R(t)+Y_0(1)=rY_0(a)\le rY(x_c/r)=:F_*$ by the binary odds bound, we have
$$
     Y_1(a)\le F_*+aY_1(1),\qquad
     Y_2(a)\le r F_*+Y_1(1)+aY_2(1).                              \tag{7}
$$
No Perron estimate on an intermediate shape is used.

Start at $b_1=F_* /(1-a)$ and perform 16 replacements
$$
        b_1\longleftarrow \log\big(1+(e^{F_*+ab_1}-1)^r\big).
$$
At each step $Y_1(1)\le b_1$, first by monotonicity in time and then since the sum of $r$-th powers of the excited weights is bounded by the $r$-th power of their sum.

If $E_2(r)\ge\rho$ we already have $H_x\ge H(-\log\rho)$. Otherwise log convexity of the **excited** sum at $a,1,r$ gives
$$
          E_2(1)\le \big(E_2(a)^r\rho\big)^{1/(r+1)}.
$$
Set $B=r F_*+b_1$. Start at $b_2=B/(1-a)$ and perform 16 replacements
$$
         b_2\longleftarrow B+a\log\big(1+[(e^{b_2}-1)^r\rho]^{1/(r+1)}\big).
$$
By (7) each iterate bounds $Y_2(a)$. This retains the potentially appreciable term $aY_2(1)$ in (7). Outward rounding gives
$$
                           E_2(a)<0.068507.                          \tag{8}
$$

### Lower bound at a third clock

Read the **same** intermediate spectrum at $u=0.79$ with $a<u<1$. Enlarge its short spatial side $t$ to $s$ in the first pressure of the difference below. The second is already the cube of spatial side $s$ read at time $t$, after a permutation. This gives
$$
 \begin{aligned}
 Y_2(u)-(u/r)Y_2(r)
       &=ur^2 t^4[p(ut,t,s,s)-p(t,s,s,s)]\\
       &\ge ur^2 t^4[p(ut,s,s,s)-p(t,s,s,s)]\\
       &=r^{-1}[Y_3(u)-uY_3(1)]\\
       &\ge r^{-1}[Y(ux/r)-uY(x/r)] .
 \end{aligned}                                                     \tag{9}
$$
The last line is (4) on the current spatial cube. In particular it depends on the **current** value $x=x(s)$. The factor $1/r$ comes from the ratio of the spatial volumes. All these clocks are in the open extraction domain since $t>s_0$ and $a t>s_0/r$.

### Convert the three clocks to entropy

Put
$$
   l(x)=\exp([Y(ux/r)-uY(x/r)]/r)-1,\quad
   C=0.068507,\quad c=\frac{r}{u-a},\quad d=\frac{r-u}{u-a}.
$$
By (9), $S=E_2(u)\ge l(x)$. The function $l$ decreases because $v(ux/r)>v(x/r)$. In the small case $T=E_2(r)<\rho$, log convexity gives $T\ge l(x)(l(x)/C)^d$. We can retain the contribution of the different excitations to entropy as follows.

Write $w_i=e^{-\lambda_i}$ for the strictly positive excited weights at $r$. Each $\lambda_i>10$ by $T<\rho$. Under probabilities $w_i^{u/r}/S$ let $z_i=e^{\lambda_i/c}$. Then $\mathbb E z=E_2(a)/S\le C/S$. Set $f(z)=(1+c\log z)z^{-d}$. It is positive, decreasing and convex for $c\log z\ge10$ because
$$
         11d>c,\qquad 11d(d+1)>(2d+1)c.
$$
Use $\log(1+T)\ge T/(1+T)$ in the entropy at $r$. Jensen now gives
$$
 \begin{aligned}
 H_x &\ge \frac{\sum_i(1+\lambda_i)w_i}{1+\rho}
       =\frac{S}{1+\rho}\mathbb E f(z)
       \ge\frac{S}{1+\rho} f(C/S)\\
     &\ge \frac{l(x)}{1+\rho}
            \left(\frac{l(x)}{C}\right)^d
            [1+c\log(C/l(x))]=:B(x).                              \tag{10}
 \end{aligned}
$$
This remains valid when $T\ge\rho$. Indeed $c\log(C/l(x_c))>11$ so $B$ decreases on $x\ge x_c$, and $B(x_c)<H(-\log\rho)$. For $\rho\le T\le1$ merge the excited weights and use binary monotonicity. If $T>1$ no atom has probability above $1/2$, hence $H_x\ge\log2$.

## 5. Escape rate and finite lattice amplification

For $x_c\le x\le8$ the interval check uses 32,768 closed cells to verify
$$
     \frac{3rB(x)-D(x)}{A(x)}
                 > 0.0095+1.35(x-x_c).                           \tag{11}
$$
The check evaluates $B$ at the right endpoint for the entropy lower bound and encloses the other functions on the whole cell. For larger $x$ use
$$
    -D(x)/A(x)=x-3\frac{rY(x/r)+xv(x)}{A(x)}\ \ge\ x-6.26
                    \qquad(x\ge8).
$$
The quotient being subtracted, including the factor 3, is below $6.26$ at 8 and decreases with $x$. As in [A45–46](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/barrier.md#3-the-spatial-contribution), set $y=e^{-x/r}$. The quotient **without** the factor 3 equals
$$
 r\left[\frac{(1+y)\log(1+y)}{y}\frac{1+y^r}{1-y^{r-1}}
              +(1+y)\frac{y^{r-1}\log(1/y)}{1-y^{r-1}}\right].
$$
All factors increase with $y$ in $(0,1)$, the final fraction by monotonicity of $\xi/(e^\xi-1)$ in $\xi=(r-1)\log(1/y)$. The quotient diverges as $x\downarrow0$, proving also the root assertion in §3.

A first hit of $x_c$ from above after $r s_0$ is impossible by (5), (10) and (11). Now start the clock at side $r s_0$. Write $b_j$ for a positive lower bound on the left side of (11) on cell $j$, and $\Delta$ for the cell width. Integrating $1/\dot x$ gives a side ratio to $s_0$ at first passage of 8 of at most
$$
            T_8=r\exp\left(\sum_j\Delta/b_j\right)<68 .
$$
Starting above 8 is allowed. For each $i=8,8+1/16,\ldots,20-1/16$ set
$$
    c_i=i+D(i)/A(i),\qquad T_{i+1/16}=T_i\frac{i+1/16-c_i}{i-c_i}.
$$
On $x\ge i$ the decreasing quotient gives $\dot x\ge x-c_i$ and $0<c_i<i$. Thus from side $T_i s_0$ use the lower solution $c_i+(i-c_i)s/(T_i s_0)$ up to $T_{i+1/16}s_0$. Its ratio to $s$ decreases, and consecutive pieces join. The certificate gives $T_{20}<436$, $c_{20}<5.21$. Continuing with that final lower solution, and using $x\ge x_c$ before $T_8s_0$, proves
$$
                   x(s)\ge0.0336\,s/s_0\qquad (s>s_0).              \tag{12}
$$
Indeed $x_c/68$ and $(20-5.21)/436$ both exceed $0.0336$. This includes the point mass case with $x=\infty$. By the odds comparison the limiting excited sum at time $s$ is at most $e^{-x(s)}$, and at time $s/r$ at most $e^{-x(s)/r}$.

We record the finite-cutoff return explicitly. For any sequence with $L/n\to s>s_0$ finite, (3) and (12) give
$$
                  z_L(L)-1\le e^{-L/(30s_0 n)}
$$
eventually, with slack from $0.0336>1/30$. At a moving boundary $s=s_0=2$ in (1) take $t'=\lceil 2n/r\rceil$ and $v'=L/t'$. At order $v'$ the negative log moment on the $L$ cube is
$$
        (L/n)^4[p_n(t'/n,L/n,L/n,L/n)-p_n(L/n,L/n,L/n,L/n)].
$$
The first pressure is bounded by its value at the seed spatial side, and the second tends to zero by the secants in §2. Thus the upper limit of the moment cost is at most $G(x_0)$ by the argument of (6). Since $v'\to r$, the binary comparison bounds the upper limit of the excited sum at $L$ by $e^{-x_0}$. For an interior $s_0$ continuity gives the boundary value directly.

For unbounded $L/n$ first choose the fixed side $S=100000s_0$ and round $Sn/r$ to the nearest positive multiple $m$ of 100. Thus $rm$ is integral. On spatial side $rm$ the actual excited sum at time $m$ is eventually below $e^{-1941}$ by (12), since $0.0336(100000)/r>1942$. Enlarge the three sides successively to $2m$. In each step, for $Y$ denoting the Perron-normalized log trace on that box,
$$
       (r-1)Y_{\rm new}(m)\le rY_{\rm new}(m)-Y_{\rm new}(rm)
                        \le 2Y_{\rm old}(m)-Y_{\rm old}(2m).
$$
Use the power bound on the numerator at $m$ and interchange the old side with time in the denominator at $rm$. Thus after three changes the excited sum is at most
$\exp[(2/(r-1))^3e^{-1941}]-1<e^{-1937}$.

Use the [elementary doubling argument J44](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/criterion.md#1-a-finite-volume-amplification). At $t_j=2^j m$ let $u_j$ be the excited sum at time $t_j$ on spatial side $2t_j$. Growing the three sides by factors up to two costs at most a factor 70 in the excited sum when $u_j\le10^{-3}$, by the same power comparison. Squaring the time weights costs at most the square of their sum. Hence $4900u_j\le(4900u_0)^{2^j}\le e^{-1928\cdot 2^j}$. For $2t_j\le L<4t_j$,
$$
        z_L(L)-1\le (70 u_j)^{L/t_j}\le e^{-1928 L/m}
                          \le e^{-L/(30s_0 n)}
$$
eventually since $m/(s_0n)\to100000/r$. This last powering step keeps the rate. No passage to a continuum spectrum at growing arguments is needed. Together the compact and unbounded cases contradict every violating sequence in (1).

## 6. Two ordinary cubes

On a violating sequence for (2) use the extraction above with the $k$ cube as zero pressure. If $R(s)\le G(x_0)$ anywhere in $(r,k]$, use that interior side $s_0=s$ in §§3–5. The bound there implies (2) since $s_0\le k$, a contradiction. Thus $R(s)>G(x_0)$ throughout this interval.

There is a small gain from integrating the entropy at a different aspect ratio. Put $h=1.755$, $U_h(s)=p(s/h,s,s,s)$, $R_h(s)=s^4(U_h(s)-q(s))$ and $G_h(x)=hY(x/h)-Y(x)$. For $h<s\le k$, let $p_i$ be the thermal list at $s/r$. Then
$$
      R_h(s)=R(s)+h\log\sum_i p_i^{r/h}\ \ge\ G_h(x_0).
$$
Indeed in the binary range, $R(s)=G(x)$ with $x<x_0$. Apply (4) at power $r/h<1$ and use that $G_h$ decreases. Above that range the Shannon entropy at $s/r$ is at least $R(s)/(r-1)\ge\log2$, and Jensen gives $\log\sum_i p_i^{r/h}\ge(1-r/h)\log2$. This proves the inequality in both cases. Hence the entropy at $s/h$ is at least $H(x_0/h)$ by the same binary or Shannon comparison at order $h$. Integrate the first line of (5) with $h$ in place of $r$, discarding only nonnegative spatial entropy. This yields
$$
        U_h(h+)-U_h(k)\ge C_*(1-h^4/k^4),\qquad
        C_*=\frac{H(x_0/h)}{4h^3}.
$$
The pressure at the unit cube is at least $U_h(h+)$ in the lower limit. Also $k^4 U_h(k)=R_h(k)$ by the normalization. Therefore
$$
            \liminf d_k(n)\ \ge\ G_h(x_0)+(k^4-h^4)C_* .
$$
At $k=2$ the right side exceeds $0.0655439$. At $k=64$ its ratio to $k^4$ exceeds $0.0046367$. The second input in the table contradicts this by $d_k(n)\le k^4 F(n)$, since the pressure is above its bulk limit. This proves (2).

## 7. An upper bound for all slab readings

Use $k=2$ in (1) and the indicated $k$ in (2). Set $g=1/(30kn)$, write $S_T=z_L(T)-1$, and take $n$ sufficiently large as above. We first strengthen the trace conclusion. Each row gives $S_T\le M e^{-gT}$ for all **integer** $T$ in its range.

| Spatial side | Time | $M$ |
|---|---|---:|
| $L\ge kn$ | $T\ge 3L/5$ | 1 |
| $L\ge 7kn/6$ | $T\ge L/2$ | 32 |
| $L\ge 120000kn$ | $T\ge L/2$ | 1 |

For the last row, the argument of §§5–6 gives a starting $m\le(100000/r+1)kn$ with $4900u_0\le e^{-1928}$. Otherwise extract on a sequence with no such clock. The pressure bound forces a successful $s_0\le k$ as above and rounding $100000s_0n/r$ then gives just such a clock. For $L\ge2m$ choose $2t_j\le L<4t_j$. The power estimate in §5 works for every $T\ge L/2\ge t_j$.

For the other two rows it remains to treat bounded $L/n\to s\ge k$ on a hypothetical violating sequence. The gap already proved makes $S_T e^{gT}$ nonincreasing, so use the smallest time. For the first row the limit at $s/r$ has excited sum at most $e^{-x(s)/r}$ with (12). At the starting boundary in (1) use $t'$ and the unpowered odds bound of §5. Increasing to $3s/5$ powers this upper bound by $3r/5>1$. In each case there is strict slack against $e^{-gT}$.

For row two start the limiting comparison at side $v=rs/2>s_0$. At time $s/2$ the excited sum on that spatial cube is at most $e^{-x(v)/r}$. Apply the three spatial enlargements of §5 to reach $s$ at the same time. These comparisons pass to the limit by (3), with rounding by multiples of 100 and all clocks in the interior. With $B_0=(2/(r-1))^3$, the excited sum there is bounded by
$$
   \exp[B_0 e^{-x(v)/r}]-1\le
        B_0 \exp[B_0 e^{-x_c/r}]e^{-x(v)/r}<32e^{-s/(60k)} .
$$
For a point mass the first bound is zero. This proves the three rows by the same subsequence argument.

### Signed spectral mass

The [two-period calculation](WILSON_SLAB_PERIODS.md) also gives a bound without assuming a gap, and sharpens the shorter-period estimate below.

Let a real reading $F$ lie in a slab of width $w$ ticks. Allow **all** spatial links and arbitrary spatial growth. Write $d=L-2w>0$ and take a row above with $T=d$. Use the [reflected spectral measure D256](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md#3-from-varying-differences-to-a-fixed-spectral-interval) in tick energy, centered at the ordinary ring mean. Then
$$
 \boxed{\displaystyle
   \sup_{|F|\le1}\nu_{F-\mathbb E_LF}((-\infty,g))
       \le\frac{S_d+2S_{L-w}+S_L}{z_L(L)}
       \le 4M e^{-g(L-2w)}.}                                    \tag{13}
$$
The band includes signed zero, negative energies and differences between excited states. The constant has no dependence on the number of inputs to $F$.

Indeed let $A$ be the slab kernel with insertion $F$, including the boundary half weights, in Perron units. Its kernel is dominated in absolute value by $K_L^w$, so its operator norm is at most one. For a cut at $w=0$ use multiplication by $F$. In a transfer eigenbasis let $\lambda_j=e^{-E_j}$ with $E_1=0$. Centering by a scalar $b'$ subtracts $b'K_L^w$. In the reflected trace the band has weight
$$
 \frac1{z_L(L)}\sum_{E_i-E_j<g}\lambda_j^d
       |A_{ij}-b'\lambda_j^w\mathbf1_{\{i=j\}}|^2 .
$$
Use the orientation of $A$ with the long gap on its column index. Zero-eigenvalue columns vanish and such rows against positive columns carry no finite energy. Padding the support inside the slab also avoids null-space conventions. All positive diagonal entries are in the band, so the sum is minimized at $b'=\operatorname{Tr}(AK_L^{L-w})/z_L(L)=\mathbb E_LF$. For an upper bound substitute $A_{11}$ instead. This kills the entire first column in the band because $E_i\ge g$ for $i>1$. The remaining column norms are at most $1+\lambda_j^w$. Summing their squares with weight $\lambda_j^d$ proves (13).

### Rare readings

There is a variance version for a shorter ring of period $L'$ at **unchanged** spatial side and coefficient. For $2w<L'<L$ and a reading square integrable on both rings,
$$
 \nu_{F-\mathbb E_LF}((-\infty,g))
 \le e^{-g(L-L')}\frac{z_L(L')^2}{z_L(L)}
                           \operatorname{Var}_{L'} F .             \tag{14}
$$
Set $B=A-(\mathbb E_{L'} F)K_L^w$ and $d'=L'-2w$. As in (13) replace the centering by $A_{11}$ and remove $\lambda_j^{L-L'}\le e^{-g(L-L')}$ for $j>1$. By the triangle inequality the remaining weighted norm is at most
$$
   \left(\sum_{j>1,i}\lambda_j^{d'} |B_{ij}|^2\right)^{1/2}
                         +|B_{11}|\sqrt{S_{L'}}.
$$
Its square is at most $z_L(L')\sum_{i,j}\lambda_j^{d'}|B_{ij}|^2$ by Cauchy–Schwarz. Here the sum includes a full basis of rows $i$, including zero-eigenvalue rows. The latter sum represents the two touching reflected marks on the shorter ring, before dividing by the partition. Cauchy–Schwarz in the ordinary probability law bounds it by $z_L(L')\operatorname{Var}_{L'}F$. Truncation in both second moments extends the argument to unbounded readings.

For example choose $L'=\lceil L/2\rceil$ with $w<L/4$ in the last row. Then (14) allows even very rare readings normalized by their variance in that shorter ring. For normalization in the original ring one needs control of the variance ratio. In the Wilson model, if a link region has the same internal faces on both periods and $N_\partial$ faces cross its boundary, the conditional law inside relative to the free interior law is between $e^{-2bN_\partial}$ and $e^{2bN_\partial}$ by the range of each face price. Integrate the exterior and minimize the second moment about a constant to get $\operatorname{Var}_{L'}F\le e^{4bN_\partial}\operatorname{Var}_L F$ for readings of this region. The estimate helps if the boundary cost is dominated by $g(L-L')$. It need not be uniform during refinement of a fixed physical region. See [the rare-event limitation](WILSON_RARE_BAND.md#5-two-limitations-of-the-transfer-argument).

## 8. Applying the criterion

With the actual coefficients of a continuum sequence, let $D$ be the number of ticks per physical unit. A uniform certificate in (1) with $n\to\infty$ and $n/D\le U<\infty$ gives a finite-volume physical floor $1/(60U)$ at all sufficiently large spatial sizes. For (2) the floor is $1/(30kU)$. To turn these bounds into a statement about the continuum fields one must use the common-parameter, ordered-limit, approximation and reconstruction hypotheses, for example [the thermal implication following A56](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/cubes.md#3-consequence-on-the-scale-of-the-continuum-problem) and [D55–57](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/clocks.md). The doubled trace estimate in §5 has precisely the small starting value required there. We claim no field construction or proof that any of these seeds occurs in the continuum regime.

One equivalent input in (1) is a two-cut integral. In the shorter ring of time $n$ and spatial side $2n$ use even $n$ and opposite full cuts with joint density $p$. By [the four-cycle identity](WILSON_COARSE_PRESSURE.md#2-which-comparison-bounds-the-pressure-from-above),
$$
 \mathcal P_n=\int\sqrt{p(x,y)p(x',y)p(x',y')p(x,y')}\,dx\,dx'\,dy\,dy' .
$$
### Two information budgets

For an even period $T$ on that same spatial cube, let $q_T$ be the law of two records from which separate channels recover the two complete opposite cuts to joint $L^1$ error at most $\varepsilon$. The full cuts themselves have $\varepsilon=0$. Put $I_T=D_{\rm KL}(q_T\|q_{T,1}\otimes q_{T,2})$ in nats. The pointwise square-root kernel has operator norm at least its matrix element on the two square roots of the marginals. The latter is the affinity with the product law, at least $e^{-I_T/2}$ by Jensen. The [inverse comparison (5)](WILSON_COARSE_PRESSURE.md#2-which-comparison-bounds-the-pressure-from-above) and the exact complete-cut kernel $K_{2n}^{T/2}/\sqrt{z_{2n}(T)}$ thus give
$$
              z_{2n}(T)^{-1/2}\ge e^{-I_T/2}-\sqrt\varepsilon .
$$
Consequently either row below implies (1) with $\varepsilon\le10^{-6}$, whenever the indicated period is even.

| Period $T$ | Sufficient $I_T$ | Lower bound for $\mathcal P_n$ with $v=e^{-I_T/2}-\sqrt\varepsilon>0$ |
|---|---:|---|
| $n$ | $0.03$ | $v^4$ |
| $n/2$ | $0.16$ | $[1+(v^{-2}-1)^2]^{-2}$ |

The second row uses $z_{2n}(n)-1\le(z_{2n}(n/2)-1)^2$. These budgets concern **total** information on the three-dimensional slice. Using coarse bands requires the comparison at the exact rectangle and bare coefficient. Local processing can increase the four-cycle integral, so a sampled lower bound alone is insufficient. See the [replica swap calculation](WILSON_SWAP_COUPLING.md) for a direct full-cut alternative.

### Six parity bits

Under [the adjoint reduction (1)–(2)](WILSON_ADJOINT_PRESSURE.md#1-finite-estimate) for **both** rectangles, put $\xi_Q=|Q|e^{-b(K+1)/512}$, with $|Q|$ the site count. Use the projected integrals $Z_{K,0}$ there in place of $Z$ to form $\mathcal P_{n,K,0}$ or $d_{2,K,0}(n)$. Sufficient bounds are respectively
$$
 \mathcal P_{n,K,0}\,e^{-144\xi_{(n,2n,2n,2n)}}\ge0.9369,\qquad
 d_{2,K,0}(n)+1152\xi_{(n,n,n,n)}\le0.0655439 .
$$
The larger volume is twice the short volume for the first comparison and sixteen times the smaller cube for the second. Insert the error $36\xi_Q$ for each log integral including its multiplicity. For $b\ge c_0\log D$, fixed $K+1>2048/c_0$ makes these errors vanish at bounded physical sizes as the mesh refines, provided the minimum side in ticks tends to infinity. The unprojected estimate has an additional $\log 8$ cost, too large for this use.

### Verification

The [Arb checks](scripts/wilson_entropy_seed.py) use 160-bit ball arithmetic, including enclosures over entire real subintervals, and check all strict numerical margins. They concern only scalar inequalities and do not sample the gauge law. The [Lean file](UnifiedTheory/Audit/WilsonEntropySeed.lean) and [axiom audit](scripts/CheckWilsonEntropySeed.lean) check finite algebraic steps, including the signed-band centering identity. Run [the extended replay](scripts/check_flux_gaps.py) with `--wilson`. The compactness, transfer, and reconstruction arguments require separate mathematical review.
