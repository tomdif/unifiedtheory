# The single cube at spatial side 96 times the clock

28 December 2026 (New York) · [Side eighteen](WILSON_SHIFTED_NEUTRAL_TRACE.md) · Analytic argument for review · [Physical implication](WILSON_TWIST_CUBE_PROPAGATION.md) · [Disc proof](WILSON_NEUTRAL_DISC.md) · [Arb checks](scripts/wilson_twist_cube_checks.py)

## 1. Which estimates change

Use the [single cube test](WILSON_TWIST_CUBE_PROPAGATION.md#1-the-input-and-the-output) with $L=96j$. We prove that for all sufficiently large $j$, uniformly in the coefficient, one of the two symmetric choices $D$ there has
$$
               z^D(L;L,L,L)-1<0.000022.                            \tag{1}
$$
The shorter clock improves both the domain of the spatial analytic comparison and the cost of summing the excited tail after bounding a second level. An additional gain comes from interpolating the successful trace from this earlier clock at the very end.

Put $a=17/50$, $p=2/96$, $h=3/96$, $B=8(1+a^2)$ and $e=4a^{96}$. Here $p$ is the spatial lower boundary for continuation, and $h$ is a time at which we sum the spectrum. By [the pair estimate (6)](WILSON_SECTOR_PAIR_UPPER.md#3-a-dimension-free-bound-at-a-longer-clock) and powering the nonnegative excited list,
$$
                 z_0(mj;L,L,L)-1\le a^m\qquad(m\ge1).
$$
Let $\Lambda$ be the ordinary Perron value on the cube. Use exactly the [two readings](WILSON_NEUTRAL_DISC.md#2-two-readings-of-a-neutral-partition) of the neutral partition in direction $x$, with both spectators of length $L$,
$$
 A(q,r)=Z^x(qL,rL,L,L)/\Lambda^{qrL}
             =\sum_i c_i(r)^q=\tfrac14\sum_i b_i(q)^r .
$$
Initially take grid points. For $r\ge1$ all the $c_i(r)$ are at most one. For $q\ge1$ all $b_i(q)$ are at most one. In the transverse list with $q=1$ the ordinary vacuum occurs with weight $1/4$. Its remaining entries have sum in $[3,3+e]$ before division by four. Also $c_1(1)=1$, $c_2(1)\le a^{96}$. The two early readings give
$$
         A(q,p)\le B^q\quad(q\ge1),\qquad
         A(h,r)\le J_r:=4^{r-1}(1+a^3)^r\quad(r\ge1).              \tag{2}
$$
For the first use the unprojected upper bound $A(1,p)\le z(pL;L,L,L)\le B$ by rotation, and raise the axial list to $q$. For the second raise the transverse list of sum at most $4(1+a^3)$ to $r$.

## 2. Bounds on the limiting spectrum

For precision, use a contradiction sequence $j\to\infty$ and take the [compact extraction](WILSON_NEUTRAL_DISC.md#passage-to-real-periods) with $1/2$ replaced by $p$ as the lower boundary in the transverse variable. On each real slice $r>p$ the sum at $q=1$ is at most $B$ by the transverse reading. On real slices $q\ge1$ the transverse $p$-power sum is at most $4B^q$. Hence the same ordered-list tail argument applies locally uniformly inside both half-planes. On $r\ge1$ the axial $h$-power bound in (2) retains convergence at $q=1$, including at moving real grid points. The labels of the transverse spectrum at $q=1$ can be kept because its $p$-power sum is bounded. The symbols below denote those limits.

For $t>1$ use the [concentrated disc](WILSON_NEUTRAL_DISC.md#3-controlling-the-second-level-as-one-side-grows) to obtain
$$
        \sqrt{c_1(t)c_2(t)}\le V_t=B^{1-d}a^{48d},
                    \qquad d=(1-p)/(t-p).                         \tag{3}
$$
Specifically, in the disc proof the analytic function is $(A(q,r)^2-A(2q,r))/2$. Its modulus in the transverse half-plane is at most $B^{2q}$ for real $q>1$, by (2) applied before subtraction. In the time half-plane the exterior pair sum is positive on the real axis and admits the power comparison in that proof. Take the auxiliary spatial anchor strictly between $p$ and $1$, and let it decrease to $p$. The limiting geometric mean of the top pair at $r=1$ is at most $a^{48}$. These are all the domain and input changes for (3).

Write $P(t)=A(1,t)$, $c(t)=c_1(t)$. The excited sum at time one is at most $J_t c_2(t)^{1-h}$ by (2). As $P(t)\ge1/4$ and $c_2(t)\le V_t$, apply this twice.
$$
 \begin{aligned}
       c(t)&\ge b_t:=1/4-J_t V_t^{1-h},\\
       c(t)&\ge 1/4-J_t (V_t^2/b_t)^{1-h}>0.249,\\
       P(t)-c(t)&\le J_t(V_t^2/0.249)^{1-h}.                       \tag{4}
 \end{aligned}
$$
The numerical steps on the last two lines use $b_t>0$ and are applied only at the target values below.

## 3. Four large transverse entries

In the transverse list at $q=1$ strip off one vacuum and rescale the remaining terms to have sum three. Write $z_i$ for them in decreasing order, $S_r=\sum_i z_i^r$, and $T=\sum_{i>3}z_i$. For $1<r<t<2r$ put $v=t/r$. Since $c(t)\le c(r)^v\le P(r)^v$, the rescaling argument of [the scalar comparison](WILSON_NEUTRAL_DISC.md#4-a-scalar-power-comparison) gives
$$
       1+S_t-4((1+S_r)/4)^v\le E(t)
              :=4J_t(V_t^2/0.249)^{1-h}+2te.                       \tag{5}
$$
Indeed the rescaled quarter sum loses at most $re/4$ at $r$, and the power derivative is at most $2v$ in the needed range since $P(r)\le 1+e/4$.

At $r=19/4,\ t=5$ the right side is below $0.00039$. The unchanged [first scalar comparison](WILSON_NEUTRAL_DISC.md#5-the-first-comparison-at-aspect-five) gives $T<0.12$, using its lower bound $0.00046$ when $S_r\le2.55$. Next if $T\le H$, the [return comparison](WILSON_NEUTRAL_DISC.md#6-returning-to-shorter-rectangles) bounds the left side of (5) below by
$$
        T^2\left[\frac{v(v-1)}{24}
               \left(\frac{1-(1-H)^r}{H}\right)^2-v H^{r-2}\right].
$$
The arithmetic replay checks (4) and these strict comparisons using the actual bracket, without feeding rounded columns back into the calculation.

| $r$ | $t$ | $H$ | Upper bound on $E(t)$ | New upper bound on $T$ |
|---:|---:|---:|---:|---:|
| 3.5 | 4 | 0.12 | $5.34\cdot10^{-7}$ | 0.008 |
| 2.8 | 3.1 | 0.008 | $8.01\cdot10^{-11}$ | 0.00008 |
| 2.5 | 2.7 | 0.00008 | $3.17\cdot10^{-13}$ | 0.000005 |
| 2.42 | 2.5 | 0.000005 | $1.09\cdot10^{-14}$ | 0.000003 |

## 4. Return to the finite boxes

The [electric character comparison](WILSON_NEUTRAL_DISC.md#7-selecting-the-symmetric-trace) uses only the four large entries, the neutral upper bound $1+e/4$ and the strict separation $1-2T-e>(1+e)T$. It gives $\min_D(z^D(L)-1)\le7T+8e<0.000022$ in the limit. Extracting the twists along the contradiction sequence would preserve the failure of this strict bound. This proves (1) for all sufficiently large $j$, with no numerical onset claimed.

It remains to compare clocks. At $pL$ the successful symmetric trace is at most $8 B<72$ in Perron units by the twist inequalities. For $n=\lceil0.91L\rceil$ the interpolation exponent at $L$ between $pL$ and $L$ is at least $(0.91-p)/(1-p)>0.904$. Log convexity on the excited list alone gives
$$
        z^D(n)-1\le 0.000022^{0.904}\,72^{0.096}<0.000111.
$$
This recovers exactly the entry threshold of [the spatial propagation](WILSON_NEUTRAL_DISC.md#8-propagating-the-gap), so its gap and trace conclusions apply as stated in [the single cube argument](WILSON_TWIST_CUBE_PROPAGATION.md#1-the-input-and-the-output). The comparison concerns the ordinary Wilson theory subject to the input (1) of that argument. No numerical evaluation of that input is part of the proof.

