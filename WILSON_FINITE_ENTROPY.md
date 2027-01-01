# An explicit finite-size test for a Wilson gap

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Three spatial entropies](WILSON_DELAYED_ENTROPY.md) · [Sampling the matched coupling](WILSON_MATCHED_PRESSURE.md) · [Entropy comparison](WILSON_ENTROPY_SEED.md) · [Opposite-cut test](WILSON_SWAP_COUPLING.md) · [Interval checks](scripts/wilson_finite_entropy.py) · [Record](data/wilson_finite_entropy.json) · [Single-clock response](WILSON_PURITY_RESPONSE.md)

## 1. Statement

Consider the ordinary periodic four-dimensional isotropic $SU(2)$ Wilson action at any one coefficient $b\ge0$, fixed through the comparison. Use all sectors and probability Haar. For spatial side $L$ let $K_L$ be the transfer divided by its leading eigenvalue, $z_L(T)=\operatorname{Tr}K_L^T$, $\gamma(L)=-\log\lambda_2(K_L)$. Use $+\infty$ for a missing second positive eigenvalue. Define the scalar
$$
        \mathcal P_n=\frac{Z(2n,2n,2n,2n)}{Z(n,2n,2n,2n)^2}
                     =\frac{z_{2n}(2n)}{z_{2n}(n)^2}.
$$
Here $Z$ is the ordinary partition integral. In any row of the table, for all integers $n\ge n_*$, the **single** input $\mathcal P_n\ge p_*$ implies
$$
 \boxed{\displaystyle
    \gamma(L)\ge c/n,\qquad
    z_L(T)-1\le e^{-cT/n}\quad
          (L\ge2n,\ T\ge L/2).}                                  \tag{1}
$$
All lengths and times in (1) are integer ticks. There is no unspecified cutoff. The proof uses integer changes of the spatial periods and real scalar inequalities.

| $n_*$ | $p_*$ | $r$ | $c$ | $x_0$ | $\ell$ | $X$ |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 0.999 | 2 | 0.25 | 15.1 | 14.6 | 15.1 |
| 5 | 0.998 | 2 | 0.5 | 13.8 | 12.8 | 13.8 |
| 8 | 0.995 | 2 | 1 | 11.95 | 9.95 | 11.95 |
| 10 | 0.99 | 2 | 0.785 | 10.57 | 9 | 10.57 |
| 25 | 0.98 | 2 | 0.33 | 9.16 | 8.5 | 11 |
| 50 | 0.97 | 2 | 0.395 | 8.29 | 7.5 | 12 |
| 100 | 0.96 | 2 | 0.27 | 7.74 | 7.2 | 16 |
| 1000 | 0.95 | 2 | 0.175 | 7.27 | 6.92 | 16 |
| 3500 | 0.94 | $7/4$ | 0.0375 | 6.885 | 6.81 | 16 |
| 35000 | 0.938 | $7/4$ | 0.006 | 6.817 | 6.805 | 16 |

The rates are sufficient constants. Use any applicable row. A stronger sufficient condition is
$$
          16\log Z(n,n,n,n)-\log Z(2n,2n,2n,2n)\le-\log p_*.
$$
Indeed $Z(n,n,n,n)^8\ge Z(n,2n,2n,2n)$ by three spatial power comparisons. Section 6 gives better two-cube thresholds.

For a real reading bounded by one anywhere in a slab of width $w$, centered in the ordinary ring of side $L$, the [signed-band proof](WILSON_ENTROPY_SEED.md#signed-spectral-mass) and [the extension to wider slabs](WILSON_SLAB_PERIODS.md#4-observations-up-to-half-the-period) give
$$
 \boxed{\displaystyle
     \nu_{F-\mathbb E_L F}((-\infty,c/n))
                \le 4\exp[-c(L-2w)/n],\qquad
                0\le2w<L,\quad L\ge2n .}                   \tag{2}
$$
The bound allows a reading using the entire spatial volume. Here energy is the signed difference of two transfer energies in lattice units. A bound on the first excitation alone would not cover differences between two excited states.

This is an analytic proof for review. It does not establish the input at any bounded physical size in the continuum regime. The [asymptotic argument](WILSON_ENTROPY_SEED.md) uses spatial entropy to reach a weaker purity assumption of $0.9369$ with an existential starting size.

## 2. Facts at integer periods

Write $p$ for log partition per lattice site. For any direction taken as time, with its other lengths held fixed, $p$ is nonincreasing by the power norm inequality. More precisely, for a length $l$ changed to $vl$ with $v\ge1$, both lengths integers, write $\pi$ for the thermal list at $l$, $H_\pi$ its entropy and $V$ the original four-volume. The same transfer expansion gives
$$
          0\le p(l)-p(vl)=\frac{-\log\sum_i\pi_i^v}{vV}
              \le (1-1/v)\frac{H_\pi}{V}.                          \tag{3}
$$
The last step is Jensen. Positivity as an operator follows by expanding the single-link crossing kernel $e^{b u\cdot v}$ on unit quaternions into nonnegative multiples of Gram kernels, taking the product and restricting by the commuting gauge projection. The static weights enter in identical halves. Time composition gives the ordinary partition and the same argument holds on every axis. All periods in this proof are at least four.

Define
$$
    Y(x)=\log(1+e^{-x}),\quad f(x)=(1+e^x)^{-1},\quad H(x)=Y(x)+xf(x),
    \quad G_B(x)=B Y(x/B)-Y(x),\quad A_B(x)=f(x/B)-f(x).
$$
For order $B>1$, let $\pi$ be the thermal probabilities at time $l/B$ on any spatial triple. Suppose $-\log\sum_i\pi_i^B\le G_B(x)$ with $x>0$. Three consequences of [the binary comparison](WILSON_ENTROPY_SEED.md#2-limits-clocks-and-a-binary-comparison) will be used.

* The entropy at time $l$ is at most $H(x)$.
* The sum of all Perron-normalized excited weights at $l/B$ is at most $e^{-x/B}$.
* At an intermediate time $l/k$ with $1<k\le B$, the minus log $k$-moment there is at most $G_k(x)$. Indeed this moment cost is $-\log\sum_i\pi_i^B+k\log\sum_i\pi_i^{B/k}$. At fixed $B$-moment the middle sum is at most the binary one by the tangent comparison. The binary cost at order $k$ decreases with its parameter.

All three bounds also hold for a point mass.

## 3. A single enlargement

Start with side $l=2n$, $B=2$. Thereafter take $B=r$. Change $l$ to $l'=vl$ by advancing to the next **strictly larger** multiple of $a$, where $a=2$ for $r=2$ and $a=7$ for $r=7/4$. Thus $l/B$ and $l'/r$ are always integral, including the first step. Set
$$
 \epsilon=\frac{a}{2n_*},\quad V_*=1+\epsilon,\quad
 d=\begin{cases}9\epsilon& n_*=4,\\8\epsilon&\text{otherwise},\end{cases}
 \qquad x=\ell+(x_0-\ell)\frac{l}{2n}.
$$
In particular $1<v\le V_*<r$, $x\ge x_0$, $d<\ell$, and
$$
                (v-1)(x-\ell)\le\epsilon(x_0-\ell).                \tag{4}
$$

The induction hypothesis on the spatial $l$ cube is
$$
    l^4[p(l/B,l,l,l)-p(l,l,l,l)]\le G_B(x).
$$
The left side is the minus log $B$-moment. It holds initially by $-\log p_*\le G_2(x_0)$.

### Control each intermediate shape

For $j=0,1,2,3$ let the spatial triple have $j$ sides $vl$ and $3-j$ sides $l$. Write $q_j$ for its pressure at time $l$, and $q_4$ for the pressure at the new cube. Put $V_j=l^4v^j$ and $R_j=V_j[p(l/B,\text{triple }j)-q_j]$. The scalar bound proved in §4 is
$$
      V_*^3 G_B(x)+(V_*^3-1)H(x-d)\le G_B(x-d).                   \tag{5}
$$
We claim $R_j\le G_B(x-d)$ for all four triples. It holds for $j=0$. Given it for $j$, the entropy at time $l$ is at most $H(x-d)$. Permute the equal short sides to apply (3) in the direction being extended. This gives
$$
          q_j-q_{j+1}\le(1-1/v)H(x-d)/V_j .
$$
Telescoping from zero gives $l^4(q_0-q_i)\le(1-v^{-i})H(x-d)$ up to $i=j+1$. For $i\le3$, spatial monotonicity in the pressure at $l/B$ therefore gives
$$
     R_i\le v^i G_B(x)+(v^i-1)H(x-d)\le G_B(x-d).
$$
This proves the claim and supplies the pressure drop through $i=4$. The argument through the triples works also for any intermediate integer target $L=vl$, irrespective of divisibility. In particular
$$
      z_L(l/B)-1\le e^{-(x-d)/B},\qquad
        \frac{x-d}{l}=\frac{x_0-\ell}{2n}+\frac{\ell-d}{l}
                     \ge\frac{c}{n}.
$$
Power the excited weights to reach every $T\ge L/r\ge l/B$ and retain any single second eigenvalue for the gap. This proves the gap and the trace estimate for $T\ge L/r$ over the whole step, including its initial side. Section 5 extends the trace range.

### Pass to the next step

Now use the aligned $l'$. Bound the pressure at $(l'/r,l',l',l')$ above by its value at $(l'/r,l,l,l)$. On this old spatial cube $l'/r=l/(r/v)$ is an intermediate time, since $1<r/v\le B$. Apply the third comparison in §2 and add the four pressure drops. This yields
$$
 \begin{aligned}
 (l')^4[p(l'/r,l',l',l')-q_4]
 &\le v^4 G_{r/v}(x)+(v^4-1)H(x-d)\\
 &=v^3rY(vx/r)-v^4Y(x)+(v^4-1)H(x-d)=:F(v).
 \end{aligned}                                                     \tag{6}
$$
The remaining scalar claim is $F(v)\le G_r(\ell+v(x-\ell))$. Its right side is exactly the required bound at $l'$.

## 4. Scalar inequalities on the entire half-line

For (5), $-G'_B=A_B>0$ is decreasing on $x\ge6$ for $B=2,7/4$. Indeed
$f(x)(1-f(x))/[f(x/B)(1-f(x/B))]\le4e^{-(1-1/B)x}<1/B$.
Thus $G_B(x-d)-G_B(x)\ge d A_B(x)$. Put $z=1-1/B$ and divide the required comparison by $e^{-x/B}$. Since $G_B(x)\le B e^{-x/B}$, $H(x-d)\le(1+x)e^{d-x}$ and $(1+x)e^{-zx}$ decreases, it suffices that
$$
 d\left[\frac1{1+e^{-x_0/B}}-e^{-zx_0}\right]>
           (V_*^3-1)\left[B+(1+x_0)e^{d-zx_0}\right] .           \tag{7}
$$

For (6) consider just the two scalar functions on $1\le u\le v$. They agree at 1. With $h=\ell+u(x-\ell)$ we must bound
$$
   F'(u)+(x-\ell)A_r(h)
     =u^2\{3rY(ux/r)-ux f(ux/r)
               +4u[H(x-d)-Y(x)]\}+(x-\ell)A_r(h)                  \tag{8}
$$
above by zero. On $[x_0,X]$ when this has positive length, divide by $u^2$. Use $A_r(h)\le A_r(x)$ and the decrease of $t f(t/r)$ for $t\ge x_0$. A sufficient inequality is
$$
     3rY(x/r)-V_*x f(V_*x/r)+4V_*[H(x-d)-Y(x)]
                     +(x-\ell)A_r(x)<0.                           \tag{9}
$$
The [script](scripts/wilson_finite_entropy.py) checks (9) on closed cells covering that interval, with interval arithmetic throughout.

For $x\ge X$ divide (8) by $u^3 f(ux/r)$. The negative term becomes $-x$. The last positive term is bounded by $(x-\ell)e^{\ell(u-1)/r}$ using $f(h/r)/f(ux/r)\le e^{\ell(u-1)/r}$. For its excess over $x-\ell$, convexity bounds $e^{\ell(u-1)/r}-1$ by $(u-1)(e^{\ell\epsilon/r}-1)/\epsilon$. Now use (4). Since $Y(t)\le e^{-t}$ and $H(x-d)\le(1+x)e^{d-x}$, putting $z'=1-V_*/r$ it suffices that
$$
  3r(1+e^{-X/r})+4(1+X)e^d[e^{-X}+e^{-z'X}]
             +(x_0-\ell)(e^{\ell\epsilon/r}-1)<\ell.              \tag{10}
$$
Here $z'X>1$ ensures the exponential majorants decrease. The script checks the initial purity, domain conditions, (7) and (10) with outward rounding for every row. Thus (8) is nonpositive. Integration proves (6) with the desired upper bound and completes induction. There is no interpolation of spatial partition functions at fractional lattice periods anywhere in the argument.

## 5. Reaching the half-period

Only $r=7/4$ requires a further argument. Given $L\ge2n$, take the last induction side $l$ with $t=l/B\le\lfloor L/2\rfloor$. There is at least one since the initial clock is $n$. The next side has integer clock $l'/r>\lfloor L/2\rfloor$, giving $1\le L/l<2V_*/r<1.15$. On side $l$ at time $t$ the excited sum is at most $e^{-x/B}=e^{-\ell/B} e^{-ct/n}$.

Enlarge each spatial side from $l$ to $L$ at this same time. At a single change put $Y_{\rm old}(u),Y_{\rm new}(u)$ for the respective log traces in Perron units. Then
$$
 (B-1)Y_{\rm new}(t)\le B Y_{\rm new}(t)-Y_{\rm new}(l)
   \le B(L/l)Y_{\rm old}(t)-Y_{\rm old}(L).
$$
The first inequality uses monotonicity in time. For the second use the spatial power bound in the numerator, then interchange time $l$ and the enlarged spatial side in the denominator. All Perron factors cancel. Thus
$$
    \log z_L(t)\le [1.15 B/(B-1)]^3 e^{-\ell/B}e^{-ct/n}
                   \le \tfrac12 e^{-ct/n}
$$
by the interval checks for $B=2,7/4$. Use $e^y-1\le2y$ for $0\le y\le1/2$ and power the excited weights to every $T\ge L/2$. This proves (1) and hence (2).

## 6. Two cubes at a finite mesh

Write $Z(n)=Z(n,n,n,n)$, $d_k(n)=k^4\log Z(n)-\log Z(kn)$ and $F(n)=\log Z(n)-n^4 f_\infty$ for bulk log per site $f_\infty$. The following table uses the last two rows of §1. Each entry in the middle two columns is a separate sufficient condition.

| Starting size | $d_2(n)$ at most | $F(n)$ at most | $c$ |
|---:|---:|---:|---:|
| $n\ge4000$ | 0.0620968 | 0.00441775 | $3/80$ |
| $n\ge40000$ | 0.0643217 | 0.00455974 | $3/500$ |

The $d_2$ column gives all of (1)–(2). For the $F$ column take $k=64$ and replace $c/n$ by $2c/(kn)$. The gap holds for $L\ge kn$, and the half-period trace and (2) hold for $L\ge 2kn/r$. No divisibility assumption on $n$ is used.

Put $r=7/4$. Seek a multiple $l$ of seven in $(rn,kn]$ with
$$
       l^4[p(l/r,l,l,l)-p(l,l,l,l)]\le G_r(x_0).
$$
Any such $l$ restarts §§3–4 with order $r$ and initial side $l$ in place of $2n$. The size condition holds since $rn\ge2n_*$, and $l$ need not be even. The resulting gap is at least $2c/l$. Section 5 works whenever $\lfloor L/2\rfloor\ge l/r$.

Suppose no such $l$ exists. Use all these multiples in increasing order from $l_1$ to $l_m$, putting $l_0=rn$ merely as a real number marking the initial **time** $n$. Set $U_0=p(n,n,n,n)$ and $U_i=p(l_i/r,l_i,l_i,l_i)$ for $i\ge1$. The entropy at time $l_i/r$ is at least $H(x_0/r)$ by the binary comparison, or by the Shannon bound beyond its range. First increase the three spatial sides at the old time. For the time increase to $l_i/r$ use convexity at the **later** endpoint (or Jensen with the earlier power below one). With $v_i=l_i/l_{i-1}$,
$$
        U_{i-1}-U_i\ge r(v_i-1) H(x_0/r)/l_i^4.
$$
This uses only the old time and the new triple, including the first step. Put $n_{\min}=4000$ or $40000$, $a_0=1+7/(rn_{\min})$ and
$$
 C=\frac{H(x_0/r)}{r^3(1+a_0)(1+a_0^2)}.
$$
Since $v_i\le a_0$, summing gives $U_0-U_m\ge C[n^{-4}-r^4/l_m^4]$. The failed test at $l_m$ and monotonicity to the $kn$ cube give
$$
 \begin{aligned}
    d_k(n)&\ge k^4 C+(kn/l_m)^4[G_r(x_0)-r^4 C]\\
           &\ge k^4 C+(1-7/(kn_{\min}))^{-4}[G_r(x_0)-r^4 C].    \tag{11}
 \end{aligned}
$$
The bracket is negative in both rows, and $l_m>kn-7$. At $k=2$ the last bound exceeds the $d_2$ entry. At $k=64$ it exceeds $64^4$ times the $F$ entry, contradicting $d_k(n)\le k^4 F(n)$. The [interval script](scripts/wilson_finite_entropy.py) checks the margins.

For the $d_2$ column there remains a short range $2n\le L<2l/r$. Here $-\log\mathcal P_n\le d_2(n)<G_2(6.78)$. Thus $z_{2n}(n)-1\le e^{-3.39}$. Since $L/(2n)<2/r<1.15$, the three spatial changes of §5 with $B=2$ give $z_L(n)-1\le\exp[2.3^3 e^{-3.39}]-1<e^{-0.0375}$. Power to every $T\ge L/2$. This completes the claim.

## 7. Covering a matched coupling interval

Here is how a **single finite calculation**, if sufficiently accurate, could cover a whole refinement tail. It depends on the [conditional cutoff comparison J42](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/volume.md#4-consequence-for-the-two-ordinary-partition-functions) with the hypotheses of [J1](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/calendar.md). That comparison would give, for a fixed allowed $K,P$ and every $N\ge K$,
$$
      d_2(PD_N;\beta_N)\le d_2(PD_K;\beta'_K)+\eta_{K,P},
$$
where $\beta'_K$ may vary with $N$. Require a common finite interval $I$ containing every admissible $\beta'_K$. In J42 the central coefficient itself belongs to the long history. An interval around one independently tuned coefficient need not cover that history.

A useful rigorous interpolation only needs values and action means at the endpoints of each subinterval of $I$. Set $m=PD_K$, $A(b)=16\log Z(m;b)$ and $B(b)=\log Z(2m;b)$. For $b=(1-t)a+te$, $0\le t\le1$, convexity of $A$ and the two tangents of $B$ give
$$
 \begin{aligned}
    d_2(m;b)
       &\le (1-t)d_2(m;a)+t d_2(m;e)
              +t(1-t)(e-a)[B'(e)-B'(a)]\\
       &\le \max\{d_2(m;a),d_2(m;e)\}
              +\tfrac14(e-a)[B'(e)-B'(a)].                       \tag{12}
 \end{aligned}
$$
For the first line average the endpoint tangent lower bounds with weights $1-t,t$. The derivative $-B'$ is the mean total plaquette price before multiplication by $b$. The same formula works with certified outward enclosures. The derivatives can also be bounded by two exterior secants of $B$ where available.

With exact action means an adaptive partition can certify interpolation error at most $\delta>0$ by bisecting where the last term exceeds $\delta$. If $W$ is the width of $I$ and $R$ the total increase of $B'$ on it, at depth $j$ there are at most $\min(2^j,WR/(4\delta\,2^j))$ failed intervals since their derivative increases are disjoint. Summing the geometric bounds gives $O(1+\sqrt{WR/\delta})$ leaves. The crude bound $R\le12(2m)^4$ already gives a number of intervals of order at most $1+m^2\sqrt{W/\delta}$. This counts parameter values only. Certifying the pressure at even one value can still be very costly.

If the maximum of (12) over the cover plus $\eta_{K,P}$ is at most the appropriate $d_2$ threshold and $PD_N$ meets the row size throughout, (1)–(2) follow at every $N$ with $n=PD_N$. In physical units this would give a floor $c/P$ and at spatial period $S$ and slab width $w$ in physical units the signed mass below that floor is bounded by $4e^{-c(S-2w)/P}$. This tends to zero at fixed $P,w$ as $S$ grows. The comparison itself, its unspecified constants, and a successful pressure cover are outstanding inputs. No numerical value for $\eta_{K,P}$ is assumed.

## 8. What an application would require

For a fixed mesh one certified lower bound on the purity in a row controls all the larger spatial volumes at that coefficient. The [swap test](WILSON_SWAP_COUPLING.md) is one way to lower-bound it. Exact sampling and adequate precision are separate problems. For a physical gap, the row must work along refinement with $n$ bounded in physical units and the same bare parameters as the fields. The [reconstruction assumptions](WILSON_ENTROPY_SEED.md#8-applying-the-criterion) remain necessary for that implication. A successful test at an isolated bare coefficient supplies no such uniform statement.
