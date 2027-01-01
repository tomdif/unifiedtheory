# Two Wilson partition functions and the rectangle correction

23 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Marked links](WILSON_MARKED_PAIRS.md) · [Gemini pressure calculation](mass_gap_swarm_20261221/route_a_pressure/WAVE15_PROVED_EXIT_AT_082_AND_RG_TO_CLAY_UV.md) · [Verification](scripts/wilson_small_exit.py) · [Record](data/wilson_small_exit.json)

**Scope.** Sections 1–2 give sufficient tests at any bare coupling and upper bounds for a reference action. Section 3 corrects the isolated character calculation in Gemini's Wave 15. Section 4 bounds the error in integrating a subset of time links of an action with rectangles. The comparison for the actual fine Wilson measures along a continuum trajectory is open.

## 1. A test with no fitted effective action

Use probability Haar and the ordinary four-dimensional isotropic periodic $SU(2)$ Wilson weight $\exp(b\operatorname{Tr}U_p/2)$, $b\ge0$. Write $Z_b(n,t)$ for the partition function on $n^3\times t$ including every electric sector. Define
$$
 \mathcal H_b(n,t)=2\log Z_b(n,t)-\log Z_b(n,2t).
$$
The bulk normalization cancels exactly. For positive transfer with Perron-normalized eigenvalues $1,r_1,r_2,\ldots$, let $U(t)=\sum_{i>0}r_i^t$ and $z(t)=1+U(t)$. For $v>1$ put
$$
 H_v(t)=v\log z(t)-\log z(vt),\quad
 Y(x)=\log(1+e^{-x}),\qquad h_v(x)=vY(x)-Y(vx).
$$
Then $\mathcal H=H_2$. For $0<u<1$,
$$
 \mathcal H\le h_2(-\log u)\ \Longrightarrow\ U(t)\le u,
 \qquad
 U(t)\le u\ \Longrightarrow\ \mathcal H\le2\log(1+u).
$$
Indeed, for the probabilities proportional to the $t$-th powers the largest atom $p_0=1/z(t)$ satisfies
$$
 p_0\ge\sum p_i^2=e^{-\mathcal H}\ge(1+u^2)/(1+u)^2>1/2.
$$
Now $\sum p_i^2\le p_0^2+(1-p_0)^2$, increasing in $p_0$ on this range. Thus $p_0\ge1/(1+u)$. The reverse estimate follows from $z(2t)\ge1$.

Here are two alternatives. In both, $m$ is any positive integer and $\gamma$ is the gap per **fine** time step.

* **Smallest box.** If $\mathcal H_b(5m,4m)\le0.006126615879$, then $\gamma\ge0.02232607/m$ on every spatial rectangle with sides at least $3600m$, and on every rectangle whose sides are multiples of $m$ at least $5m$.
* **Larger allowance.** Let $n=2t$, $t\ge4$ an integer, $N=nm$ and $39\lceil N/40\rceil\le N$. This includes all such $N\ge1522$ and every multiple of 40. If $\mathcal H_b(N,tm)\le0.065013165841$, then **$\gamma\ge1/(25N)$ on every spatial rectangle of sides at least $N$**.

For the first test the ceiling is rounded down from $h_2(-\log 0.00307274)$. Apply [the last row of the transfer argument](WILSON_MARKED_PAIRS.md#5-from-operator-bounds-to-the-transfer-gap) starting with $U(4m;5m,5m,5m)\le0.00307274$. All [axis exchanges, time changes](WILSON_SWARM_BRIDGE.md#2-changing-a-single-side) and [earlier-period estimates](WILSON_820_REPLAY.md#4-independent-clock-calculation) use ratios, so one may replace every length by $m$ times that length and the transfer by its $m$-th power. This proves the assertion for multiples. For larger arbitrary integer targets first use the full cube of side $3600m$ at time $1800m$. In the plain infinite induction stop each growing side at its prescribed target. Each partial change costs at most the full change by monotonicity in the new order. A stopped side requires no further changes. The resulting subsequence of times tending to infinity suffices to bound each eigenvalue. For the second test the ceiling is rounded down from $h_2(6.785/2)$. Apply [the aspect-ratio theorem](WILSON_ASPECT_SEED.md#1-a-sufficient-condition-at-any-bare-coefficient) at time $N/2$.

In particular, with lattice spacing $a$ and $Na\le R$ the second rate in physical units is at least $1/(25R)$. The test must hold along the **same** refining family used to construct the theory. Passing it to the reconstructed continuum states also requires a limiting argument.

## 2. How much comparison error is allowed?

For any reference coefficient $c$ put
$$
 F(q)=\log Z_b(nm,qm)-\log Z_c(n,q).
$$
It suffices that $2F(t)-F(2t)$ be at most the indicated ceiling less an upper bound on $\mathcal H_c(n,t)$. Contributions linear in $q$ cancel, even if their coefficients are large. For example $|F(q)-dn^3q|\le\epsilon n^3 q$ at both periods costs at most $4\epsilon n^3t$. For a sequence of comparisons one may add the signed differences at successive scales. No reflection positivity is needed on any intermediate model.

For $(n,t)=(5,4)$ the [uniform fourth moment](WILSON_MARKED_PAIRS.md#5-from-operator-bounds-to-the-transfer-gap) through $c=0.820$ gives $\mathcal H_c\le0.004575282705$. The first test therefore allows **$0.001551333174$**. For the second test the following entries are rounded outwards. They concern the entire pair of boxes, with no volume divisor.

| $n$ | $t$ | $\mathcal H_c$ upper at $c=0.820$ | Upper through $0.820$ | Allowed difference through $0.820$ | Allowed difference through $0.821$ |
|---:|---:|---:|---:|---:|---:|
| 8 | 4 | 0.040284154253 | 0.045433063534 | 0.019580102307 | 0.010698106208 |
| 10 | 5 | 0.032434547005 | 0.038202280225 | 0.026810885616 | 0.016168746487 |
| 12 | 6 | 0.026819462831 | 0.033169537244 | 0.031843628597 | 0.019212941415 |
| 16 | 8 | 0.017432469041 | 0.023866507786 | 0.041146658055 | 0.026154706932 |
| 32 | 16 | 0.002372668644 | 0.004926805480 | 0.060086360361 | 0.048498051516 |
| 40 | 20 | 0.000819282029 | 0.002091388986 | 0.062921776855 | 0.054826947869 |
| 80 | 40 | 0.000003521317 | 0.000024080635 | 0.064989085206 | 0.064312456079 |

The inputs at side five are respectively $0.00208739$, $0.00229026$, $0.00262381$. For reproducibility, enlarge the three sides at time four to $k=8$ for the first row and separately to $k=7$ to start the remaining rows. Use $(k/4)\log(1+U(4))$ for the first cost and invert $h_{5/4}$ at that cost. For each subsequent single enlargement $s\to k$ at time $r$, replace the lower parameter $x$ by a lower bound on $h_{s/r}^{-1}(h_{k/r}(x))$, using the [plain comparison](WILSON_SWARM_BRIDGE.md#2-changing-a-single-side). After three changes lift the order to $k/r$. For $r=4,\ldots,11$ grow the current cube to $8,9,11,12,14,16,17,19$ respectively, then use the nearest integer to $1.55(r+1)$ with ties to even. Multiply the outgoing parameter by $(r+1)/r$ to advance time. At each requested time $t>4$ branch to a cube of side $2t$ by three plain changes at fixed time. Evaluate $h_2$ there. The replay rounds the lower inverse parameters down by checking the inequality directly.

## 3. Correcting the rectangle character calculation

The [Wave 15 script](mass_gap_swarm_20261221/route_a_pressure/wave15_proved_exit_and_rg_uv.py#L519) evaluates $I_2(2b)/I_1(2b)$. For the convention of §1, write $\tau(U)=\operatorname{Tr}U/2$, $d_j=j+1$ and $\chi_j$ for the character of spin $j/2$. The one-loop normalized character expansion is
$$
 w_b(U)=\frac{e^{b\tau(U)}}{\int e^{b\tau}dU}
   =\sum_{j\ge0}d_j c_j(b)\chi_j(U),
 \qquad c_j(b)=I_{j+1}(b)/I_1(b).
$$
Indeed the Haar angle density is $(2/\pi)\sin^2\theta$ and $\chi_j=\sin((j+1)\theta)/\sin\theta$. The coefficient before normalizing is $I_j(b)-I_{j+2}(b)=2(j+1)I_{j+1}(b)/b$. Thus $c_1(0.820)=0.19948760179\ldots$. Doubling the argument would use $e^{b\operatorname{Tr}U}$.

For the two unit squares inside a $1\times2$ rectangle, base their holonomies $U,V$ at the seam with compatible orientation. The outer trace is the trace of $UV$. The two holonomies have independent Haar law under product link Haar, by conditioning on all but one private edge on each square. Subtract the trivial feature from **each** of the three factors. Character orthogonality gives
$$
 \int\chi_i(U)\chi_j(V)\chi_k(UV)\,dU\,dV
   =\mathbf 1_{\{i=j=k\}}/d_k.
$$
For negative rectangle coefficient $-\lambda$, the isolated integral is therefore
$$
 P(b,\lambda)=\int(w_b(U)-1)(w_b(V)-1)(w_{-\lambda}(UV)-1)\,dU\,dV
   =\sum_{j\ge1}(-1)^j d_j^2 c_j(b)^2 c_j(\lambda).
$$
In particular the first term is $-4c_1(b)^2c_1(\lambda)$. For $b=0.820$ the two cases in Wave 15 give

| $\lambda$ | Upper absolute first term | Signed integral enclosure | Upper sum of absolute terms |
|---:|---:|---:|---:|
| 0.15375 | 0.006112510257 | $[-0.006106112311,-0.006106112310]$ | 0.006118912721 |
| 0.0615 | 0.002447025546 | $[-0.002446000388,-0.002446000387]$ | 0.002448050994 |

The smaller coefficient is $(3/16)(0.820)/(5/2)$, keeping the plaquette coupling fixed. The series of $I_j$ yields $c_j(r)\le(r/2)^j/(j+1)!$ for $r>0$ by termwise comparison. After $j=12$ the ratio of consecutive majorants is below $1/2$, so twice the first omitted majorant suffices.

Two distinct unwrapped rectangles by themselves have zero integral after removing each constant feature, by integrating a private edge. A repeated copy of a single rectangle would require a different expansion. These are isolated Haar integrals. Neither the vanishing pair nor the three-face estimate bounds the sum of all connected clusters in an interacting background.

## 4. Integrating time columns in the presence of rectangles

Consider all elementary plaquettes with arbitrary real coefficients and all planar $1\times2$ rectangles with coefficients of magnitude at most $\lambda$, counting each unoriented geometric rectangle once. Use $\tau$ on each loop. Assume $n,T\ge5$. Choose $p=3$ or $4$ dividing $n$. Keep free the time links in the $C=n^3/p$ columns with $x_1+x_2+x_3=0\bmod p$, and condition on every other link. The only distinct columns in one loop are separated axially by one or two lattice spacings, so the selected columns are conditionally independent.

In unit quaternions every selected column has an integral over a ring of spins $g_i\in S^3$, with log weight
$$
 \sum_i \left(a_i\cdot g_i+g_i^\top J_i g_{i+1}\right),
 \qquad \|J_i\|\le j=6\lambda.
$$
Indeed loops of temporal extent one give arbitrary fields. A time-long rectangle at this column uses two consecutive time links. All the other links in it are frozen. Quaternion multiplication by a unit and quaternion conjugation are orthogonal maps, so the real part gives a bilinear form of norm one. There are six possible opposite columns. This representation needs no sign restriction.

**Claim.** Put $q=j(1+j^2/4)/4<1$. For any integer $1\le h<T$ there is one explicit rule using only the previous $h$ bonds and the corresponding fields, applicable at both temporal periods. Replace each selected log column integral by the sum of this rule over its time positions, then integrate the exterior. For $\mathcal H=2\log Z_T-\log Z_{2T}$, the resulting error is at most
$$
                 4Cj\left(2q^{T-1}+q^{2T-1}+Tq^{h-1}\right).            \tag{1}
$$
Here the range $h$ is measured in the field and bond variables. The underlying time-long rectangles themselves extend two steps. For $j=0$ the column integral is exactly a product.

### Uniform contraction with arbitrary exterior

Use the [chord variance bound](WILSON_STAR_GAP.md#2-a-variance-bound-for-the-linear-tilt) for the linear tilt of Haar on $S^3$. The variance of a real $L$-Lipschitz function is at most $L^2/4$, and its mean has field derivative of norm at most $L/4$ by covariance. Consider one forward transition in an open chain given the previous spin $x$ and a fixed terminal value. Allow both endpoints in the closed unit ball. The conditional law of the next spin is a positive mixture of tilts with fields
$$
                        a_i+J_{i-1}^{\top}x+v,\qquad |v|\le j.
$$
This follows by conditioning on the spin after it. The component means differ from the mean at $v=0$ by at most $Lj/4$. Total variance is therefore at most $L^2(1/4+j^2/16)$. Differentiating the **whole** conditional expectation in $x$ gives covariance with a linear functional of the next spin. Its chord Lipschitz constant in that spin is at most $j$ per unit direction. Cauchy–Schwarz and interpolation along the chord give a Lipschitz constant at most $qL$ in $x$.

Let $K_h(x,y)$ denote the partition function over the interior spins of a segment of $h$ bonds, with the two endpoint fields omitted. The gradient of $\log K_h$ in $y$ is the final bond matrix transposed times the conditional mean of the preceding spin. For fixed $y$ the latter has Lipschitz constant at most $q^{h-1}$ in $x$, by composing the forward conditional transitions on each scalar projection. This includes the direct bond at $h=1$. Thus
$$
 \left|\log\frac{K_h(x,y)K_h(x',y')}{K_h(x,y')K_h(x',y)}\right|
       \le j q^{h-1}|x-x'|\,|y-y'|.                              \tag{2}
$$

### Closing the ring and deleting the distant past

Repeat any **fixed exterior** of period $T$ for a single column. Write $D_L$ for the ring integral of that column at length $L$, a multiple of $T$. The two copies with integrand $K_L(x,x)K_L(y,y)$ give $D_L^2$ and the crossed copies $K_L(x,y)K_L(y,x)$ give $D_{2L}$, both with the same two cut fields. By (2),
$$
      |\log D_{2L}-2\log D_L|\le4j q^{L-1}.
$$
Consequently $\Lambda_T=\lim_{r\to\infty}2^{-r}\log D_{2^rT}$ exists and $|\Lambda_T-\log D_T|\le4j q^{T-1}$ by the geometric sum of the normalized errors.

For a segment ending at $i$ define
$$
 f_{i,h}(x)=\log\frac{\int K_h(x,y)e^{a_i\cdot y}d\sigma(y)}{K_h(x,0)} .
$$
Use $f_{i,h}(0)$ as the rule. Equation (2) gives $|f_{i,h}(x)-f_{i,h}(0)|\le j q^{h-1}$ for $|x|\le1$. In a longer open chain, the log increment of adding site $i$ is the log of a weighted average of $\exp(f_{i,h}(x))$, with weights given by the earlier chain through $x$ times $K_h(x,0)$. The denominator at zero simply deletes the last bond and site. Its difference from the rule is bounded by the same amount. Telescope over $2^r$ copies of the period. Closing the open chain costs at most $j$ in log weight. The finitely many initial increments and this closing cost vanish after division by $2^r$ and passage to the limit. Hence
$$
          |\Lambda_T-\sum_{i=1}^T f_{i,h}(0)|\le Tj q^{h-1}.
$$
This proves a uniform per-column error $4j q^{T-1}+Tj q^{h-1}$. Sum over independent selected columns. A pointwise log error remains bounded by that same number after positive exterior integration. Applying the argument to each exterior separately at $T$ and $2T$ proves (1). No identification of the two exterior measures was used.

### Size of this one error

| $n$ | $T$ | $\lambda$ | $C$ | $h$ | Upper bound (1) | Allowance through $c=0.820$ |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 8 | 0.0615 | 1024 | 7 | 0.009326839663 | 0.041146658055 |
| 32 | 16 | 0.0615 | 8192 | 8 | 0.013903463975 | 0.060086360361 |
| 32 | 16 | 0.15375 | 8192 | 15 | 0.008973370393 | 0.060086360361 |
| 40 | 20 | 0.15375 | 16000 | 16 | 0.005924005090 | 0.062921776855 |
| 80 | 40 | 0.15375 | 128000 | 18 | 0.007410135936 | 0.064989085206 |

The rules control **only the middle difference** in
$$
 \mathcal H_{\rm fine}-\mathcal H_{\rm ref}
   =(\mathcal H_{\rm fine}-\mathcal H_{\rm rect})
    +(\mathcal H_{\rm rect}-\mathcal H_{\rm local})
    +(\mathcal H_{\rm local}-\mathcal H_{\rm ref}).
$$
In particular, integrating another color after this step creates interactions beyond the original rectangles. Iterating (1) as if the same ring geometry survived would be unjustified. The first and last differences, including the actual effective interactions and the remaining exterior, still require estimates.

## 5. Reproduction

Regenerate the [marked-link bounds](WILSON_MARKED_PAIRS.md#6-reproduction-and-limits) first if needed. The following comparisons agree at both precisions. The scale for the output bounds is $10^{12}$, with the three input trace integers retained in the original units $10^{-8}$.

~~~sh
work=$(mktemp -d)
python3 -B scripts/wilson_small_exit.py --bits 160 > "$work/160"
python3 -B scripts/wilson_small_exit.py --bits 256 > "$work/256"
cmp "$work/160" data/wilson_small_exit.json
cmp "$work/256" data/wilson_small_exit.json
~~~
