# A cumulative lower bound on three-clock curvature if light states survive

[Three-clock setup](WILSON_PRESSURE_EXIT.md) · [Ordered levels](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary) · [Four-length theorem](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md)

There is a necessary **cumulative** signal even if the curvature decays and there is no area pressure term. The argument uses a count of levels with weight given by an integral over clock ratios. Its derivative charges a level only while its energy is above a small fixed cutoff. This allows an arbitrarily small power bound on the individual bins, and a cumulative upper bound on only a subsequence.

**The dynamical upper estimate on the refining Wilson sequence is open.** No change of the coupling or of the action on the auxiliary boxes is allowed.

## 1. Statement

Use the physical rectangular assumptions, common subtraction, ordered levels and limit order in [the three-clock test, §1](WILSON_PRESSURE_EXIT.md#1-the-estimates-to-prove). In particular we use A6, K1344 and the individual comparison GBR1186–87 with the planar slope restored. For the field conclusion retain the ordered-limit, approximation and reconstruction hypotheses there. Write $L=L_0 e^u$ and $F_u(t)$ for the log partition above bulk at time $tL$ on the spatial cube of side $L$. For $j\le u<j+1$ choose $r_j\ge 1/2$ and put
$$
 d(u)= F_u(1/2)-F_u(1)+\frac{F_u(1+r_j)-F_u(1)}{2r_j},
 \qquad e_j=\int_j^{j+1} d(u)\,du,\qquad H_j=1+\sum_{k=j_0}^j e_k .
$$
These quantities use the [finite Wilson ratio (3)](WILSON_PRESSURE_EXIT.md#1-the-estimates-to-prove) with mesh limits first at each fixed bin. Only the three periods shown are measured. The additional clock ratios used in the proof define weights on a spectral list.

Suppose
$$
             e_j\to0,\qquad H_j/r_j\to0 .                       \tag{1}
$$
Define $w_j=\sup_{k\ge j}e_k$. If $w_j=0$ eventually, the separation follows directly from §§2–4. Unless there is exponential separation above a finite cluster as in K1346, we have
$$
 \boxed{\displaystyle
  \liminf_{J\to\infty}\frac{\sum_{j=j_0}^J e_j}{\log(1/w_J)}
                  \ \ge\ \frac{\log 2}{2}.}                     \tag{2}
$$
In particular, with the additional field hypotheses this lower bound is necessary if positive reconstructed energies approach zero.

For $0<\epsilon\le1$ assume $e_j=O(j^{-\epsilon})$. One can take $r_j=\lceil(1+\log j)^2\rceil$ for $\epsilon=1$ and $r_j=\lceil j^{1-\epsilon}\log j\rceil$ otherwise. A sufficient upper test in either case is
$$
 \liminf_{J\to\infty}\frac{1}{\log J}\sum_{j=j_0}^J e_j
                           <\epsilon\frac{\log2}{2}.            \tag{3}
$$
Thus with the squared logarithmic choice, $\limsup j e_j<(\log2)/2$ also suffices. The longer clock allows an improved threshold and a subsequence test compared with the $\lceil12\log j\rceil$ row of the earlier result. Equation (3) follows from (2) since $w_J=O(J^{-\epsilon})$. Condition (1) also admits much slower decay if the long clock is chosen accordingly.

**No numerical smallness constant with a slowly shortening first period.** [Section 5](#5-shortening-the-first-period) shows that $e_j=O(1/j)$ with *any* constant suffices when the first period divided by $L$ tends to zero arbitrarily slowly, the last period uses $r_j=\lceil(1+\log j)^2\rceil$, and the linear cancellation weights are adjusted as below.

## 2. Removing the vacuum correction from the growth estimate

We first show that under (1) the dimensionless vacuum correction tends to zero. Use the notation of [§§2–4 of the three-clock test](WILSON_PRESSURE_EXIT.md#2-a-cancellation-in-the-spectral-sum). In particular
$$
 D_i=-L\eta_i,\quad c=-D_1\ge0,\quad W=\sum_i e^{-D_i},\quad X=\log W,
 \quad p_i=e^{-D_i}/W,\quad B=\mathbb E_p D_i,\quad V=\operatorname{Var}_p D_i,
 \quad A_*=X+B+\tfrac12\min(V,4).
$$
Set $a_j=A_*(j)$, $R(u)=X(u)/r_j$ on bin $j$, and $h=\log2$. We will need the following consequences of the earlier proof:
$$
 \begin{aligned}
 X'&=-4B,\qquad
 B_+\le 2d+R,\qquad c\le 11d/2+R+|X-A_*|,\\
 |A_*'|&\le C[1+d+B_++c+c(u-h)]d,\\
 |X(u)-A_*(u)|&\le\int_0^\infty e^{-4t}
                (|A_*'(u+t)|+14d(u+t))\,dt .                  \tag{4}
 \end{aligned}
$$
These follow respectively from (8), (8c), (8a) and (9) of that proof. The weighted supremum estimate there uses only $e_j\to0$ to obtain $P(u)\le2(N+A_*(u))$. Thus, on a fixed sufficiently late tail $k,j\ge U$,
$$
       \sup_{[k,k+1]}X\le C e^{3|k-j|}(1+a_j).                 \tag{5}
$$
Here and below constants may depend on the extraction and the starting range. The upper slope in time gives $d\le F_u(1/2)-X+c/2$. Enlarging the three spatial sides from $L/2$ to $L$ costs at most $7c(u-h)$ by K1347. Therefore
$$
 d(u)\le 4\int_{u-h}^u B_+(v)\,dv+7c(u-h)+c(u)/2 .           \tag{6}
$$

For precision set $C_k=\sup_{[k,k+1]}c$, $R_k=\sup_{[k,k+1)}R$, and for a sequence $b$ put
$$
 b_j^*=\sup_{k\ge U} e^{-7|k-j|/2}|b_k| .
$$
These suprema are finite for $C,R$ by $0\le c\le X=O(e^{2u})$. Since $e_k$ is bounded, $H_j/H_k\le1+C|j-k|$. Combining this with (5) gives
$$
 R_j^*=o((1+a_j)/H_j).                                         \tag{7}
$$
In fact after division by $(1+a_j)/H_j$ the terms are bounded by $C e^{-|k-j|/2}(1+C|k-j|)H_k/r_k$, uniformly small for large $k$, and exponentially small for each fixed $k$.

Write $T_k=\int_k^{k+1}(|A_*'|+14d)$. Equations (4) and (6) give for $k\ge U+1$
$$
 T_k\le C e_k (1+C_{k-1}+C_k+R_{k-1}+R_k).
$$
Consequently $T_j^*=o(1+C_j^*+R_j^*)$. To see this split off a fixed finite initial range, then use the small supremum of the remaining $e_k$ and the bounded cost of shifting the weight by one. The last line of (4) implies
$$
 \left(\sup_{[k,k+1]}|X-A_*|\right)_j^*\le C T_j^* ,
$$
where the star acts on the sequence indexed by $k$. This follows by summing the forward exponential kernel, since $7/2<4$. Finally $c(u)\le e^{4(u-v)}c(v)$ for $v\le u$ by normalized pressure monotonicity. Average the upper bound on $c$ in (4) over the preceding full bin to obtain
$$
 C_j^*\le C R_j^*+o(1+C_j^*+R_j^*).
$$
This uses $e_j^*\to0$ and an exponentially small initial boundary term. Absorb the $C_j^*$ error. Together with (7) we have
$$
 C_j^*+R_j^*=o\big(1+(1+a_j)/H_j\big).
$$
In particular, by the bound on $T_j$, eventually
$$
             a_{j+1}-a_j\le e_j\left(K+\frac{a_j}{2H_j}\right)
$$
for a fixed $K$. Comparison with $M H_{j-1}$ for sufficiently large $M\ge 2K$ gives $a_j=O(H_j)$ by induction. Hence $C_j^*+R_j^*\to0$ and (6) gives $d\to0$ uniformly on the bins.

Returning to (4), now $T_j=O(e_j)$, $V\le4(e^d-1)=O(d)$, and
$$
 \sup_{[j,j+1]}\big(|X-A_*|+|X-a_j|\big)
      \le C\sup_{k\ge j}e_k .                                  \tag{8}
$$
Also $B\to0$ uniformly. These conclusions used no rate of decay in (1).

## 3. An integral weight on levels

For $a>0$ fixed, define
$$
 q(x)=e^{-x/2}-e^{-x},\qquad I(a)=\int_a^\infty q(x)\,\frac{dx}{x},
 \quad \phi_a(x)=\frac{I(\max(x,a))}{I(a)},\quad
 N_a=\sum_i\phi_a(D_i).
$$
The identity $q(x)/x=\int_{1/2}^1 e^{-tx}dt$ gives $I(a)\uparrow\log2$ as $a\downarrow0$. The count is finite and locally absolutely continuous. On compact scale intervals a strictly earlier trace than $1/2$ controls the differentiated tails using $|D_i'|\le C(1+|D_i|)$, as in the ordered comparison. We may increase the starting length for this. For fixed $a$,
$$
 N_a\ge(1-o(1)) W .                                             \tag{9}
$$
Indeed $\mathbb P_p(D_i>a)=o(1)$ by $B,V\to0$, and each retained term in $W$ is at most $e^c=1+o(1)$.

Fix $0<\alpha<1$ and use [the one-sided level bound (8)](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary). For $D_i>a$,
$$
 -D_i'\le \left(\frac3{1-\alpha}-1+o(1)\right)D_i
$$
because $c(u)$ and $c(u+\log\alpha)$ tend to zero. The cutoff has derivative zero almost everywhere on its level set. We obtain
$$
 N_a'\le \frac{3/(1-\alpha)-1+o(1)}{I(a)}
                     \sum_{D_i>a} q(D_i).                     \tag{10}
$$

We claim the sum in (10) is at most $(1+o(1))W d$, uniformly on late bins. Write $Z_i=D_i-B$ and $M(t)=\mathbb E_p e^{tZ_i}$. Let $E=\{D_i>a\}$, $p_E=\mathbb P_p(E)$ and $m=\mathbb E_p[Z_i\mathbf1_E]$. Then $p_E=O_a(d)$ and $m\ge0$ eventually. Conditional Jensen on the complement gives
$$
 \frac{\log M(-r_j)}{2r_j}\ge
         \frac{\log(1-p_E)}{2r_j}+\frac{m}{2(1-p_E)}.
$$
Using $e^{x/2}-1\ge x/2$ on that complement yields
$$
 \begin{aligned}
 \mathbb E_p[(e^{Z_i/2}-1)\mathbf1_E]
 &\le M(1/2)-1+m/2\\
 &\le \log M(1/2)+\frac{\log M(-r_j)}{2r_j}+O_a(d^2+d/r_j)
   =(1+o(1))d .
 \end{aligned}
$$
Here each log contribution is nonnegative by centering, and $r_j\to\infty$. Replacing $Z_i$ by $D_i$ changes the estimate by $o(d)$ since $B=o(1)$ and $\mathbb E_p[e^{Z_i/2}\mathbf1_E]=O_a(d)$. This proves the claim, also when $d=0$.

Divide (10) by (9) and integrate. If $H_j$ is unbounded, first keep $a,\alpha$ fixed and then send both down to zero, obtaining
$$
                    \limsup_{j\to\infty}\frac{X(j)}{H_j}
                                  \le \frac{2}{\log2}.         \tag{11}
$$
If $H_j$ is bounded, the same integration bounds $W$ on the entire tail.

## 4. Upward crossings give a lower bound at every late size

If $W$ is bounded, $c\to0$ from §2 gives K1345 and hence K1346. Suppose instead $W$ is unbounded. In each bin $k$ choose an interior point with $d\le2e_k$. There $V+|B|=O(\sup_{l\ge k}e_l)$ by (8). The [integer estimate in §5](WILSON_PRESSURE_EXIT.md#5-keeping-the-number-of-thermally-occupied-levels-bounded) gives
$$
 \left|W-\#\{i:D_i\le1\}\right|\le W(|B|+2\mathbb E_p D_i^2).
$$
By (8) the oscillation of $X$ in that bin costs the same order. Consequently at every $u\in[k,k+1]$,
$$
          \operatorname{dist}(W(u),\mathbb Z)
                 \le C W(u)\sup_{l\ge k}e_l .
$$
For each late $j$ choose the first half-integer strictly above $W(j)$. Continuity and unboundedness force a later crossing, where the right side is at most $C(W(j)+1)w_j$. Thus $X(j)\ge \log(1/w_j)-O(1)$. Combining this with (11) proves (2).

## 5. Shortening the first period

Replace the short aspect $1/2$ by $0<t_j\le1/2$ and the integrand by
$$
 d_{t_j}(u)=F_u(t_j)-X+\frac{1-t_j}{r_j}(F_u(1+r_j)-X).
$$
Require $t_j L_0 e^j$ above the reference threshold, and form $e_j,H_j,w_j$ from this new integrand. Keep (1). For any fixed $0<t\le1/2$ such that $t_j\le t$ eventually, (2) holds with $(\log 2)/2$ replaced by $\log(1/t)/2$.

Indeed $d_{t_j}=\log M(1-t_j)+(1-t_j)\log M(-r_j)/r_j$ and $\log M$ is nondecreasing on the positive half-line by centering and convexity. Thus $d_{1/2}\le d_t\le d_{t_j}$. Apply §2 to $d_{1/2}$ using its own no-larger cumulative sums up to a fixed initial constant. This gives $c\to0$, $R\to0$, $B\to0$ and (8) with the measured bin integrals on the right. For fixed $t$, the upper slope estimate as in (6) gives
$$
 d_t(u)\le 4\int_{u+\log t}^u B_+(v)\,dv
            +(t^{-3}-1)c(u+\log t)+(1-t)c(u)\to0 .
$$
Use $q_t(x)=e^{-t x}-e^{-x}$ in §3. Its integral against $dx/x$ over $(0,\infty)$ is $\log(1/t)$. The Jensen argument there applies with $1/2$ replaced by $1-t$ as the positive moment parameter, and $1/(2r_j)$ replaced by $(1-t)/r_j$. More explicitly,
$$
 \mathbb E_p[(e^{(1-t)Z_i}-1)\mathbf1_E]
 \le M(1-t)-1+(1-t)m
 \le d_t+O_{a,t}(d_t^2+d_t/r_j),
$$
using $p_E=O_a(d_{1/2})$. This bounds the derivative of the modified count by means of $d_t$, whose integral is at most the measured one. The rounding in §4 still uses $d_{1/2}$. The proof takes $t$ fixed throughout, so it needs no uniform estimates near zero aspect.

Consequently if $t_j\to0$ and positive energies survive arbitrarily close to zero under the field hypotheses, then
$$
         \frac{\sum_{k=j_0}^J e_k}{\log(1/w_J)}\longrightarrow+\infty .
$$
For example choose $t_j=1/\lceil2+\log\log(j+2)\rceil$ and $r_j=\lceil(1+\log j)^2\rceil$. The estimate $e_j=O(1/j)$ would give (1) and keep this quotient bounded, hence would prove the gap. These are still just three finite clock lengths at each fixed physical size. At finite mesh one may use spatial sides divisible by the denominator of $t_j$ within each fixed bin and the corresponding log-size Riemann weights. No shrinking physical clock is taken at fixed cutoff.

## 6. A moving integral weight

Here is a choice allowing another logarithm in the sufficient estimate. Take $0<\gamma<1/3$, $r_j=j$, and $t_j=1/\lceil(j+1)^\gamma\rceil$ for large $j$. Write $e_j$ for the measured integral as in §5. Assume $e_j=O((\log j)/j)$. Unless K1346 holds,
$$
 \boxed{\displaystyle
    \liminf_{J\to\infty}\frac1{\log J}
       \sum_{j=j_0}^J \frac{e_j}{\log j}\ge \frac{\gamma}{2}.}     \tag{12}
$$
Start at $j_0\ge2$. In particular, $\limsup j e_j/\log j<\gamma/2$ suffices for separation.

Indeed $H_j=O((\log j)^2)$, so (1) holds. Apply §2 to the half-clock integrand as in §5. Its bounds on $a_j$ and (8) give $X=O((\log j)^2)$ and $|X-A_*|=O((\log j)/j)$. Average the first line of (4) for $c$ over the preceding full bin as before, using $R=O((\log j)^2/j)$. Thus
$$
          c(u)=O((\log j)^2/j).
$$
The integral of $B_+$ on each such bin is of the same order by (4). Use the intermediate smooth aspect $t=t(u)=u^{-\gamma}\ge t_j$ and the upper slope inequality of §5. Its history spans only $O(\log j)$ bins with indices asymptotic to $j$, hence
$$
        0\le d_t\le O((\log j)^3/j+j^{3\gamma-1}(\log j)^2)=o(1).
$$
The Jensen estimate in §5 is uniform here. Its Taylor remainder is $O(d_t^2)$ since $0\le\log M(1-t)\le d_t$, and $p_E=O_a(d_t)$ controls the other error. Thus, writing $q_t(x)=e^{-tx}-e^{-x}$ as before,
$$
 \sum_{D_i>a} q_t(D_i)\le(1+o(1))W d_t,\qquad
 \sum_{D_i>a} e^{-tD_i}=O_a(Wd_t).
$$

Use the count in §3 with $I_t(a)=\int_t^1 e^{-sa}\,ds/s=\gamma\log u+O_a(1)$. For fixed $x>a$ its weight $I_t(x)/I_t(a)$ has derivative in $v=\log(1/t)$ at most $e^{-tx}/I_t(a)$ by the quotient rule. The weight below $a$ remains one. In (10) the extra derivative therefore costs at most $O_a(v' Wd_t/I_t(a))$, with $v'=\gamma/u$. Differentiation is local on compact scale intervals, where a strictly earlier positive physical clock controls the tail. Equation (9) is unchanged. Divide by the count, use $d_t\le d_{t_j}$, and integrate to obtain for every fixed $0<\alpha<1$
$$
 X(J)\le O_{a,\alpha}(1)+
      \sum_{j=j_0}^J \left(\frac{3/(1-\alpha)-1}{\gamma}+o(1)\right)
                        \frac{e_j}{\log j}.
$$
If K1346 fails, §4 forces $X(J)\ge\log J-O(\log\log J)$. Since $e_j/\log j=O(1/j)$, dividing by $\log J$ and sending $\alpha$ down to zero proves (12).

The lower bounds hold in particular for a gapless physical reconstruction under the hypotheses of §1. They do not determine the actual size of the measured curvature at weak coupling. The one-reference pressure estimate controls the coarse growth used for the weighted suprema but supplies neither small bin averages nor the strict reverse of (2).
