# A Wilson trace bound with a separate normalization at each vertex

31 December 2026 (New York) · Finite proof for review · [Worker calculation §§1–5](wilson_swarm/results/transfer-20261231T151344554668Z.md) · [Earlier sector argument](WILSON_JOINT_SHIFT_MOMENTS.md) · [Exact arithmetic](scripts/check_wilson_coupled_corners.py) · [Record](data/wilson_coupled_corners.json) · [Lean](UnifiedTheory/Audit/WilsonCoupledCorners.lean)

## 1. Result

Take the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson action, one fixed half-trace coefficient $b>0$, and all electric sectors. For spatial sides $c=(c_1,c_2,c_3)$ let $Q_c$ be the transfer divided by its Perron root $\ell_c$. Put
$$
 U_t(c)=\operatorname{Tr}Q_c^t-1,\qquad
 \gamma(c)=-\log\lambda_2(Q_c).
$$
Use $+\infty$ if no second eigenvalue is positive. Take even $N\ge8192$ and write $u=U_N(2N,2N,2N)$. Each row is a separate implication. If $0<u\le a$, then
$$
 \begin{aligned}
 \gamma(c)&\ge [g+\log(a/u)]/N &&(c_i\ge2N),\\
 U_t(c)&\le [(u/a)e^{-g}]^{t/N} &&(t\ge BN,\quad 2N\le c_i\le 2t).
 \end{aligned}                                                     \tag{1}
$$
For noninteger $t$ only the spectral sum is meant. At $u=0$ take arbitrarily small positive upper bounds instead.

| $a$ | Finite stages $J$ | $B$ | $g$ |
|---|---|---|---|
| .14315 | 26 | 3962 | .017 |
| .143 | 21 | 806 | .087 |
| .1425 | 19 | 426 | .169 |
| .141 | 17 | 226 | .290 |
| .140 | 16 | 164 | .345 |
| .120 | 13 | 63 | .899 |
| .10330 | 13 | 63 | 1.216 |
| .097382 | 12 | 46 | 1.310 |

Writing $Z(n)$ for the ordinary partition integral on the cube of side $n$, a sufficient condition for the first row is
$$
                      16\log Z(N)-\log Z(2N)\le .24729 .            \tag{2}
$$
Indeed [the purity comparison](WILSON_FRACTIONAL_SHIFTS.md#6-from-two-cubes-to-the-trace-input) gives purity at least $e^{-.24729}>(1+.14315^2)/(1+.14315)^2$. The largest probability is at least the purity, hence above $1/2$. Merging the remaining probabilities gives the upper bound $(1+u^2)/(1+u)^2$, decreasing on $[0,1]$.

This sharpens the worker's $.141$ sufficient threshold and its $.139$ rate at $.141$. The new ingredient keeps the penalty for the old squared trace together with the new normalization at each vertex. The output mixture changes weights. We also charge the nonzero momentum subsets of the old trace and reuse one contracting row in the infinite tail. No value of the actual Wilson integral is certified by these calculations. Establishing the premise on the refining trajectory is open.

## 2. Changing one side

Use the positive gauge-projected transfer, clock permutations, Perron pressure and translation insertions of [the sector proof](WILSON_SHIFTED_SECTORS.md#2-an-exact-difference-of-two-sector-weights). In particular the normalized log partition per site decreases in each period by the power norm comparison in that clock. The same holds after taking an infinite-time limit. The ordinary kernel is strictly positive, and the Perron state has trivial translation labels.

For even $n\ge8192$ take
$$
 M=2\lceil 11n/16\rceil,\qquad
 d=M/n,\quad d_0=11/8\le d\le d_+=5633/4096 .
$$
At the start let $U_n\le\theta h$, $0<\theta\le1$. Choose up to three eligible sides of length $2n$. The others are fixed. Enlarge the eligible sides successively to $2M$, keeping the clock at $n$ until the corner estimates are made. At corner $q$ there are $q$ enlarged sides. The following notation pertains to corner $q$ and its immediate predecessor, marked with a minus.

Let $y$ range over the excited eigenvalues of $Q_c^n$, counted with multiplicities. At corner $q$ denote by $b_i$ the mass $\sum y/\theta$ for one specified subset of $i$ enlarged axes on which the momentum labels are odd, even on the other enlarged axes. Permutations give identical masses for any such subset. By separate coordinate reflections every eigenvalue within that subset has multiplicity at least $2^i$, since neither $0$ nor $M$ is odd on a circle of length $2M$. Define
$$
 V=\sum_{i=0}^q {q\choose i}b_i,\qquad
 C=\ell_{c^-}^M/\ell_c^n,\qquad r=(1-1/C)/\theta,\qquad z_i=b_i/C .
$$
On the old corner sum $y^d/\theta$ within one specified subset of $i$ odd enlarged axes, inserting the sign under translation through $n$ on the side being changed. Call this signed sum $t_i$. On that side a negative sign gives another multiplicity factor of two because $n$ is even. Use $L_2=\sum_{\rm old}y^{2d}/\theta^2$.

The exact identities and inequalities are
$$
 \begin{aligned}
 &C\ge1,\qquad
    C^2=(1+\textstyle\sum_{\rm new} y^2)/(1+\textstyle\sum_{\rm old} y^{2d}),
    \qquad 1+\theta V\le C(1+\theta V^-)^d,\\
 &z_i-z_{i+1}=\mathbf1_{i=0}r+t_i\quad (0\le i<q),\\
 &2r/\theta=r^2+\sum_{\rm new}(y/(C\theta))^2-L_2 .
 \end{aligned}                                                     \tag{3}
$$
For the first line use pressure monotonicity at infinite time, interchange $2n,2M$ for the ratio, and use pressure monotonicity at time $n$ for the upper bound. The last line follows by division of the ratio identity by $C^2$.

For the middle line close time $n$ by the new half-period $M$ and any choice of the other enlarged half-periods. In the two distinguished axes the generators are $(n,M)$ and $(0,2M)$. Replace the second by twice the first minus the second, subtracting full spectator periods. This gives $(2n,0)$ by a unimodular operation. Read along the changed axis as time $M$ with shift $n$ and the same spectator shifts. Fourier averaging these identities over the spectator shifts projects onto the chosen subset. The ground state survives only for the empty subset. This argument keeps the parity labels distinct from the electric sectors.

## 3. A common mixture for masses, signs and lower bounds

Suppose $b_i^-\le\overline{m_i}$ for a single probability mixture of nonnegative vectors $m$, with $v_m=\sum_i{q-1\choose i}m_i<1/3$ on every row. Initially the list consists only of $(h)$. Since $C^2\le1+\theta V$, (3) gives $C\le(1+\theta V^-)^d$, so $0\le r\le d V^-<1/2$. Also
$$
   \sum_i{q\choose i}z_i\le r+\overline{p_m},
   \qquad p_m=(1+v_m)^{11/8}(1+v_m/4096)-1.                       \tag{4}
$$
Indeed use convexity in $\theta$ and in $V^-$ followed by $(1+v)^{1/4096}\le1+v/4096$.

For the signed masses use the following caps, permitting upward rounding of their positive magnitudes,
$$
       P_i=2^i(m_i/2^i)^{11/8},\qquad
       D_i=2^{i+1}(m_i/2^{i+1})^{11/8}.
$$
Then $-\overline{D_i}\le t_i\le\overline{P_i}$ by the multiplicities, $d\ge11/8$, $\theta\le1$ and Jensen. For each $i>0$ split the mixture between the two endpoints $-D_i,P_i$ using a common fractional position for that coordinate across all rows. Their average realizes the actual $t_i$. Use independent splitting conditional on a row.

Put $k=14/3$ and use the perspective $P(x,y)=|x|^k/y^{k-1}$ for $y>0$, with $P(0,0)=0$. In each subset Hölder interpolation of powers $1,d,2d$ gives
$$
        L_2\ge \sum_{i=0}^{q-1}{q-1\choose i} P(t_i,\overline{m_i}). \tag{5}
$$
Indeed the direct lower bound has an extra factor $\theta^{-1}$ and power $(2d-1)/(d-1)\le k$, and $|t_i|\le\overline{m_i}$. Its unsigned sum dominates the absolute signed sum. For $s\ge0$ the tangent at the ratio $s^3$ gives
$$
      P(x,y)\ge T_s(x,y)=(14s^{11}x-11s^{14}y)/3.
$$
For each $i>0$ take a common $s_i$ across rows and use the affine bound on the realized endpoints. For coordinate zero use a more accurate bound as follows.

Consider the maximum of the tangents $T_s(x,1)$ over $s=0,.85,.92,.97,1$ on $[0,1]$. The graph is piecewise linear, nonnegative and bounded by $x^k$. Its five vertices after the left endpoint are the four successive intersections and $(1,1)$. For $t_0>0$, put $\lambda=t_0/\overline{P_0}$. Split each old row independently of the other splits, according to the two vertices bracketing $\lambda$, with weights giving mean abscissa $\lambda$, using the convention below for the first segment. On a vertex $(x,y)$ set the signed value to $xP_0$ and penalty to $yT_{s_0}(P_0,m_0)$. The average penalty is at most
$$
          \lambda^k P(\overline{P_0},\overline{m_0})
              =P(t_0,\overline{m_0}).
$$
This uses the same vertex weights on each row and a nonnegative ordinate. The comparison holds even when the averaged tangent is negative. For $t_0$ at or below the first intersection times $\overline{P_0}$ interpolate between $-D_0$ and the first intersection times $P_0$, both with zero penalty. Zero denominators with zero masses require only the zero-penalty choice.

Write $s_i'$ for the signed values at one combined vertex, and $\Pi$ for the sum of the penalties including the binomial multiplicities in (5). The resulting enlarged mixture has $\overline{s_i'}=t_i$ and $\overline{\Pi}\le L_2$. Downward rounding of $\Pi$ preserves this inequality.

## 4. Keeping the normalization with each vertex

At each such vertex set
$$
 G_i=\sum_{\ell=i}^{q-1} s_\ell',\qquad
 H_i=\left[G_i+2^{-q}
        \left(p_m-\sum_{j=0}^q{q\choose j}G_j\right)\right]_+ .
$$
Here $G_q=0$. Equations (3)–(4) give $z_i\le\overline{H_i}+\mathbf1_{i=0}r$. For a vector $H$ put
$$
 F(x,H,\Pi)=x^2+(H_0+x)^2+
          \sum_{i=1}^q {q\choose i}H_i^2/2^i-\Pi.
$$
By (3), reflection multiplicities and (5) we have $2r/\theta\le F(r,\overline H,\overline\Pi)$. Choose a **different** $0\le R\le.012$ at each vertex satisfying
$$
             F(R,H,\Pi)\le2R,\qquad F(1/2,H,\Pi)<1.               \tag{6}
$$
These scalar checks are included in the integer calculation. Now
$$
  F(\theta\overline R,\overline H,\overline\Pi)
     \le \overline{F(\theta R,H,\Pi)}\le 2\overline R .
$$
The first step is joint convexity, the second monotonicity for nonnegative $x,H$. Also $F(1/2,\overline H,\overline\Pi)<1$. The convex function $x\mapsto F(x,\overline H,\overline\Pi)-2x/\theta$ is therefore strictly negative on $(\theta\overline R,1/2]$. Thus $r\le\theta\overline R$.

The output list for the next corner is
$$
        m_i'=(H_i+\mathbf1_{i=0}R)/(1-R).
$$
Indeed $C\le(1-\theta^2\overline R)^{-1}$. If the old combined vertex weights were $\alpha$, the weights $\alpha(1-R)/(1-\overline R)$ on this list dominate all $b_i$ simultaneously by the bound on $z_i$. Using the old weights without the change would not prove this assertion. Upward rounding is permitted. At each corner let
$$
  h_q^*=\max_{m'}\sum_{i=0}^q {q\choose i}2^i(m_i'/2^i)^{11/8},
        \qquad h_0^*=h^{11/8}.
$$
The total of each output vector is below $1/2$, checked directly. Reflection multiplicity and convexity then give $U_M\le\theta^d h_q^*$.

## 5. Intermediate sides and arbitrary late times

Write $R_j$ for the largest certificate value in (6) at the $j$-th change. For $l\le3$ eligible sides, allow any intermediate integer lengths in $[2n,2M]$, even or odd. At either clock $n,M$ the log partition is separately convex in each length by trace Hölder. Interpolate between the corners. To normalize, use that infinite-time log Perron pressure per spatial site is smallest when all $l$ eligible axes are enlarged. The spatial volumes interpolate exactly.

At corner $q$ the resulting normalization penalty at clock $M$ is
$$
      \ell_q^M/\ell_l^{M/d^{\,l-q}}
         =\prod_{j=q+1}^l C_j^{d^{-(j-1-q)}} .                    \tag{7}
$$
This telescopes since $C_j=\ell_{j-1}^M/\ell_j^n$. The first exponent is one. The extra factor $d$ in this equality in the worker's §4 can be used as an upper bound. At clock $n$ the exponents in (7) are divided by $d$. In both cases each factor is bounded by $1+1.013\theta^2R_j$, since $C_j\le(1-\theta^2R_j)^{-1}$ and $R_j\le.012$.

Consequently, writing $h'$ for the following upper bound, every intermediate triple satisfies
$$
 \begin{aligned}
    h'&=\max_{0\le q\le3}
         \left[(1+h_q^*)\prod_{j=q+1}^3(1+1.013 R_j)-1\right],\\
    U_M&\le\theta^d h',\qquad U_n\le\theta .
 \end{aligned}                                                     \tag{8}
$$
For $U_M$ every nonconstant term has an amplitude factor at most $\theta^d$, since $2>d$. For $U_n$ the corresponding factor is at most $\theta$ and $(1+.5)(1+1.013\cdot.012)^3<2$. In each case the corner bound after paying the penalty is uniform and thus survives logarithmic interpolation. The extra factors through three changes are harmless if fewer sides are eligible.

Start with $n_0=N$, $h_0=a$ and $\theta_0=u/a$. Iterate $n_{j+1}=2\lceil 11n_j/16\rceil$, $h_{j+1}=h_j'$ using (8). For a fixed target triple $c_i\ge2N$, at each stage take the triple with sides $\min(c_i,2n_j)$. Only the sides currently at the cap can change. At stage $J$ the trace excess at this capped triple is bounded by $(u/a)^{n_J/N}h_J$.

The calculations below verify
$$
 n_J/N\le d_+^J<B,\qquad h_J e^{gB}<a_*,\qquad
             a_* = .143,\quad a_*'<a_* .
$$
Hence on the capped triple at $n_J$ the trace excess is at most $a_* \beta^{n_J/N}$, with $\beta=(u/a)e^{-g}$. Use the single row $h=a_*$ at each subsequent stage with $\theta=\beta^{n_j/N}$. The first inequality for $U_M$ in (8) preserves this bound at every later capped triple.

For any $t\ge BN$ choose $j$ with $n_j\le t<n_{j+1}$. If $c_i\le2t$ we can reach $c$ by the intermediate length change at clock $n_j$. The second inequality in (8) gives $U_{n_j}(c)\le\beta^{n_j/N}$. Raising to $t$ by the power norm inequality gives (1). For any fixed $c_i\ge2N$, let $t$ grow to obtain the gap inequality.

## 6. Exact checks and remaining question

The [integer replay](scripts/check_wilson_coupled_corners.py) uses grid $1/D$, $D=10^{36}$. All decimal parameters are rational. At each depth $q=1,2,3$ it checks $6^q2^{q(q-1)/2}$ vertices. To compute the tangents in §3 it takes $s_i$ to be the upward rounded eighth root of $\max_m m_i/2^i$, additionally multiplying by $.935$ and rounding down for $i>0$. This is a free choice of supporting line. The tangents and their intersections in the scalar variable $\lambda$ use exact fractions.

Caps, $p_m$, the clipped $H_i$, the positive squared contributions and output coordinates are rounded upward. Penalties are rounded downward. For each vertex the smaller root of the inequality in (6) is rounded up and clipped below at zero, then both inequalities are checked directly by integer products. The script checks the intermediate totals, step bounds and terminal inequalities. For $0\le x\le1$, an upper bound on $e^x$ is its Taylor sum through degree twelve plus twice the degree-thirteen term, by comparison of successive terms. The exponential checks use $x=gB/128$ or the pressure bound divided by $128$, then raise to the power $128$.

~~~sh
python3 -B -W error scripts/check_wilson_coupled_corners.py | diff -u data/wilson_coupled_corners.json -
~~~

The [Lean file](UnifiedTheory/Audit/WilsonCoupledCorners.lean) checks ten algebraic steps, including the finite Jensen argument, the quadratic barrier, the change of weights and the response slack. Use the [combined replay](WILSON_SWARM_STATUS.md#replay-and-stop-condition) to check the proof bodies. The Python calculation checks the directed numerical bounds separately.

For the $.14315$ input the first enlarged bound is below $.143146$. Its small margin is one reason to use exact arithmetic. The calculation verifies only the numerical part of this finite implication. The analytic steps and the passage to a nontrivial continuum theory require separate verification. In particular the bound (2) at a bounded physical scale has not been proved.

## 7. What this gives on one physical extraction

Use [the continuum audit §2](WILSON_CONTINUUM_AUDIT.md#2-inputs-on-one-extraction) in its original $SU(2)$ setting. Keep its ordered subsequences, measurement cube $L=PD$ and the coefficient of that very cube. Fix $R>0$. Suppose for arbitrarily large retained $P$ and arbitrarily fine retained meshes at each such period, there is an even $8192\le N\le RD$ satisfying a fixed row $u\le a$. Then
$$
               m_{\rm selected}\ge g/R .                            \tag{9}
$$
In particular (2) would suffice for $.017/R$. The pressure hypothesis refers to auxiliary cubes of sides $N,2N$ at the measurement coefficient. The measurement period itself can be much longer.

Indeed $L/N\ge P/R$ guarantees $L\ge BN$ eventually on those periods. Apply (1) at $t=L$, $c=(L,L,L)$ to obtain $U_L(c)\le e^{-gP/R}$. The purity defect of the measurement cube is at most $2U_L(c)$ by [the four-copy argument](WILSON_CONTINUUM_AUDIT.md#3-a-finite-bound-at-every-delay-from-one-four-copy-placement). Thus its ordered upper exponential rate is at least $g/R$. The first implication of [the audit](WILSON_CONTINUUM_AUDIT.md#1-one-sequence-can-suffice-with-a-moving-test-size) proves (9) under its hypotheses. This uses the full trace conclusion of (1), since a single eigenvalue bound alone need not control the thermal weight. No premise in (9) is checked by the arithmetic replay.

## 8. A necessary pressure profile if the gap fails

In the setting of §7 let $m$ be the infimum of the strictly positive selected spectrum, assumed finite. For $R>0$ define
$$
    T(R)=\max_{\text{rows }(a,g)}
            a\min\{1,e^{g-mR}\},\qquad
    A(R)=\log\!\left(\frac{(1+T(R))^2}{1+T(R)^2}\right) .
$$
Let $\mathcal N_R(D)$ contain all even $N$ from 8192 to $RD$. The following uses lower limits along the same extraction:
$$
 \begin{aligned}
 \liminf_P\liminf_D\min_{N\in\mathcal N_R(D)} U_N(2N,2N,2N)&\ge T(R),\\
 \liminf_P\liminf_D\min_{N\in\mathcal N_R(D)}
                     [16\log Z(N)-\log Z(2N)]&\ge A(R).            \tag{10}
 \end{aligned}
$$
If the first bound failed, some fixed row would admit $u\le u_0<a$ and $g+\log(a/u_0)>mR$ on arbitrarily late retained periods and meshes. The proof of §7 with this stronger rate contradicts the definition of $m$. For the second bound use the purity comparison at any threshold strictly below $T(R)$ and pass upward to $T(R)$.

In particular if $m=0$ then $T(R)=.14315$ for every fixed $R$, and $A(R)>.24729$. Let $f_b$ be the infimum of the log partition per site over periodic four-cubes at this same coefficient. Define $F_b(N)=\log Z(N)-N^4 f_b\ge0$. For any fixed positive integer $J'$,
$$
 F_b(N)\ge
 \sum_{j=0}^{J'-1}16^{-j-1}
        \big[16\log Z(2^j N)-\log Z(2^{j+1}N)\big] .
$$
Apply (10) at each of the finitely many enlarged radii before taking $J'\to\infty$. A zero gap thus forces
$$
 \liminf_P\liminf_D\min_{N\in\mathcal N_R(D)} F_b(N)
       \ \ge\ A(R)/15 > .016486 .                                 \tag{11}
$$
The radii are fixed before the two limits. An upper bound below this floor at a fixed physical scale would contradict gaplessness. The test on the right of (10) avoids the infinite sequence of auxiliary volumes altogether.
