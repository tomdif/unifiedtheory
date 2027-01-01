# Comparing two time periods on the same Wilson box

[Aspect estimate](WILSON_ASPECT_PRESSURE.md) · [Seam derivatives](WILSON_SEAM_SCORE.md) · [Finite checks](scripts/wilson_clock_curvature.py) · [Record](data/wilson_clock_curvature.json)

The test uses a change of temperature. Take two complete spatial cuts half a period apart and try to distinguish the time periods $s$ and $55s$ from those cuts. A sufficiently large overlap of the two laws implies a gap under the physical hypotheses below. The test allows the overlap to tend to zero. In particular, **any inverse polynomial lower bound in the physical side** suffices at the schedule in §1.

The measured log ratio cancels both the bulk contribution and any multiplicative factor common to the three clocks on that spatial box. The latter factor can even depend on the box. Recovering a bound for the absolute Perron-normalized trace after this cancellation requires an argument between different spatial sizes. Sections 2–3 supply it. Section 5 gives an alternative involving sums of local terms on two modified temporal steps. A sufficient upper bound on their long-range covariance on the actual Wilson trajectory remains open.

The [fixed-aspect continuation](WILSON_LOCAL_CLOCK.md) lets one spatial side grow faster, keeps the shortest time at half the other spatial sides, and replaces the covariance inequality in §5 by an exact two-parameter integral.

## 1. What to measure

Use ordinary periodic isotropic $SU(2)$ Wilson integrals with all sectors. Use the actual bare coefficient of each reference on every auxiliary shape on that reference. Let $n_j=2^{j-1}n_1$ in ticks, $4\mid n_1$, with $n_1/D\to L_1>0$ for $D$ ticks per physical unit. The physical sides are $L_j=2^{j-1}L_1$. Choose even clocks $s_j$ with $s_j/n_j\to a_j$. Initially take $a_j=j^{-3}$ on a tail. Write $Z(t)=Z(t,n_j,n_j,n_j)$ at the fixed index and cutoff. Set
$$
 \Theta_j(R)=\log\frac{Z(s_j)Z((2R-1)s_j)}{Z(Rs_j)^2},
 \qquad R\in\mathbb N,\quad R>14.
$$
This is nonnegative by log convexity. Use the common rectangular limits, the exterior-power comparison, the scale growth and field hypotheses of [the dyadic aspect test](WILSON_ASPECT_PRESSURE.md#5-two-ways-to-apply-the-result), including bounded bulk-subtracted pressure on one fixed physical cube. We take mesh refinement first at each fixed set of lengths, then the large physical reference. Write $\mathcal U$ for those ordered upper limits or use one common extraction.

A sufficient test for separation of zero from positive spectrum in the reconstructed theory is
$$
 \boxed{\displaystyle
       \limsup_{j\to\infty}\frac{\mathcal U\Theta_j(28)}{j^2}
                   \le \frac{2}{9}.}                              \tag{1}
$$
The $2/9$ is a growth threshold for log ratios. No numerical continuum mass is inferred. More generally, assume
$$
       0<a_j\le1/2,\quad j a_j\log(2j)\to0,\qquad
       S_j=a_j L_j\ \text{eventually nondecreasing},\quad S_j\to\infty.
$$
It suffices to have
$$
        \limsup_j j a_j\mathcal U\Theta_j(R)
                         \le \tfrac49(1-14/R).                  \tag{2}
$$
Only a tail of the clocks matters. We state (2) with a strict margin instead of equality if using only the non-strict growth exponent $4/3$ in place of the [strict improvement](WILSON_SCALE_MARGIN.md).

**Two opposite cuts.** For the symmetric transfer $K$ at this coefficient let $q_t(x,y)=K^{t/2}(x,y)^2/Z(t)$ denote their joint density against product Haar for even $t$. Since the kernels are nonnegative, for $s=s_j$ and $s'=(2R-1)s$,
$$
 A(q_s,q_{s'})=\int\sqrt{q_s q_{s'}}
   =\frac{\operatorname{Tr}K^{(s+s')/2}}{\sqrt{Z(s)Z(s')}}
   =e^{-\Theta_j(R)/2}.                                         \tag{3}
$$
In the experiment with the two periods equally likely, the minimum probability of a wrong decision is $(1-\mathrm{TV})/2$, by choosing the higher density. The overlap $1-\mathrm{TV}=\int\min(q_s,q_{s'})$ is at most $A$. Hence for (1) it suffices that the overlap has lower limit at least $\exp(-j^2/9)$ at each sufficiently large fixed $j$. A fixed polynomial loss in $L_j$ costs only $O(j)$ in minus the log.

One can also use the thermal energy distribution. Probabilities on transfer levels proportional to $\lambda_i^t$ have precisely the same affinity (3) by summing the powers. A constant multiplicity $k$ at a single energy gives $\Theta=0$ for every $k$. Thus (3) is insensitive to an exactly degenerate cluster. The proof must control the possibility that its size grows as the spatial side grows.

## 2. How earlier sizes bound a longer clock

In a common physical limit let $q$ be the pressure per four-volume after the common bulk subtraction. An omitted argument is infinite. Write
$$
 F(T,L)=TL^3 q(T,L,L,L),\quad
 X_i=F(L_i,L_i),\quad c_i=L_i^4 q(L_i,L_i,L_i),\quad
 B_i=a_i F(S_i,L_i).
$$
All are nonnegative. The Perron-normalized log at $S_i$ is $F(S_i,L_i)-a_i c_i$. In particular $B_i$ includes $a_i^2 c_i$. This convention simplifies the constants. Restrict to a fixed starting index $i_0$ where all periods are above the reference threshold and the clocks $S_i$ are nondecreasing.

**Directional estimate.** For each $t\ge a_i$, with up to two other finite spectators of lengths at least $L_i$, the [inverse-square directional comparison](WILSON_ASPECT_PRESSURE.md#3-comparing-two-different-thresholds) gives
$$
 L_i^4\,[q(t L_i,\ldots)-q(\ldots)]
 \le \frac{a_i^2}{t^2}L_i^4 [q(S_i,\ldots)-q(\ldots)]
 \le \frac{B_i}{t^2}.                                           \tag{4}
$$
Here at least one direction is already infinite. The second bound uses $L_i^4 q(S_i,L_i,L_i,L_i)=B_i/a_i^2$ and pressure monotonicity. The endpoint follows by continuity or directly at $t=a_i$. Infinite spectators are justified by the pressure tail in [§2 of that proof](WILSON_ASPECT_PRESSURE.md#2-extracting-only-the-rectangles-that-are-needed). Removing sides one at a time gives
$$
 c_i\le3 B_i,\qquad L_i^4 q(t L_i,L_i,L_i)\le(2+t^{-2})B_i.       \tag{5}
$$

**Spatial enlargement.** The log partition above bulk as a function of one length has slope at most the top exponent of the transfer in that direction. Equivalently subtract that exponent times length and use monotonicity of normalized power sums. Fix $T=tL_i$ with $t\ge a_i$. Enlarge each spatial side from $L_i$ to $2L_i$. The top exponent per spectator volume is at most $q(T,L_i,L_i)$ at every step, by monotonicity in the already enlarged spectators. The added four-volume is $7 T L_i^3$. Thus
$$
 \begin{aligned}
 F(T,L_{i+1})-F(T,L_i)&\le7(2t+1/t)B_i,\\
 X_{i+1}-X_i&\le15c_i\le45B_i .
 \end{aligned}                                                   \tag{6}
$$
For the second line enlarge all four sides at a cost per added volume at most $q(L_i,L_i,L_i)$. This reasoning also holds on each finite mesh before (4).

Fix $j$ large and put $T=R S_j$. Take $m$ with $L_m\le T<2L_m$, so $i_0\le m<j$ eventually. For $m\le i<j$ put $t_i=T/L_i$. Then $a_i\le t_i<2$ since $T\ge S_i$. At $m$,
$$
      F(T,L_m)\le X_m+(t_m-1)c_m\le X_m+3B_m .
$$
Use (6) to reach spatial size $L_j$. The $14t_i$ terms cost at most $28 B_i$, and $3+28\le45$. On the inverse-time terms use $a_j/t_i=2^{i-j}/R$. This proves
$$
  \boxed{\displaystyle
 a_j F(R S_j,L_j)\le a_j X_{i_0}
       +45a_j\sum_{i=i_0}^{j-1}B_i
       +\frac7R\sum_{i=i_0}^{j-1}2^{i-j}B_i .}                   \tag{7}
$$
All the terms involving unknown earlier pressures occur on strictly smaller spatial boxes. Using just the volume ratio to reach $L_j$ would cost order $(L_j/T)^3$ and would lose this estimate.

## 3. Recovering the absolute trace

Let $\theta_j$ be the limit of $\Theta_j(R)$ on this extraction. Its bulk subtraction cancels exactly. Since $F((2R-1)S_j,L_j)\ge0$, (7) gives
$$
 B_j\le a_j\theta_j+2a_j X_{i_0}
       +90a_j\sum_{i=i_0}^{j-1}B_i
       +\frac{14}{R}\sum_{i=i_0}^{j-1}2^{i-j}B_i .               \tag{8}
$$
Write $b_j=jB_j$ and $d=\limsup_j j a_j\theta_j$. We claim
$$
                       \limsup_j b_j\le\frac{d}{1-14/R}.          \tag{9}
$$

Suppose $d<\infty$. On multiplying (8) by $j$, the coefficients of earlier $b_i$ sum to
$$
 90 j a_j \sum_{i=i_0}^{j-1}\frac1i
      +\frac{14}{R}\sum_{i=i_0}^{j-1}\frac ji\,2^{i-j}
          \longrightarrow 14/R<1 .
$$
The first term vanishes by hypothesis. In the second sum the part $i<j/2$ is at most $2j\,2^{-j/2}$ before the coefficient. For $i\ge j/2$ use domination by $2\cdot2^{-(j-i)}$ and take limits at each fixed distance $j-i\ge1$. Each fixed earlier index has vanishing coefficient. Eventually the sum is below some $\rho<1$ and the source term $j a_j(\theta_j+2X_{i_0})$ is bounded by some $C$. Induction bounds all $b_j$ by the maximum of the finite prefix and $C/(1-\rho)$. Now split off an arbitrary fixed prefix and take upper limits on the tail. For $b=\limsup b_j$ this gives $b\le d+14 b/R$, proving (9).

By (2) and (9), $b\le4/9$. The [vanishing-aspect criterion (9)](WILSON_ASPECT_PRESSURE.md#5-two-ways-to-apply-the-result) applies since the normalized log trace at $S_j$ is at most $F(S_j,L_j)$. The same proof works with ordered upper bounds for $\theta_j$, since every fixed finite prefix is taken on a common physical extraction. Under the stated four-length propagation and reconstruction hypotheses this separates zero from the positive spectrum. It allows multiple vacua.

**A single energy loss instead.** Let $y_j(t)$ be the Perron-normalized log trace on $L_j^3$ at physical time $t$. If $D_j=y_j(S_j)-y_j(2S_j)$ then $\theta_j\le(R-1)D_j$ by monotonicity and convexity of $y_j$. A better constant follows from (7) directly. For any integer $R>7$,
$$
 B_j\le a_j F(R S_j,L_j)+(R-1)a_j D_j .
$$
This uses $F(S_j,L_j)-F(R S_j,L_j)\le y_j(S_j)-y_j(R S_j)$. Repeating (9) gives the factor $(R-1)/(1-7/R)$ times $\limsup j a_j D_j$. Taking $R=14$ gives 26. Thus
$$
          \limsup_j j a_j D_j\le 2/117                           \tag{10}
$$
suffices. One may bound $D_j$ by $S_j$ times the mean transfer energy above the vacuum at $S_j$, since the mean decreases with time. This route uses only an energy difference, with no need to estimate a thermal multiplicity separately.

## 4. The same measurement with finite outputs

Ordinary processing increases affinity. The following two methods give the **lower** bounds on (3) needed here.

**Adjacent-step records.** Under the hypotheses of [the finite record](WILSON_FINITE_WALL.md#5-complete-cuts-and-pressure) use the same construction at both periods, with budget $A_0>0$. Let $p_s,p_{s'}$ be the pair laws of the two opposite records. Their common decoder gives $L^1$ errors against $q_s,q_{s'}$ at most $4e^{-(2A_0+6)n_j^3}$ each. On success the central cut laws depend only on the adjacent labels. Use a common default on failure. Thus
$$
    A(q_s,q_{s'})\ge A(p_s,p_{s'})-4e^{-(A_0+3)n_j^3}.
$$
Indeed decoding increases affinity, and changing either decoded law costs at most the square root of its $L^1$ error by Cauchy–Schwarz. The alphabet grows with the cutoff.

**Two short-ring lists.** Use the [public lists](WILSON_CUT_DICTIONARY.md#2-the-finite-tables) with common proposal time $w\le s/8$ and common length $M$ at both periods. For their tables $p^{lh}_{ij}(t)$ at period $t$,
$$
       A(q_s,q_{s'})\ge A_M:=\mathbb E_{l,h}\sum_{i,j=1}^M
           \sqrt{p^{lh}_{ij}(s)\,p^{lh}_{ij}(s')}.               \tag{11}
$$
The sum excludes failures. This is the affinity of two subprobabilities including the lists. On decoding the two successful indices, each law is dominated by the actual pair law, since one can continue the rejections after exhausting the lists. Data processing and monotonicity of the square root give (11). Using the minimum of each pair of entries gives a lower bound on $1-\mathrm{TV}$.

The [distinguished-index comparison (7)](WILSON_CUT_DICTIONARY.md#3-a-one-sided-bound-and-a-relative-error) gives
$$
 0\le A(q_s,q_{s'})-A_M
       \le\sum_{t=s,s'}\sqrt{2(z_w^2/z_t-1)/M}.
$$
Indeed the ideal pair laws with uniform distinguished indices and unused entries sampled from the proposal have exactly the full affinity. Apply Cauchy–Schwarz to the two changes in square roots. A bounded earlier trace permits fixing $M$ before mesh refinement at a given shape and absolute tolerance. This accuracy bound is unnecessary if a lower estimate is proved directly. The rejection probabilities still require actual Wilson kernels.

## 5. A covariance of bounded local terms

Here is a second sufficient estimate at finite mesh. Only two temporal steps in a **single** Wilson ring are modified. A symmetric insertion of two extra slices handles all the necessary even times.

Let $q\ge4$ be even. On a marked step with boundary spatial fields $x,y$, introduce two new spatial layers $z_1,z_2$ and three layers of temporal connectors, all with product probability Haar. Let $U_0$ be the sum of real temporal plaquette parts from $x$ to $y$ with the **product** of the three connectors on each side. Let $U_1$ be the sum of the temporal plaquette parts along the three successive steps through $z_1,z_2$, plus the spatial plaquette parts on both new layers. Use unit quaternion real parts. Keep the spatial half weights on $x,y$ unchanged. The new electric and interior log weight is
$$
         b[(1-v)U_0+v U_1],\quad 0\le v\le1,\qquad
         D=b(U_1-U_0),\quad |D|\le18 b n_j^3 .                    \tag{12}
$$
Here we use the convention $e^{b\operatorname{Re}U_p}$ on the whole ring. Constant terms per site cancel in all second differences. There are $3n_j^3$ terms in $U_0$ and $15 n_j^3$ in $U_1$. The integrated kernel $B_v$ is symmetric by reversal. At zero the product connector is Haar so $B_0=K$, and $B_1=K^3$.

Write $A_v=K^\ell B_v K^{q/2-1-\ell}$ with $\ell=\lfloor(q/2-1)/2\rfloor$. Glue this half to its reflection, using the same $v$ on both sides. The marked steps are separated by at least $q/2-1$ base steps. Denote the two scores by $D_0,D_1$ and set
$$
       J(q)=\int_0^1\operatorname{Cov}_{v,v}(D_0,D_1)\,dv .
$$
Conditionally on the cuts at the ends of the half, the two scores are independent with identical means. For $u_v=A_v/\|A_v\|_{\rm HS}$,
$$
      \|u'_v\|_{\rm HS}^2
           =\operatorname{Var}_{v,v}\!\big(\mathbb E[D_0\mid\text{cuts}]\big)
           =\operatorname{Cov}_{v,v}(D_0,D_1)\ge0 .
$$
Differentiate the positive amplitude under the compact integral as in [the seam calculation](WILSON_SEAM_SCORE.md#2-exact-entropy-and-the-score). The independent noise inside each half is absent. From $A_0=K^{q/2}$ and $A_1=K^{q/2+2}$,
$$
 d(q)=\log\frac{Z(q)Z(q+4)}{Z(q+2)^2},\qquad
 2(1-e^{-d(q)/2})=\|u_1-u_0\|_{\rm HS}^2\le J(q).                \tag{13}
$$
The last inequality is Cauchy–Schwarz. For $J(q)<2$ this gives $d(q)\le-2\log(1-J(q)/2)$.

**Accumulating the differences.** Set $h=(R-1)s/2$ with $s=s_j$ and $w_k=\min(k+1,2h-1-k)$ for $0\le k\le2h-2$. Then
$$
 \Theta_j(R)=\sum_{k=0}^{2h-2}w_k d(s+2k),\qquad
 \sum_{k=0}^{2h-2}\frac{w_k}{(s+2k)^2}
      \le\frac{(1+2/s)^2}{4}\log\frac{R^2}{2R-1}.                \tag{14}
$$
The first telescopes over a square of $h$ increments in each direction. Apply the same identity to $-\log q$, whose step-two second difference is $-\log(1-4/(q+2)^2)\ge4/(q+2)^2$, to get the second.

At fixed $j$ define $C_j=\mathcal U\max_{q=s,s+2,\ldots,(2R-1)s-4} q^2 J(q)$. When finite, the maximum of $J(q)$ itself goes to zero since $s\to\infty$ in ticks. From (13)–(14),
$$
         \mathcal U\Theta_j(R)\le\tfrac14 C_j\log\frac{R^2}{2R-1}.
$$
In particular at $R=28$, $a_j=j^{-3}$ a sufficient condition under §1 is
$$
                    \boxed{\limsup_j C_j/j^2\le1/3.}             \tag{15}
$$
Indeed $\log(784/55)<8/3$ by the degree-eight lower Taylor sum for $\exp(8/3)$. One may equally use the sum of the $w_k J(s+2k)$ in upper limit in (1) if the maximum unweighted $J$ tends to zero. The deterministic bound $J(q)\le(18 b n_j^3)^2$ from (12) is far too large. Proving (15) requires control of correlations between two entire spatial sums.

## 6. Using just the first three multiples on a longer box

The large factor $55$ in (1) can be avoided by changing one spatial side. Keep the same $L_j,a_j$ as in (2), choose a fixed integer $m>55$, and change the spatial shape to $(m L_j,L_j,L_j)$. Define
$$
  \Xi_j(m)=\log\frac{Z(s_j)Z(3s_j)}{Z(2s_j)^2}
$$
on this shape, with all lengths again in ticks at the finite cutoff. A sufficient test under the same analytic hypotheses is
$$
 \boxed{\displaystyle
      \limsup_j j a_j\,\mathcal U\Xi_j(m)
                       \le\frac{4(m-55)}{81}.}                   \tag{16}
$$
For $m=64$, $a_j=j^{-3}$ this permits $\limsup_j\mathcal U\Xi_j(64)/j^2\le4/9$. The corresponding overlap in (3) now compares just $s$ and $3s$. An eventual lower bound $\exp(-j^2/6)$ on the limiting common mass $1-\mathrm{TV}$ would suffice with slack.

**Proof.** Write $L=L_j$, $s=S_j$ in physical units in the following calculation and define
$$
 H(t)=t L^3 q(t,L,L),\qquad
 g(t)=H(t)-t L^3 q(L,L),\qquad
 B_j^*=a_j H(s).
$$
$H$ is the top exponent per length $L$ in the elongated direction. In particular $g\ge0$, $g$ is convex in $t$ by the long-period limit of log convexity, and $t g(t)$ is nonincreasing by the directional comparison (4). Here the other two spectators have fixed lengths $L,L$.

Estimates (4)–(7) hold with $B_i^*$ replacing $B_i$ throughout since $B_i^*/a_i^2=L_i^4 q(S_i,L_i,L_i)$ already dominates every **three**-period pressure used on the right of (4). In particular $L^4 q(L,L)\le2 B_j^*$, giving
$$
        a_j g(s)\ge (1-2a_j^2) B_j^* .
$$
For the log partition above bulk on the longer geometry write $F_m(t)=m H(t)+Y_m(t)$. The residual $Y_m$ is the log trace in Perron units with the elongated side as clock. Hence $0\le Y_m(t)\le Y_1(t)=F(t,L)-H(t)$. By convexity between $3s/2$ and $3s$,
$$
 g(2s)\le\tfrac23 g(3s/2)+\tfrac13 g(3s)
        \le\tfrac49 g(s)+\tfrac13 g(3s).
$$
The linear subtraction cancels in the second difference. Dropping the nonnegative endpoint residuals and using $H(2s)\ge g(2s)$ yields
$$
 \begin{aligned}
 \lim\Xi_j(m)
  &\ge m g(s)-2(m-1)g(2s)+m g(3s)-2 F(2s,L)\\
  &\ge\frac{m+8}{9}g(s)+\frac{m+2}{3}g(3s)-2F(2s,L).
 \end{aligned}
$$
Use (7) at $R=2$ for $F(2s,L)$. That estimate alone only requires $R\ge1$ with $RS_j<L_j$. We get
$$
 \frac{m+8}{9}(1-2a_j^2) B_j^*
 \le a_j\lim\Xi_j(m)+2a_j X_{i_0}
       +90a_j\sum_{i<j}B_i^*+7\sum_{i<j}2^{i-j}B_i^* ,
$$
where both sums start at $i_0$. The limiting coefficient on the left is larger than seven. The same boundedness and tail argument as in §3 gives
$$
 \limsup_j j B_j^*\le \frac9{m-55}\limsup_j j a_j\,\mathcal U\Xi_j(m).
$$
For clarity, an estimate of $B_i^*$ only controls a three-period pressure. To finish directly, (4) with $B_i^*$ bounds every removal of a finite side used in [the mixed-box proof](WILSON_ASPECT_PRESSURE.md#5-two-ways-to-apply-the-result), replacing its $D_i$ by $B_i^*$. Thus the integral over a doubling of the vacuum correction against $d\log L$ is bounded by
$$
       \left(\frac{27}{16}+\frac{15\cdot4^{-k}}{32}\right)
              \max_{j\le i\le j+k+1} B_i^*
$$
for each fixed $k\ge1$ on the eventual tail, since $a_i\to0$. Also $c(yL_j)\le3y^2B_j^*$ for $1\le y\le2$ by three removals. Condition (16) gives $\limsup jB_j^*\le4/9$. Sending $k\to\infty$ after the size limit gives the same $3/4$ bound on the integrated growth coefficient as in the cited proof, and the same field implication.

Equations (12)–(15) carry over to this geometry with $m n_j^3$ spatial sites, $R=2$ in (14), and the threshold in (16). For instance $\limsup C_j/j^2\le6$ suffices when $m=64$, $a_j=j^{-3}$, since $\tfrac64\log(4/3)<4/9$.

## 7. How much of the required growth is known?

The [wide-box comparison](WILSON_BULK_TRACE.md#1-normalization-and-main-estimate) gives an asymptotic for (1). In the common physical limits write $d(t)=t^2q(t)$ for the one-finite-period pressure coefficient and $D_\infty=\lim_{t\to\infty}d(t)\ge0$. At $S_j=L_j/j^3$,
$$
 \frac{\theta_j}{L_j^2 j^3}
    =d(S_j)-\frac{d(28S_j)}{14}+\frac{d(55S_j)}{55}
          +O(j^{-6})\longrightarrow\frac{729}{770}D_\infty .    \tag{17}
$$
Indeed the vacuum exponent cancels in this second difference. Apply the wide-box bound to each of the three normalized traces. The combined absolute error here is at most $672 C_0 j^{-6}$ with $C_0$ as in that bound. Even if the leading term vanished, this error would still allow order $L_j^2/j^3$ in the unscaled second difference.

A check on this limitation is the [three-pair modular family](WILSON_PRESSURE_DYNAMICS.md#5-a-nonzero-residual-with-vanishing-one-period-pressure). It has identically zero one-period excess pressure, while on the cube its partition at time $t$ is $B(t/L)^3$ with $\log B(y)=\pi/(12y)+O(e^{-\pi/y})$ at zero. Its spectrum has a gap of order $1/L$ and
$$
     \theta_j\sim \frac{\pi}{4}\frac{729}{770}j^3 .
$$
Thus it fails (1) even with $D_\infty=0$. On the box of aspect $m$ the three arguments of $B$ become $mt/L,t/(mL),t/(mL)$, and $\Xi_j(m)\sim(\pi/12)(1/m+2m)j^3/3$ since $1-2/2+1/3=1/3$. This is a control for rectangular spectra only. The cited analysis explains why the model fails additional Wilson shift tests.

The [Lean audit](UnifiedTheory/Audit/WilsonClockCurvature.lean) and [checker](scripts/CheckWilsonClockCurvature.lean) concern the scalar steps of (5)–(10), finite sums, geometric bounds and the longer-box interpolation and thresholds. The exterior-power comparison, field implication and the estimates needed on the actual Wilson laws are outside this audit. Run `python3 -B scripts/wilson_clock_curvature.py` to reproduce the [record](data/wilson_clock_curvature.json). It includes rational arithmetic and interval enclosures on positive two-state transfers. In that check the marked link is replaced by three links through two spins, with the spins sampled uniformly at zero coupling to the insertion. The two sector amplitudes are explicit, and the covariance in (13) is the squared angular speed of their vector. Interval integration over 256 panels covers each of the 107 step-two comparisons in each example. These finite examples do not bound the physical covariance.
