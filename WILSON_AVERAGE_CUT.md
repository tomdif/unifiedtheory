# One pair of opposite Wilson cuts per scale

[Cumulative pressure](WILSON_CUMULATIVE_PRESSURE.md) · [Cut integrals](WILSON_COARSE_PRESSURE.md) · [Gemini Route A](mass_gap_swarm_20261221/route_a_pressure/REPORT.md) · [Finite checks](scripts/wilson_average_cut.py) · [Record](data/wilson_average_cut.json) · [Lean](UnifiedTheory/Audit/WilsonAverageCut.lean)

A bounded average of the information shared by two opposite spatial cuts suffices for a gap under the finite propagation and field hypotheses below. **Any finite bound** works. The cuts come from one specified rectangular geometry per scale. The average need only stay bounded along a subsequence of endpoints. The estimate on the actual refining Wilson laws remains open.

The proof uses the three-clock loss in the [cumulative inequality (3)](WILSON_CUMULATIVE_PRESSURE.md#2-an-exact-finite-comparison). A spatial secant bounds three changes of period from one shorter clock. A second secant absorbs the remaining time change into the following scale. The information comparison uses [Gemini Route A, Theorem 2B.1](mass_gap_swarm_20261221/route_a_pressure/REPORT.md). Section 5 specifies the clock correction needed for a separate application in Wave 8.

## 1. What to measure

Use the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson measure, probability Haar and all sectors. Write $Z$ for the raw partition integral. On each reference of physical side $P$ with $D$ ticks per physical unit use the **same actual bare coefficient** throughout the comparison. Fix $n_1$ divisible by four with $n_1/D$ tending to a fixed positive physical length. For $j\ge1$ put
$$
 n=n_j=2^{j-1}n_1,\qquad m=m_j=j+1,\qquad
 C_j=\log Z(n/2,n,n,mn)-\tfrac12\log Z(n,n,n,mn).
$$
On the first box take the complete spatial link records at times $0,n/4$. Denote their joint law by $q_j$ and their mutual information in nats by $I_j$. The spatial dimensions of each cut are $n,n,mn$. The two boxes defining $C_j$ have the same spectators. A common bulk term cancels.

Write $\mathcal U=\limsup_{P\to\infty}\limsup_{D\to\infty}$ on the chosen field extraction, or use the corresponding upper limit on a single sequence. A sufficient condition is
$$
 \boxed{\displaystyle
    \liminf_{N\to\infty}\mathcal U\,
                \frac1N\sum_{j=1}^N C_j<\infty .}                 \tag{1}
$$
One can replace $C_j$ by $I_j$ or by $-2\log(1-\mathrm{TV}_j)$, where $\mathrm{TV}_j$ is the total variation distance from the product of the marginals, with values in $[0,1]$. For example a common upper bound on $\mathrm{TV}_j$ strictly below one suffices. All upper limits are taken at fixed $N$ first. There is no assumption on the existence of separately normalized limiting rectangular pressures.

To see the replacements, let $M_q$ have kernel the pointwise square root of the joint density in product reference measures, and let $\mathcal C_2(q)=-2\log\|M_q\|_4$ use the Schatten 4-norm. The [complete-cut formula (4)](WILSON_COARSE_PRESSURE.md#2-which-comparison-bounds-the-pressure-from-above) gives
$$
 M_{q_j}=T^{n/4}/\sqrt{\operatorname{Tr}T^{n/2}},\qquad
 \mathcal C_2(q_j)=C_j\ge0.                                      \tag{2}
$$
The operator identity uses product Haar on each cut. Indeed the two halves of the ring give equal nonnegative kernels, and the fourth power of the operator has trace $Z(n,n,n,mn)/Z(n/2,n,n,mn)^2$. Here $T$ is the unnormalized spatial transfer. For any such law $q$, use the product $\nu$ of its marginals as the reference. This preserves the nonzero singular values by the isometries multiplying by square roots of the marginal densities. Testing on unit constants gives
$$
 \|M_q\|_4\ge\|M_q\|_{\rm op}\ge
        \int\sqrt{dq/d\nu}\,d\nu
       \ge \max\{1-\mathrm{TV}(q,\nu),\exp(-I_q/2)\}.
$$
The first lower bound on the integral follows by comparing the square root to the minimum of the two densities. The second follows by Jensen under $q$ applied to $(dq/d\nu)^{-1/2}$. Taking $-2\log$ proves the assertions.

## 2. Replacing four changes of period by one cost

Let $p$ be the log partition per lattice site. It is nonincreasing in each period by power-norm monotonicity. The log partition is separately convex at integer clocks by Hölder. These apply on every axis by [Wilson transfer positivity and symmetry](WILSON_FINITE_ENTROPY.md#2-facts-at-integer-periods).

Use $B_j=m^{-1}\log Z(mn,n,n,n)$, $\Delta_j=B_j-B_{j+1}/16$ and
$$
 \begin{aligned}
 F_j(t)&=\log Z(tn,n,n,n),&
 R_j&=2F_j(1/2)-B_j,\\
 Y_j&=2F_j(1/2)-F_j(1),&
 \Theta_j&=F_j(1/2)+F_j(3/2)-2F_j(1),\\
 \lambda_j&=\frac{2j}{2j+1}\left(\frac{j-1}{j}\right)^3 .
 \end{aligned}
$$
Thus $R_j\ge Y_j\ge0$ and $\Theta_j\ge0$. The [finite inequality](WILSON_CUMULATIVE_PRESSURE.md#2-an-exact-finite-comparison) is
$$
           R_{j+1}+2\lambda_j\Theta_j\le\lambda_j R_j+16\Delta_j .
                                                                    \tag{3}
$$

**Three spatial changes.** Let $p_i$ be the pressure with clock $mn$ and $i$ of the three spatial sides doubled from $n$ to $2n$, for $0\le i\le3$. Write $p_{\rm short}=p(mn,n,n,n/2)$. When making change $i$, first compare to the pressure $p^-_{i-1}$ with the changing side shortened to $n/2$ and all other sides unchanged. Then
$$
 p_{i-1}-p_i\le\tfrac12(p^-_{i-1}-p_{i-1})\le\tfrac12(p_{\rm short}-p_{i-1}).
$$
Indeed the log partition at $n$ is at most two thirds of the value at $n/2$ plus one third of the value at $2n$, and the volume factors give the first inequality. The second uses monotonicity on the previously doubled sides. Thus $p_{\rm short}-p_i\le(3/2)(p_{\rm short}-p_{i-1})$. Since $p_{\rm short}-p_0=2C_j/(mn^4)$,
$$
        n^4(p_0-p_3)\le[(3/2)^3-1]n^4(p_{\rm short}-p_0)
                                    =\frac{19}{4m}C_j.           \tag{4}
$$

**The remaining clock change.** Put $T_0=mn$, $T_1=2m_{j+1}n$ and $f(t)=\log Z(t,2n,2n,2n)$. The time contribution satisfies
$$
 \begin{aligned}
 \Delta_j-n^4(p_0-p_3)
 &=\frac{1}{8m}\left[f(T_0)-\frac{T_0}{T_1}f(T_1)\right]\\
 &\le\frac{1-T_0/T_1}{8m}\,[2f(n)-f(2n)]
   =\frac{1-T_0/T_1}{8m}\,Y_{j+1}.                               \tag{5}
 \end{aligned}
$$
For the inequality, divide the bracket in the first line by $1-T_0/T_1$. This gives the intercept at zero of the secant through $T_0,T_1$. Its slope is at least the one through $n,2n$ because $T_1>T_0\ge2n$. Extrapolating the later secant back to $2n$ gives at most $f(2n)$ by convexity, and going back to zero proves the bound. Equality of $T_0$ and $2n$ is allowed.

Insert (4)–(5) in (3), using $Y_{j+1}\le R_{j+1}$. With $\gamma_j=1-2/m_j+1/m_{j+1}$ we obtain the single-cost recurrence
$$
 \boxed{\displaystyle
   \gamma_j R_{j+1}+2\lambda_j\Theta_j
               \le\lambda_jR_j+\frac{76}{j+1}C_j.}               \tag{6}
$$
In particular $\lambda_1=0$ and $\gamma_1=1/3$. There is no cost from an initial pressure value.

## 3. Selection at a bounded physical size

Multiply (6) by $j$ and sum. With $d_j=(j-1)\gamma_{j-1}-j\lambda_j$ for $j\ge2$ this gives
$$
 N\gamma_N R_{N+1}+\sum_{j=2}^N
       (d_j R_j+2j\lambda_j\Theta_j)
                         \le76\sum_{j=1}^N C_j .                  \tag{7}
$$
Use $\lambda_j\le(1-1/j)^3$ to get
$$
 d_j\ge(j-1)\left(\frac1{j+1}-\frac1{j^2}\right)>0.
$$
For $j\ge8$ this lower bound exceeds $1/2$, since $(j-1)/(j+1)\ge7/9$ and $(j-1)/j^2\le1/8$. Also $\lambda_j\ge(16/17)(7/8)^3>1/2$ there. If $N\ge16$ and $\sum_{j\le N}C_j\le CN$, the segment $\lceil N/2\rceil\le j\le N$ has at least $N/2$ members, each contributing at least $(Y_j+N\Theta_j)/2$ to (7). Consequently at some such index
$$
                         Y_j+N\Theta_j\le304C .                  \tag{8}
$$

Under (1) take a finite $C\ge1$ strictly above the limiting lower bound. Arbitrarily large fixed $N$ then admit (8) eventually in the prescribed ordered limits. Apply [the three-clock selection argument](WILSON_CUMULATIVE_PRESSURE.md#4-what-the-selection-implies) with $M=304C$. More explicitly fix $K=\lceil e^M\rceil$ and use the common constants $\epsilon,c,n_*$ of [K1381–82](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_seed.md) for $1\le k\le K$, with aspect bound $\max(8,K+1)$. Take $0<e_0<1/6$, $3e_0\le\epsilon$, and one sufficiently large qualifying $N$ with $304C/N\le\log(1+e_0^2/K^3)$. Equation (8) gives [A216](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/three.md) with $B=K$. The selected $j$ may depend on the fine theory. The bound $n_*\le n_j\le U D$ for a fixed finite $U$ holds eventually because $N$ was fixed first.

Assume the companion finite propagation argument and the [field hypotheses of A199](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/finite_rank.md#1-inputs-at-the-actual-large-volume), including bounded cylinder approximations and separated-copy estimates, compatible common limits, translation and continuity assumptions, reconstruction with a nonnegative Hamiltonian $H$ and the required density of words and smearings. Then $\dim E_H([0,c/U))\mathcal H\le K^2$. This isolates zero from the positive spectrum. With the additional symmetries of A200 or the stated two-direction variant the whole interval $(0,c/U)$ has zero spectral projection. The bound allows multiple vacua. Neither the propagation constants nor the resulting mass are numerical estimates here.

## 4. Two other ways of testing (1)

**Observed records.** Suppose a joint record law $q'_j$ admits a density relative to the product of its marginals and two separate stochastic channels recover $q_j$ from its records within $L^1$ error $\varepsilon_j$. The [inverse channel inequality (5)](WILSON_COARSE_PRESSURE.md#2-which-comparison-bounds-the-pressure-from-above) gives
$$
       e^{-C_j/2}\ge\|M_{q'_j}\|_4-\sqrt{\varepsilon_j}.
$$
Consequently a bounded average of $-2\log s_j$ suffices, where
$$
 s_j=\max\{1-\mathrm{TV}'_j,\exp(-I'_j/2)\}-\sqrt{\varepsilon_j}
$$
and a nonpositive $s_j$ incurs infinite cost. For example $\mathrm{TV}'_j\le1-\delta$ and $\sqrt{\varepsilon_j}\le\delta/2$ with any common $\delta>0$ suffice. The [posterior estimate (10)](WILSON_COARSE_PRESSURE.md#4-obtaining-the-two-channels-on-the-actual-histories) is one conditional source of these separate channels if its exact-coefficient, rectangular, calendar, geometry and pinning hypotheses hold on these boxes. Forward observation alone gives the wrong inequality for inferring (1).

**Unconstrained adjoint integrals.** As in [Gemini Route A, Wave 5 §3](mass_gap_swarm_20261221/route_a_pressure/WAVE5_EXPLICIT_ADJOINT.md), use the local $SO(3)$ integral $Z_K$ of [adjoint pressure (1)–(2)](WILSON_ADJOINT_PRESSURE.md), without the six parity bits. Here $K$ is the range parameter, unrelated to the rank bound in §3. Write $C_j^K$ for the same log difference as $C_j$ using these integrals. Under the size and coefficient conditions there, let $V=mn^4$ and $\xi=V\exp[-b(K+1)/512]$. Then
$$
             |C_j-C_j^K|\le\tfrac32\log8+1548\xi .
$$
The first volume is $V/2$ and the second carries coefficient $1/2$. For $b\ge\kappa\log D$ with fixed $\kappa>0$, a fixed integer $K$ with $K+1>2048/\kappa$ makes $\xi\to0$ at every fixed endpoint. Thus boundedness in (1) is equivalent for the two integrals, despite the bounded parity error in each term. The sign of $C_j^K$ is not used. No positivity assumption on a modified transfer is needed. This estimate does not bound the adjoint integrals themselves.

## 5. Which two cuts and a counterexample

[Gemini Route A, Wave 8 §3](mass_gap_swarm_20261221/route_a_pressure/WAVE8_3CLOCK_EXTREME.md) uses the purity $\mathcal P_n=Z(2n,(2n)^3)/Z(n,(2n)^3)^2$, but names the opposite cuts at $0,n$ on the time-$2n$ torus for its information inputs. Equation (2) at fixed spatial triple $(2n)^3$ gives $-\tfrac12\log\mathcal P_n$ from the **time-$n$** ring at $0,n/2$ for even $n$. On the time-$2n$ ring it gives $-\tfrac12\log[Z(4n)/Z(2n)^2]$ instead. Odd $n$ requires a separate argument for equal halves. The distinction affects the conversions from information bounds to purity. It does not challenge the use of a directly measured purity. In the free-energy version the total defect is $n^4(p(n^4)-p_\infty)$ when $p$ denotes log partition per site, as required by $d_2(n)\le16F(n)$ in the [finite test](WILSON_FINITE_ENTROPY.md).

A finite transfer illustrates why the clock distinction matters. Take 100 independent copies of a symmetric two-state stochastic matrix with eigenvalues $1,r$, $0<r<1$, and choose $x=r^n=1/1000$. The purity at clock $n$ is
$$
          \left(\frac{1+x^2}{(1+x)^2}\right)^{100}<0.819.
$$
On the time-$2n$ ring each bit pair at $0,n$ has uniform marginals and joint mass $(1+\rho ab)/4$ for $a,b\in\{-1,1\}$, $\rho=2x/(1+x^2)$. This follows by squaring the matrix entries of the $n$-step kernel and normalizing. Its information is
$$
 i(\rho)=\tfrac12[(1+\rho)\log(1+\rho)+(1-\rho)\log(1-\rho)]
        \le\frac{\rho^2}{2(1-\rho^2)} .
$$
Integrate $i'(u)=\operatorname{arctanh}u\le u/(1-\rho^2)$ on $[0,\rho]$. For the product, $100i(\rho)<0.000201$ and $\mathrm{TV}\le\sqrt{100i(\rho)/2}<0.0101$ by Pinsker. These long-ring values meet the proposed information and variation bounds for $p_*=0.93690$, yet the short-clock purity misses the target. This is a counterexample to the general transfer inference. It is a synthetic transfer, with no assertion that the Wilson theory has this spectrum.

The [finite checks](scripts/wilson_average_cut.py) and [record](data/wilson_average_cut.json) check the secant arithmetic, the summation constants, synthetic spectral examples and the two-state calculation. The Lean file verifies six algebraic steps including the coefficient 76 and the selection bound 304 from the given recurrence and segment bounds. These checks do not evaluate a large-volume Wilson integral or formalize the field implication.
