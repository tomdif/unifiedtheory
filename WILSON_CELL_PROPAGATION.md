# Propagation on the remaining links and the selected physical mass

29 December 2026 · Conditional implication for review · [Quantitative test](WILSON_CELL_RESPONSE.md) · [Geometry](WILSON_CELL_RESAMPLING.md)

Assume [one row of the local test and its analytic and reconstruction hypotheses](WILSON_CELL_RESPONSE.md#2-a-fixed-test-and-two-alternatives). In the notation there, put
$$
     D_\theta=\max\{12(e^\theta-1)^2,(e^{2\theta}-1)^2\}
                                    \qquad(\theta>0).
$$
Then
$$
  \boxed{\displaystyle m_{\rm selected}\ \ge\
                 \frac{\theta c}{a(c+D_\theta/2)} .}               \tag{1}
$$
For example one can take $\theta=\log(1+\min\{1,\sqrt{c/6}\})$ to get at least $\theta/(2a)$. This proves an implication. No row of the test has been proved on the required Wilson trajectory.

## 1. The possible longer interactions

Keep the notation $q_i=Q_i h$ and $T_i h=\Pi q_i$ for $h\in\mathcal H$. For distinct $i,k$ with nonroot difference,
$$
   \langle T_i h,T_k h\rangle
      =\langle q_i,q_k\rangle
                      -\sum_{S\ne\varnothing}\langle\Pi_S q_i,\Pi_S q_k\rangle .
$$
The first term is nonnegative. A term in the sum requires $i,k\in N_j$ for **each** $j\in S$. By the cross polytope description in [the geometry proof](WILSON_CELL_RESAMPLING.md#1-a-cover), this forces $|i-k|=2$ with unique midpoint $j$ and $S=\{j\}$. For each fixed $i$ different such partners have different midpoints. This is why the distance-two terms can be paid for using mutually orthogonal components of $q_i$.

Use time distance in the normalized grid on the circle. Let $V$ contain the indices with $Q_i f\ne0$, put $w_i=\sinh(\theta d(i,V))$ and $h=e^{-tH} f$. Write $E=\sum_i\|q_i\|^2$ and $W=\sum_i w_i^2\|q_i\|^2$. Direct differentiation gives
$$
     W'=-2\left\|\sum_i w_i T_i h\right\|^2
                 -\sum_{i,k}(w_i-w_k)^2\Re\langle T_i h,T_k h\rangle .
$$
For roots use $-2\Re\langle T_i h,T_k h\rangle\le\|T_i h\|^2+\|T_k h\|^2$. Of these only twelve per site have nonzero time difference, all of size one. At distance two bound the negative term using the analogous sum of squares of $\Pi_{\{j\}} q_i$ and $\Pi_{\{j\}} q_k$. All remaining terms are harmless by their sign. Since
$$
        |w_i-w_k|\le (e^{\theta d(i,k)}-1)\sqrt{1+w_i^2},
       \qquad
       \|T_i h\|^2+\sum_j\|\Pi_{\{j\}} q_i\|^2\le\|q_i\|^2,
$$
we get $W'\le D_\theta(W+E)$. In particular the two contributions take a maximum, with no factor counting all the distance-two neighbors.

For $f,g\in\mathcal H$ of norm at most one with update supports at distance $d_0$, integration as in [the heat estimate](WILSON_HEAT_PROPAGATION.md#1-only-the-norms-of-the-observations-enter) gives
$$
             |\langle f,(1-e^{-tH})g\rangle|
                          \le 4 e^{-\theta d_0+D_\theta t/2}.       \tag{2}
$$
Indeed $W(0)=0$, and the integral of $W+E$ up to $t/2$ is at most $e^{D_\theta t/2}/2$ by Gronwall and the norm derivative. Differentiate the heat pairing with equal times on both entries, using $\langle Q_i h,Q_i h'\rangle$ for each term. Cauchy–Schwarz with the two cosh weights gives (2) since their product is at least $e^{\theta d_0}/4$. A reading with no update support is fixed.

## 2. Keeping physical probes in the reduced space

Choose a fixed small open positive-time box over spatial origin with spatial radius at most one in maximum norm. Offset the grid by $1/4$ in the three spatial coordinates, measured in normalized lengths. Every ball center is at spatial distance at least $\sqrt3/4$ in these units from the time axis. Thus all sufficiently fine readings $F$ in this box, their time translates and their reflections lie in $\mathcal H$. A reflected link can add one tick at the support edge and the margin allows it. For $|F|\le1$ set
$$
           B=(F-\tau_2 F)/2,\qquad f=\Theta B,\quad g=\tau_k B
$$
with $k$ any fixed positive integer in physical time. As $P$ grows the two supports of the updates have distance at least $k/a_P-O(1)$ since $A_i$ has time radius at most one in normalized lengths. The margin is independent of $k$ for sufficiently large periods at each $k$.

Apply the [global stochastic inequality](WILSON_CELL_RESPONSE.md#4-global-stochastic-spectrum) to $e^{-uH}f$ and likewise for $g$. These are bounded by one since $e^{-uH}$ is Markov. Take iterated limits of the spectral measures on $[0,\infty]$, first refining at each fixed $P$ and then increasing $P$. Along an extraction the limiting diagonal measures $\rho$ satisfy
$$
                      \int x(x-c)e^{-2ux}\,d\rho(x)\ge0
                                      \qquad(u>0).
$$
The integrand extends continuously by zero at infinity. A compact interval of positive weight inside $(0,c)$ contradicts this inequality as $u$ increases since the positive contribution decays at least as fast as $O(e^{-2uc})$ for $u\ge1$. This still allows an atom at zero.

For $G_s=(1+sH)^{-1}f$ we have $|G_s|\le1$, $G_s\in\mathcal H$ and
$$
             \sum_i\|Q_iG_s\|^2\le 1/(4s),\qquad R_jG_s=0 .
$$
Every physical cube of maximum radius $.92$ is inside one region since $2(.92)<a_P/32$. Its omission error in mean square is thus at most $1/(4s)$ by monotonicity of conditional variance. Apply [the single-center repairs and the private sign bound](WILSON_REFERENCE_PATCH_GAP.md#3-from-a-missing-unit-cube-to-any-fixed-missing-cube), with $s\to\infty$ last, to get $\langle G_s,f\rangle\to0$ in these limits. Here $f$ is itself a difference of two readings differing by a time translate of two physical units, after reversing the order and sign. In detail, for each fixed $R$ the repairs take the error for omitting the radius-$R$ cube to zero. The prediction of $f$ from its exterior has squared norm bounded in upper limit by $C(d_0'^{-2}+d_0'^4/R)$ for every large fixed spacing $d_0'$ and $R\ge100d_0'$. Take $R$ large and then $d_0'$ large. This excludes an atom at zero. Repeat for $g$ at each fixed $k$.

This argument uses the actual Wilson law for the repair step. A lower bound for positive spectral support alone would give no control of zero. In the special case of the exact ambient inequality without additive errors at all sufficiently fine meshes, the constant kernel and the zero means of the differences already exclude zero by the uniform gap.

## 3. Two different spectral measures

Spectral Cauchy–Schwarz bounds the variation of the stochastic cross measure by half the sum of the two diagonals, also after weak limits. Consequently the contribution of $e^{-tH}$ to the pairing is at most $e^{-ct}$ in ordered upper limit for fixed $t>0$. There is no need for the reduced generator to commute with translations or reflections of the original probes. By (2) and $a_P\to a$ we obtain
$$
       \overline{\lim}|\langle f,g\rangle|
             \le C_\theta e^{-\theta k/a+D_\theta t/2}+ e^{-ct}.
$$
Take $t=\theta k/[a(c+D_\theta/2)]$. The resulting exponent per physical time is the right side of (1).

Finally the pairing still uses the **original** field. In its positive reflected transfer representation the integrand is $x^k(1-x^2)^2/4$ for $x=e^{-\Delta E}$. On a compact positive energy interval $[u,v]$ strictly below the exponent this is bounded below by $e^{-kv}(1-e^{-2u})^2/4$. Apply the [physical moment argument](WILSON_REFERENCE_LINK_GAP.md#4-physical-decay), taking successively many integer $k$ in a diagonal extraction. This excludes the entire open interval and gives (1) under the [field identification and density assumptions](WILSON_LOCAL_TO_SELECTED.md#1-statement). It does not establish those assumptions or nontriviality.

[Checks](scripts/wilson_cell_response_checks.py) · [Data](data/wilson_cell_response_checks.json) · [Lean](UnifiedTheory/Audit/WilsonCellResponseBounds.lean)

