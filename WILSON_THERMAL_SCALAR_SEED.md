# A time-invariant scalar test on a single periodic Wilson box

29 December 2026 · Conditional implication · [Trace drop](WILSON_THERMAL_TRACE_DROP.md) · [Half shifts](WILSON_HALF_SHIFT_AMPLIFICATION.md) · [Checks](scripts/wilson_thermal_rate_checks.py) · [Finite algebra](UnifiedTheory/Audit/WilsonThermalRateBounds.lean)

## 1. A pressure budget and a scalar rate

Take the physical time transfer of a spatial cube of side $2m$, $m\ge4$ even, at the given bare coefficient $b>0$. Let $Z(t)$ denote the ordinary Wilson partition at time length $t$ on this section. The two inputs are

* an upper bound on $P=\log [Z(m/2)^2/Z(m)]$, requiring no Perron normalization,
* a lower bound $\lambda>0$ on the first positive eigenvalue of the scalar gradient generator on **one** ordinary periodic $m\times(2m)^3$ box. Restrict to gauge invariance, time translation, time reflection and the time-cycle center flip, with **no** spatial symmetry restrictions.

Use the link metric and speeds of [the row estimate](WILSON_THERMAL_ROW_RATES.md#1-a-finite-inequality-with-no-unknown-boundary-law), and let $\ell$ be given by (1) there for any nonzero grid frequency. For any $u>0$ one has
$$
 \boxed{\displaystyle
    P\ \le\ 2\log[1+u(1+\ell)^{m/2}]-\log(1+u)
          \quad\Longrightarrow\quad
          z_m-1\le u ,
 }                                                               \tag{1}
$$
where $z_j$ is the full trace in Perron units. In particular at $u=.08698$ the [half-shift theorem](WILSON_HALF_SHIFT_AMPLIFICATION.md#1-one-ordinary-trace-at-one-length) gives a transfer gap of at least $.03290/(2m)$ per tick on **every** spatial triple of sides at least $2m$ at the same bare coefficient. Both inputs in (1) remain to be established on a suitable physical sequence.

## 2. Keep the vacuum out of the convexity step

Write $x_t=z_t-1$. If $x_m>0$, (2) of the [trace estimate](WILSON_THERMAL_TRACE_DROP.md#1-an-estimate-using-one-ordinary-circle) gives $x_{m-1}/x_m\ge1+\ell$. The positive sum of powers **after removing the vacuum** is log convex, by Cauchy–Schwarz. Consequently
$$
          x_t\ge x_m(1+\ell)^{m-t}\qquad (1\le t\le m).
$$
For any earlier integer $1\le t<m$ this gives
$$
 \frac mt\log Z(t)-\log Z(m)\ge
       \frac mt\log[1+(1+\ell)^{m-t}x_m]-\log(1+x_m).
$$
The derivative of the right side with respect to $x_m$ is positive since $m/t>1$ and $(1+\ell)^{m-t}\ge1$. Taking $t=m/2$ proves (1). The case $x_m=0$ is immediate. The same proof works on arbitrary spatial sections up to the step of using the half-shift theorem.

## 3. Scaling with the cutoff

With unit speeds suppose $\liminf m^2\lambda/b\ge C>0$ on a refining sequence with $m\to\infty$. Fix $h\ge1$ integral and choose $\theta=2\pi h/m$. Direct substitution gives
$$
 \liminf m\log(1+\ell)\ \ge\
          L_h(C)=\frac{4\pi h}
           {(1+2/(\pi h))(1+6\pi^2h^2/C)}.                         \tag{2}
$$
Indeed $A_m(d)/m\to1/(2\pi^2h^2)+1/(4\pi h)$, $J_\theta/b\to3$ and $m^2d\to2\pi^2h^2$. For example $C=1200$, $h=5$ give $L_h>24.95$, so at $.08698$ even $\limsup P\le19.9$ would suffice, with strict room. More generally choosing the nearest integer to $\sqrt{C/(6\pi^2)}$ gives $L_h(C)\sim\sqrt{2C/3}$ as $C\to\infty$. To see the dependence on a prior pressure bound one can use $2\log(1+u e^{L/2})-\log(1+u)\ge L+2\log u-\log(1+u)$.

For a physical conclusion choose **one fixed** physical width for $m$ along the common-coefficient extraction and satisfy (1) eventually there. If $m a\to W>0$ for tick size $a$, the lower bound in physical units tends to $.03290/(2W)$. Passing to a statement about a selected theory needs the state, field approximation, symmetry and reconstruction hypotheses of [the one-cube comparison](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion). Letting $W$ diverge without a further argument would lose the positive bound. Neither this step nor (2) proves the scalar lower bound, the pressure budget or the construction of the field theory.
