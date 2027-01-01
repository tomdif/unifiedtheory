# Simultaneous exceptional-box probabilities for signed curvature

27 December 2026 · Proof for review · [Periodic row bound](WILSON_CONDITIONAL_FIELD_ROWS.md) · [Spatial routing](WILSON_SPATIAL_FLUX_ROUTING.md) · [Scalar Green function](WILSON_FOUR_DIMENSIONAL_GREEN.md)

## 1. Statement

On the periodic four-dimensional Wilson lattice, choose one axis as time with any period $p\ge2$. Use the [row functions and initial frames](WILSON_CONDITIONAL_FIELD_ROWS.md#1-statement) on this axis, with any deterministic choice of tested and untested slots for each crossing. On each initial slice use a spatial orthogonal connection $R$ on $\mathbb R^d$ and real symmetric matrix coefficients $M_{yi}$ of bounded norm. They may be arbitrary measurable functions of the **untested noisy midpoints on that crossing** and deterministic data. Form the potential at a spacetime site $y$ as
$$
                      V_y=\sum_i M_{yi} F_{yi},
$$
using tested scalar components at that site, each at most once. Use zero coefficients as desired. The finite dimensions and coefficient bounds can enter the constants. Unit transports in the time direction can be arbitrary orthogonal matrices, even functions of the entire sample. Use $\mathcal D$ for the sum of squared differences with these time transports and with $R$ on the spatial bonds.

Take any deterministic family of disjoint rectangular site boxes $\Lambda$ with side lengths in $[L,2L]$. Each interval fits in one period, and we take only internal bonds in a lift of the box. For any $0<\epsilon\le1$ and integer $1\le L\le c\epsilon\sqrt b$ there are indicators $J_\Lambda$ such that simultaneously for all $f$ on all the boxes
$$
 \boxed{\begin{aligned}
  \left|\sum_{y\in\Lambda} f_y^{\mathsf T} V_y f_y\right|
       &\le \epsilon\left(\mathcal D_\Lambda(f)+L^{-2}\|f\|_\Lambda^2\right)
                                     + C J_\Lambda\|f\|_\Lambda^2,\\
       \Pr(J_\Lambda=1\text{ for every }\Lambda\in S)
                           &\le e^{-c\epsilon^2 b |S|}
                    \qquad\text{for each subset }S .
 \end{aligned}}                                                       \tag{1}
$$
There is no parity restriction on any side. A partition exists if every side is at least $L$, by taking intervals of length $L$ and adding any remainder to the last interval. Omitting bonds between boxes only decreases the right side of the comparison without the indicators.

## 2. The random tests for fixed Green rows

On each spatial section of each box form $Q_y$ by [spatial routing §§1–3](WILSON_SPATIAL_FLUX_ROUTING.md#1-an-identity-for-every-connection), using only that section. Use $G_\Lambda$ from [the scalar estimate (1)](WILSON_FOUR_DIMENSIONAL_GREEN.md#1-free-ends) on the **four-dimensional** box. Fix a source $x_\Lambda$ in each of the boxes of $S$. We claim that for some fixed $\lambda>0$,
$$
   \mathbb E\exp\left(\lambda b\sum_{\Lambda\in S}\sum_{y\in\Lambda}
                              G_\Lambda(x_\Lambda,y) Q_y\right)
                       \le \exp(C L^2 |S|).                          \tag{2}
$$

On one crossing at $t$, use as $\phi_t$ the exponential with just the terms of that initial time. For fixed untested midpoints the sum without $\lambda b$ is a nonnegative quadratic in the tested components. It is even under their joint sign change. Its matrix $A_t$ is block diagonal by spatial sections because the boxes are disjoint, the coefficients are held fixed, and the component lists are disjoint. The use of all untested midpoints in any coefficient does not affect this statement. By [the weighted estimate (4)](WILSON_SPATIAL_FLUX_ROUTING.md#4-the-weighted-operator-estimate) and [the Green row bound](WILSON_FOUR_DIMENSIONAL_GREEN.md#2-from-row-sums-to-all-vector-fields),
$$
      \|A_t\|\le C,\qquad
      \operatorname{Tr} A_t\le C q_t,\qquad
        q_t=\sum_{\Lambda\in S}\sum_{\substack{y\in\Lambda\\y_0=t}}
                                                      G_\Lambda(x_\Lambda,y),
      \qquad \sum_t q_t=L^2|S| .
$$
Choose $\lambda$ small enough for [the determinant estimate (3)](WILSON_FOUR_DIMENSIONAL_GREEN.md#3-a-quadratic-exponential-comparison) with $2\lambda$ and $C_0=1$. It gives the required second moment bound on $\phi_t$ for **every** admissible test law on that row, with $K_{\phi_t}=\exp(C\lambda q_t)$ independent of the midpoints. The tests are bounded for each fixed system. Apply [the periodic theorem (2) and §5](WILSON_CONDITIONAL_FIELD_ROWS.md#5-working-in-the-frame-of-each-initial-cut). For odd $p$ the extra product costs at most $2^{2L|S|}$ since every box uses at most $2L$ times. This proves (2). In particular the proof avoids a conditional law for the full spacetime potential given all the midpoints.

## 3. Failure and deterministic comparison

Mark $\Lambda$ when
$$
                   \max_{x\in\Lambda}\sum_{y\in\Lambda}
                      G_\Lambda(x,y)Q_y>\tau,\qquad \tau=c_0\epsilon^2 .
$$
For simultaneous failure choose a witnessing row in each marked box of $S$. Union bounding over these choices and applying (2) gives
$$
      \Pr(\text{all fail in }S)
          \le\exp\left(|S|\,[4\log(2L)+ C L^2-\lambda b\tau]\right).
$$
Choose $c_0>0$ sufficiently small below, then take $c$ in the length restriction sufficiently small depending on $c_0$. This gives the probability in (1).

On an unmarked box sum [the deterministic spatial estimate (3)](WILSON_SPATIAL_FLUX_ROUTING.md#3-reducing-to-a-nonnegative-potential) across slices with $\delta=\epsilon/2$. The resulting $C\delta^{-1}\sum Q_y |f_y|^2$ is bounded by $C\tau/\delta$ times the four-dimensional comparison form by [the scalar bound (2)](WILSON_FOUR_DIMENSIONAL_GREEN.md#2-from-row-sums-to-all-vector-fields), at most half the allowance for small fixed $c_0$. On a marked box use $\|V_y\|\le C$. All the estimates are deterministic for fixed data once the mark is determined. This proves (1).

## 4. Two variants

If conditionally on some data the entire spacetime vector list has the linear exponential estimate with $C_0$ and is bounded at each site, one can use spatial connections and matrices measurable with respect to those data. Apply the determinant estimate directly to $\bigoplus_t A_t$ to get (2) with constants depending also on $C_0$, conditionally. No Wilson transfer is then needed. This applies in particular to a field of independent centered pin errors with a uniform sub-Gaussian estimate at fixed earlier fields. The independence here refers to different slots, with the components within a slot allowed to be dependent.

For a bounded nonnegative $Q$ satisfying [the simultaneous price bound (5)](WILSON_SPATIAL_FORM_BOUND.md#4-nonnegative-costs-on-the-same-scale) with constant $K$, the corresponding unsigned estimate (6) there also has the simultaneous tail
$$
                 \Pr(\text{all fail in } S)\le e^{-c\epsilon b |S|/K}
                 \quad (1\le L\le c\sqrt{\epsilon b/K}).
$$
Take as the coefficient list the sum of the witnessing Green rows on the boxes of $S$, extended by zero and divided by the uniform entry bound. Disjointness ensures the coefficients are in $[0,1]$ and their sum is at most $C L^2 |S|$. Exponential Markov and the same union bound prove the claim.
