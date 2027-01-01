# Resampling the two middle cuts at a fixed physical distance

29 December 2026 · Conditional gap argument · [Pair translation](WILSON_PAIR_TRANSLATION.md) · [Four kernels](WILSON_FOUR_BRIDGE_WEIGHTS.md) · [Obstruction](WILSON_BRIDGE_HALF_OBSTRUCTION.md)

## 1. A physical test with three observations

Use the original periodic Wilson cubes and the field, approximation and ordered-limit hypotheses of [the one-lifetime criterion](WILSON_ONE_LIFETIME_CRITERION.md#1-the-new-input). The extra lower bound in that criterion is unnecessary here. Fix integers $h,k\ge1$ and one open box with compact closure strictly in positive time. Use $D$ ticks per physical unit and period $P$ in those units. Write
$$
       Z_t=(X_{tD},X_{tD+PD/2}),\qquad v_t=v_A(Z_t)
$$
where $X_j$ is the entire spatial cut at tick $j$, $A$ is any fine event inside the open box, and $v_A(Z_0)=\Pr(A\mid Z_0)$ is the conditional probability in the actual periodic law. Use the same prediction rule at every time. Sample $Z_0'$ independently of $Z_0$ given $Z_{-h},Z_h$, with its true conditional distribution. Put
$$
 \begin{split}
   D_h(v)&=\tfrac12\mathbb E|v_0-v_A(Z_0')|^2
             =\mathbb E\operatorname{Var}(v_0\mid Z_{-h},Z_h),\\
   B_{kh}(v)&=\tfrac12\mathbb E|v_{-kh}-v_{kh}|^2 .
 \end{split}                                                       \tag{1}
$$
At $k=1$ this uses just three times for the pairs, and one further conditional draw at the middle time. The time width is independent of the physical size of the ambient cube. Conditional on the four bounding cuts the middle pair is sampled as **two independent Wilson bridges**, each across $2h$ physical units. The event defining the prediction need not lie in either bridge.

A sufficient estimate for a gap is, for some $1/(2k)<r<1$,
$$
       \boxed{\displaystyle
    \limsup_{P\to\infty}\limsup_{D\to\infty}\sup_A
                    [r B_{kh}(v_A)-D_h(v_A)]\le0 .}               \tag{2}
$$
If (2) holds, the selected mass satisfies
$$
  m_{\rm sel}\ge -\frac{\log z_*}{2h},\qquad
            r(1+z_*)\sum_{j=0}^{k-1}z_*^j=1,\quad 0<z_*<1 .       \tag{3}
$$
For $k=1$ the lower bound is $(2h)^{-1}\log(r/(1-r))$. For example $r=3/4$ gives $(\log3)/(2h)$. All static components cancel in both terms of (2). The comparison tolerates a vanishing absolute error even on events whose prediction variance vanishes. The hypothesis (2) is **open** on the Wilson sequence. [Strict positivity of a transfer kernel is insufficient](WILSON_BRIDGE_HALF_OBSTRUCTION.md), even at the threshold $r=1/2$ for $k=1$.

## 2. Upper bound on the resampling cost

Use any fixed family of bounded readings $F$ in the box, in the sense of one reading per regulator of uniformly bounded norm. Write $v=v_F$. On an extraction with convergent reflected integer moments, let $\nu$ be the limiting positive measure of [the pair calculation](WILSON_PAIR_CUT_FREQUENCIES.md#1-the-two-sets-of-spectral-weights). Then
$$
 \begin{split}
    B_{kh}(v)&\longrightarrow\int (1-e^{-2khE})\,d\nu(E),\\
    \limsup D_h(v)&\le\int \tanh(hE)\,d\nu(E).
 \end{split}                                                       \tag{4}
$$
Only fixed integer lags are needed for this calculation. By the [translation estimate (2)](WILSON_PAIR_TRANSLATION.md#1-result) and reflection, the joint lags of readings $v^{(j)}=v_{\tau_j F}$ for fixed nonnegative integers $j$ satisfy
$$
       \langle v_0^{(i)},v_t^{(j)}\rangle
                 \longrightarrow\int e^{-(i+j+|t|)E}\,d\nu(E)       \tag{5}
$$
for any fixed integer $t$. For $t<0$ interchange the two observations using stationarity and conjugation. The support can be enlarged to any fixed box in making the estimates, and is unchanged in the hypothesis. Equation (5) immediately gives the first line of (4).

For a real polynomial $p(x)=\sum_j a_j x^j$ use the two-sided predictor
$$
                   G=\sum_j a_j(v_{-h}^{(j)}+v_h^{(j)}).
$$
It is measurable on the endpoints. Thus $D_h(v)\le\|v_0-G\|^2$. By (5) the limit of this upper bound is
$$
   \int \big[1-4y p(x)+2(1+y^2)p(x)^2\big]\,d\nu(E),
                      \qquad x=e^{-E},\quad y=x^h .
$$
The polynomial can approximate $y/(1+y^2)$ uniformly after the two limits. The quadratic minimum is $(1-y^2)/(1+y^2)$, which proves (4). A single optimized real scalar in place of the polynomial can be worse for a mixture. It is essential here that the shifted readings are allowed in a predictor, with no lower hypothesis on those shifted readings. A nonlinear conditional mean can improve on this upper bound.

## 3. From the sign to a physical interval

The private-link event construction of [the earlier criterion §2](WILSON_ONE_LIFETIME_CRITERION.md#2-an-event-test-controls-the-positive-spectrum) gives (2) for all uniformly bounded real readings of a slightly smaller box. The affine constant drops out of the two differences. For complex readings use the sum of the two real quadratic forms. Consequently the integral of
$$
        \tanh(hE)-r(1-e^{-2khE})
             =\frac{1-z}{1+z}
                 \left[1-r(1+z)\sum_{j=0}^{k-1}z^j\right],
                                  \qquad z=e^{-2hE}                 \tag{6}
$$
is nonnegative on every limiting reflected measure. This multiplier is continuous in $x=e^{-E}$ on the closed unit interval, including zero and infinite energy. It is strictly negative for $0<E<-(\log z_*)/(2h)$ since the polynomial in (3) is strictly increasing from $r$ to $2kr$. The [primary and selected-spectrum argument](WILSON_ONE_LIFETIME_CRITERION.md#3-passing-a-possibly-discontinuous-test-to-primary-words) applies, yielding (3).

A convenient variant for trying to prove (2) is to resample **less**. Conditional expectation on any larger information set containing the two endpoints gives an expected conditional variance bounded above by $D_h$. For instance one may resample only a box about the first middle cut with time thickness less than $2h$, keeping its actual exterior, and leave the opposite middle cut unchanged. Any lower bound of the form (2) for that smaller variance suffices. No locality of $v_A$ on the cut is assumed.

For a different variant, the best error of additive predictors on the two endpoints allows a weaker input than (2). Its exact limit is computed in the [linear prediction calculation](WILSON_BRIDGE_COEFFICIENT_LIMIT.md).
