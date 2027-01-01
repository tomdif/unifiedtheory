# An interior action density estimate for weighted Wilson laws

28 December 2026 · Analytic argument for review · [First-order test](WILSON_INTERIOR_FORCE_TEST.md) · [Transported kernel](WILSON_TRANSPORTED_FORCE_KERNEL.md) · [Application](WILSON_ROOT_SCALE_TIGHTNESS.md)

## 1. Result

Use the torus, root and squared chord sums $E_s$ of [the first-order test](WILSON_INTERIOR_FORCE_TEST.md#1-scope), now with dyadic $l$ comparable to $\beta^{1/4}$ and $l\le\beta^{1/4}$. Use a list of functions $f_i$ indexed by roots with
$$
              \sum_i\|f_i\|^2\le1,\qquad
                 \sum_i\|D_{B_{2l}(i)} f_i\|^2=O(\beta).
$$
Here and below each cube is centered at its corresponding starting site unless another center is given. All sums include the ambient Wilson expectation when probability norms are used. Suppose the joint mass $|f_i|^2 d\mu$ on $E_{4l}(i)>2\delta^2$ is at most $\eta$, for some sufficiently small absolute $\delta>0$. There exist weights $0\le u_i\le |f_i|$ supported on $E_{4l}(i)\le4\delta^2$, losing at most $2\eta$ in squared mass for each fixed $\eta>0$ and all sufficiently large $\beta$, with
$$
 \boxed{\displaystyle
        \sum_i\mathbb E u_i^2 E_r(i)\le C_\eta (r/l)^4,
                                      \qquad 1\le r\le l.}           \tag{1}
$$
Constants may depend on the comparison between $l$ and $\beta^{1/4}$ and on the fixed norm bound. This is a mean estimate after truncation, with no uniform-integrability claim for the discarded measure.

We suppress the sum over roots in the proof. Write $\langle X\rangle_u=\sum_i\mathbb E u_i^2 X_i$ and $U(r)=\langle E_r\rangle_u$. We will use nonnegative weights with $\sum_i\|u_i\|^2\le1$, $\sum_i\|Du_i\|^2=O(\beta)$ on the same free sets, supported in the stated small-action event. Weak derivatives of a scalar weight vanish almost everywhere on its zero set.

## 2. Choosing a weight with decay at the root

The signed inequality (3) of [the first-order test](WILSON_INTERIOR_FORCE_TEST.md#3-a-force-test-retaining-the-boundary-annulus) applies at scales $s\le l$ on the support. In its integration with $u^2$ the derivative of $u$ contributes, for any fixed small $\epsilon>0$,
$$
 \frac{C s}{\beta}\sum_i\mathbb E |u_i|\, |Du_i|\sqrt{E_s(i)}
                 \le \epsilon U(s)+ C_\epsilon s^2/\beta .
$$
The divergence term is at most $Cs^4/\beta$. The annulus coefficient in the first-order test is fixed, so the $\epsilon$ term still allows a fixed $\rho<1$ in
$$
                  U(s/K)\le \rho U(s)+C s^4/\beta .
$$
We may take $K$ dyadic by choosing it so in that proof. Starting with $u_i^0=\chi_i |f_i|$ with its stated smooth large-box cutoff, this gives
$$
                 \langle E_s\rangle_{u^0}\le C (s/l)^a
                                    \qquad(1\le s\le l)             \tag{2}
$$
for some $0<a<1$ with $\rho K^a<1$. Indeed divide by $(s/K)^a$ in the recursion and sum a geometric series, starting at $l$, and use monotonicity between sampled scales. Stop before nonintegral scales, covering the last bounded ratio by monotonicity. The derivative norm assumption for $u^0$ follows from the cutoff bound of the first-order test and contraction under taking the norm.

Set $b=a/2$. For each dyadic $s\le l$ multiply $u^0$ by a smooth factor between zero and one, equal to one up to $E_s=D_0(s/l)^b$ and zero from $2D_0(s/l)^b$ on. Choose $D_0$ sufficiently large depending on $\eta$. By (2) the loss of squared mass in all these cuts is bounded by
$C D_0^{-1}\sum_s(s/l)^{a-b}\le\eta$.
The original cutoff loses at most $\eta$. The summed pointwise gradient norms of the new factors are at most $C_{D_0}\sum_s(l/s)^{b/2}=O_{D_0}(l^{b/2})$ since $|D E_s|\le C\sqrt{E_s}$. Thus the product weight $u$ still satisfies the derivative hypothesis. On its support
$$
                \sqrt{E_s}\le C_{D_0}(s/l)^{b/2}\quad(1\le s\le l).
                                                                    \tag{3}
$$
This small power will control the contributions from scales larger than the current ball.

## 3. A square estimate summed over interior centers

Fix dyadic $r$ with $128r\le l$. For $x\in B_r$ let $E_t(x)$ denote the same squared chord sum recentered at $x$ in root coordinates. For integers $1\le s\le t\le64r$ put
$$
                  V_s(t)=\sum_{x\in B_r}\langle E_s(x)E_t(x)\rangle_u.
$$
We claim, for some fixed $a'>0$,
$$
       V_s(s)\le C\delta^2 s^4 (s/(64r))^{a'}
                                \big[U(128r)+C_\eta r^4/\beta\big]. \tag{4}
$$
The coefficient of $U$ outside $\delta^2$ is absolute. To see this, apply the signed test at each $x$ with outer radius $t$ and inner radius $t/K$, multiplying by $u^2 E_s(x)$ before integration. All needed spatial neighborhoods fit inside $B_{4l}$ and the force test is supported on free links. For $t$ divisible by $K$ and $s\le t/K$, this gives
$$
        V_s(t/K)\le\rho' V_s(t)+ C_\eta\delta^2 s^4 t^4/\beta,
                                      \qquad \rho'<1.                \tag{5}
$$
Here are the estimates after the same integration by parts. Pointwise $\sum_{x\in B_r} E_v(x)\le C v^4 E_{128r}$ for $1\le v\le64r$ by counting the roots per face. The divergence of the test field costs at most $Ct^4$ for each center, multiplied by $E_s(x)$, giving the stated error after division by $\beta$. The derivative of the extra $E_s(x)$ costs at most
$$
       \frac{Ct}{\beta}\sum_{x\in B_r}\langle\sqrt{E_s(x) E_t(x)}\rangle_u
                 \le C\delta^2 s^2 t^3/\beta
                 \le C\delta^2 s^4 t^4/\beta
$$
by the same count and Cauchy–Schwarz. The derivative of $u$ costs at most
$$
       \epsilon V_s(t)+\frac{C_\epsilon t^2}{\beta^2}
               \sum_i\mathbb E |Du_i|^2\sum_{x\in B_r} E_s(x)
            \le \epsilon V_s(t)+C_{\epsilon,\eta}\delta^2 s^4t^2/\beta
$$
using the support of the derivative. Choose $\epsilon$ small for (5). Initially $V_s(64r)\le C\delta^2 s^4 U(128r)$. Iterate down from $64r$ to the last scale at least $s$, then use monotonicity as in (2). Choosing $a'>0$ less than one with $\rho' K^{a'}<1$ proves (4). This square estimate avoids paying a logarithm for the number of scales inside $B_r$.

## 4. Recovering the full four powers

Put $v_r=\sqrt{U(r)}$. Use [the transported kernel](WILSON_TRANSPORTED_FORCE_KERNEL.md#1-pointwise-decomposition) at all sites of $B_r$ with $N=l/256$ for sufficiently large dyadic $l$. Take $r$ dyadic with $r\le N$. All the free derivatives involved are within $B_{2l}$. Take the norm in the weighted law and counting measure over $x\in B_r$ in (1) of that argument. By small action, $h_p\le2|F_p|$ on this set. The linear force term costs at most $C_\eta r^2/\sqrt\beta$ by (2) there and the derivative hypothesis, and the boundary term at most $C(r/l)^2$. For the nonlinear term use Minkowski over the dyadic scales.

* For $s\le r$ the cost at scale $s$ is at most $C s^{-2} V_{64s}(64s)^{1/2}$. By (4) the sum costs at most $C\delta v_{128r}+C_\eta r^2/\sqrt\beta$. The first coefficient is independent of the losses in the choice of $u$.
* For $s>r$ we have $E_{64s}(x)\le E_{128s}$ throughout $B_r$. By (3) the cost is at most $C_{D_0}(r/s)^2 (128s/l)^{b/2} v_{128s}$.

Normalize by $(r/l)^2$ and put $w_r=v_r(l/r)^2$. Since $l\le\beta^{1/4}$, we have obtained
$$
    w_r\le C_\eta+C_1\delta\,128^2 w_{128r}
       +C_{D_0}'\sum_{r<s\le N}(128s/l)^{b/2} w_{128s} .            \tag{6}
$$
The coefficient $C_1$ is absolute. From the start choose $\delta$ small enough that $C_1\delta\,128^2<1/4$, in addition to the earlier smallness conditions. Choose a fixed $0<\lambda<1/256$ so the total coefficient of terms with $128s<\lambda l$ in the sum is at most $1/4$. This is possible by dyadic summability. For $r\ge\lambda l$ we have $w_r\le2\delta/\lambda^2$ by support. Thus in (6) the terms of the sum with $128s\ge\lambda l$ are bounded independently of $l$. The maximum of $w_r$ over the finite list of dyadic radii up to $l$ is at most a fixed constant plus one half of that maximum. This proves the uniform bound on $w_r$. Pass to intermediate radii by monotonicity and square to get (1).

All losses in this proof are taken at fixed tolerances before refinement. In particular (1) does not claim a tail rate uniform as $\eta\downarrow0$, or a bound in maximum norm over spatial translates.
