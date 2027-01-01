# An exact positive interpolation of one Wilson kinetic step

29 December 2026 · Analytic argument for review · [Quaternion coefficients](WILSON_GLN_QUATERNIONS.md) · [Spin estimates](WILSON_CLOCK_FUSION.md) · [Application](WILSON_UNEQUAL_COUPLING_GAP.md)

For a fixed generator constructed from infinite divisibility see the earlier [electric clock](external/yang_mills/ElectricLevyInterpolationOfTheTrueWilsonTick.txt). Here we use a varying generator, positive convolution quotients and estimates on their jump moments. For the connection between the two clocks see the [averaged calculation](WILSON_AVERAGED_CLOCK.md).

## 1. The time parameter

On one unit-quaternion link use the normalized convolution $K_b$ of [the character calculation](WILSON_GLN_QUATERNIONS.md#2-the-wilson-operator), $b>0$. Use the clock $t=1/b$ and set $K_\infty=I$. Let
$$
   C_n=n(n+2),\quad w_n=2C_n/(n+1),\quad
   A_c(b)=b I'_{\sqrt{1+c}}(b)/I_{\sqrt{1+c}}(b),\quad
   a_n(b)=b(A_{C_n}(b)-A_0(b)).
$$
Since the multiplier in degree $n$ is $I_{n+1}(b)/I_1(b)$, its derivative in $t$ is minus $a_n(b)$ times that multiplier. Thus $L_b$ with eigenvalues $-a_n(b)$ evolves the exact Wilson convolution. On a product of links the generators add. The parameter dependence of $L_b$ is kept throughout.

For $b\ge2$ the estimates needed below are
$$
   \alpha_b w_n\le a_n(b)\le H_b C_n,\qquad
   \alpha_b=\frac{b}{\sqrt{b^2+4}+\sqrt{b^2+1}},
                 \qquad H_b=\frac12+\frac1b .                       \tag{1}
$$
A further property is positivity of every finite forward step in $t$, including the convolution **quotient** for two distinct positive times. The following construction gives the specific small-step measures used in the spin argument.

## 2. A scalar hitting time

For $c\ge0$, $x\le0$ define
$$
 F_c(x)=\frac{I_{\sqrt{1+c}}(be^x)}{I_1(be^x)}
                       \frac{I_1(b)}{I_{\sqrt{1+c}}(b)} .
$$
The convergent defining series for real order $\nu\ge1$ is
$I_\nu(z)=\sum_{k\ge0}(z/2)^{2k+\nu}/(k!\,\Gamma(k+\nu+1))$. Differentiation gives $bA_c'=1+c+b^2-A_c^2$, and
$$
      F_c''+2 A_0(be^x) F_c'=c F_c,\qquad F_c(0)=1 .
$$
The function is bounded on the negative half-line by the small-argument series. Start a scalar diffusion at $-\delta<0$ with generator $\partial_x^2+2 A_0(be^x)\partial_x$ and stop at zero at time $\tau$. On this half-line the smooth drift is bounded above and at least two, so the hitting time is almost surely finite and has finite mean. For instance use the same Brownian path with constant drift two for an upper comparison of the stopping time. Itô's formula stopped at $\tau$ and bounded convergence give
$$
                          F_c(-\delta)=\mathbb E e^{-c\tau}.         \tag{2}
$$
This could equally be obtained by solving the stopped equation on increasing compact intervals. In particular $0<F_c\le1$.

Let $q$ have the law of round sphere Brownian motion from $1$ at this independent random time $\tau$, with generator $\Delta$ (no factor $1/2$). Its central convolution multiplies degree $n$ by $F_{C_n}(-\delta)$ by the Casimir formula. These are precisely the ratios of the Wilson multipliers at coefficients $be^{-\delta}$ and $b$ in that order. In other words the step from $1/b$ to $e^\delta/b$ is a probability convolution. Writing
$$
                         \int H\,dJ_{b,\delta}=\frac b\delta\mathbb E H(q)
$$
for the rescaled measure, we have for a smooth reading
$$
   L_b f(U)=\lim_{\delta\downarrow0}\int [f(qU)-f(U)]\,dJ_{b,\delta}(q).
                                                                    \tag{3}
$$
Indeed $F_c'(0)=A_c(b)-A_0(b)$. Below we bound the approximant multipliers by a constant times $C_n$ using the mean of $\tau$. This permits taking the limit on smooth functions and through fixed finite products by the rapid decay of their harmonic coefficients. Equation (3) uses no assumption of a time-independent convolution semigroup in the Wilson coefficient.

## 3. Uniform bounds on the scalar clock

Write $h_c(b)=b(A_c-A_0)/c$ for positive $c$ and take its continuous extension to $c=0$ by differentiation in the order. Differentiating (2) at $c=0$ and then in $\delta$ at zero gives
$$
                    \lim_{\delta\downarrow0}(b/\delta)\mathbb E\tau=h_0(b).
$$
All these derivatives on the function side exist by the series near $b>0$ and $\sqrt{1+c}=1$; on the expectation side the first uses the integrable hitting time. The multiplier bound for (3) follows from $1-e^{-C_n\tau}\le C_n\tau$.

For $c>d\ge0$, subtraction of the Riccati equations gives
$$
    \frac{A_c(b)-A_d(b)}{c-d}=
          \int_0^b \exp\left(-\int_r^b(A_c(z)+A_d(z))\,dz/z\right)\frac{dr}r .
                                                                    \tag{4}
$$
The integrating factor eliminates the lower boundary term since $A_c$ starts at $\sqrt{1+c}$. The formula extends by continuity to coincident indices. The series shows $A_c$ increasing in $b$ by differentiating a weighted mean of $2k+\sqrt{1+c}$ in $\log b$, hence
$\sqrt{1+c}\le A_c(b)\le\sqrt{1+c+b^2}$. Thus (4) is at most $1/(\sqrt{1+c}+\sqrt{1+d})$ and at least $1/(\sqrt{1+c+b^2}+\sqrt{1+d+b^2})$. For $c=C_n,d=0$, multiply the lower bound by $b(n+1)/2$ to compare $a_n$ to $w_n$. The resulting ratio is increasing with $n\ge1$, which proves the first inequality of (1).

To bound $h_c$ above, first note for integer $j\ge1$ that
$$
           A_{j^2-1}(b)=j+b r_j(b)\ge\sqrt{(j+1)^2+b^2}-1.
$$
Indeed $b(1-r_j^2)\le(2j+2)r_j$ by $u\le1$ in [the differential comparison](WILSON_KINETIC_SPIN_GROWTH.md#2-a-differential-comparison). Since
$$
            b h_c'= b-(A_c+A_0-1)h_c ,
$$
$H_b$ is an upper barrier from $b=2$ onward. At $2$, $h_c\le b/2=H_b$. At contact it suffices to have $(2\sqrt{4+b^2}-3)H_b>b+1/b$. After rearranging and squaring positive sides, the difference of the squares is $b(4b^2-9b+16)>0$ after clearing the factor $2b$ before squaring. This proves $h_c\le H_b$ for all $c\ge0$, including the clock mean and the upper bound in (1).

## 4. The cost of large displacements

With $d(q)=|1-q|$ the chord distance on $S^3$, the limits of the second and fourth moments in the rescaled measures are
$$
 \begin{split}
       M_2&=2 a_1\le6H_b,\\
       M_4&=8a_1-3a_2=24(h_3-h_8)\le96/b^2,\qquad b\ge2 .
 \end{split}                                                       \tag{5}
$$
For the identities, $d^2=2(1-x)$ and $d^4=5-8x+(4x^2-1)$ with $x=\operatorname{Re}q$. The normalized degree two character is $(4x^2-1)/3$. Use (3) at the identity.

For the last bound put $z=h_3-h_8\ge0$ by (4). Then
$$
              b z'=(1-A_3-A_0)z+(A_8-A_3)h_8 .
$$
Use $4/b^2$ as an upper barrier from $b=2$ where $z\le h_3\le b/3$. To check it we need
$$
          b^2(A_8-A_3)h_8\le4(A_3+A_0-3).
$$
For $2\le b\le4$, (4) gives $A_8-A_3\le1$, $h_8\le b/4$. The right side is at least $4(\sqrt{25+4b^2}-5)$ by the two integer-order bounds and the triangle inequality in dimension two. This exceeds $b^3/4$ since $b(\sqrt{25+4b^2}+5)<64$. For $b\ge4$ use (4) again with the monotonicity in the two indices and the mean bound, giving $A_8-A_3\le5H_b/b$. The left side is at most $5b(3/4)^2<4(2b-5)$, which suffices. This proves (5).

In particular for $b\ge6$, $\limsup_{\delta\downarrow0}\int d^3\,dJ_{b,\delta}\le20/b$ by Cauchy–Schwarz. For $j\ge4$ the corresponding limsup at power $j$ is at most $2^{j-4}96/b^2$. This lets all terms of order three and higher be bounded together. None of the coefficient estimates depend on a finite maximum spin.
