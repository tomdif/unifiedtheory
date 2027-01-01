# Fisher information for the changing Wilson cube

27 December 2026 (New York) · Analytic proof for review · [Uniform strip](WILSON_DIAGONAL_STRIP.md) · [Holomorphic lift](WILSON_SPECTRAL_LIFT.md) · [A bounded test of the spectrum](WILSON_BALANCED_ENTROPY.md)

## 1. Statement

Use the common-coefficient rectangular extraction and full ordinary thermal spectrum of [the strip argument](WILSON_DIAGONAL_STRIP.md). Write $P$ for the cube side, $\theta=\log P$, $p_i(\theta)$ for its ordered positive thermal probabilities, $H(\theta)=-\sum p_i\log p_i$, and
$$
                  \mathcal I(\theta)=
                   \sum_i \frac{\dot p_i(\theta)^2}{p_i(\theta)}
$$
where a dot means $d/d\theta$. The number of positive modes is locally constant, possibly infinite. Use an empty contribution for zero modes. At almost every $\theta$ with $P/2$ above the reference,
$$
 \boxed{\displaystyle
       \mathcal I(\theta)+4\dot H(\theta)
                 \le44\big[H(\theta)+P^4(q(P/2)-q(P))\big]
                 \le704\sup_{\theta-\log2\le y\le\theta}H(y).}    \tag{1}
$$
Here $q$ is the bulk-subtracted pressure per four-volume on the four-cube. In particular if $B$ bounds the entropy over an interval of log sizes together with its preceding $\log 2$, then
$$
           \int_{u}^{v}\mathcal I(\theta)\,d\theta
                      \le [704(v-u)+4]B                             \tag{2}
$$
there. This estimates the mean square change of the **ordered probabilities**, including all low and high levels. Estimating every log weight separately only gives a quadratic cost in the entropy bound.

## 2. Ordering and derivatives

Fix $a>R$ and use the strip coordinate $u=\log(P-a)$ and the exponents $\omega_i(u)$ from [§2 of the strip proof](WILSON_DIAGONAL_STRIP.md#2-the-missing-short-traces-do-not-shrink-the-strip). First the ordered nonnegative costs $-\omega_i$ satisfy
$$
 e^{-4|h|}(-\omega_i(u))\le -\omega_i(u+h)
                                \le e^{4|h|}(-\omega_i(u)).         \tag{3}
$$
Indeed apply Harnack to $\Re\langle v,(I-M)v\rangle$ for every unit vector on the disk centered at $u$, meaning the disk of radius $\rho$ in its $\zeta$ coordinate. The two bounds for the ratios at $u+h$ are the maximum and minimum of the Poisson kernel at $\tanh(2h)/\rho$, tending to $e^{\pm4|h|}$. The bounds hold also if the starting value is zero. Min–max for $I-M$ on the real diameter gives the bounds on $1-e^{\tau\omega_i}$ at each finite rank. Use value 1 for the ranks missing from this list of costs, padding the Hilbert space by a common zero space for $M$ if necessary. Now take $\rho\uparrow1$ and $\tau\downarrow0$. A finite rank on one side cannot be missing on the other. This proves (3).

Consequently the lists are locally Lipschitz at each finite rank, with $|\partial_u\omega_i|\le4(-\omega_i)$ almost everywhere. The same differentiability set works for every rank, by countability. At a differentiability point any equal ordered exponents have equal derivatives since their difference is one-signed and vanishes there. Changing $a$ only changes the smooth coordinate and adds a common smooth scalar to all exponents. Thus there is a single full-measure set of log sizes on which the derivatives exist for **all** allowed $a$ below the point. To see this first cover the half-line by countably many such coordinate intervals. At these points one may set $a=P/2$ **after** computing derivatives with $a$ held fixed.

All series below can be differentiated once termwise at such points. Near a fixed $u$, (3) bounds first difference quotients by a constant times $-\omega_i(u)$, and the rectangular trace is finite at a power strictly below 1 since $P>R$. Thus all needed polynomial factors of the cost are summable with a slightly reduced exponent. This also gives absolute continuity of the individual probabilities and the required local summability of their derivatives. The full log partition and entropy are smooth from the rectangular readings, as in [the joint analyticity argument](WILSON_SPATIAL_FISHER.md#3-first-and-second-derivatives).

## 3. Identifying the slopes and charging the Fisher information

Use (3) of [the strip argument](WILSON_DIAGONAL_STRIP.md#3-one-space-for-comparisons-at-nearby-cube-sizes) at a differentiability point. For $\sigma\ge1$ the lower sum has first derivatives in the exponents $v_i=4(c_i-b_i)$, and second derivatives $16\omega_i$ at zero displacement. The actual trace and the lower sum agree there. Differentiation at this minimum of the difference gives
$$
             \sum_i e^{\sigma\omega_i}
                           \big(\partial_u\omega_i-v_i\big)=0
                                   \qquad(\sigma\ge1).
$$
By uniqueness of the exponential sum, the weighted difference vanishes separately at each distinct exponent. Explicitly divide by the largest exponential and take $\sigma\to\infty$, then repeat with the remaining terms. The derivatives within each tied group agree. Hence the conditional mean of $v_i$ given the value $\omega_i$ equals $\partial_u\omega_i$.

Write $F=\log Z_1$ with $a$ fixed. Take the second derivative of the log lower sum at this same minimum. Jensen within tied groups gives
$$
 \partial_u^2 F\ \ge\ \operatorname{Var}_p v +16\mathbb E_p\omega
          \ \ge\ \operatorname{Var}_p(\partial_u\omega)+16(F-H).   \tag{4}
$$
The lower sum is twice differentiable with the same earlier-time slack used in §2. In particular no second derivatives of individual ordered eigenvalues have been taken. Since $\log p_i=\omega_i-F$, the variance in (4) is precisely the Fisher information for $u$.

## 4. Conversion to log side

At the evaluation point put $b=P/(P-a)>1$. We have
$$
   \dot u=b,\quad\ddot u=-b(b-1),\qquad
   F=P^4[q(P)-q(a)],\qquad
   \dot F=4(F-H).
$$
The last identity is the derivative in the four equal directions using the usual entropy formula. Therefore
$$
 \begin{aligned}
    \mathcal I
         &\le b^2\partial_u^2 F+16b^2(H-F)\\
         &=\ddot F+(b-1)\dot F+16b^2(H-F)\\
         &=(16 b^2-4 b-12)(H-F)-4\dot H .
 \end{aligned}                                                     \tag{5}
$$
With $a=P/2$ at the point, $b=2$ gives the factor 44. Since $q'(P)=-4H(\log P)/P^5$, the pressure difference multiplied by $P^4$ is at most 15 times the supremum over the preceding log interval. This proves (1). Integration using $H\ge0$ proves (2).

Only the limits on fixed rectangles and positivity enter this estimate. Its integrated form controls motion without a lower bound on spectral spacings, even though the number of modes visible in thermal averages can grow with size. The [next argument](WILSON_BALANCED_ENTROPY.md) uses a bounded spectral function so that a small exceptional probability at a very high energy cannot make the test ineffective.
