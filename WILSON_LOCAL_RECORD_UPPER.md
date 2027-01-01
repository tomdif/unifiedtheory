# Information in a local Wilson record given the opposite half of the ring

[Energy band bound](WILSON_BAND_UPPER.md) · [Full record comparison](WILSON_RECORD_UPPER.md) · [Reflected increment](WILSON_REFLECTED_INCREMENT.md)

A local record with a fixed finite alphabet has information at most of order $t^{-2}$ about the whole opposite half of the ring. The change over one unit of displacement is at most of order $t^{-3}$. The information for distinguishing two neighboring positions of the record is at most of order $t^{-4}$. These estimates require the band bound and absence of a surviving static component for the centered outcomes. They apply to arbitrarily rare outcomes, with no lower probability threshold.

A massless Gaussian field attains all three powers. In the Gaussian comparison the full-cut relative entropy subtraction also leaves a polynomial rate. These facts limit what can be inferred from the local estimates about the Wilson gap.

## 1. Record and hypotheses

Use the isotropic Wilson rings and the ordered mesh and volume limits of [the band estimate](WILSON_BAND_UPPER.md). Make a local observation with $K$ possible outcomes in a spatial cube of side $a>0$ and time interval $[0,a]$. A single cut is allowed. The local probabilities $f_i$ given the field satisfy $0\le f_i\le1$ and $\sum_i f_i=1$. This includes ordinary indicators and arbitrary private randomization. Use **one common observation translated in time** at each cutoff and volume. Let $R_t$ be the record when the interval starts at physical time $t>0$. Take the mesh first and then the volume at each fixed displacement, so eventually $t+a<P/2$. Round the translates consistently.

Write $C=(X_0,X_{P/2})$ for the two complete cuts, and $\mathcal E$ for the closed opposite half of the ring, including $C$. Times in subscripts are physical. Set
$$
        p_i=\mathbb E f_i,\qquad U_i=\mathbb E(f_i-p_i)^2,
        \qquad \pi_i(t)=\mathbb P(R_t=i\mid C).
$$
Use limiting values for $p_i,U_i$ below. Let $\nu_i$ be a limiting reflected spectral measure of $f_i-p_i$ at finite energies and momenta. Assume along the common extraction that
$$
                         \nu_i\{E=0\}=0 .                         \tag{1}
$$
One sufficient condition is convergence of the local pair correlations to a spatially ergodic field law with the same translates and reflected observables. Indeed the momentum cone places the static mass at zero momentum. Spatially averaging the reflected pair at any fixed positive time isolates the zero-momentum mass by dominated convergence. Ergodicity gives zero for the centered average, and the spectral measure is positive. For sequences of readings without such a limit, (1) must be checked separately. A static contribution can carry information forever.

We consider common limits of the posterior vectors and record probabilities at all positive rational displacements. These limits can be taken on a subsequence by compactness, first in mesh and then in volume, as can the bounded moments and spectral measures. For estimates involving other fixed real displacements add them to the countable set before extraction. Section 2 constructs the compatible smooth limiting paths. No convergence of posteriors to conditional expectations in a new continuum field is necessary. Such an identification would require additional justification.

Let $T$ be any fixed channel of $\mathcal E$, with private randomness independent of the record. It may change with cutoff and volume but must be the same channel at the compared displacements. It can be the whole half, the pair $C$, a single complete cut, or a nonlinear decoder of the exterior. For a common limiting law of the posteriors $\rho_i(t)=\mathbb P(R_t=i\mid T)$ define
$$
 I_T(t)=\mathbb E\sum_i\rho_i(t)\log\frac{\rho_i(t)}{p_i},\qquad
 \mathcal G_T(t)=\mathbb E\sum_i\frac{|\rho'_i(t)|^2}{\rho_i(t)}.
$$
The first quantity is the limit of the ordinary record information. The second is Fisher information for displacement in the limiting path. Set terms with probability zero to zero. Define $L=\sum_{p_i>0} U_i/p_i\le K-1$. Then for $s\ge t\ge2a$, with an absolute constant $C_0$,
$$
 \boxed{\begin{aligned}
 I_T(t)&\le C_0 L a^2/t^2,\\
 |I_T(s)-I_T(t)|&\le C_0 L a^2(t^{-2}-s^{-2}),\\
 \mathcal G_T(t)&\le C_0 L a^2/t^4.
 \end{aligned}}                                                    \tag{2}
$$
The middle estimate compares information before taking any upper limits. For a fair independent bit $B$, choose lag $t$ or $s$ according to $B$ and give the observed outcome and $T$ to a decoder. Then
$$
               I(B;R_{\mathrm{chosen}},T)
                    \le C_0 L a^2(t^{-1}-s^{-1})^2.              \tag{3}
$$
For the first two estimates one can use $C_0$ independent of $K$, even for highly unequal probabilities. For private randomization $L$ can be much less than $K-1$.

## 2. The posterior has a spectral Gram matrix

On the finite ring the two halves are independent conditional on $C$ and reflection at zero interchanges them. The law of $R_t$ conditional on $\mathcal E$ therefore has probabilities $\pi_i(t)$. For any two fixed translates on the positive half,
$$
    \mathbb E[(\pi_i(t)-p_i)(\pi_i(s)-p_i)]
       =\mathbb E[\theta_0(f_{i,t}-p_i)(f_{i,s}-p_i)]
       =\int e^{-(t+s)E}\,d\nu_i(E) .                            \tag{4}
$$
Use the cutoff spectral measure and the actual rounded gaps in this identity before the limits. Translation of the two insertions relative to each other accounts for $t+s$. The large positive energy tail at fixed positive gaps is harmless by the bounded total mass. For energies below $-\epsilon$ compare with a gap of order $P/2$ and use Cauchy–Schwarz on the reflected pair there. Tightness in momentum on compact energy intervals follows from [the momentum estimate](WILSON_MOMENTUM_UPPER.md). Thus (4) passes to the limits.

To include $T$, extract the posteriors $\rho_i(t)$ together with $\pi_i(t)$ on the same countable set of times. The identity
$$
            \rho_i(t)=\mathbb E[\pi_i(t)\mid\mathcal R],
            \qquad \mathcal R=\sigma(\rho_j(s):j,s)
$$
holds in the resulting law. Before the limits the tower identity holds against every bounded continuous test of a finite number of the $\rho$ values, since these are functions of the same $T$. Pass to the limit and use the monotone class theorem. Entropy passes by continuity on a fixed finite simplex, including at its boundary.

By (4) the assignment $e^{-tE}\mapsto\pi_i(t)-p_i$ extends by linearity and isometry from the closed span in $L^2(\nu_i)$ to the corresponding closed span of random variables. The heat functions are smooth in that norm for $t>0$. This constructs smooth $L^2$ paths with the asserted values, and projection onto $\mathcal R$ gives the paths for $\rho$. One can take versions with twice continuously differentiable sample paths on compact positive intervals. Integrate a jointly measurable third derivative first to recover the second, then the first and the path itself. The third derivative is integrable on each such interval almost surely by its $L^2$ bounds. Match the resulting versions on overlaps using a countable dense set. Positivity and the sum constraint then hold everywhere almost surely.

By (1) and the integrated estimate in [§4 of the band bound](WILSON_BAND_UPPER.md#4-which-signals-does-this-rule-out), for $t\ge a$ and $0\le j\le3$,
$$
  \|\partial_t^j(\rho_i(t)-p_i)\|_2^2
          \le\int E^{2j} e^{-2tE}\,d\nu_i
          \le C_j U_i\,a^2/t^{2j+2}.                            \tag{5}
$$
Use $\sup_{x\ge0}x^{2j}e^{-x}<\infty$ for one heat factor. In particular, for $t\ge2a$,
$$
        \left\|\sup_{t/2\le r\le3t/2}|\rho_i''(r)|\right\|_2
                        \le C \sqrt{U_i}\,a/t^3.                 \tag{6}
$$
This follows by integrating the third derivative and using Minkowski's inequality.

## 3. Small posterior probabilities

Fix one outcome with $p=p_i>0$, write $y=\rho_i(t)$, and denote the supremum in (6) by $M$. Nonnegativity on the interval gives
$$
                  |y'|^2\le C y\left(M+y/t^2\right).             \tag{7}
$$
Indeed Taylor's bound in the direction opposite the derivative gives $h|y'|\le y+Mh^2/2$ for $0<h\le t/2$. Use $h=\min(t/2,\sqrt{2y/M})$ with the evident limiting cases. At zero the derivative vanishes.

On $y\ge p/2$ the expected contribution to the Fisher information is at most $2\mathbb E|y'|^2/p$. On the complementary event $A$ use
$$
 \mathbb P(A)\le C U_i a^2/(p^2t^2),\qquad
 \mathbb E[1_A |y'|^2/y]\le C\left(
          \sqrt{\mathbb P(A)}\|M\|_2+p\,\mathbb P(A)/t^2\right).
$$
Equations (5)–(7) give a combined bound $C U_i a^2/(p t^4)$. This handles the division by a random posterior probability without a positive floor.

The first information bound follows from $\log x\le x-1$ and (5). For its variation use
$$
      y\log^2(y/p)\le (y-p)^2/p
$$
by $2|\sinh(z/2)|\ge |z|$ for $z=\log(y/p)$. Cauchy–Schwarz, the Fisher estimate and (5) give
$$
 \mathbb E|y'\log(y/p)|\le C U_i a^2/(p t^3).
$$
The entropy integrand $y\log(y/p)-y+p$ has path derivative $y'\log(y/p)$ extended by zero at $y=0$. This is continuous there by (7). Integrate before taking expectations and sum to obtain (2).

For (3) the conditional Jensen–Shannon divergence for two probability vectors $v,w$ with equal priors is at most
$$
 \frac12\sum_i \frac{(v_i-w_i)^2}{v_i+w_i}
               \le \sum_i(\sqrt{v_i}-\sqrt{w_i})^2
$$
by comparison to their average using $\log x\le x-1$. The expected squared distance on the right is at most
$$
                    \frac14\left(\int_t^s\sqrt{\mathcal G_T(r)}\,dr\right)^2.
$$
Apply Minkowski first to the regularized paths $\sqrt{\rho_i+\epsilon}$, then decrease $\epsilon$ to zero. The distribution of $T$ is independent of the bit. This proves (3).

## 4. Which actual increments are covered?

For exterior observations $A,B$ one has $I(R_t;A\mid B)\le I(R_t;A,B)$ and the difference of this conditional information at two displacements is bounded by the sum of the two variation bounds for $T=(A,B)$ and $T=B$. There is also a finite-ring consequence involving a genuine sequence of nested cuts. For fixed positive integer $N$ and $P>2N$,
$$
 \sum_{j=0}^{N-1}I(R_t;X_{-j}\mid X_{-j-1},X_{-N})
                     \le I(R_t;\mathcal E).                      \tag{8}
$$
Apply the chain rule to the ordered exterior cuts from $-N$ through zero. Earlier cuts beyond the two endpoints of the intervening arc give no further conditioning by the Wilson bridge property. Thus the average of these increments for $N$ of order $t$ costs at most $C L a^2/t^3$ in the limits. With a genuinely stationary Markov line and the corresponding compatible posteriors, $I(R_t;X_0\mid X_{-1})=I_{X_0}(t)-I_{X_0}(t+1)$ and the one-step bound applies directly. A finite periodic ring has a reverse term in this last identity.

The $J$ in [the full comparison](WILSON_RECORD_UPPER.md#3-upper-bound-for-the-actual-one-step-increments) concerns **complete** cuts. Replacing a whole cut by one local record lowers the information to be bounded. An upper bound after that replacement does not upper bound the original quantity. Also, summing bounds over separately decoded patches would miss information in their joint pattern. For example the parity of many independent fair bits has zero mutual information with any proper subset and one bit with the full list. Neither (2) nor (8) supplies a dimension-free inequality in the opposite direction.

## 5. A gapless field attaining the three local powers

Take a real stationary centered Gaussian field with spatial Fourier covariance
$$
                  e^{-|t||p|}/(2|p|),\qquad p\in\mathbb R^3 .
$$
It can be defined on spatially smeared variables by this covariance. Each momentum has the covariance of a stationary Gaussian Markov process, since at ordered times the factors multiply across the middle time after dividing by the equal-time variance. The field has gapless dispersion $E=|p|$. For a nonnegative nonzero smooth $f$ supported in a cube of side $a$, set $R_t=1_{\{\phi_t(f)>0\}}$. Define the probability measure
$$
 d\omega(p)=\frac{|\widehat f(p)|^2}{2|p|A_f}\,d^3p,\qquad
 A_f=\int\frac{|\widehat f(p)|^2}{2|p|}\,d^3p .
$$
The centered record has no static component and satisfies the energy-band inequality. Indeed the covariance of centered Gaussian signs with values $\pm1/2$ at correlation $r$ is $\arcsin(r)/(2\pi)$, by the angle of the two half-planes for an isotropic two-dimensional normal. The series has positive odd powers. Thus the spectral probability after dividing by variance is a mixture of sums of one or more independent copies of $(|p|,p)$ with law $\omega$. Its energy mass below $v$ is at most $\omega(|p|\le v)$. Center the cube at zero. On $|p|\le1/a$ one has $\Re\widehat f(p)\ge(5/8)\widehat f(0)$ by $\cos z\ge1-z^2/2$. Radial integration gives $\omega(|p|\le v)\le(64/25)(av)^2$, within the one-cut bound.

Give the decoder the full cut at zero. After normalizing $\phi_t(f)$ to variance one, its conditional mean $Z_t$ is Gaussian of variance
$$
       v_t=\int e^{-2t|p|}\,d\omega(p)\sim c/t^2,\qquad
       c=\frac{\pi|\widehat f(0)|^2}{2A_f}.
$$
This conditional mean is the time-zero field with the extra Fourier multiplier $e^{-t|p|}$. The residual is independent of the cut by zero covariance. The posterior is $\Phi(Z_t/\sqrt{1-v_t})$, where $\Phi$ is the standard normal distribution function. The same radial rescaling gives $v'_t\sim-2c/t^3$ and $\mathbb E|Z'_t|^2\sim 3c/(2t^4)$. Consequently
$$
          I(t)\sim c/(\pi t^2),\qquad
          I(t)-I(t+1)\sim 2c/(\pi t^3),\qquad
          \mathcal G(t)\sim 3c/(\pi t^4).                         \tag{9}
$$
For the first two, $g(x)=\log 2-h_2(\Phi(x))$ has $g(x)=x^2/\pi+O(x^4)$ near zero and bounded second derivative. The latter follows directly by differentiation and the normal tail bound $\Phi(-x)\ge c_0\Phi'(x)/(1+x)$ for $x\ge0$, obtained by integrating over $[x,x+1/(1+x)]$. For a standard normal $N$, differentiation of $\mathbb E g(\sqrt{v/(1-v)}N)$ therefore gives a derivative tending to $1/\pi$ as $v\downarrow0$. For the last asymptotic put $W_t=Z_t/\sqrt{1-v_t}$. The factor $\Phi'(W_t)^2/[\Phi(W_t)(1-\Phi(W_t))]$ tends to $2/\pi$ and is bounded by one by Cauchy–Schwarz on the covariance of a normal and its threshold bit. Also $t^2(W'_t-Z'_t)\to0$ in $L^2$ and $t^2 W'_t$ has bounded fourth moments by Gaussianity. This proves (9).

The neighboring-lag test (3) also attains order $t^{-4}$. Indeed
$$
       \mathbb E|Z_{t+1}-Z_t|^2
            =\int e^{-2t|p|}(1-e^{-|p|})^2\,d\omega(p)
            \sim 3c/(2t^4).
$$
The difference of the two posterior probabilities equals $(Z_{t+1}-Z_t)/\sqrt{2\pi}+o_{L^2}(t^{-2})$. This follows by the bounded second derivative of $\Phi$, the fourth moments of these Gaussian variables and $v_{t+1}-v_t=O(t^{-3})$. The Jensen–Shannon divergence of two Bernoulli laws is at least half the squared probability difference by Pinsker's inequality.

## 6. What the full entropy subtraction can leave

For a comparison with [the two-period identity](WILSON_RECORD_UPPER.md#1-a-finite-comparison-for-one-strip), place the Gaussian modes on a spatial torus of side $P$ with regularized frequencies $\omega_p=\sqrt{|p|^2+P^{-2}}$, $p\in(2\pi/P)\mathbb Z^3$. There is one real oscillator per listed momentum after counting sine and cosine modes. Use a finite momentum cutoff first. The stationary unit-variance transition of each mode at lag $q$ has correlation $e^{-q\omega_p}$. Its Perron-normalized trace is $(1-e^{-q\omega_p})^{-1}$ by integrating the Gaussian transition density on the diagonal. The ring of length $P$ has correlation
$$
       r_p(q)=\frac{e^{-q\omega_p}+e^{-(P-q)\omega_p}}{1+e^{-P\omega_p}}
$$
by multiplying the two transition densities. The identity
$$
       1-r_p(q)^2=
       \frac{(1-e^{-2q\omega_p})(1-e^{-2(P-q)\omega_p})}
            {(1+e^{-P\omega_p})^2}
$$
and the Gaussian pair information $-\tfrac12\log(1-r^2)$ therefore give
$$
       I_q=\tfrac12 Y(2q)+\tfrac12 Y(2P-2q)+\sum_p\log(1+e^{-P\omega_p}).
$$
Remove the momentum cutoff at fixed $P$. The last two terms together are bounded independently of $P>2q$ by an exponentially summable series in the integer momentum. The error in the record identity (1) of that note is at most $2Y(P-q)$, also bounded. At fixed $q$ the first term divided by $P^3$ is a Riemann sum with integrable logarithmic singularity. For instance the zero mode costs $O(\log P/P^3)$ and each dyadic shell of radius $r\le1$ above the mesh costs $O(r^3(1+|\log r|))$. Expanding the logarithm and integrating each positive exponential gives
$$
 \begin{aligned}
  \lim_{P\to\infty}\frac{Y(2q)}{P^3}
     &=\int_{\mathbb R^3}\frac{-\log(1-e^{-2q|p|})}{(2\pi)^3}\,d^3p
       =\frac{\pi^2}{720q^3},\\
  \lim_{P\to\infty}\frac{I_q}{P^3}
     &=\lim_{P\to\infty}\frac{D_q^{\rm KL}}{P^3}
       =\frac{\pi^2}{1440q^3}.
 \end{aligned}                                                     \tag{10}
$$
Here the divergence can equivalently be defined by increasing finite sets of modes. To compute $I(X_0;X_q\mid X_{q+1})$, condition on $X_{q+1}$. For a single mode the conditional correlation squared equals
$$
   \frac{(r_p(q)-r_p(q+1)r_p(1))^2}
        {(1-r_p(q+1)^2)(1-r_p(1)^2)} .
$$
The reverse increment $I(X_0;X_{q+1}\mid X_q)$ has squared conditional correlation given by the same expression with $q,q+1$ interchanged in the two long lags. With $a=e^{-q\omega_p}, b=e^{-\omega_p}, d=e^{-(P-q-1)\omega_p}$ this reverse value simplifies to
$$
               \frac{d^2(1-a^2)(1-b^2)}
                    {(1-a^2d^2)(1-b^2d^2)}\le d^2.
$$
Hence its total information is at most $Y(2P-2q-2)/2$, bounded at fixed $q$ as $P$ increases. The chain rule then gives a limiting forward increment per volume
$$
         \frac{\pi^2}{1440}\,[q^{-3}-(q+1)^{-3}]
                               \sim\frac{\pi^2}{480q^4}.
$$
The spatial infrared regulator in this example varies with $P$. This is a comparison of signal and information estimates, with no claim of the Wilson action or its uniform reference bound at fixed auxiliary sizes. It shows that even a subtraction accounting for half the whole thermal log trace can leave a gapless information rate.

## 7. Finite replay

Run `python3 -B scripts/wilson_local_record_upper.py` to reproduce [the check record](data/wilson_local_record_upper.json). The [script](scripts/wilson_local_record_upper.py) checks 162 posterior means and 1,530 entries of (4) by exact rational arithmetic on six finite two-state rings. It also verifies the algebra of the Hellinger comparison, Gaussian pair and reverse correlations, chain rule and radial constants. These checks do not address the analytic limits or the full Wilson rate.
