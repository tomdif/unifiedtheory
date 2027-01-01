# Testing the information exponent on a refining free field

30 December 2026 (New York) · Model calculation · [Wilson information criterion](WILSON_CUT_MEMORY_DENSITY.md) · [Earlier unit lattice calculation](WILSON_GAUSSIAN_CUT_COUNT.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. What the test measures

Consider a real free scalar with mass parameter $\mu_P>0$, on a periodic four-cube of physical side $P$ with mesh $1/d$. Use the nearest-neighbor precision $\mu_P^2-d^2\Delta_{\rm ticks}$, up to an overall scalar. Take integer $a\ge1$, $2a\mid P$, and all spatial cuts at successive times separated by $a$. Start the alternating conditional draws at equilibrium. Write $I_j$ for the mutual information between the original even cuts and the even cuts after $j$ full sweeps, in nats. In asymptotic statements refine first, keeping all these physical parameters fixed, then send $P$ to infinity with $j=\lceil c\log P\rceil$, $c>0$.

* For fixed $\mu_P=\mu>0$,
$$
       I_j\sim \frac{P^4}{128\pi^2 a b^{3/2} j^2}
                         \cosh(a\mu)^{-4j},
           \qquad b=\frac{a\tanh(a\mu)}{\mu}.                       \tag{1}
$$
The largest exponent in the [power test](WILSON_CUT_MEMORY_DENSITY.md#1-a-scalar-target-on-the-unmodified-four-cube) is $\beta=4c\log\cosh(a\mu)$. Consequently its mass expression gives $a^{-1}\operatorname{arcosh}(e^{\beta/(4c)})=\mu$, the exact limiting energy of the zero spatial momentum mode. No larger lower bound depending solely on that exponent and clock could hold throughout this Gaussian class.

* With $\mu_P=1/P$,
$$
                 I_j\sim\frac{\zeta(3)}{128\pi^2 a^4}
                                      \frac{P^4}{j^2}.              \tag{2}
$$
There is **no positive power saving**. Both cases have positive transfer kernels and $\log z(ad)=O_a(P^3)$ uniformly through refinement. The same analysis controls the transition between the two cases in §3.

In particular a fixed fractional decrease of information per unit volume, or even its convergence to zero, could hold in a massless limit. Pressure at a fixed clock, positivity and independent bridge resampling by themselves cannot supply the logarithmic-time power estimate for Wilson. The model here has no non-Abelian gauge dynamics. This calculation tests the criterion and does not decide the Wilson estimate.

## 2. One sweep and the pressure bound

Use centered spatial frequency labels $\mathbf k$ modulo $Pd$ in each coordinate. After a real spatial Fourier change each time chain has diagonal precision $2+\lambda_d/d^2$ and neighboring entries $-1$ up to scale, where
$$
 \lambda_d=\mu_P^2+4d^2\sum_{\nu=1}^3\sin^2(\pi k_\nu/(Pd)),
 \qquad \epsilon_d=2d\,\operatorname{arsinh}(\sqrt{\lambda_d}/(2d)).
$$
This counts the two real modes of each conjugate pair. Write $r=e^{-\epsilon_d/d}$. The cyclic product of the transition densities for $x'\mid x\sim N(rx,1-r^2)$ gives precisely the chain after a scalar change of variable, because $r+r^{-1}=2+\lambda_d/d^2$. The one-step kernel in the standard normal stationary space is reversible. Composition multiplies the parameters, so the positive square root uses $\sqrt r$. Its Perron value is one by contraction and constants. The coordinate change and the stationary weight conjugation cancel in the normalized cyclic law. The trace at $ad$ ticks equals the integral of the Lebesgue transition density at $x'=x$ with parameter $r^{ad}$, namely $(1-e^{-a\epsilon_d})^{-1}$. This also follows by squaring the Hilbert–Schmidt norm of the kernel with half that time.

For $1/P\le\mu_P\le M$ the resulting pressure satisfies
$$
   \log z(ad)=\sum_{\mathbf k}-\log(1-e^{-a\epsilon_d})
                                  \le C_{a,M}P^3 .                 \tag{3}
$$
Indeed $\epsilon_d\ge c_M(1+|\mathbf k|)/P$ by the sine bound on centered frequencies and a lower linear bound for $\operatorname{arsinh}$ on a bounded interval. In the expansion of the logarithm, the sum at power $l\ge1$ before division by $l$ is bounded by $C e^{-c l/P}(1+(P/l)^3)$ by counting shells. Summing gives (3). For each fixed label $\epsilon_d\to\epsilon=\sqrt{\mu_P^2+|2\pi\mathbf k/P|^2}$.

Passing to cuts replaces $r$ by $q=e^{-a\epsilon_d}$. On the two parities the two diagonal precision blocks are identical scalars and the off-diagonal Fourier symbol has magnitude $q|1+e^{4\pi i a k_0/P}|$ in units where that diagonal is $1+q^2$. Thus for centered $k_0$ modulo $P/(2a)$ the canonical correlations are
$$
                     u_d(k)=\frac{|\cos(2\pi a k_0/P)|}
                                         {\cosh(a\epsilon_d)} .
$$
Whiten each parity and apply the real singular vector changes. The resulting pairs are independent standard normal pairs with correlations $u_d$. A conditional draw takes $x$ to $u_d x+\sqrt{1-u_d^2}\,Z$ with fresh standard noise. After $j$ full sweeps each endpoint pair has correlation $u_d^{2j}$. Integrating the bivariate Gaussian log density ratio gives $-\tfrac12\log(1-u_d^{4j})$ per mode. Therefore, **after refinement**,
$$
  I_j=-\tfrac12\sum_{k_0\bmod P/(2a)}\ \sum_{\mathbf k\in\mathbb Z^3}
                \log(1-u(k)^{4j}),\qquad
  u(k)=\frac{|\cos(2\pi a k_0/P)|}{\cosh(a\epsilon)}.                \tag{4}
$$
The time label still runs over just $P/(2a)$ values. At fixed $P,j$ the lower estimate on $\epsilon_d$ gives an exponential summable majorant at large spatial labels. All low modes have strictly positive energy and pass to the limit individually.

For comparison, in one mode write $v=u_d^{2j}$. The conditional density ratio of the return after $2j$ sweeps, evaluated on the diagonal at $x$, is $(1-v^4)^{-1/2}\exp(v^2 x^2/(1+v^2))$. The integral of that ratio against the stationary law is $(1-v^2)^{-1}$. Thus the upper bound $\log\operatorname{Tr}T^{2j}$ in [the return estimate](WILSON_CUT_MEMORY_DENSITY.md#3-a-bound-on-rare-pairs-at-every-sweep) is exactly $2I_j$ at every finite cutoff. Under the true endpoint law the log likelihood has variance $\sum_k u_d^{4j}\le 2I_j$. Indeed writing the second endpoint as $vX+\sqrt{1-v^2}Z$, its centered contribution is $(v^2/2)(X^2-Z^2)+v\sqrt{1-v^2}XZ$ for independent standard normals. In (2) the failure of the power test is typical, since the log likelihood divided by its diverging mean tends to one in probability by Chebyshev's inequality.

## 3. The asymptotic constant

Allow $1/P\le\mu_P\le M$, $\mu_P\to\mu\ge0$. Set $\rho_P=\operatorname{sech}(a\mu_P)$ and suppose $\rho_P^{4j}\to\chi\in[0,1]$. Write $b=a\tanh(a\mu)/\mu$ for $\mu>0$ and $b=a^2$ at zero. We prove the more general formula
$$
 \boxed{\displaystyle
     \frac{j^2 I_j}{P^4\rho_P^{4j}}\ \longrightarrow\
       \frac{1}{128\pi^2 a b^{3/2}}
                \sum_{l\ge1}\frac{\chi^{l-1}}{l^3}.}              \tag{5}
$$
The first term of the series is always one. For instance $\mu_P=\lambda/\sqrt j$ at fixed $\lambda>0$ gives $\chi=e^{-2a^2\lambda^2}$.

Put $e_P(k)=-\log(u(k)/\rho_P)$, with infinite value at zeros of the cosine. Uniformly for bounded $z=k\sqrt j/P$,
$$
           4j e_P(k)=8\pi^2(a^2 z_0^2+b|\mathbf z|^2)+o(1).
$$
This follows by expanding $-\log\cos$ and $s\mapsto\log\cosh(a\sqrt s)$, whose derivative at $\mu^2$ is $b/2$ including at zero. Over the entire label set one has
$$
 e_P(k)\ge C_{a,M}
      \left[(k_0/P)^2+\min\{(|\mathbf k|/P)^2,|\mathbf k|/P\}\right]
$$
for some positive constant. Use the lower quadratic bound for $-\log\cos$ on the centered time interval, positivity of the spatial derivative on bounded intervals, and linear growth of $\log\cosh$ at infinity. For fixed $l\ge1$ this gives the Riemann sum limit
$$
       \frac{j^2}{P^4}\sum_k e^{-4lj e_P(k)}
        \ \longrightarrow\ \int_{\mathbb R^4}
                e^{-8\pi^2 l(a^2z_0^2+b|\mathbf z|^2)}\,dz
          =\frac{1}{64\pi^2 l^2 a b^{3/2}} .
$$
For example the scaled tails are bounded by a Gaussian in $z_0$ and a constant times $e^{-c|\mathbf z|}$ outside the spatial unit ball. For all $l$, the unscaled sum is bounded by
$$
 C(1+P/\sqrt{lj})(1+P^3/(lj)^{3/2})
              \le C'(1+P^4/(lj)^2)
$$
by the same estimates and shell counting. Expand (4) in powers and multiply its $l$-th term by the normalization in (5). The result is bounded by $C l^{-3}$ since $\rho_P^{4j(l-1)}\le e^{-c j l/P^2}$ for $l\ge2$, using $\mu_P\ge 1/P$. The first term stays bounded separately. Summable domination now gives (5). The limits $\chi=0$ at fixed positive mass and $\chi=1$ at mass $1/P$ give (1) and (2).

## 4. Checks

The [script](scripts/wilson_gaussian_cut_memory.py) compares the predicted correlations with direct inversions of 72 cyclic precision matrices. It checks 216 mutual informations independently by block determinants. The [record](data/wilson_gaussian_cut_memory.json) includes 18 refined mode sums with $j=\lceil4\log P\rceil$ and three mass choices. At $P=256$, $a=1$ the ratios of computed information to the leading terms are about $1.010$ for fixed mass $.75$, $1.016$ for $.5/\sqrt j$ and $1.010$ for $1/P$. These are numerical checks of the derivation.

For the spatial truncation $|\mathbf k|_\infty\le K=P/2$, each omitted shell of maximum norm $t$ has $24t^2+2$ labels. On that shell $u(k)\le2e^{-2\pi a t/P}$, so the information per mode is at most $(2e^{-2\pi a t/P})^{4j}$. Sum geometrically with $t=K+1+r$ and shell multiplicity bounded by $(24(K+1)^2+2)(1+r)^2$. The reported tail estimate concerns truncation only. The calculations use floating point and do not certify rounding error.
