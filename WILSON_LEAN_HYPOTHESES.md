# Infrared localization with logarithmic dependence on the adjoint norm

31 December 2026 · Mathematical proof for review. No new Lean verification.

## 1. Result on the actual actors

Use an upstream `Spec.Final` and `EveryPhase.Almanac` as in [the source audit](WILSON_CONTINUUM_BRIDGE.md#2-what-the-local-source-supplies). Work in any actor of this almanac, in particular the one identified by `baseR` with `F.action`. Write $A$ for a complex polynomial of physical field words whose individual test supports lie in $|t|\le r$, $|x|\le r$, $r>0$. Denote its vacuum vector by $v=A\Omega\ne0$, and set
$$
 K=\max(1,\|A^*\Omega\|/\|v\|),\qquad L=r(1+\log K).
$$
The adjoint is the actual reversed word from `YM/EveryPhase/Polynomials.lean`. For $E>0$,
$$
 \boxed{\displaystyle
 \frac{\|\mathbf1_{(0,E]}(H)v\|}{\|v\|}
     \le 5400\,L E .}                                                   \tag{1}
$$
The proof uses only locality, positivity and the forward cone. The [previous estimate](external/yang_mills/SwarmPhysicalDecayGraphCost.txt) has cost proportional to $r\sqrt{1+K^2}$. Taking the better estimate when $K$ is small is useful. In particular (1) forces an **exponential** adjoint cost in $1/(rE)$ for fixed nonzero low-energy fraction.

For precise inputs, normalize both vectors by $\|v\|$, and let $\mu,\nu$ be the corresponding diagonal momentum measures of $A\Omega,A^*\Omega$. Their total masses satisfy $\mu(1)=1$, $\nu(1)\le K^2$. Both are supported on $\omega\ge |p|$. With positive Fourier sign, they obey
$$
 \widehat\nu(t,x)=\widehat\mu(-t,-x)
             \qquad (|x|>|t|+4r).                                      \tag{2}
$$
This follows from `cave`, `comm_expect`, `op_comm` and `transl_support`, as in `EveryPhase.Light.late`. For general $t$ the two support points have spatial distance at least $|x|-2r$ and absolute temporal difference at most $|t|+2r$. This gives the stated version of the upstream unit-time locality argument. No assumption on the operator norm of $A$ enters. Neither mass is conditioned on the complement of the vacuum.

## 2. A bound on the heat of the reversed word

Fix a unit spatial direction $e$ and $s>0$. In the open unit disk set $z=(1+w)/(1-w)$ and
$$
 f(w)=\int \exp\!\left[-\frac{s}{2}\big((\omega+p\cdot e) z+
                        (\omega-p\cdot e)/z\big)\right]d\nu(\omega,p).
$$
The cone makes the integrand bounded by one, since $z$ and $1/z$ have positive real parts. Hence $f$ is holomorphic by Morera and bounded by $K^2$. At $w=0$ it equals $\int e^{-s\omega}d\nu$.

For $w=e^{i\theta}$ away from $\pm1$ the radial boundary value is an ordinary Fourier transform, by bounded convergence. Here $z=i y$, $y=\cot(\theta/2)$ and the arguments are
$$
 t=-s(y-y^{-1})/2,\qquad x=-s(y+y^{-1})e/2 .
$$
Consequently $|x|-|t|=s\min(|y|,1/|y|)$. On the arcs where this exceeds $4r$, (2) bounds the boundary modulus by **one**. For uniform angle, $y$ has density $1/[\pi(1+y^2)]$, so the exceptional fraction is bounded by $4\arctan(4r/s)/\pi\le16r/(\pi s)$, also when $s\le4r$. Apply the submean inequality to $\log\max(1,|f|)$ and take radial limits by bounded convergence. This proves
$$
 \int e^{-s\omega}d\nu\le\exp\left(\frac{32r\log K}{\pi s}\right)
                      \le\exp(11L/s).
$$
Minimizing $sE+11L/s$ yields
$$
             \nu\{\omega\le E\}\le e^{2\sqrt{11 LE}}.                 \tag{3}
$$
The zero endpoint follows by taking $s\to\infty$. The analytic argument concerns a scalar integral of positive measures. It requires no analyticity of the Lorentz action on the word domain.

## 3. Compact time averaging

Choose an integer $N\ge1+\log_2 K$. Let $\eta$ be the law of a sum of independent uniforms on $[-128L/j^2,128L/j^2]$, $1\le j\le N$. Since $\sum_{j=1}^N j^{-2}\le2$, its support lies in $[-256L,256L]$. Its real even Fourier transform $g$ obeys
$$
 g(\omega)=\prod_{j=1}^N\operatorname{sinc}(128 L\omega/j^2),\quad
 |g(\omega)|^2\le4e^{-b\sqrt{L\omega}}+4^{-N},\quad b=16\log 2.
$$
Indeed the first $\min(N,\lfloor8\sqrt{L\omega}\rfloor)$ factors have modulus at most $1/2$. Also $|g(\omega)|\ge1/2$ for $0\le\omega\le1/(512L)$ by $|1-g|\le256L\omega$.

Form $\mu'=|g|^2\mu$, $\nu'=|g|^2\nu$. By (3), Tonelli and $2\sqrt{11}/b<5/8$,
$$
 \nu'(1)\le4^{-N}K^2+4b\int_0^\infty e^{-bu}\nu\{\sqrt{L\omega}\le u\}\,du
        \le\frac14+\frac{4b}{b-2\sqrt{11}}<11 .
$$
Thus $\mu'(1)+\nu'(1)\le12$. Averaging (2) in time against the symmetric law $\eta*\eta$ gives (2) for the primed measures when $|x|>|t|+4r+512L$. This uses only scalar measures.

## 4. Apply the commutator estimate

Take $T=258L$, $R=3T$. For $|t|\le T$ the primed commutator vanishes at $|x|>R$. For a direct constant, write $a(u)=\int_0^1\sin(tu)\,dt$. This is nonnegative for all $u\ge0$ and at least $u/\pi$ for $0\le u\le1$, as in `EveryPhase.Average`. Let $\rho$ be the spatial image of $a(T\omega)\mu'$ plus the reflected spatial image of $a(T\omega)\nu'$. Its Fourier transform is the time-odd part of $\widehat\mu'(t,x)-\widehat\nu'(-t,-x)$ divided by $i$ and averaged over $0\le t\le T$. Thus $\rho$ is positive, and its Fourier transform is bounded by 12 and supported in the ball of radius $R$.

Fourier inversion gives $\rho$ a density bounded by $12\operatorname{Vol}(B_R)/(2\pi)^3$. For $0<E\le1/(512L)$, the cone and the bound on $a$ give
$$
 \mu'\{0<\omega\le E\}
 \le\frac{\pi}{T}\int_{|p|\le E}|p|^{-1}d\rho(p)
 \le\frac{12R^3}{3T}E^2.
$$
The point $p=0$ is $\rho$-null, so its part with $0<\omega\le E$ is also $\mu'$-null by strict positivity of the pulse there. Undoing the filter costs at most four in squared norm. Since $4\cdot12R^3/(3T)=432\,(258L)^2<(5400L)^2$, this proves (1). At larger $E$ the trivial unit bound suffices.

An alternative for formalization uses `EveryPhase.Light.annulus` and `dyadic` directly on the primed measures pushed forward by $(\omega,p)\mapsto(T\omega,Tp)$, with unit-clock locality radius 3 and total mass bound 12. Their coefficient is $(64/9)\cdot3^3\cdot12$ before undoing the filter. This gives (1) with constant $24768$ and bypasses the density argument. The complex disk and compact averaging steps above still require formalization.

## 5. What would close the gap

If a unit packet $x$ supported in $(0,E]$ is approximated within $1/4$ by $v$, then $\|\mathbf1_{(0,E]}(H)v\|/\|v\|\ge3/5$. Therefore
$$
               r(1+\log K)\ge\frac{1}{9000 E}.                        \tag{4}
$$
This applies to **every** such approximation by actual compactly supported complex words. Along any $E_j\downarrow0$, it would suffice to prove that whenever the selected projection is nonzero, at least one unit packet therein admits an approximation with $E_jr_j(1+\log K_j)\to0$ along the populated indices. One may allow growing radii and even $K_j=\exp(o(1/(E_jr_j)))$ if $E_jr_j\to0$. Equation (4) excludes infinitely many populated indices under that premise. One empty positive band gives a gap by the [physical heat criterion](external/yang_mills/HeatGap.lean).

The missing premise is quantitative control of the physical norm of the reversed polynomial for such a preparation. Density alone bounds only the forward error. The [constructed packet](external/yang_mills/EnergyWindow.lean) provides a nonzero packet in one finite band, with no such approximation bound for arbitrarily low bands. The proof here improves the allowable growth of the adjoint cost but leaves the selected mass gap open.
