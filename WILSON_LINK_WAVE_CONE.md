# A propagation speed for the cosine of the single-link generator

28 December 2026 · Analytic argument for review · [Heat estimate](WILSON_HEAT_PROPAGATION.md) · [Application to a reference patch](WILSON_REFERENCE_LINK_GAP.md)

This result uses the **ordinary fine Wilson law**. The propagation statement needs no history, lower spectral estimate or continuum field construction. The cosine is for a resampling generator, not the physical Hamiltonian. The distinction is important in using the bound.

## 1. A limiting matrix element

Let $d\to\infty$ be the ticks per physical unit on periodic four-dimensional Wilson tori with nondegenerate plaquettes. Let $Q_e$ be identity minus the conditional expectation omitting the single geometric link $e$. For a fixed $a>0$ take
$$
                  B=(ad)^2\sum_e Q_e .
$$
Use real readings $f,g$ of $L^2$ norms at most one. The sets of link indices with $Q_e f\ne0$ and with $Q_e g\ne0$ are separated in **time of link midpoints** by at least $b d-o(d)$ ticks, using circle distance, with fixed $b>0$. Use any weak subsequential limit $\nu$ of the signed spectral measures $\langle f,E_B(\cdot)g\rangle$ on $[0,\infty]$. Total variation is at most one by spectral Cauchy–Schwarz. All the following conclusions apply to any such limit even if the readings, geometries and bare coefficients all vary.

There is no atom of this **cross measure** at infinity. Write $R=\sqrt{2/3}\,b/a$. Then
$$
       \boxed{\displaystyle
        \int \cos(u\sqrt x)\,d\nu(x)=\int d\nu(x)
                              \qquad (|u|\le R).}                  \tag{1}
$$
No convergence of the finite-mesh cosine at individual times is asserted. The integral in (1) is taken after extracting the measure.

If, in addition, $\nu$ is supported in $[c,\infty)$ for some $c>0$, then
$$
       \boxed{\displaystyle
          \left|\int d\nu\right|\le
            \operatorname{sech}\!\left(\sqrt{2c/3}\ b/a\right).}   \tag{2}
$$
If the extra support hypothesis is only $\{0\}\cup[c,\infty)$, the same bound holds on $|\int_{(0,\infty)}d\nu|$. A contribution at zero is not bounded by (1).

## 2. A heat estimate uniform under refinement

For a pair of different links take $\rho_{ef}=1$ on a common plaquette and zero otherwise in [the weighted heat estimate (1)–(2)](WILSON_HEAT_PROPAGATION.md#1-only-the-norms-of-the-observations-enter). Noninteracting conditional projections commute. For a spatial link, the only neighbors at different midpoint times are two parallel links at distance 1 and four temporal links at distance $1/2$. For a temporal link there are twelve spatial links at distance $1/2$. Consequently
$$
    A_\theta\le\max\{2(e^\theta-1)^2+4(e^{\theta/2}-1)^2,\
                               12(e^{\theta/2}-1)^2\}
                   =3\theta^2+O(\theta^3) .
$$
Use $\theta=z/d$ and heat time $t(ad)^2$ with fixed $z,t>0$. Along the chosen subsequence,
$$
     \left|\int(1-e^{-tx})\,d\nu(x)\right|
                \le 4\exp\left(-zb+\tfrac32 z^2a^2 t\right).
$$
The integrand is continuous on the compactification. Minimize at $z=b/(3a^2t)$ to obtain
$$
       \left|\int(1-e^{-tx})\,d\nu(x)\right|
                     \le 4 e^{-R^2/(4t)} .                        \tag{3}
$$
This is for every fixed $t$ in the limit, without requiring the finite-lattice small-$\theta$ expansion to hold at diverging $z$. Sending $t$ down to zero proves the assertion at infinity. The same argument applies to iterated limits by first extracting the compactified measures at each volume and then taking the volume limit.

## 3. From real heat times to a support interval

For $u\ge0$ let $h(u)=\int(1-\cos(u\sqrt x))\,d\nu(x)$, bounded and continuous. Gaussian integration and (3) give
$$
        \left|\int_0^\infty e^{-s u^2}h(u)\,du\right|
                      \le 2\sqrt{\pi/s}\,e^{-s R^2}\qquad(s>0).
$$
A signed function can have cancellations here, so a positivity argument for $h$ would not suffice. Push forward $e^{-u^2} h(u)\,du$ by $y=e^{-u^2}$ to a signed measure $\omega$ on $[0,1]$. Its $n$th moment is bounded by $2\sqrt{\pi/(n+1)}\,e^{-(n+1)R^2}$. Hence
$$
         \sum_{n\ge0} z^{-n-1}\int y^n\,d\omega(y)
$$
is analytic on $|z|>e^{-R^2}$ and real on the positive real axis there. It agrees with $\int(z-y)^{-1}d\omega(y)$ in the upper half of that domain by expansion at infinity and uniqueness. On compact intervals of $(e^{-R^2},\infty)$ the imaginary part thus tends uniformly to zero from above. Integrate its negative divided by $\pi$ against continuous test functions compactly supported in this open interval. On the transform side these are Poisson averages and tend to the integral against $\omega$, proving that $\omega$ vanishes there. The map in the pushforward is one-to-one and $h$ is continuous. This proves (1), including the endpoints.

## 4. Shifting the wave equation by the proposed floor

For $0\le u\le R$ set $C_x(u)=\cos(u\sqrt x)$ and $S_x(u)=\int_0^u C_x(v)\,dv$. The solution with initial data $(1,0)$ at frequency squared $x-c$ satisfies
$$
        y_x(u)=C_x(u)+c\int_0^u S_x(u-v)y_x(v)\,dv.
$$
Indeed apply $\partial_u^2+x$ and check the initial values. The iterated series is absolutely uniformly convergent for $x\ge0$ because term $j$ is bounded by $c^j u^{2j}/(2j)!$, using $|S_x(w)|\le w$. Each term is an integral of a product of cosines of nonnegative time arguments summing to at most $u$, by opening every $S_x$ integral. Expand that product into the average of cosines at signed sums of the arguments, still in $[-R,R]$. By (1) its integral against $\nu$ is the value at $x=0$ multiplied by $\int d\nu$. Thus
$$
                \int y_x(R)\,d\nu(x)=\cosh(R\sqrt c)\int d\nu .
$$
But $|y_x(R)|=|\cos(R\sqrt{x-c})|\le1$ on $x\ge c$. This gives (2). Subtracting an atom at zero preserves (1) and cannot increase total variation. The same proof therefore gives the variant stated after (2).

This reasoning uses a statement of **support** for the limiting resampling spectrum. Small mean energy, or a polynomial bound on mass below a window shrinking to zero, would not supply that statement. [The application](WILSON_REFERENCE_LINK_GAP.md) separates exclusion of an open interval from removal of a possible atom at zero.

