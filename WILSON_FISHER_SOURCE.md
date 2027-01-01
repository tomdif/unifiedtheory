# A larger source in the Wilson Fisher inequality

24 December 2026 AST · Proof for review · [Spectral inequality](WILSON_FISHER_SPECTRUM.md) · [Excitation coordinates](WILSON_EXCITATION_FLOW.md) · [Lowest-site estimate](WILSON_LOWEST_SITE.md) · [Route D Wave 34](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE34_PILLAR4_STAR_CAPS_0780_0570_COMPLEX_PAST_055_AND_SIGNED_CLOCKS.md)

## 1. What changes in the spectral test

Use the ordinary isotropic $SU(2)$ Wilson transfer on the Gauss space, or its electric-neutral restriction, at any fixed periodic spatial sides at least five. Write
$$
 u(z)=\log\rho(T(z)),\qquad v(z)=\log\rho(\wedge^2 T(z)),\qquad
 \Gamma(z)=2u(z)-v(z).
$$
Here $\rho$ is spectral radius. At positive real $B$ this is the ordinary transfer gap in the chosen space. Elsewhere it measures separation of the top modulus when defined. Use the analytic transfer without division by entire scalar factors with zeros. The signed combination cancels common analytic scalar normalizations.

Let $h=11/(6\pi)$, $\kappa=\pi/(2h)=3\pi^2/11$, $\Omega=\{|\Im w|<h\}$, and
$$
 \psi(w)=w+\frac{a}{2}\log(1+w^2/100),\qquad 0\le a\le1.
$$
Use the branch zero at zero. The strip is convex, and $|\psi'(w)-1|\le 1/(10-h)<1$ by partial fractions, so $\psi$ is injective. The real line maps increasingly onto itself. The undeformed case is $a=0$.

Use the Riesz measures in this coordinate
$$
 \mu=\frac{\Delta(u\circ\psi)}{2\pi},\quad
 \sigma=\frac{\Delta(v\circ\psi)}{2\pi},\quad
 \zeta=(2\mu-\sigma)_+ .
$$
Let $r_0=0.023995$, $D=\Omega\setminus\overline{B(0,r_0)}$, and $G_D$ be its positive Dirichlet Green function with singularity $-\log|w-w'|$. For real $X>r_0$, $B=\psi(X)$,
$$
 \boxed{\displaystyle
 \Gamma(B)\ge 5.56\,G_\Omega(X,0)-\int_D G_D(X,w)\,d\zeta(w),\qquad
 G_\Omega(X,0)=\log\coth\frac{\pi X}{4h}.}                         \tag{1}
$$

This improves the earlier universal coefficient 4 and reduces the kernel of the loss term. The argument needs a quantitative bound on a small circle beyond zero-freeness, as pointed out in Route D Wave 34 §2.2. We get it by varying the temporal factors in a different complex parameter. It does not require harmonicity of $\Gamma$ near zero.

In particular if the integral in (1) is at most $(5.56-\epsilon)G_\Omega(X,0)$ uniformly along a sequence of couplings and spatial sizes, then
$$
     \Gamma(B)\ge 2\epsilon e^{-\kappa X}
       =2\epsilon(1+X^2/100)^{a\kappa/2}e^{-\kappa B}.               \tag{2}
$$
We used $G_\Omega(X,0)=2\operatorname{arctanh} e^{-\kappa X}$. Here $X/B\to1$ at large $B$. A positive $a$ supplies an adjustable power of $B$ at the cost of asking for control on the deformed domain. The required integral bound for large $B$ is **open**. A fixed zero-free disk does not imply it.

## 2. Small complex couplings

The temporal convolution multipliers after normalizing the trivial label to one are $I_{j+1}(z)/I_1(z)$ for $j=0,1,\ldots$. This follows from the character calculation in [the line estimate](WILSON_LINE_GAP.md#1-the-one-link-kinetic-kernel), using the [integral formula](https://dlmf.nist.gov/10.32#E3) and [Bessel recurrence](https://dlmf.nist.gov/10.29#E1), followed by analytic continuation. Put $R_j(z)=I_{j+1}(z)/I_j(z)$ for $j\ge1$. For $|z|\le r<1$ the [factorial series](https://dlmf.nist.gov/10.25#E2) gives
$$
 |R_j(z)|\le\frac{|z|}{2(j+1)}
 A(r),\qquad A(r)=\frac{1-r^2/8}{(1-r^2/12)(1-r^2/4)}.
$$
In detail the normalized factorial series of $I_j$ after the leading term is removed has tail bounded by $e^{r^2/(4(j+1))}-1$. In the denominator use $2-e^{r^2/8}$ as a lower bound and in the numerator $e^{r^2/12}$ as an upper one, then use $e^x\le1/(1-x)$. Ratios at zero are defined by continuity. For $r\le0.590$ these adjacent ratios have modulus less than one. Their products show that the norm on the one-link excitation space is bounded by $|z|A(r)/4$.

For $r=0.024$, $2.84 A(r)(107/76)<4$. Applying [the excitation estimate](WILSON_EXCITATION_FLOW.md) gives
$$
                 \Gamma(z)\ge4\log(2.84/|z|),\qquad 0<|z|\le0.024 .  \tag{3}
$$
The short estimate in the same proof gives the asymptotic lower bound $4\log(4/|z|)-160|z|/3-4\log A(|z|)$ near zero.

## 3. From (3) to (1)

On $|w|=r_0$ we have $|\psi(w)|\le r_0+r_0^2/(2(100-r_0^2))<0.024$. Also the maximum of $G_\Omega(w,0)$ there is $\log\coth(\pi r_0/(4h))$. To see this set $x+iy=\pi w/(4h)$ and use
$$
 |\tanh(x+iy)|^2=
 \frac{\cosh(2x)-\cos(2y)}{\cosh(2x)+\cos(2y)} .
$$
At fixed $x^2+y^2$ the ratio $\cosh(2x)/\cos(2y)$ increases with $y^2$, by $\tanh(2x)/x\le2\le\tan(2y)/y$ in this small disk. The minimum is on the real axis.

The rational inequality used in the [verifier](scripts/wilson_excitation_flow.py) is
$$
 \left(\frac{2.84}{0.024}\right)^{100}
   >\left(\frac1t+\frac t3\right)^{139},\qquad
 t=\frac{3(3.1415)^2}{22}r_0.
$$
Since $\pi>3.1415$ and $\coth t\le 1/t+t/3$, this implies $4\log(2.84/0.024)>5.56\max_{|w|=r_0}G_\Omega(w,0)$. For the hyperbolic inequality differentiate $(1+t^2/3)\sinh t-t\cosh t$. Its derivative is $t(t\cosh t-\sinh t)/3\ge0$. The lower bound on $\pi$ can be obtained from Machin's identity with alternating-series truncation as in the verifier.

Exhaust the strip by bounded regular domains $\Omega_j$ containing the closed inner disk and $X$. Set $D_j=\Omega_j\setminus\overline{B(0,r_0)}$. In $D_j$ the function $G_{\Omega_j}(\cdot,0)$ is harmonic. The boundary traces of $\Gamma\circ\psi-5.56G_{\Omega_j}(\cdot,0)$ are nonnegative by (3) on the inner circle and by spectral ordering on the outer boundary. Apply the [Riesz comparison](WILSON_FISHER_SPECTRUM.md#3-proof-of-1) to the difference. Its negative contribution at $X$ is bounded by $\int_{D_j} G_{D_j}(X,w)\,d\zeta(w)$. The argument uses the difference of the two subharmonic representatives, with exhaustion levels of integrable boundary traces. No choice of values at simultaneous poles changes the comparison. Increase the domains and use monotone convergence of Green functions. This proves (1), allowing infinite cost.

## 4. An independent disk excluding the loss measure

For spatial sides at least 52, the [lowest-site calculation](WILSON_LOWEST_SITE.md) also gives a simple dominant transfer eigenvalue throughout
$$
                   |z|\le0.590>11/(6\pi).
$$
At every point of this disk the gap between the two largest moduli is at least the corresponding Wilson rate of that calculation in negative log ratios. To see the coefficient comparison, first use the coarse bound $|R_l|\le1$ for all $l\ge1$. The recurrence
$$
 R_j(z)=\frac{z}{2(j+1)+z R_{j+1}(z)}
$$
gives $|R_{j+1}(z)|\le r/(2j+3)$ at $r=0.590$. For $b=0.610$, positivity gives $0<R_{j+1}(b)\le b/(2j+4)$. Thus
$$
 |R_j(z)|\le\frac r{2(j+1)-r^2/(2j+3)}
       \le\frac b{2(j+1)+b^2/(2j+4)}\le R_j(b)
$$
because $4(b-r)-rb^2/6-br^2/5=28259/30000000>0$. Take products to dominate all normalized absolute character coefficients simultaneously. In particular angular cancellations are unnecessary. The temporal and spatial scalar factors removed here are nonvanishing throughout this disk.

The spectral conclusion for **complex** weights needs a separate last step. The positive bounds still dominate every term of the absolute log expansion. At a fixed spatial torus, normalize every log cluster that misses a time slab by translating its first occupied slice to zero. Its projected interval has a definite span $l$, the number of crossed slabs. On periods $n>l$ the list of such terms per initial slice is independent of $n$, as in [the winding proof](WILSON_WAVE26C_AUDIT.md#5-temporal-wrapping-and-the-entire-finite-spatial-spectrum). Terms of span at least $l_0$ have absolute sum per time step at most $4|X_{\rm sp}|\mu e^{-g l_0}$, first on finite circles and then in the limit over cut intervals. This uses the same eight links per slab and weighted cluster estimate, including for clusters covering a whole circle.

Accordingly the convergent sum over finite cut intervals, plus the removed bulk term, defines a number $f$ with
$$
            \operatorname{Tr} T(z)^n=\exp(n f+O(n e^{-g n}))
$$
at fixed spatial torus for large integer $n$. For $A=e^{-f}T(z)$, the series $\sum_{n\ge n_0}(\operatorname{Tr} A^n-1)t^n$ is analytic for $|t|<e^g$. The trace-class spectral expansion near zero writes it as the sum of $(t\alpha)^{n_0}/(1-t\alpha)$ over nonzero eigenvalues $\alpha$ with algebraic multiplicity, minus $t^{n_0}/(1-t)$. The sum is locally normally convergent away from its poles since $\sum|\alpha|<\infty$. Thus the pole at one must cancel with a single eigenvalue 1, and there can be no other eigenvalue of modulus greater than $e^{-g}$. This gives the claimed simplicity and uniform bound. The leading ray stays neutral by continuity from zero and the center symmetry. A simple dominant nonzero eigenvalue has locally harmonic log modulus, so $\mu$ vanishes on the physical disk, or its inverse image in the $w$ coordinate. Hence $\zeta$ vanishes there as well.

For the heat kernel the same absolute comparison and complex trace argument work at $\Re(1/z)\ge1/0.822$ with $z\ne0$. Neither disk extends to arbitrarily large real Wilson coupling. The missing estimate in (2) remains an infrared problem.
