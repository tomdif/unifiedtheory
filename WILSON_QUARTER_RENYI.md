# Recovering shorter thermal traces from likelihoods on a single cube

27 December 2026 (New York) · Proof for review · [Shannon bound](WILSON_QUARTER_ENTROPY.md) · [A four-cut second-moment criterion](WILSON_QUARTER_CLOCK.md) · [Existing purity criterion](WILSON_ENTROPY_SEED.md)

## 1. Statement and special cases

Use a periodic transfer of length $s$, split into $r$ equal steps with $r$ even, $r\ge4$, as in [the four-cut proof](WILSON_QUARTER_ENTROPY.md#1-an-inequality-at-a-single-period). Use the true law $W$ of the $r$ cuts. Let $U$ be the product of the $r/2$ consecutive disjoint **pair** marginals. Put
$$
 D_\alpha=\frac1{\alpha-1}\log\int(dW/dU)^\alpha dU,\qquad
 H_\beta(p)=\frac{\log\sum_i p_i^\beta}{1-\beta},\qquad
 p_i=q_i^s/z(s),\quad z(v)=\operatorname{Tr} Q^v .
$$
Here $Q$ is in Perron units. The definition of $D_\alpha$ keeps the actual pair marginals fixed. At a finite mesh the time powers of $Q$ in traces can be taken spectrally. For every $\alpha>1$,
$$
 \boxed{\displaystyle
       (r/2-1)H_\beta(p)\le D_\alpha,\qquad
       \beta=\frac{\alpha}{1+(r/2)(\alpha-1)}.}                    \tag{1}
$$
This supplies **upper** estimates of normalized traces at earlier times from the original circle, since $(1-\beta)H_\beta=\log z(\beta s)-\beta\log z(s)$. Here are three implications, writing $Y=\log z$.

| Number of cuts | Measured order | Bound |
|----:|----:|:---|
| 4 | 2 | $\tfrac32 Y(2s/3)-Y(s)\le D_2/2$ |
| 6 | 2 | $2Y(s/2)-Y(s)\le D_2/2$ |
| 4 | 3 | $2Y(s/2)-Y(s)\le D_3$ |

The last row uses the additional argument in §3. At order 2, $D_2=\log(1+\chi^2(W\Vert U))$. The second and third rows thus test exactly the half-time purity used in [the earlier propagation proof](WILSON_ENTROPY_SEED.md#1-results), by upper bounds on its negative logarithm. The comparisons use the same actual bare parameter. The likelihood estimates themselves are open.

## 2. A cycle bound and one interpolation

Use the one-cut reference $\pi$. Write $a$ for the kernel of $A=Q^{s/r}/z(s)^{1/r}$ and $\phi$ for the density of one pair under $U$. In fact (1) holds with **any** common strictly positive continuous symmetric probability density $\phi$ on two cuts in the product reference, using that same product for $U$. Write $U'$ for the product using instead the other perfect matching of consecutive pairs, and $w,u_0,u_1$ for the densities of $W,U,U'$ against $\pi^{\otimes r}$.

Put $h=\alpha-1>0$. For $-1\le\Re z\le h$, let $B_z$ have kernel
$$
                  a(x,y)\left(\frac{a(x,y)}{\sqrt{\phi(x,y)}}\right)^z .
$$
At real part $-1$ its Hilbert–Schmidt norm is one. At real part $h$ the absolute cycle estimate and Cauchy–Schwarz give
$$
 \begin{aligned}
   \|B_{h+it}\|_{S^r}^r
    &\le \operatorname{Tr}B_h^r
       =\int w^{1+h}(u_0 u_1)^{-h/2}\,d\pi^{\otimes r}\\
    &\le\left(\int w^{1+h}u_0^{-h}\int w^{1+h}u_1^{-h}\right)^{1/2}
       = e^{h D_\alpha}.
 \end{aligned}                                                     \tag{2}
$$
The last step is rotation of the same measured circle. The cycle estimate again uses even $r$ and the integral for the trace of $(B^* B)^{r/2}$. It does not require positivity in spectral order of $B_h$.

For clarity, set $q=r\beta>2$. Then $1/q$ is the value at zero of the affine function taking $1/2$ at $-1$ and $1/r$ at $h$. Let $\kappa$ be one minus that function. With $V=A^q/\operatorname{Tr} A^q$ apply the strip principle to
$$
                     F(z)=\operatorname{Tr} B_z V^{\kappa(z)} .
$$
The reference $V$ has trace one. At the two boundary lines the spectral powers have the dual Schatten norms one, so the bounds on $F$ are 1 and $e^{hD_\alpha/r}$ respectively. The functions are analytic inside and bounded on the closed strip by the same Hilbert–Schmidt truncations as in [the entropy proof](WILSON_QUARTER_ENTROPY.md#2-interpolation-on-one-edge-of-the-circle). Apply the strip principle after dividing out $\exp((1+z)hD_\alpha/(r(1+h)))$. Since $\kappa(0)=1-1/q$, this gives
$$
      (\operatorname{Tr} A^q)^{1/q}=F(0)
                             \le e^{hD_\alpha/(r(1+h))}.
$$
Taking logarithms gives (1), since $\operatorname{Tr} A^q=\sum p_i^\beta$ and $(1-\beta)(1+h)/(\beta h)=r/2-1$. At $\alpha\downarrow1$ the resulting estimate is the Shannon bound.

## 3. The half-time trace from four cuts at order three

Now take $r=4$ and the actual pair law $\phi=a c$, where $c$ is the kernel of $A^3$. At $h=2$ the kernel in (2) is $a^2/c$. Consequently
$$
       \operatorname{Tr} A^2
          =\operatorname{Tr} B_2 A^3
          \le\|B_2\|_{S^4}\|A^3\|_{S^{4/3}}\le e^{D_3/2}.
$$
Here $\operatorname{Tr} A^2=z(s/2)/\sqrt{z(s)}$, proving the third row. This last argument uses the actual pair law even though (1) allows a different product reference.

## 4. A one-size criterion

For a cube of side $s$ ticks with $r\mid s$ define $\rho=dW/dU$. The following are **alternative sufficient tests** on the entire cut laws:
$$
 \begin{array}{rl}
 r=6:\quad &\displaystyle\int(\rho-1)^2\,dU \le .139 ,\\[2pt]
 r=4:\quad &\displaystyle\int\rho^3\,dU\le1.139 .
 \end{array}                                                       \tag{3}
$$
Both give $2Y(s/2)-Y(s)\le\tfrac12\log(1.139)<-\log(.9369)$ since $1.139\cdot.9369^2<1$. Thus at sufficiently large $s$ [the purity implication](WILSON_ENTROPY_SEED.md#1-results) gives a gap of at least $1/(30s)$ per tick on every spatial cube of side $l\ge s$. The physical interpretation with $s/D\to P$ uses the common-coefficient and selected reconstruction hypotheses of [the one-cube argument](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion). Under these assumptions the selected rate is at least $1/(30P)$ if one test holds at this fixed physical size on all the required fine reference tunings. The [four-cut second-moment version](WILSON_QUARTER_CLOCK.md) uses only order two with a smaller threshold.

The moment controls arise here as possible inputs. In particular the [stretched exponential estimate](WILSON_THERMAL_LOG_TAILS.md) is for the **logarithm** of the density and does not prove either likelihood moment in (3).
