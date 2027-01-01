# Recovering the invariant-mass measure from scalar correlations

29 December 2026 · Proof for review · [Scalar rigidity](WILSON_SCALAR_CLOCK_RIGIDITY.md) · [Wilson scale application](WILSON_POINT_MASS_PROFILE.md)

## 1. Inversion at a finite energy

Use the normalization $d\nu=d\zeta(m)d^3p/E$ from [the scalar result (2)](WILSON_SCALAR_CLOCK_RIGIDITY.md#1-result), removing the possible atom of energy zero. Write $\rho$ for the continuous energy density. Let $Z$ be the pushforward of $\zeta$ under $m\mapsto m^2$. Define for $x>0$
$$
             h(x)=\frac{\rho(\sqrt x)}{4\pi\sqrt x},\qquad
           B(x)=\frac2\pi\int_0^x\frac{h(v)}{\sqrt{x-v}}\,dv .
$$
Then
$$
 \boxed{\displaystyle
      B(x)=\int (x-y)_+\,dZ(y),\qquad
      B'_-(x)=\zeta([0,\sqrt x)),\quad B'_+(x)=\zeta([0,\sqrt x]).} \tag{1}
$$
In particular any point mass at the positive invariant mass $\sqrt x$ gives a jump in the one-sided derivatives. By (4) of the first link $h(v)=\int\sqrt{(v-y)_+}\,dZ(y)$. Apply Tonelli. The remaining integral is $(x-y)\int_0^1\sqrt{u/(1-u)}\,du=(x-y)\pi/2$ for $y<x$. The derivative identities follow by one-sided difference quotients and local finiteness. At zero the right derivative is $\zeta(\{0\})$ with $B(0)=0$.

For $0<\sigma<1$ and $M>0$ one has
$$
        \zeta([0,\sigma M])\le
                \frac{\rho(M)}{4\pi M^2\sqrt{1-\sigma^2}},
        \qquad
           \rho(M)\le4\pi M^2\zeta([0,M)).
$$
Thus $\rho(M)=0$ is exactly the required support exclusion below $M$ for this scalar measure. These inequalities also explain why a small positive density need not exclude very light states.

## 2. Extracting a zero-mass pole and the lower edge from position space

With the zero-energy constant removed write $C_+(r)$ for the radial two-point function. Formula (3) of the first link and the change $u=r^2/(4v)$ give
$$
    \boxed{\displaystyle
       \frac{r^2 C_+(r)}{4\pi}
         =\int k(rm)\,d\zeta(m),\qquad
          k(s)=\int_0^\infty e^{-u-s^2/(4u)}\,du .}                 \tag{2}
$$
The function $k$ decreases strictly from one to zero. The right side is completely monotone as a function of $r^2$ by its positive exponential representation. Monotonicity and domination at any fixed $r>0$ give
$$
        \lim_{r\to\infty}\frac{r^2 C_+(r)}{4\pi}=\zeta(\{0\}),
        \qquad
        \zeta([0,1/r])\le\frac{r^2 C_+(r)}{4\pi k(1)}.
$$
A nonzero massless pole in this formula lives at positive energies $E=|p|$. It is distinct from a constant in position space.

If $\zeta\ne0$ and $m_*=\min\operatorname{supp}\zeta$, the lower edge formula is
$$
               m_*=\lim_{r\to\infty} -r^{-1}\log C_+(r).
$$
For $r>r_0>0$ bound the Laplace integral from above by $e^{-(r-r_0)m_*} C_+(r_0)$ and from below by a positive constant times $e^{-r(m_*+\delta)}$ using (4) of the first link. Let $\delta\downarrow0$. A zero value of the pole test alone gives no conclusion on strict positivity here.

## 3. A normalized comparison at two physical distances

For $0<r<R$ the quotient $k(Rm)/k(rm)$ is strictly decreasing in $m\ge0$. Here is a direct proof. For $s>0$ change variables in (2) by $u=se^w/2$ to get $k(s)=sK_1(s)$ in the [integral normalization](WILSON_SCALAR_CLOCK_HARMONICS.md#2-decay-selects-one-solution-of-each-radial-equation). Differentiating (2) gives $k'(s)=-sK_0(s)$. Thus
$$
        -\frac{d\log k(s)}{d\log s}=s\frac{K_0(s)}{K_1(s)} .
$$
The reciprocal ratio $K_1/K_0$ is the expectation of $\cosh w$ under density proportional to $\exp(-s\cosh w)$ on $w\ge0$. Its derivative is minus the variance, so the right side in the display is strictly increasing. Taking the difference of logarithmic derivatives proves the comparison, also at zero by continuity.

For any $M>0$, write
$$
   A=\frac{R^2 C_+(R)}{r^2 C_+(r)},\qquad
   q=\frac{k(RM)}{k(rM)},\qquad
   w=\frac{\int_{[0,M)} k(rm)d\zeta(m)}{\int k(rm)d\zeta(m)} .
$$
For a nonzero scalar measure,
$$
              \max\{0,(A-q)/(1-q)\}\le w\le\min\{1,A/q\}.          \tag{3}
$$
Indeed $A$ is the weighted average of the quotient with values in $[q,1]$ below $M$ and at most $q$ at higher masses. For instance $A>q$ certifies some positive weight below $M$. The converse fails for a single such comparison, since one can mix a very small amount of that weight with larger masses. If $A\le q$ for a fixed $r$ and arbitrarily large $R$, the lower edge formula and $\lim_{s\to\infty}s^{-1}\log k(s)=-1$ give $m_*\ge M$. The latter limit follows by bounding the exponent $u+s^2/(4u)$ near its minimum at $s/2$ from above for a lower bound on $k$, and by $\eta u+\sqrt{1-\eta}\,s$ from below for an upper bound, then sending $\eta\downarrow0$.

