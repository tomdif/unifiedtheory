# Necessary rates for the local update criterion on bare Wilson boxes

28 December 2026 (New York) · Proof for review · [Slow test](WILSON_BARE_OVERLAP_TEST.md) · [Physical criterion](WILSON_LOCAL_CUBE_CRITERION.md) · [Checks](scripts/wilson_conditional_rate_tests.py)

## 1. Necessary estimate

Use the $n^4$ updates of [the slow test](WILSON_BARE_OVERLAP_TEST.md#1-one-mode-for-the-entire-window), with $F_i^-\subset U_i\subset F_i$, $L<w\le 2L$, $w/L\to c\in(1,2]$, $B=\sqrt b\le w-1$ and $m=(n-1)L+w\le B^{1+1/2000}$. The full periods exceed $400m$. The parameter $L$ counts fine lattice spacings. Let $K=\sum_i (1-P_{U_i})$, using the corresponding exact conditional updates of the ordinary four-dimensional $SU(2)$ Wilson law. Include all links of the union and all their plaquette neighbors in a collar region $\mathcal C$.

Suppose for a constant $\gamma>0$ that every real reading $|g|\le1$ of the region satisfies
$$
      \|Kg\|_2^2\ge\gamma\langle g,Kg\rangle-\epsilon_B,
                          \qquad 0\le\epsilon_B\longrightarrow0.        \tag{1}
$$
Then, for $\rho=c/(n-1+c)$ and $J(n,c)$ as in the slow test,
$$
       \boxed{\displaystyle \gamma\le
                  \rho^2 (n\rho)J(n,c)^3\le 16\rho^2 .}              \tag{2}
$$
This includes the starting-site and touching-site conventions. In (1) one can also use a varying rate, obtaining (2) for its upper limit by passage to subsequences and testing any smaller positive constant.

## 2. Why a variance test bounds a dissipation rate

As in [the exterior substitution](WILSON_LOCAL_CUBE_CRITERION.md#2-boundary-readings-and-two-updates), (1) holds for every bounded reading of the full configuration with the same bound. Indeed the union and the region off $\mathcal C$ are conditionally independent given the collar outside the union by the plaquette factorization. Generate the far exterior as a measurable function of this collar and an independent seed. With seed fixed, substitution commutes with every update since none changes this collar and each update law depends only on local links. Integrate (1) over the seed.

Take the real reading $f$ of the slow test. For $T>1$ fixed put $f_T=T\tanh(f/T)$, and $h_t=e^{-tK}f_T$ for $t\ge0$. We have
$$
 \begin{gathered}
       \|f-f_T\|_2\le C/T,\qquad
       \langle f_T,Kf_T\rangle\le\langle f,Kf\rangle ,\\
       |h_t|\le T,\qquad \|h_t\|_2\le\|f_T\|_2\le\|f\|_2 .
 \end{gathered}
$$
Use $|u-\tanh u|\le C u^2$ and the fourth moment bound for the first estimate. For the second use conditional independent copies and the one-Lipschitz property. The semigroup is Markov by its Poisson series in the uniform average of the projections.

Writing $e(t)=\langle h_t,Kh_t\rangle$, (1) gives
$$
    e'(t)=-2\|Kh_t\|_2^2\le -2\gamma e(t)+2T^2\epsilon_B,\qquad
        e(t)\le e^{-2\gamma t}e(0)+T^2\epsilon_B/\gamma .
$$
Also
$$
 \begin{aligned}
       \|f_T\|_2^2-\langle f_T,h_t\rangle
          &=\int_0^t e(s/2)\,ds\\
          &\le e(0)/\gamma+tT^2\epsilon_B/\gamma .
 \end{aligned}                                                       \tag{3}
$$

By the [inner comparison (2)](WILSON_CONDITIONAL_BLOCK_COMPARISON.md#5-consequences-and-a-change-of-convention),
$$
    V_{F^-}(h_t)\le C_{n,c}\, e(t)+T^2 O(B^{-\infty}).
$$
Consequently
$$
    |\langle f_T,h_t\rangle|
         \le\|f\|_2\left(\sqrt{V_{F^-}(h_t)}+\|P_{F^-} f_T\|_2\right),
      \qquad \|P_{F^-} f_T\|_2\le o(1)+C/T .
$$
Apply these estimates to (3). First let $B\to\infty$ with $T,t$ fixed, bounding the upper limit of $e(0)$ by the right side of (2). The remaining square root term costs $O_{n,c}(e^{-\gamma t})$. Then let $t\to\infty$ and finally $T\to\infty$. Since $\|f\|_2\to1$, this gives (2). The inner comparison is needed here because (1) alone allows nonvanishing variance at positive rates tending to zero.

## 3. What the bound excludes

For $c=3/2$ the coarse bound $16\rho^2$ in (2) is already strictly below the [sufficient threshold $\Gamma_n(0)$](WILSON_BOX_MULTIPLIERS.md#3-the-numerical-certificates) at every tabulated $n$. For $n=32$ one has
$$
 \begin{aligned}
        16\rho^2 &=144/4225<0.03409,\\
        \rho^2(n\rho)J(32,3/2)^3 &<0.010618,\\
                   \Gamma_{32}(0)&>0.062415 .
 \end{aligned}
$$
Even maximizing $16\rho^2$ over $c\le2$ gives $64/1089<0.05877$ at this $n$. The comparison with the exact rational thresholds and the sine integral are [checked separately](scripts/wilson_conditional_rate_tests.py). For the integral, summing the geometric progression with midpoints $(j+c/2)/(n-1+c)$ gives, with $s=\pi/(n-1+c)$,
$$
       J(n,c)=n\rho+
           \frac{\sin(cs)\sin((c-1)s)}{\pi\sin s}.
$$

These are obstructions to meeting the specified sufficient bounds **at polynomial bare sizes**. In [the mass implication](WILSON_LOCAL_CUBE_CRITERION.md), the spacing is fixed in physical units and its size in lattice spacings grows with the refinement. The hypotheses here do not extend to that scale on an exponentially refining trajectory. In particular there is no negative conclusion about a physical mass or about the validity of the local test at a fixed physical spacing. The estimate shows why interchanging the two size regimes requires a new argument.

