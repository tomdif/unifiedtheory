# A single four-cut test for the physical mass

27 December 2026 (New York) · Conditional proof for review · [Velocity bound](WILSON_CUT_VELOCITY.md) · [Translation and stopping](WILSON_CLOCK_TRANSPORT.md) · [Three probabilities](WILSON_THREE_PROBABILITIES.md) · [Alternative without an error rate](WILSON_SHARP_TIME_RATE.md)

## 1. The one estimate still required

Use the original periodic Wilson cubes of side $s=P D$ ticks. Assume the one-reference pressure bound A6 in the form
$$
                1+\log\operatorname{Tr}K^{\lfloor bD\rfloor}
                            \le C_b(1+P^3)                          \tag{1}
$$
for some fixed $b\ge1$, at the actual bare coefficients, on the same family as the local and selected construction of [the three-probability implication](WILSON_THREE_PROBABILITIES.md#1-statement). Here $K$ is the ordinary transfer in Perron units. Use those reconstruction hypotheses and the finite Wilson transfer identities. No auxiliary effective action, conditional posterior or analytic cell continuation is needed in the proof below.

Fix one integer $\ell\ge256 b$. On each actual cube read only the complete spatial cuts at the **four physical times** $0,\ell,2\ell,3\ell$. Call the two end cuts $I$ and the two inner cuts $X,Y$ in that order. For $0<\rho<1/2$ let
$$
    \epsilon(P,D)=
       \sup_{|A(X,I)|\le1}
       \big[(1-\rho^2)\mathbb E\operatorname{Var}(A\mid I)
                         -\mathbb E\operatorname{Var}(A\mid Y,I)\big] .
$$
All tests are real. The absolute allowance includes possible exceptional end fields and rare decisions. The quantity is nonnegative by the zero test. Its value for the reversed four cuts is the same by reflection.

Our sufficient **open Wilson estimate** is that for one such $\rho,\ell$,
$$
          \boxed{\displaystyle
              \limsup_{P\to\infty} P^3\log^2(2P)\,
                    \limsup_{D\to\infty}\epsilon(P,D)=0 .}         \tag{2}
$$
This is a single geometry for each period and mesh. No additional test at any longer bridge or uniformity over arbitrary pinned fields is required. Under (2) the selected mass above zero satisfies
$$
            \boxed{\displaystyle
             m\ge \frac1\ell\log\frac{1+\sqrt{1-4\rho^2}}{2\rho}.} \tag{3}
$$
For example take $\rho=2/5$. The proposed lower bound is $(\log2)/\ell$ if $21/25$ of the error given the two end cuts survives revealing the second inner cut, up to the allowance in (2).

The other [four-cut route](WILSON_SHARP_TIME_RATE.md) allows the error to tend to zero arbitrarily slowly. It uses additional qualitative agreement estimates and an exterior comparison. Here the inverse-volume rate with a logarithm allows a translation estimate to replace both of those steps. Neither hypothesis is shown for the refining Wilson law.

## 2. Movement against the residual of the updates

Use any bounded real positive-time fine reading $|F|\le1$ supported in a fixed open box with time interval compactly contained in $(\ell/4,\ell/3)$. Fix $n\ge1$ and put $G=\tau_{n\ell}(F-\tau_1 F)$. For all sufficiently large $P$, use a consecutive subgrid of complete cuts at spacing $\ell$ including the cuts of indices $-1,0,n,n+1$. Use an interval of $m+2$ grid cuts and position $-1,0$ centrally, for instance at distances at least $\lfloor m/3\rfloor$ from both extreme interior sites. Put
$$
         f=\mathbb E[\Theta F\mid\mathcal X],\qquad
         g=\mathbb E[G\mid\mathcal X].
$$
By Wilson factorization $f$ uses only $-1,0$, and $g$ only $n,n+1$, with $|f|\le1,\ |g|\le2$. The two arc interiors are independent given the grid, so
$$
          C_F(n\ell)-C_F(n\ell+1)=\langle f,g\rangle .
$$
Here $C_F(t)=\mathbb E[(\Theta F)\tau_t F]$ at physical delay $t$.

Use $r=(1-\sqrt{1-4\rho^2})/(2\rho)$, $\kappa=1-2\rho$. Choose
$$
          m=\lceil A\log(2P)\rceil,\qquad
          T=\lceil A m\log(2P)\rceil
$$
with $A$ large enough in terms of $\rho$ that $e^{-\kappa T/m}$ and $r^{\lfloor m/3\rfloor}$ are $O(P^{-3})$. This grid fits in half the time period, and $n$ is fixed before increasing $P$. Take $h=\mathcal P^T f$ from [the stopped path calculation](WILSON_CLOCK_TRANSPORT.md#2-a-stopped-interval-of-updates). That argument uses only four consecutive observed cuts for each interior update comparison. By (2) there and the path inverse,
$$
 \begin{aligned}
    |\langle f-h,g\rangle|
        &\le \frac{8 r^n}{\sqrt{1-4\rho^2}}
                                     + C_\rho\log(2P)\sqrt{\epsilon(P,D)},\\
    \sum_i u_i(h)&\le C_\rho
              \big(P^{-3}+\log(2P)\sqrt{\epsilon(P,D)}\big).
 \end{aligned}                                                    \tag{4}
$$
The sum in the second line includes both endpoint errors. It does not assert that $h$ has small variance.

Since $h$ is a function of the grid, $\langle h,g\rangle=\mathbb E[h G]$. Apply [the translation inequality (1)](WILSON_CLOCK_TRANSPORT.md#1-translation-inequality) to $\tau_{n\ell} F$. From (1) and (4),
$$
      |\langle h,g\rangle|\le
          C_{\rho,b} P^{3/2}\big(P^{-3}+\log(2P)\sqrt{\epsilon(P,D)}\big)
                                                         +o_D(1).
$$
The mesh limit at each fixed $P$ is essential here. By (2) this term vanishes in ordered upper limit, giving
$$
   \overline{\lim}\, |C_F(n\ell)-C_F(n\ell+1)|
                                \le 8 r^n/\sqrt{1-4\rho^2}.        \tag{5}
$$
The bound holds for every fixed $n$ and also for tests varying with the mesh and period. All constants on the right of (5) are independent of $n$.

## 3. Restriction to one open box is sufficient

On any sequence realizing an ordered limit extract the positive measures of the fine reflected transfer pairings for $F$, in the variable $x=e^{-E}$ for signed energy differences. As in [the difference argument](WILSON_LOCAL_TO_SELECTED.md#2-a-difference-test-that-tolerates-stationary-weight), all moments pass along a further extraction by the eventual bounds on the next moment. The limit $\mu$ has mass at most one and support in $[0,1]$ by boundedness of all its moments. Thus (5) gives
$$
                        \int x^{n\ell}(1-x)\,d\mu(x)\le C_\rho r^n .
$$
It follows that $\mu((q,1))=0$ for $q=r^{1/\ell}$. This step first removes possible negative signed energies in the limit. We have not discarded a negative contribution to a finite-mesh difference.

For $F$ a real event of the indicated open box,
$$
        C_F(1)-C_F(2)-q(C_F(0)-C_F(1))
                    \longrightarrow\int (1-x)(x-q)\,d\mu(x)\le0
$$
on that extraction. Therefore the ordered upper limit of the supremum of the left side is zero, since a violating sequence would admit the same argument and the empty event gives equality. This is exactly [the three-probability test at $t=0$](WILSON_THREE_PROBABILITIES.md). Its approximation and continuation to the selected fields gives (3).

