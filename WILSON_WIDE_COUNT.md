# High-energy state counts and subpolynomial rank at fixed physical size

25 December 2026 AST · Conditional proof for review · [Hot trace](WILSON_WIDE_TRACE.md) · [Earlier bare count](WILSON_THERMAL_COUNT.md) · [Scale convention](WILSON_TERMINAL_SIGNAL.md) · [Finite scalar deductions](UnifiedTheory/Audit/WilsonWideTrace.lean)

## 1. The count

Assume the analytical inputs and the prescription in [the hot trace proof](WILSON_WIDE_TRACE.md). Eigenvalues of the ordinary Wilson transfer on a periodic spatial cube of integer side $L$, divided by the largest, are $e^{-E_i}$, $E_i\ge0$. Count with multiplicity. Write $a=\pi^2/15$, $b=b_k\to\infty$, $H_b=\tfrac32\log b+\log\log b$, and let
$$
           s/2^k\asymp b^\omega,\qquad r=L/s\to\infty .
$$
Then for each fixed $x>0$,
$$
 \boxed{\displaystyle
    \log\#\{i:s E_i\le x r^3\}=H_b+
              \left[4(a x^3/27)^{1/4}+o(1)\right]r^3 .}             \tag{1}
$$
This holds also in the neutral electric sector. No fixed cutoff on $r$ as a function of $b$ is required. At very small spatial sizes the common $H_b$ matters.

For the neutral version, the projector is the average over the eight spatial center operations. Each thermal trace with a center operation at integer time is nonnegative by the integral kernel, and the identity operation gives the full trace. Thus the log cost is at most $\log 8$. Taking $\tau>0$ fixed, apply the hot trace result at clock $\tau s$, with unchanged $k,b$. For real clocks squeeze between neighboring integers by monotonicity of the trace in Perron units. The result in either sector is
$$
                 \log z_L(\tau s)=H_b+a\tau^{-3}r^3+o(r^3).          \tag{2}
$$
For a thermal state with probabilities proportional to $e^{-\tau s E_i}$ the scaled log moment generating function of $s E_i/r^3$ at argument $t r^3$ tends to $a[(\tau-t)^{-3}-\tau^{-3}]$ for $t<\tau$. In particular $H_b$ cancels before dividing by $r^3$. Markov bounds at small positive and negative $t$ give exponentially small tails outside every fixed open neighborhood of $3a/\tau^4$. This also gives convergence of the rescaled mean by uniform exponential tails.

The counting upper bound uses $e^{\tau x r^3}z_L(\tau s)$, optimized at $\tau=(3a/x)^{1/4}$. For the lower bound tilt at $\tau$ putting the expected scaled energy strictly below $x$. In an interval of radius $\epsilon$ about $3a/\tau^4$ contained below $x$, there are at least
$$
          (1-o(1))z_L(\tau s)\exp[\tau(3a/\tau^4-\epsilon)r^3]
$$
states. Let $\epsilon$ decrease to zero and increase the center to $x$. This proves (1).

## 2. Fluctuation size

For the full transfer and $r\to\infty$ with $r\le C b^\delta$ as in [the finite-part calculation](WILSON_HOT_CONSTANT.md), under the ordinary thermal probability at time $s$,
$$
           \frac{s E_i-3a r^3}{\sqrt{12a r^3}}
                       \ \Longrightarrow\ \mathcal N(0,1).          \tag{3}
$$
Indeed take $\tau=1-t/\sqrt{12a r^3}$ for fixed real $t$. In this range (1) of the finite-part proof and (10) of the hot trace proof give
$$
 \log z_L(\tau s)-\log z_L(s)
       =a r^3(\tau^{-3}-1)+\tfrac32\log \tau+o(1).
$$
Indeed the extra log of the bracket in the finite-part formula changes by $o(1)$ since $\log(b/r^3)$ stays comparable to $\log b$. Rounding costs $O((1+r^3)/s)=o(1)$ in the shape terms. The log moment of the centered variable tends to $t^2/2$. Convergence of the moment generating functions around zero proves (3), including convergence of the polynomial moments by exponential tails. A bounded multiplicative trace loss alone would not imply this fluctuation result for a sector.

## 3. Arbitrarily fine cutoffs at fixed physical size

Use the decreasing compensated prescription of [the calibration proof](WILSON_TERMINAL_CALIBRATION.md#3-comparing-bare-coefficients), $D=2^j$ at a fixed large stopping threshold. Let $B\to\infty$, and fix $0<l_0\le L/D\le l_1<\infty$. Write $u$ for a dimensionless energy threshold, $N_L(u)=\#\{i:L E_i\le u\}$. Uniformly for $u\to\infty$ with $L u^{-1/4}\ge B^\omega$,
$$
          \boxed{\displaystyle
           \log N_L(u)\sim 4(a/27)^{1/4}u^{3/4}.}                    \tag{4}
$$
Again this holds also in the neutral sector. Unlike an asymptotic in the number of states at fixed mesh, the fine coefficient can grow arbitrarily fast compared with $u$.

To see this, take $s=L u^{-1/4}$ and use the largest $k\le j$ for which $2^k b_k^\omega\le s$. This includes $k=0$ and eventually excludes $j$. Step ratios are bounded and $j-k\to\infty$. Since $b_k=\Theta(1+j-k)$ by the compensated decrease and bounded change of parameter,
$$
      j-k=\log_2(D/s)+\omega\log_2 b_k+O(1),\qquad b_k=\Theta(\log u).
$$
It follows that $H_b=o(u^{3/4})$, $r^3=u^{3/4}$. Now use (1) with $x=1$.

There is also a mesh-independent bound on $\log z_L(t)$ for each $t/L\ge\epsilon>0$. A concise contradiction proof uses the uniformity just obtained. If it diverged on a sequence, choose $u$ increasing so slowly that $u^{3/4}=o(\log z_L(t))$ there, while $L u^{-1/4}\ge B^\omega$. But $s=L u^{-1/4}<t$ eventually, and (2) bounds $\log z_L(t)$ by $O(u^{3/4})$. This works uniformly on compact ranges of $L/D$. It does not use a bound on the physical gap.

In particular after any refinement with $L/D$ in that compact range one can take a subsequence on which the ordered $L E_i$ converge in $[0,\infty]$ and the normalized heat traces converge at every positive fixed aspect. Indeed $\log z_L(t/2)$ uniformly bounded controls high-energy tails at $t$. The limiting list has finite multiplicities, and every fixed index is finite by the uniform divergence of the counts in (4). The limit has the same counting asymptotic by choosing continuity points bracketing each threshold, or by a diagonal contradiction using (4). This does not identify a unique vacuum, the continuum fields or one common limiting list for all extractions.

## 4. A useful rank bound

Keep $L/D$ in the same compact range, $n=L/2$ an integer, and fix $C>0$, $0\le\eta<1/3$. If $P$ retains just eigenvalues
$$
                 e^{-E_i}\ge \rho=\exp[-C(\log n)^{1+\eta}/n],
$$
then
$$
 \log\operatorname{rank}P\sim
           4(a/27)^{1/4}(2C)^{3/4}(\log n)^{3(1+\eta)/4}=o(\log n). \tag{5}
$$
At the same time $\rho^{\lfloor n/(4(\log n)^\eta)\rfloor}=n^{-C/4+o(1)}$. These two facts allow approximation of derivatives of long thermal traces by a subpolynomial number of states with insertions at shorter separations. A large rank at low energies is compatible with (5). It remains necessary to decide the energy and response of the lowest states.
