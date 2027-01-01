# A normalized susceptibility test with a unit threshold

25 December 2026 AST · Conditional proof for review · [Short-distance trace](WILSON_SYM27_REFINED_TRACE.md) · [Earlier first derivative](WILSON_PURITY_RESPONSE.md) · [Continuous readings](WILSON_TERMINAL_NET.md)

## 1. The observable

Take the ordinary periodic four-dimensional $SU(2)$ Wilson measure at bare coefficient $\beta$. Use the **same** $\beta$ on the two shapes $(n,2n,2n,2n)$ and $(2n)^4$. For $t=n,2n$ write $S_t$ for the sum of real quaternion parts of all plaquettes on the shape of time $t$. Write $Z_t(\beta)$ for its integral with weight $e^{\beta S_t}$. Set
$$
 R(\beta)=2\log Z_n(\beta)-\log Z_{2n}(\beta),\qquad
 D_1=2\mathbb E S_n-\mathbb E S_{2n},\qquad
 D_2=2\operatorname{Var} S_n-\operatorname{Var}S_{2n}.
$$
The two **total** action variances are extensive. There is no division by volume here. We have $R\ge0$ by the positive transfer trace and $R'=D_1$, $R''=D_2$ by bounded differentiation. Any common scalar per site cancels from $R$, including in its derivatives.

Let $A(v)$ be the positive number in [the short-distance trace formula](WILSON_SYM27_REFINED_TRACE.md#1-statement), and define
$$
 \begin{split}
     C_0&=2\log A(1/2)-\log A(1),\qquad a=2/3,\\
     F(x)&=\frac{\exp[a(x-C_0)]}{(1+a x)^a},\qquad
     u(x)=a-\frac{a^2}{1+a x},\qquad v(x)=\frac{a^3}{(1+a x)^2},\\
     G(x)&=F(x)+\lambda\log(1-e^{-x}),\qquad Y_n(\beta)=G(R(\beta)),\\
     \mathcal C_n(\beta)&=
          F(R)\big[u(R)D_2+(u(R)^2+v(R))D_1^2\big]
          +\frac{\lambda}{e^R-1}
                  \left[D_2-\frac{D_1^2}{1-e^{-R}}\right].
 \end{split}                                                        \tag{1}
$$
Fix any $\lambda>0$. The function $G$ is strictly increasing on $x>0$ and $\mathcal C_n=Y_n''$ exactly. At finite $\beta>0$ the transfer has at least two positive eigenvalues (its temporal convolution has all positive character coefficients on invariant functions), hence $R>0$. The log term tending to $-\infty$ at zero is essential. With $F$ alone the left side of (2) would be forced to reach $1-o(1)$ even in a massive theory by the lower bound $F\ge0$. We will need no differentiation of an asymptotic expansion. The normalization turns a growing term proportional to $\log b$ and its $\log\log b$ correction into a leading term of slope one in a weak terminal coefficient $b$.

Use the compensated prescription (3) of [the calibration bound](WILSON_TERMINAL_CALIBRATION.md#3-comparing-bare-coefficients) with the stopping scale $D(B)=2^j$ at a large fixed threshold. Assume that prescription and the short-distance trace result including its analytic hypotheses. In particular the uniform marked and last-step bounds in those hypotheses are not independently verified here.

## 2. From a curvature measurement to a uniform gap

The parameter $A$ below is a large real number, distinct from the function $A(v)$. Use any sufficiently small fixed $\omega>0$ from the short-distance trace result with $\omega<1$. Put
$$
 \kappa=\frac{11\log2}{3\pi^2},\qquad
 h=\lceil\omega\log_2 A\rceil,\qquad q=\lceil A^2/\kappa\rceil,\qquad
 k=j+q,\qquad 2n=2^{k+h}.
$$
Let $X$ and $Z$ be the unique bare coefficients on the large branch giving $b_k(X)=A$, $b_k(Z)=2A$. They depend on $B$ only through $j$. For large $A$ one has $B<X<Z$. On $[B,Z]$ put
$$
  W(\beta)=
  \begin{cases}
     (\beta-B)/(X-B),&B\le\beta\le X,\\
     (Z-\beta)/(Z-X),&X\le\beta\le Z .
  \end{cases}
$$
For $\varepsilon>0$ fixed, for all sufficiently large fixed $A$ and all sufficiently large $B$,
$$
 \boxed{\displaystyle
    \int_B^Z W(\beta)[\mathcal C_n(\beta)]_+\,d\beta
             \le 1-\varepsilon
       \quad\Longrightarrow\quad
               \gamma_B(M)\ge\frac1n
                         \quad(M\ge2n).}                         \tag{2}
$$
Here $\gamma$ is the log gap per tick on the ordinary spatial cube, including all sectors. The coefficient on the right is the lower endpoint **itself**. We may omit the weight for a stronger test. The large size factor $2n/D(B)=2^{q+h}$ is fixed with respect to $B$. One can replace $q$ by any function of $A$ such that $q/A\to\infty$. The actual dynamical inequality on the left remains open.

To check (2), for either inverse coefficient the earlier steps stay in the large range by the compensated decrease. The composition to $k$ has derivative $1+O(1/A)$ between $X,Z$, since $\sum_{l\ge0}(A+c l-C)^{-2}=O(1/A)$ in the derivative product. Thus
$$
       Z-X=A+O(1),\qquad X-B\asymp A+q .
$$
For the second comparison, at step $j$ the $X$ trajectory has compensated parameter between $A+\kappa q/2-O(1)$ and $A+2\kappa q+O(1)$, while the $B$ trajectory is in the fixed stopping window. Comparing back to the initial coefficients uses upper and lower derivative bounds uniform up to $j$ on the intervening interval. This does not continue the weak-coupling recursion below its domain for the original $B$.

At either $X$ or $Z$ the terminal spatial side is $2^h$ and satisfies (1) of [the short-distance trace proof](WILSON_SYM27_REFINED_TRACE.md). Indeed $A^\omega\le2^h\le2A^\omega$, within the allowed factors for both $A$ and $2A$. Its equation (3) at $L=1/2$, power two gives
$$
      R=\tfrac32\log b+\log\log b+C_0+O(1/\log b)
                           \qquad(b=A,2A).
$$
Plugging this directly into (1) gives
$$
  Y_n(X)=A(1+o_A(1)),\quad Y_n(Z)=2A(1+o_A(1)),\quad
  s:=\frac{Y_n(Z)-Y_n(X)}{Z-X}=1+o_A(1),                             \tag{3}
$$
with errors uniform in $j$. In fact they are $O((1+\log\log A)/\log A)$ in the relative values and the slope.

A real integration by parts gives
$$
               s-\frac{Y_n(X)-Y_n(B)}{X-B}
                         =\int_B^Z W(\beta)\mathcal C_n(\beta)\,d\beta. \tag{4}
$$
For any $g>0$, if $R(B)>g$ the right side is strictly greater than
$$
            s-\frac{Y_n(X)-G(g)}{X-B}=1+o_A(1).                     \tag{5}
$$
Take $g=-\log(0.995)$. The hypothesis of (2) contradicts (5) for large enough $A$. Hence the [finite purity bound at 0.995](WILSON_FINITE_ENTROPY.md#1-statement) gives the gap, including the stated quantifiers on $M$. This calculation would still work at a smaller fixed positive $g$ if desired. The singularity of $G$ allows the numerator $Y_n(X)-Y_n(B)$ to be of order $q$ or much larger for a small enough $R(B)$.


## 3. A version using only the region above the threshold

The following alternative avoids a singular derivative and permits the coefficient of a successful test to be selected within a bounded interval. Use $F$ alone in (1), that is, use $\lambda=0$, but restrict the integral to $R>g$. Denote its curvature by $\mathcal C^0_n$. If
$$
         \int_{[B,Z]\cap\{R>g\}} W(\beta)[\mathcal C^0_n(\beta)]_+
                    \,d\beta\le1-\varepsilon,                       \tag{6}
$$
then **some** $\beta_*\in[B,Z]$ has $R(\beta_*)\le g$ and hence $\gamma_{\beta_*}(M)\ge1/n$ for $M\ge2n$. Otherwise the omitted part is empty and (3)–(5) for $F$ yield a contradiction. No assertion about the original $B$ follows without an additional assumption. Since $0\le\beta_*-B\le C_A$ uniformly, the ratio $D(\beta_*)/D(B)$ is between one and a finite constant depending on $A$ by the composition bounds. Thus successes even on only one unbounded sequence give a refining, scale-matched sequence. In (6) clipping the *domain of integration* is essential. Taking the distributional second derivative of $\max(F(R),F(g))$ would insert slope jumps at threshold crossings.

For either version, when there is a sequence of successes the stationary gap is in physical units bounded below by a positive constant, at least $2^{1-q-h}$ with the stopping normalization of the successful coefficients. The compatible stationary boxes of the [signal proof](WILSON_TERMINAL_SIGNAL.md) overlap this range, supplying a finite upper bound as well. To apply the result also to the periodic cubes used in [the continuous-measurement construction](WILSON_TERMINAL_NET.md), use the trace bound $z_M(T)-1\le e^{-T/n}$ for $T\ge M/2$ of the same one-size theorem. In the finite-period reflected measure the part with the first index excited at time separation $t$ and slab width $w$ is bounded by
$$
         \sum_{i>0,k} \lambda_i^{M-2w-t}\lambda_k^t
                             |J_{ik}|^2 / z_M(M)
$$
in Perron units for a bounded centered insertion $J$. Here $M$ denotes the side in ticks, and $t,w=O(D)$ for each fixed pair of physical readings. The trace estimate for every clock at least $M/2$ therefore applies when $M/D$ diverges. Indeed take the insertions of bounded polynomials centered in the periodic law. Their operator norms in Perron units are at most their ordinary sup bounds by domination. Thus the preceding excited sum is at most $\|J\|^2(z_M(\lceil M/2\rceil)-1)$ for large enough $M/D$, tending to zero. The stationary mean differs from the periodic one by $o(1)$ by the same bound for a single insertion. The remaining first-index vacuum term for a centered reading is therefore at most $o(1)+C_J e^{-t/n}$. Passing to the extracted limit gives exponential decay of centered reflection pairings. By the spectral theorem on the dense family of those centered polynomials the reflection Hamiltonian would have a simple vacuum and the stated lower gap. This implication still assumes a successful curvature test and the analytic inputs for the field construction.

## 4. Coarser grids and the unavoidable loss of slope

There is a weaker test using a short list of ordinary integrals. On **any** partition $B=t_0<\cdots<t_m=X<t_{m+1}=Z$ let $s_i$ be the successive secant slopes of $G(R)$, $0\le i\le m$. Replace the left side of (2) by
$$
                    \sum_{i=1}^m [s_i-s_{i-1}]_+.                   \tag{7}
$$
Indeed if this is at most $1-\varepsilon$ then by (3) all slopes on $[B,X]$ are at least $\varepsilon/2$ for large $A$, forcing $Y_n(B)\le Y_n(X)-(\varepsilon/2)(X-B)$. This tends to $-\infty$ as $A$ increases. Thus $R(B)$ falls below any fixed $g>0$. In a grid version of (6) with $\lambda=0$, count a rise only if **all three** grid values involved have $R>g$. If all grid tests failed then every rise would count, again impossible. So at least one tested coefficient succeeds. A very coarse grid can reduce to an algebraic restatement of the desired small endpoint. A useful upper estimate would control the positive rises independently, for instance via (1).

Conversely, if there are cutoffs $B\to\infty$ and $M/D(B)\to\infty$ with $D(B)\gamma_B(M)\to0$, then for **every** sufficiently large fixed $A$, eventually at those cutoffs
$$
   \int_B^Z W[\mathcal C_n]_+\,d\beta,\quad
     \sum_{i=1}^m [s_i-s_{i-1}]_+
          \ \ge\ 1-O\!\left(\frac{1+\log\log A}{\log A}
                                 +\frac A{A+q}\right)               \tag{8}
$$
for any fixed $\lambda>0$ and every grid. For the integral this is (5), since a successful test at $B$ contradicts the failure sequence. For the sum at least one slope on $[B,X]$ cannot exceed the full secant there, which has upper bound $O(A/(A+q))$ by the same endpoint comparison. The constants are independent of the grids. Equation (8) gives a necessary amount of positive curvature despite permitting sign changes.

No convexity or concavity of a thermal observable in the bare coefficient follows just from transfer positivity. For instance take a tensor product of two symmetric two-state Markov transfers, with nontrivial eigenvalues $e^{-1/\beta},e^{-32/\beta}$. The four eigenvalues are $e^{-j/\beta}$ for $j=0,1,32,33$. At clock one the second derivative of $\log(1-e^{-R})$ is positive at $\beta=8$. At small $\beta$ it is negative. This example is a diagnostic of the sign risk. Neither it nor the finite controls below decide the curvature of the four-dimensional Wilson model.


## 5. Checks and a more local condition

[The script](scripts/wilson_thermal_curvature.py) checks the normalization, curvature identities and sign example at finite precision including Arb enclosures, and tests the scalar grid and integral comparisons on explicit profiles. See [the record](data/wilson_thermal_curvature.json). [The Lean file](UnifiedTheory/Audit/WilsonThermalCurvature.lean) contains selected algebraic steps for this note and [the separated-variance criterion](WILSON_SEPARATED_VARIANCE.md). The latter isolates a sufficient bound on small positive slopes. Neither replay establishes a Wilson curvature estimate.
