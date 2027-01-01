# Cancelling the short-distance part of the thermal susceptibility

25 December 2026 AST · Proof for review · [Curvature test](WILSON_THERMAL_CURVATURE.md) · [First derivative](WILSON_PURITY_RESPONSE.md) · [Shift subtractions](WILSON_SCORE_TRANSPORT.md)

## 1. One small region of the response to check

In the four-dimensional $SU(2)$ Wilson setting of [the curvature calculation](WILSON_THERMAL_CURVATURE.md#1-the-observable) consider spatial side $2n$, time periods $n,2n$ and a common coefficient $\beta>0$. Write
$$
       R=2\log Z_n-\log Z_{2n},\qquad
        x=R',\qquad x'=R''=2\operatorname{Var} S_n-
                                      \operatorname{Var} S_{2n}.
$$
Here $S_t$ is the total real plaquette sum with $t$ time steps. We give a finite upper bound on $x'$ in terms of well-separated measurements. The bound keeps a regression on $x$ and cancels the two terms with the short-distance variance **before** making an estimate. It does not postulate positivity of $x$. In §5 we use the estimate in a test that needs an upper bound on relative curvature only for **small positive slopes**. The bound required there is open.

Let $n\ge 16$ be even, $l=n/2$. On either period let $M_i$ be the sum of real parts of the temporal plaquettes of step $i$ plus half those of the spatial plaquettes at each of its ends, so $\sum_i M_i=S_t$. Write
$$
       \mu_t=\mathbb E_t M_0,\quad C_t(j)=\operatorname{Cov}_t(M_0,M_j),
       \qquad \delta=\mu_n-\mu_{2n}=x/(2n).
$$
Take $1\le m\le l-1$, for example $m=\lfloor n/4\rfloor$. Put $a=1+2m$, $X_i=M_i-\mu_n$ and
$$
    J=X_0^2+2\sum_{j=1}^m X_0 X_j,\qquad
           T_t=\sum_{j=m+1}^{t-m-1} C_t(j).                         \tag{1}
$$
The centering in $J$ stays the same in both periods.

## 2. An exact identity

Let $K$ be the positive symmetric one-step transfer in the probability Haar convention. Work with its Hilbert–Schmidt inner product on real kernels. A reading $F$ on the closed arc $[0,l]$ has kernel $J_F$ obtained by inserting it in that slab including the fixed end cuts, with half weights at the ends. Unused steps just supply powers of $K$. Put
$$
   U=\frac{K^l}{\sqrt{Z_n}},\quad V=U-\frac{U^3}{P},\quad
   P=\operatorname{Tr}U^4=e^{-R},\qquad
    D(F)=J_F/\sqrt{Z_n}-(\mathbb E_n F) U .
$$
Then
$$
 \begin{split}
     \langle D(F),V\rangle&=\mathbb E_n F-\mathbb E_{2n} F,\\
     \langle D(F),D(G)\rangle&=\operatorname{Cov}_n(F,\theta G),\\
             \|V\|^2&=Z_n Z_{3n}/Z_{2n}^2-1\le e^{R/2}-1=:\Lambda.
 \end{split}                                                       \tag{2}
$$
Here $\theta$ reflects the closed arc onto its other half about time zero. Indeed $\|U\|=1$, $V\perp U$ and the two inner products with $U$ and $U^3/P$ close the same slab in the two periods. The product of two inserted kernels integrates the interiors independently at fixed endpoints with opposite time orientations. For the last line use $Z_{3n}\le Z_{2n}^{3/2}$. The third period is unnecessary for the inequality.

Use $G=D(J)$ and $H=D(X_0)$, allowing separate translations of each reading inside the arc or independent convex combinations of such translates. Each has the same pairing with $V$ under these changes. Write $G,H$ as the kernels of the resulting measurements. We have the exact formulas
$$
   \boxed{\quad \delta=\langle H,V\rangle,\qquad
        \frac{x'}{2n}=\langle G,V\rangle+a\delta^2+T_n-T_{2n} .\quad} \tag{3}
$$
Indeed $\operatorname{Var} S_t=t\sum_{j=0}^{t-1} C_t(j)$. At period $n$, $\mathbb E_n J=C_n(0)+2\sum_{j=1}^m C_n(j)$. At period $2n$ the corresponding expression for $\mathbb E_{2n}J$ has an **extra** $a\delta^2$ from centering at $\mu_n$. Subtract, include the remaining two sums and use (2). The extra term has positive sign in (3).

For $1\le j\le t/2$, $C_t(j)\ge0$ decreases weakly in $j$. In the eigenbasis of $K$ this follows by inserting $K'-\mu_t K$ on both steps and averaging $j,t-j$. The weights are nonnegative multiples of
$\lambda_i^{t-j-1}\lambda_k^{j-1}+\lambda_k^{t-j-1}\lambda_i^{j-1}$,
which decrease up to the midpoint by the two-term power comparison. Zero eigenvalues are included by continuity. Thus
$$
           0\le T_n\le(n-a)C_n(m+1),\qquad
           T_{2n}\ge(2n-a) C_{2n}(n)\ge0.                            \tag{4}
$$
The contact term $C_t(0)$ has disappeared from the quantities to be bounded by (2)–(4). Choosing $m=\lfloor n/4\rfloor$ and centering the full interval of $J$ as closely as possible in $[0,l]$, the two copies of $J$ in $\|G\|^2$ have order $n$ separation on both sides. Each copy still contains close pairs. Only their **connected correlation across the separation** is needed.

## 3. An upper bound with a signed component

Put $\nu=\|H\|^2$ and for $\nu>0$ set
$$
   c=\langle G,H\rangle/\nu,\qquad
      E=\|G\|^2-\langle G,H\rangle^2/\nu .
$$
They involve at most four score steps in any one expectation. Then
$$
 \boxed{\displaystyle
 x'\le c x+\frac{a}{2n}x^2+
             2n\left[\sqrt{E\left(\Lambda-\frac{x^2}{4n^2\nu}\right)}
                               + T_n-T_{2n}\right]=:\mathcal U .}     \tag{5}
$$
This is Cauchy–Schwarz between $G-cH$ and $V-\delta H/\nu$ in (3). The radicand is nonnegative by (2). When $\nu=0$ necessarily $x=0$. Use $c=0$, $E=\|G\|^2$ and omit the subtraction in parentheses. We may replace $T_n-T_{2n}$ by the bounds in (4) or drop just $T_{2n}$. With any such upper estimate and either $\lambda=0$ or $\lambda>0$ in (1) of the curvature test, replacing $D_2$ by $\mathcal U$ increases the expression, since the coefficient of $D_2$ is strictly positive. The resulting integral estimate suffices for that test.

There are two refinements. First, any added kernel orthogonal to both $U$ and $U^3$ changes neither pairing with $V$. For example the difference of two translates can have an arbitrary real coefficient. One may project away a whole family of such kernels before doing the regression. Second, for the bound only, one can orthogonally project $G,H$ to blocks between **equal** eigenvalues. This uses that $V$ is a function of $K$. In particular the nonzero block of $H$ at equal eigenvalue $\lambda_i=\lambda_j$ is the insertion of $K'-\mu_n K$ there times $\lambda_i^{l-1}/\sqrt{Z_n}$, independently of the shift. The unprojected version already needs no eigenvectors.


## 4. Near a small slope

Suppose on an interval $[B,y]$ we know $R\ge g>0$, $R(y)\le M$ and $R'(y)\ge b_0>0$. Here $b_0$ is a real slope, unrelated to a bare coefficient. Let $0<b\le b_0$ and choose an integer $J\ge1$. If
$$
                  (y-B)b\,2^{-J}>M-g,                              \tag{6}
$$
the connected interval of $R'>b2^{-J}$ ending at $y$ cannot reach $B$. Otherwise integration contradicts $R(y)-R(B)\le M-g$. Working within this increasing portion, take for each $0\le i<J$ the first reach of $b2^{-i}$ after the initial $b2^{-J}$, and before it the last reach of $b2^{-i-1}$. This gives disjoint interiors on which $R'$ lies between the respective levels and $g\le R\le M$. If on the $i$-th such interval $[u_i,v_i]$ we have
$$
                 x'\le K_i x^2,\qquad K_i>0,
$$
then
$$
   \log2=\int_{u_i}^{v_i}\frac{x'}x\,d\beta
          \le K_i\int_{u_i}^{v_i}x\,d\beta
          =K_i[R(v_i)-R(u_i)] .
$$
Consequently
$$
             \boxed{\quad \sum_{i=0}^{J-1}\frac{\log2}{K_i}
                                      \le M-g .\quad}                \tag{7}
$$
These deductions permit nonmonotonicity of the slope within each interval and arbitrary behavior on earlier parts of the full path. The upper bounds may be imposed only where $x'>0$, and may be replaced by upper bounds for (5).

For instance, with $H_J=\sum_{i=1}^J i^{-1}$, there must be a point in one of the bands with
$$
  \frac{[x']_+}{(1+i)x^2}\ \ge\ \frac{(\log2) H_J}{M-g}
          \qquad (b2^{-i-1}\le x\le b2^{-i}).                       \tag{8}
$$
This follows by applying (7) to the maximum of the left side on the closed intervals. A zero maximum cannot give any increase. The right side of (8) diverges with $J$. In particular an arbitrarily large **fixed** bound on the left sides would suffice, without a small numerical constant, if we can test enough bands.

## 5. Application to matched lengths

Assume now the [weak trace and compensated prescription](WILSON_THERMAL_CURVATURE.md#1-the-observable). Set $g=-\log(0.995)$. Fix $A$ sufficiently large **once**. Choose $h$ there and $k=j+q$, $2n=2^{k+h}$ as there, allowing any sufficiently large fixed integer $q$. The estimates for $X,Z$ are uniform in $q$. In particular
$$
     R(X)=\tfrac32\log A+\log\log A+C_0+O(1/\log A),\quad
     R(Z)-R(X)=\tfrac32\log2+O(1/\log A).
$$
Write $R_0=\tfrac32\log A+\log\log A+C_0$. Choose $A$ large enough that $R(X)<R_0+1/4$, $R(Z)>R_0+3/4$, $Z-X\le2A$ and $R(X)>g$. Take $M=R_0+1$. Between the last hit of the lower intermediate level before the first hit of the upper one, the mean value theorem gives a point $y\in[X,Z]$ with $R(y)\le M$, $R'(y)\ge 1/(4A)$. This keeps the bound on the value even in case of a very large overshoot elsewhere.

Here is one concrete conditional gap test. Choose any $K>0$ and $0<b\le1/(4A)$, and then a **finite** $J$ with $(\log2)H_J>K(M-g)$. Choose $q$ so large that $(X-B)b2^{-J}>M-g$ uniformly, possible by $X-B\asymp A+q$. For each sufficiently large starting coefficient $B$ under consideration use just this one spatial cube and the following implication on $[B,Z]$, at the two time periods:
$$
 \left.
 \begin{array}{c}
 g\le R(\beta)\le M,\\
 b2^{-i-1}\le x(\beta)\le b2^{-i},\qquad 0\le i<J
 \end{array}\right\}
    \quad\Longrightarrow\quad
   \mathcal U(\beta)\le K(1+i)x(\beta)^2 .                            \tag{9}
$$
One can use $x'$ in place of $\mathcal U$. There is no requirement at zero or negative slope, large positive slope, or on the regions of already very high or already sufficiently low entropy. If $R$ stayed above $g$ throughout the interval, (8) and (5) would contradict (9). Thus **at some** $\beta_*\in[B,Z]$ the [finite trace test](WILSON_FINITE_ENTROPY.md) gives
$$
         \gamma_{\beta_*}(L)\ge1/n,\qquad
           z_L(t)-1\le e^{-t/n}\quad(L\ge2n,\ t\ge L/2).            \tag{10}
$$
The scale ratio $2n/D(\beta_*)$ is bounded above and below independently of $B$ for these fixed choices. If the test succeeds on an unbounded sequence, the conditional continuum consequence follows as in [§3 of the curvature proof](WILSON_THERMAL_CURVATURE.md#3-a-version-using-only-the-region-above-the-threshold). This gives a selected sequence. It does not provide (10) at the original $B$ without additional information.

Conversely if no such refining sequence with a successful finite purity test exists, the relative acceleration in (8) must become arbitrarily large on the indicated family. We can choose $b$ arbitrarily small before choosing $J$ and $q$, so this forces the effect on small positive slopes, still above the target $g$. This localizes what a failure would require. The input (9) is a dynamical condition, and the needed number of intervals and sizes may be very large.


## 6. Checks

[The finite program](scripts/wilson_separated_variance.py) compares (2)–(5) with direct sums and differentiated spectra on 288 finite positive transfer rings, at three truncations per ring. It also tests the slope argument on scalar profiles. In one nearly pure case the susceptibility difference was too small for naive subtraction in double precision. An 80-decimal replay of the exactly symmetric model gave $R\approx 7.73\cdot10^{-17}$, $R''\approx4.48\cdot10^{-13}$ and upper bound $2.27\cdot10^{-7}$. Thus (5) can lose a large factor. See [the finite record](data/wilson_separated_variance.json).

~~~sh
python3 -B scripts/wilson_thermal_curvature.py
python3 -B scripts/wilson_separated_variance.py
~~~

The [combined Lean module](UnifiedTheory/Audit/WilsonThermalCurvature.lean) has [18 axiom queries](scripts/CheckWilsonThermalCurvature.lean), including scalar regression, slope levels and summation. Differentiation, transfer identities, the upstream asymptotic and the open relative curvature bound are outside the formalization.
