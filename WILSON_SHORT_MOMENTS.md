# Thermal curvature from few states and short insertions

25 December 2026 AST · Proof for review · [Curvature test](WILSON_THERMAL_CURVATURE.md) · [Separated variance](WILSON_SEPARATED_VARIANCE.md) · [Thermal count](WILSON_WIDE_COUNT.md) · [Checks](scripts/wilson_short_moments.py) · [Data](data/wilson_short_moments.json)

## 1. What can be reduced

Use the ordinary four-dimensional $SU(2)$ Wilson transfer with spatial side $2n$, comparing time periods $n$ and $2n$ at the same $\beta>0$. Let $R=2\log Z_n-\log Z_{2n}$. On any fixed compact physical range of $2n/D(\beta)$ as in [the count, §3](WILSON_WIDE_COUNT.md#3-arbitrarily-fine-cutoffs-at-fixed-physical-size), **assuming the estimates there**, the following data suffice to determine $R,R',R''$ up to error $O_A(n^{-A})$ for any fixed $A>0$.

* Retain the Perron state and every eigenvalue in Perron units at least $\rho=\exp(-C_A\log n/n)$. This takes $n^{o(1)}$ states, with the sharper count below.
* Use the first and second single-step insertions on this retained space and, for each retained basis vector $i$, a list of scalar insertions with at most $O_A(\sqrt{n\log n})$ intervening transfer steps and the retained terms subtracted.

Thus for each fixed finite interval of matched physical lengths there are $n^{1/2+o(1)}$ scalar entries besides the specification of the eigenstates. No numerical rank claim is made for the ambient transfer itself. The asymptotic count is conditional. The formulas and errors in §§2–4 hold on a finite spatial grid without the continuum hypotheses.

The goal is to replace the upper bound in [(9) of the small-slope criterion](WILSON_SEPARATED_VARIANCE.md#5-application-to-matched-lengths) by a signed approximation with controlled remainder. Large contributions from an excursion out of the retained space and back must be included. Truncating the spectrum on **both** sides of every insertion can discard such terms even when all long trace tails are small.

## 2. Exact response in a fixed eigenbasis

Let $K$ be the operator divided by its leading eigenvalue at the point of differentiation, so its eigenvalues are $1=r_0>r_1\ge\cdots\ge0$. Take $V,W$ to be the first and second derivatives divided by the **same fixed** constant. Work in an orthonormal eigenbasis at this point. Include any null space. Put
$$
   a=V_{00},\qquad X=V-aK,\qquad
   Y=W-2aV+(2a^2-W_{00})K.
$$
This is the jet obtained by multiplying by
$\exp(-a h-(W_{00}-a^2)h^2/2)$ at displacement $h$. It preserves $R$ and its derivatives since the two coefficients of total length agree. It sets $X_{00}=Y_{00}=0$. Neither differentiability of individual excited levels nor a lower bound on their spacings is needed.

For $t=n,2n$ define
$$
 \begin{split}
 z_t&=\operatorname{Tr}K^t,\qquad
 a_t=\frac{\sum_i X_{ii} r_i^{t-1}}{z_t},\\
 f_t(x,y)&=\sum_{k=0}^{t-2}x^{t-2-k}y^k,\\
 b_t&=\frac{\sum_i Y_{ii} r_i^{t-1}
                   +\sum_{i,j}|X_{ij}|^2 f_t(r_i,r_j)}{z_t}.
 \end{split}
$$
Use $0^0=1$. Differentiating the trace of an integer power twice and cycling factors gives
$$
     \boxed{\displaystyle
      R'=2n(a_n-a_{2n}),\qquad
      R''=2n(b_n-b_{2n}-n a_n^2+2n a_{2n}^2).}                      \tag{1}
$$
These are finite sums of trace-class products for $n\ge4$ and the Wilson transfer, whose kernel and derivatives are Hilbert–Schmidt on a finite spatial box. Alternatively the absolute estimate on $b_t$ in §4 follows directly by splitting $r_i\ge r_j$ and the reverse. A stable value for $R$ itself is
$$
     R=2\log(1+u_n)-\log(1+u_{2n}),\qquad
                     u_t=\sum_{i>0}r_i^t .
$$
Compute the two terms using the logarithm near one with arguments $u_t$ rather than first adding the vacuum contribution in low precision.

## 3. Approximation using short moments

Let $P$ retain the first $d$ states, including 0, and let $Q=1-P$. Use $0<\rho\le1$ such that $r_i\ge\rho$ on $P$ and $r_i\le\rho$ on $Q$. Write $z_t^P,a_t^P,b_t^P$ for the versions of the preceding formulas using only retained indices in every sum. For each $i$ in $P$ form
$$
 \begin{split}
 w_{ik}&=
    \frac{\mathbf1_{k\le n-2} r_i^{n-2-k}}{z_n^P}
       -\frac{r_i^{2n-2-k}}{z_{2n}^P}
                             \quad(0\le k\le 2n-2),\\
 q_{kl}&=4^{-k}(2-\mathbf1_{l=0})\binom{2k}{k-l}\quad(0\le l\le k),\\
 c_{il}&=\sum_{k=l}^{2n-2}w_{ik}\rho^k q_{kl},\qquad
 \mu_{il}=\langle QX i,T_l(2K/\rho-1)\,QX i\rangle .
 \end{split}                                                        \tag{2}
$$
Here $i$ inside a vector expression denotes the eigenvector, and $T_l$ is a Chebyshev polynomial of the first kind. Set the first summand in $w$ to zero when absent. For $i=0$ and $k\le n-2$ compute the difference of inverse traces by subtracting the two excited tails first. The scaling in the polynomial only needs to be used on the complementary subspace. In particular $|\mu_{il}|\le\mu_{i0}$. These numbers are linear combinations of the matrix elements of $X Q K^j Q X$ for $j\le l$. In a recurrence insert $Q$ at every step to avoid magnifying leakage from $P$.

For a degree $m$ replace the term $b_n-b_{2n}$ in (1) by
$$
              b_n^P-b_{2n}^P+2\sum_{i\in P}\sum_{l=0}^m c_{il}\mu_{il}.
                                                                      \tag{3}
$$
Also replace $a_t$ by $a_t^P$. Call the resulting responses $\widehat R',\widehat R''$. Indeed
$y^k=\rho^k\sum_{l\le k}q_{kl} T_l(2y/\rho-1)$
by expanding $\cos^{2k}(\theta/2)$. Hence (3) at full degree includes all mixed index pairs with their respective projected denominators. The factor two counts the two orderings. The error of truncation **in (3)** is at most
$$
                            J_m=2\sum_{i\in P}\mu_{i0}
                                            \sum_{l>m}|c_{il}| .     \tag{4}
$$
The coefficients are determined by the retained eigenvalues only. The subtraction in (2) takes place before the absolute value. It can be important when the thermal state is nearly pure.

## 4. Explicit full errors

Take $0\le h\le n-2$ with a finite upper bound $Z\ge\operatorname{Tr}(Q K^h)$, allowing $h=0$ for a finite omitted rank. Use $U\ge\|X\|$, $V_2\ge\|Y\|$. Put
$$
 \begin{split}
 e_t&=Z\rho^{t-2-h},\qquad B_t=V_2+2(t-1)U^2,\\
 A_t&=e_t(\rho U+\rho^2 |a_t^P|)/z_t^P,\\
 E_t&=\frac{e_t(\rho V_2+2(t-1)U^2)}{z_t^P}
         +\frac{e_t\rho^2 B_t(z_{t-2}^P+e_t)}{(z_t^P)^2}
         + t A_t(2|a_t^P|+A_t).
 \end{split}
$$
Then, using $R^P$ with the two truncated traces,
$$
 \boxed{\begin{split}
 |R-R^P|&\le\rho^2(2 e_n+e_{2n}),\\
 |R'-\widehat R'|&\le 2n(A_n+A_{2n}),\\
 |R''-\widehat R''|&\le 2n(E_n+E_{2n}+J_m).
 \end{split}}                                                       \tag{5}
$$
In fact $0\le z_t-z_t^P\le\rho^2 e_t$ and the omitted numerator of $a_t$ is bounded by $\rho U e_t$. The completely omitted numerator with both indices in $Q$ in the second response is at most $e_t(\rho V_2+2(t-1)U^2)$. For the double sum, use $f_t(r_i,r_j)\le(t-1)\max(r_i,r_j)^{t-2}$ and bound the sum of squared entries in any row or column by $U^2$. Splitting by the larger eigenvalue gives the factor two. The full corresponding numerator obeys the analogous bound $B_t(z_{t-2}^P+e_t)$. This pays for the error when replacing the denominator in $b_t$ by $z_t^P$. The last term in $E_t$ bounds the change in $t a_t^2$. Combining with (4) proves (5).

For a degree estimate independent of the individual coefficient list,
$$
       J_m\le 8(2n-1) U^2 z_{n-2}^P
                                   \exp[-(m+1)^2/(2n)].             \tag{6}
$$
For each $k\ge1$ the omitted Chebyshev weight is the probability that a fair binomial of length $2k$ differs from $k$ by more than $m$. The exponential moment of its centered value is $\cosh^{2k}(\lambda/2)\le\exp(k\lambda^2/4)$. Optimization and summing both tails give at most $2e^{-(m+1)^2/k}$. Since $\rho\le r_i$, one has $|w_{ik}|\rho^k\le2r_i^{n-2}$. This yields (6).

## 5. Length and rank in the Wilson problem

Write $L=2n$ for the spatial side. The absolute score of one full transfer step with the spatial terms split between its two ends is bounded by $6 L^3$. Its first two derivatives before scalar recentering have kernels bounded in absolute value by $6 L^3$ and $(6 L^3)^2$ times the positive kernel. Thus after dividing by the Perron eigenvalue the same bounds hold for their operator norms by testing the absolute values of two unit vectors. We can use $U\le 12 L^3$ and $V_2\le6(6 L^3)^2$ in the sense that the right sides are valid choices for the norm bounds. Use $h=n/2$. By [the fixed physical size trace bound](WILSON_WIDE_COUNT.md#3-arbitrarily-fine-cutoffs-at-fixed-physical-size) we can bound $z_h$, hence $Z$ and $z_{t-2}^P$, independently of $n$ in any of the indicated compact ranges.

Take for instance
$$
       C_A=2(A+11),\qquad
       m=\left\lceil\sqrt{2(A+11)n\log n}\right\rceil,\qquad
       \rho=e^{-C_A\log n/n}.
$$
For large $n$, $e_n+e_{2n}=O(n^{-(A+11)})$. Equations (5)–(6) cost at most another factor $O(n^8)$ for the responses. The rank estimate [(5) of the count](WILSON_WIDE_COUNT.md#3-arbitrarily-fine-cutoffs-at-fixed-physical-size) gives
$$
       \log d\sim4\left(\frac{\pi^2}{405}\right)^{1/4}
                           (2 C_A\log n)^{3/4}.
$$
This proves §1. The moment degree is short even compared with $n/(\log n)^a$ for every fixed $a$. The statement bounds the number of required scalar data and their temporal extent. It supplies no algorithm of that complexity for computing a retained state on the growing spatial lattice. In particular an absolute-precision issue remains when evaluating the signed data.

In [the small positive slope test](WILSON_SEPARATED_VARIANCE.md#5-application-to-matched-lengths), choose all the fixed comparison parameters first. Then over its prescribed interval in $\beta$, $2n/D(\beta)$ stays in a compact positive range independent of the initial bare coefficient. Since the finitely many lower ends of the slope bands are strictly positive constants, the right side of (5) for the curvature can be made smaller than any fixed fraction of their squares for large $n$. Thus, for example, the sufficient bound with a fixed positive slack on each band can use (3) in place of the full curvature. The needed control on these signed moments in the Wilson theory is open.

## 6. A near-pure case

The [program](scripts/wilson_short_moments.py) uses the seven-state transfer of the [separated variance check](WILSON_SEPARATED_VARIANCE.md#6-checks) at seed 0, $\beta=0.3,n=24$. Its scores are symmetrized exactly in the original double inputs before evaluating the matrix exponentials and derivatives with 85 decimal digits. Independent differentiation by matrix products gives
$$
        R=7.7275634161\,10^{-17},\qquad
        R''=4.4842239831227431\,10^{-13}
$$
to the digits shown. The earlier Cauchy–Schwarz upper was about $2.27\,10^{-7}$. Keeping three states alone gives $4.4812165957\,10^{-13}$. For three retained states and $\rho=0.08$ the new bounds give the following [numerical results](data/wilson_short_moments.json).

| Degree | Approximation to $10^{13} R''$ | Absolute bound from (5) |
|---:|---:|---:|
| 0 | 4.48579779784 | $2.61\,10^{-16}$ |
| 6 | 4.48422397788 | $4.74\,10^{-21}$ |
| 12 | 4.48422398222 | $3.96\,10^{-21}$ |

The replay uses high precision without interval rounding, hence these are checks of the analytic error bounds. A further 72 tests on finite systems include repeated and zero eigenvalues and dense off-diagonal changes of eigenvectors. They use no Wilson input.

