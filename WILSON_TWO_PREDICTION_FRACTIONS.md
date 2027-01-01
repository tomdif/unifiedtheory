# Two prediction fractions on the original Wilson cubes

27 December 2026 (New York) · Conditional proof for review · [Localization](WILSON_RESIDUAL_LOCALIZATION.md) · [Remote anchor](WILSON_MOVING_ANCHOR.md) · [One-sided prediction](WILSON_PINNED_PREDICTION.md) · [Alternative using longer bridges](WILSON_SHARP_TIME_RATE.md)

## 1. Two open estimates

Use the original periodic, isotropic four-dimensional $SU(2)$ Wilson cubes of side $s=PD$ in ticks, $D$ ticks per physical unit, and the transfer and field reconstruction assumptions of [the local passage](WILSON_LOCAL_TO_SELECTED.md). For one fixed positive integer $\ell$ write $X_j$ for the complete spatial cut at physical time $j\ell$. We take the mesh limit at fixed $P$, then $P\to\infty$, using the same family as for the selected theory. Use even $s$ and the actual bare coefficients. No pressure bound, comparison with an auxiliary box or effective action is needed.

For random variables $U,X,Y,W$ put
$$
  e(c;U,X,Y,W)=
    \sup_{|A(X,U,W)|\le1}\big[
        c\,\mathbb E\operatorname{Var}(A\mid U,W)
                     -\mathbb E\operatorname{Var}(A\mid U,Y,W)\big].
$$
Use real readings with independent spatial gauge invariance. One can use all real readings instead. The tests can use **both** given cuts as parameters. Define $W_*$ to be the cut at an independent uniformly chosen tick between $-s/3$ and $-s/4$, including the chosen tick in the record.

Two sufficient estimates are
$$
 \boxed{\begin{aligned}
    \overline{\lim}\ e(1-\rho^2;X_0,X_1,X_2,X_3)&=0,\\
    \overline{\lim}\ e(c;X_0,X_2,X_3,W_*)&=0,
 \end{aligned}}\quad
 0<\rho<1/2,\qquad
 \frac{r^4}{1+r^2+r^4}<c<1,\qquad
 r=\frac{1-\sqrt{1-4\rho^2}}{2\rho}.                              \tag{1}
$$
Both upper limits are in the order just specified. The second is an average of suprema since the location is a finite label. For example at $\rho=2/5$ the first fraction is $21/25$ and **any second fraction strictly above $1/21$ suffices**. These are conditions on integrated prediction errors with arbitrary vanishing additive allowances. They are not conditions at every fixed value of the conditioning fields.

Under (1) the selected gap above zero is at least
$$
                  \frac{-\log r}{\ell}
                   =\frac1\ell\operatorname{arcosh}\frac1{2\rho}. \tag{2}
$$
In particular this gives $(\log 2)/\ell$ for the example. The one-sided argument for two steps followed by one, used alone, [asks for more than $1/3$](WILSON_SECOND_READING.md). Here the extra consecutive-cut inequality makes a much smaller second fraction sufficient. The two Wilson bounds in (1) are unproved.

## 2. A martingale for the remaining part

Take $f=f(X_{-1},X_0)$, real of modulus at most one. Use the grid, $m=2k+1$, anchor $W=W_*$, updates, $h=\mathcal P^T f$, filtration and $M_i$ of the [localization proof](WILSON_RESIDUAL_LOCALIZATION.md). The first error in (1) is denoted by $\epsilon$. At fixed $i$, the second estimate applies also to $X_{i-2}, X_i, X_{i+1}, W$. Translating these three local cuts to the stated positions changes the distribution of the random location by TV $O_i(\ell/P)$ including rounding. This is applied to fixed indices only.

Work along a sequence realizing any relevant ordered upper limit. Let $k\to\infty$ sufficiently slowly with $k\ell<P/20$. Take $T=m^2$ so $T/m\to\infty$ and choose $k$ slowly enough that $(T/m)\sqrt\epsilon\to0$. The update gradient estimate in [§1 of the localization proof](WILSON_RESIDUAL_LOCALIZATION.md#1-removing-updates-beyond-a-chosen-time) gives
$$
             \sup_{-k\le i\le k}u_i(h)\le
                         e^{-(1-2\rho)T/m}+2\sqrt\epsilon/[\rho(1-2\rho)]
                         \longrightarrow0 .
$$
For each fixed $i$, pass to a common subsequence on which
$$
              b_i=\lim\|M_i-M_{i-1}\|_2^2
$$
exists. These are orthogonal martingale differences before taking limits. By [the stopped estimate (1)](WILSON_RESIDUAL_LOCALIZATION.md#1-removing-updates-beyond-a-chosen-time), with $C_\rho=2/\sqrt{1-4\rho^2}$,
$$
                 b_{i+1}\le C_\rho^2 r^{2i}\quad(i\ge1).           \tag{3}
$$
We have not assumed that a function unchanged by individual resamplings is determined by two endpoints.

Fix $i$ and write $\mathcal G=\mathcal F_{i-2}$. Put $A=\mathbb E[h\mid\mathcal G,X_i]$ and $B=\mathbb E[h\mid\mathcal G,X_{i+1}]$. By [the two-site removal (2)](WILSON_RESIDUAL_LOCALIZATION.md#2-removing-two-sites-at-once) they differ from $M_i,M_{i+1}$ respectively by vanishing $L^2$ errors. Both have conditional mean $M_{i-2}$ on $\mathcal G$. Thus, writing $x=b_{i-1}+b_i$ and $y=b_{i+1}$,
$$
 \begin{aligned}
     \|A-M_{i-2}\|_2^2&\to x,\qquad
     \|B-M_{i-2}\|_2^2\to x+y,\\
     \langle A-M_{i-2},B-M_{i-2}\rangle&\to x .
 \end{aligned}
$$
The whole revealed past in $\mathcal G$ apart from $X_{i-2},W$ can be used as parameters in the second test, by the independent-seed argument. Indeed conditional on the two given cuts and the location, the earlier data are in the other arc. Consequently
$$
   \|\mathbb E[A\mid\mathcal G,X_{i+1}]-M_{i-2}\|_2^2
                        \le (1-c)\|A-M_{i-2}\|_2^2+o(1).
$$
In the scalar product project its first term onto $\mathcal G,X_{i+1}$. Schwarz gives $x^2\le(1-c)x(x+y)$, hence even when $x=0$
$$
              \boxed{\displaystyle
                  b_{i+1}\ge\frac c{1-c}(b_i+b_{i-1}) .}          \tag{4}
$$

## 3. Why a small second fraction works

Set $p=c/(1-c)$ and let $\lambda$ be the positive root of $\lambda^2=p(\lambda+1)$. The strict fraction in (1) says $\lambda>r^2$. Put $d_i=b_i+(p/\lambda)b_{i-1}$. Then (4) gives $d_{i+1}\ge\lambda d_i$, since $p+p/\lambda=\lambda$. A positive value at **any fixed index** contradicts the decay (3) toward the right. Thus every $b_i$ vanishes. The relevant comparison is with a decaying geometric sequence, which is why $\lambda$ need not exceed one.

For any fixed $L\ge1$ and $j\ge1$, orthogonality gives
$$
       \|h-M_{-L}\|_2^2=\|h-M_j\|_2^2+
                                \sum_{i=-L+1}^j\|M_i-M_{i-1}\|_2^2.
$$
After the subsequence limit the upper bound is $C_\rho^2 r^{2j}$. Send $j\to\infty$. The remaining part can therefore be read from the past up to $-L$, including the remote cut. This conclusion is only needed for the residual from $f$ at the origin. The proof makes no assertion for all possible almost-invariant tests.

## 4. Removing the past by reflection

Use a real $|F|\le1$ of bounded physical support in a fixed open positive-time box with time interval strictly inside $(\ell/4,\ell/3)$. Take any fixed integer $n\ge1$ and set
$$
     f=\mathbb E[\Theta F\mid X_{-1},X_0],\qquad
     G=\tau_{n\ell}(F-\tau_1 F),\qquad
     g=\mathbb E[G\mid \text{grid}, W].
$$
Here $\tau$ is in physical units and $\Theta$ reflects at zero. The first translation by one in the filter is allowed also when $\ell=1$. The reading $g$ uses only the cuts from $n$ through at most $n+2$. This follows from independent bridges given the grid. In particular the two supports do not use the same open time interval, $\mathbb E[(\Theta F)G]=\langle f,g\rangle$, and $\langle h,g\rangle=\mathbb E[hG]$. We take inner products of real variables.

By the [update covariance calculation (4)](WILSON_FOUR_CUT_ANGLES.md#3-inverting-the-path-matrix),
$$
        |\langle f-h,g\rangle|
               \le 12 r^n/\sqrt{1-4\rho^2}+o(1).
$$
Indeed the initial gradient has at most two sites and the second vector at most three with norm at most two per site. The additive error after summing $T$ times is $O_\rho((T/m)\sqrt\epsilon)$ for this fixed support. For $\mathbb E[hG]$ replace $h$ by $M_{-L}$ with vanishing cost. At each fixed location of the remote cut this predictor is supported on the closed negative half for the reflection at $-L\ell$ once the period is large enough. Reflection positivity and Cauchy–Schwarz bound the square of the pairing by
$$
                  \int x^{2(n+L)\ell}(1-x)^2\,d\mu_F(x) ,
$$
where $\mu_F$ is the positive reflected measure at the original origin, using $x=e^{-E}$ for signed energy differences in physical units. The predictor has modulus at most one, and the bound remains true on averaging its random location.

Take a further subsequence for the reflected measures. As in [the local moment passage](WILSON_LOCAL_TO_SELECTED.md#2-a-difference-test-that-tolerates-stationary-weight), all fixed moments converge by bounds on the next moments and the limiting measure is supported on $[0,1]$. The last integral goes to zero as $L\to\infty$. Consequently in every such limit
$$
           \int x^{n\ell}(1-x)\,d\mu_F(x)
                         \le 12 r^n/\sqrt{1-4\rho^2} .
$$
One can choose a common subsequence for the countably many $n$, or repeat the comparison on subsequences of a fixed moment limit. This excludes every compact positive energy band strictly below $-\log r/\ell$. Use separate real and imaginary parts for complex readings, with the positive-form bound on the mixed terms. For clarity one can either invoke the [open-box implication](WILSON_THREE_PROBABILITIES.md) or extend to every fixed bounded positive-time support. In the latter case enclose $F$ between $0$ and $d\ell$ with fixed $d$, project $\Theta F$ on sites $-d,\ldots,0$ and $G$ on sites $n,\ldots,n+d+1$. The stopped proof is unchanged except that $C_\rho$ can be multiplied by $d+1$ for the initial gradients. The pairing constant becomes at most $2(d+1)(d+2)/\sqrt{1-4\rho^2}$. The support factors are independent of $n$, so the same compact energy bands are excluded for every such reading. The [local passage](WILSON_LOCAL_TO_SELECTED.md#1-statement) gives (2).

No rate in $P$ is required for either error. In particular (1) is one possible replacement for both the rate in [the absolute update proof](WILSON_FOUR_CUT_ALLOWANCE.md) and the list of qualitative agreements in [the longer-bridge proof](WILSON_SHARP_TIME_RATE.md).
