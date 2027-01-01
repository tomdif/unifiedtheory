# A qualitative agreement test on longer bridges

27 December 2026 (New York) · Conditional proof for review · [Rate on four consecutive cuts](WILSON_FOUR_CUT_ANGLES.md) · [Physical implication](WILSON_SHARP_TIME_RATE.md)

## 1. A test with no required rate

Use the chain of full fine cuts spaced by $\ell$ in [the projection calculation](WILSON_FOUR_CUT_ANGLES.md). For $m$ interior sites let the two pins be $I_m=(X_0,X_{m+1})$. At two specified indices $1\le u<v\le m$ impose the following condition on binary readings:
$$
 \begin{split}
     &E=E(X_u,I_m),\qquad F=F(X_v,I_m),\\
     &\Pr(E\ne F)\longrightarrow0\quad\Longrightarrow\quad
                     \inf_{C=C(I_m)}\Pr(E\ne C)\longrightarrow0.   \tag{1}
 \end{split}
$$
Use this on every sequence realizing the ordered limits, uniformly for arbitrary mesh-dependent events. Equivalently, with $\overline{\lim}$ denoting the mesh-then-volume upper limit, we require
$$
      \lim_{\delta\downarrow0}\ \overline{\lim}\
           \sup_{\Pr(E\ne F)\le\delta}
                         \inf_{C=C(I_m)}\Pr(E\ne C)=0 .
$$
Near agreement must be explained by information in the pins. No numerical modulus is needed, even at any single $m$.

For the application take successive Fibonacci lengths $a<b$ starting at $1,2$. Use $m=a+b-1$ and the sites $u=a$, $v=b$. Thus the numbers of interior sites are $2,4,7,12,20,\ldots$ and the complete time gaps between the four cuts are $a,b-a,a$ in units of $\ell$. At $m=2$ this follows from [the numerical hypothesis (1)](WILSON_FOUR_CUT_ANGLES.md#1-the-only-numerical-input). Indeed $E$ has prediction error given $X_v,I_m$ at most $\Pr(E\ne F)$. The inequality bounds the error predicting $E$ from the pins by $(\Pr(E\ne F)+\epsilon)/(1-\rho^2)$. A majority bit costs at most twice that error. The larger fixed sizes require only (1) above. This is a separate **open** hypothesis for those sizes.

## 2. What the qualitative test removes

Let $Q_m$ denote prediction by the two pins. For every fixed listed $m$, if a sequence of bounded real tests $f$ of the pins and interior cuts satisfies $|f|\le1$ and
$$
                     \max_{1\le i\le m}\|D_i f\|_2\to0,
$$
then, under the agreement tests up to $m$,
$$
                             \|f-Q_m f\|_2\to0.                    \tag{2}
$$
All statements here apply along diagonal sequences on which the stated finite collection of agreement moduli holds in the limit. They give ordered upper-limit statements by taking such a sequence along any putative violation. To make this explicit, for each desired majority error $1/k$ choose a positive threshold in the displayed modulus with upper limit below $1/(2k)$. Impose the bounds by $1/k$ for successively many $k$ and all the finitely many needed lengths in the diagonal selection. Translations are harmless.

First (1) implies the analogous assertion for real readings $A(X_u,I_m)$ and $B(X_v,I_m)$ in $[-1,1]$ approaching one another in $L^2$. Indeed at a common threshold $s\in[-1,1]$ the mean disagreement integrated in $ds$ is $\|A-B\|_1$. Outside a set of thresholds of length $o(1)$ it tends uniformly to zero, by taking the square root of that integral as cutoff. Use the majority decision from the pins at each threshold. These decisions are measurable jointly in the threshold by conditional distributions. Integrating, then subtracting one, gives a pin predictor of $A$ in $[-1,1]$ with vanishing $L^1$ and hence $L^2$ error.

Second, an interval implication such as (2) holds also when arbitrary further cut data exterior to the interval are parameters of the tests. Its conclusion then conditions on those data in addition to the pins. Generate the exterior conditionally on the pins from a uniform seed independent of the interior. For fixed seed the tests are functions of that interval with its pins, and the individual internal updates use only their two immediate neighbors. If the conclusion failed in the enlarged problem, choose seeds with the sum of squared update errors tending to zero but the squared residual bounded below. They exist by boundedness and Markov's inequality on the seed, and would contradict the original assertion. This justifies the use of subintervals even when their pins are themselves random sites of a larger interval.

Induct on the listed lengths, using the number of **steps** including the two end steps of the bridge. For one step there is no interior, and for two steps (2) is the defining one-site error. For successive available step lengths $a<b$, take the interval of length $a+b$. Retain $X_a$ and erase the two open portions of lengths $a,b$ by induction. More explicitly, prediction removing the left interior and prediction removing the right interior commute, since the portions are independent given $X_a,I_m$. Their product is prediction by $X_a,I_m$ and its error is at most the sum of their errors. These errors tend to zero by the external-parameter observation. Hence $f$ is close to $A(X_a,I_m)$. Splitting instead at $X_b$ gives $B(X_b,I_m)$. The real form of (1) now proves (2). This is why the Fibonacci list works. Both sides of **both** splits have lengths already treated.

## 3. The covariance after removing the pins

Assume also the numerical hypothesis with $\rho<1/2$. For each fixed listed $m$, [estimate (2)](WILSON_FOUR_CUT_ANGLES.md#1-the-only-numerical-input) and the row-sum bound give
$$
 \lim_{T\to\infty}\overline{\lim}\ 
             \sup_{|f|\le1}\|P^T f-Q_m f\|_2=0 .
$$
Indeed along a contrary sequence with $T$ tending to infinity, every update error tends to zero by the first estimate in (4) there, whose error bound is uniform in $T$. Apply (2) above, noting $Q_m P^T=Q_m$. Alternatively impose the successive agreement moduli in a diagonal selection as in §2. No uniformity in $m$ is needed.

In the second estimate in (4) there take the ordered limits **at fixed** $T$ before taking $T$ large. If $f,g$ are real, bounded by one, and depend on sets of interior sites $A,B$ respectively, with arbitrary dependence also on the pins, the result is
$$
   \boxed{\displaystyle
     \overline{\lim}\left|\mathbb E[fg]-\mathbb E[(Q_m f)(Q_m g)]\right|
          \le \sum_{i\in A,\ j\in B}
                  \frac{r^{|i-j|}}{\sqrt{1-4\rho^2}},
        \qquad r=\frac{1-\sqrt{1-4\rho^2}}{2\rho}.}                 \tag{3}
$$
Indeed all initial update norms are at most one and vanish at sites off the respective supports. The qualitative hypotheses affect neither the coefficient nor the rate. On the other hand, (3) still contains the common response to two endpoint fields. The passage removing this term uses the [exterior estimate](WILSON_EXTERIOR_PREDICTION.md), applied to filtered local readings.

