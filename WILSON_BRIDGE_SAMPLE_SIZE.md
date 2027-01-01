# Reducing the number of sampled cuts in the invariant test

28 December 2026 · Finite probability bound · [Bridge test and definitions](WILSON_BRIDGE_SIGN_TESTS.md) · [Thresholds](WILSON_INVARIANT_PERSISTENCE.md)

## 1. One power of the inverse scale

In the [64 decision experiment](WILSON_BRIDGE_SIGN_TESTS.md#1-a-finite-test-with-no-eigenfunctions-supplied) replace the number of independent cut samples by
$$
      L=a+2Qv,\qquad d=e^{-L},\qquad
                 N_c=\lceil10^6(1+L)e^L\rceil .                    \tag{1}
$$
This replaces $e^{2L}$ in the earlier bound. Both the persistence test (2) and the direct matrix test (5) there remain sufficient with the same thresholds. The size still grows exponentially in $L$, which can itself be extremely large. The estimate below uses a rank-one trace exponential argument and a two-dimensional lower estimate. It does not require a spectral separation at the boundary of the sampled plane.

## 2. Two concentration estimates

Let $X_i=g_i\otimes g_i$ be independent samples on a real separable Hilbert space with $\|g_i\|\le1$, common law, mean $C$, and $\widehat C$ their average over $N$ samples. For any fixed orthogonal projection $F$, if $\|FCF\|\le h$ with $h>0$, then for $\theta,t>0$ with $N\theta t\ge1$,
$$
   \Pr\{\|F\widehat C F\|\ge t\}
       \le (2/h)\exp\{-N[\theta t-(e^\theta-1)h]\}.                \tag{2}
$$
Here is a direct proof. For a positive finite-rank $A$ and $X=u\otimes u$, $\|u\|\le1$, set $f(x)=\operatorname{Tr}(e^{A+xX}-I)$, on the finite span of their ranges. Write $B=A+xX$. Differentiating the exponential series gives
$$
    f'(x)=\langle u,e^B u\rangle,\qquad
    f''(x)=\int_0^1\langle u,e^{sB}u\rangle
                      \langle u,e^{(1-s)B}u\rangle\,ds\le f'(x).
$$
For the integral identity one can expand the two power series and integrate the monomials. For the inequality use scalar Hölder on the spectral weights of $u$, giving a product bounded by $\|u\|^2\langle u,e^B u\rangle$. Thus $f(\theta)\le f(0)+(e^\theta-1)f'(0)$. For $A$ the previous sum times $\theta$ and $u=Fg_i$, the conditional mean of $f'(0)$ is at most $1+h f(0)$ by $\operatorname{Tr} FCF\le1$ and positivity of $e^A-I$. Iteration bounds the expected trace excess by $[(1+(e^\theta-1)h)^N-1]/h$. The stated event forces trace excess at least $\tfrac12 e^{N\theta t}$, giving (2).

For the leading $j=1$ or 2 eigenvectors of $C$, suppose $\lambda_j(C)\ge d>0$. Compress the vectors to these coordinates and divide each coordinate by the square root of its population eigenvalue, giving $w$. Then $\mathbb E w w^\top=I_j$, $\|w\|^2\le1/d$. The expected squared Hilbert–Schmidt error of their empirical second moment about $I_j$ is at most $j/(Nd)$, by independence and $\mathbb E\|w\|^4\le j/d$. It follows by min-max that
$$
          \Pr\{\lambda_j(\widehat C)<0.9\,\lambda_j(C)\}
                                       \le 100j/(Nd).               \tag{3}
$$
The proof applies at repeated eigenvalues with any fixed choice of population eigenvectors.

## 3. The invariant bridge plane

Apply (2) to the projected columns of [the bridge construction](WILSON_BRIDGE_SIGN_TESTS.md#2-why-a-low-invariant-state-is-detected). Write $\lambda_i$ for the population eigenvalues of $C$, $\mu_i$ for the sample eigenvalues, and $y=e^{-2Qv}$. Thus $\lambda_1=1/z_{2l}$ and $\lambda_1 y\ge d$. The following applications of (2) each have failure probability below $10^{-3}$.

* At $F=I$, $h=\lambda_1$, $\theta=1/8$, $t=1.25\lambda_1$, the exponent in brackets is at least $0.02\lambda_1$.
* Whenever $\|FCF\|\le0.0004 b_0$ for a fixed $b_0\ge d$, use $h=0.0004 b_0,\ t=0.002 b_0,\ \theta=1$. The exponent in brackets is at least $0.001 b_0$.

Indeed both prefactors are at most $5000 e^L$, whereas $N_c d\ge10^6(1+L)$. Also $100j/(N_c d)\le0.0002$. The bounds can be combined without independence of the tests.

Suppose first that the scaled invariant gap is at most $Q$. Then $\lambda_2\ge\lambda_1 y\ge d$. With probability at least $0.99$ we have $\mu_2\ge0.9\lambda_2$ by (3), $\mu_1\le1.25\lambda_1$ and
$$
                \|F\widehat C F\|\le0.002\lambda_2 ,
$$
where $F$ now projects to invariant energies above $5Q/4$, including the transfer nullspace in this sector. Indeed $\|FCF\|\le e^{-Qv/2}\lambda_2<0.0004\lambda_2$ since $Qv\ge16$. In particular $\mu_2/\mu_1\ge(0.9/1.25)y>y/2$.

For any unit vector $w$ of the sampled two-plane we have $\mu_2 w\otimes w\le\widehat C$ in quadratic form order. Thus
$$
  \|Fw\|^2\le0.002/0.9,\qquad
  \langle w,(1-K)w\rangle
                  \le 5/64+0.002/0.9<0.081 .
$$
Use the same angular list. One decision has both nodal squared norms above $0.43$. Both compression norms for that split exceed $1-0.081/0.43>0.81$. The lower bound $0.81^{256/255}e^{-1/255}>0.80$ suffices in [both probability tests](WILSON_INVARIANT_PERSISTENCE.md#3-physical-choices-and-a-finite-tolerance). This proves the detection claim with (1).

Conversely for a scaled invariant gap at least $2Q$, project orthogonally away from the true leading vector. Now $\|FCF\|\le y^2\lambda_1\le0.0004 y\lambda_1$. Use the second application of (2) with $b_0=y\lambda_1$ and (3) with $j=1$. With probability at least $0.99$, min-max gives $\mu_2\le0.002y\lambda_1$ and $\mu_1\ge0.9\lambda_1$, proving the small-ratio conclusion. For the persistence scores the high-gap estimate at $16Q$ holds deterministically as before.

The estimates are conditional on the true probability of the sampled cut and access to the actual bridge densities. Real bounds for these probabilities, including their dependence on physical size and coupling, remain the central missing step.

## 4. Checks

The [finite replay](scripts/wilson_bridge_sample_size.py) and [record](data/wilson_bridge_sample_size.json) include 384 rank-one exponential increments, 2,016 scalar spectral comparisons and 30 expectation bounds from enumerating 2,178 independent words. The [Lean inequalities](UnifiedTheory/Audit/WilsonBridgeSampleSize.lean) and [axiom list](scripts/CheckWilsonBridgeSampleSize.lean) cover ten scalar steps including the trace recursion, sample loss, projection and test margins. The probability and spectral arguments are given above.

