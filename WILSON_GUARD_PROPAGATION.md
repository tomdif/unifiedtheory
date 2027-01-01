# Propagation on a marginal of alternating time bands

27 December 2026 (New York) · Finite proof for review · [Conditional band locality](WILSON_GUARD_INFORMATION.md#3-marginal-on-spaced-time-bands) · [Heat propagation](WILSON_HEAT_PROPAGATION.md) · [Agreement condition](WILSON_GUARD_AGREEMENT.md)

## 1. A variance test with an absolute allowance

Let $k$ be a multiple of 8. Use any probability law of $k$ standard Borel variables in circular order, one variable for each band. Assume the following averaged independence estimate with error $\epsilon$ for each band. Whenever conditioning on a sublist of other variables that contains both neighbors, the joint law of that band and all other unconditioned bands is within TV $\epsilon$ of the product of their conditional marginals **on average** over the conditioning list. In particular we may condition on all bands but two nonneighbors. This is [estimate (4)](WILSON_GUARD_INFORMATION.md#3-marginal-on-spaced-time-bands) for the intermediate Wilson record under the stated history inputs. For the marginal on ordered complete time cuts of a nearest-slice Wilson transfer the error is zero.

Let $P_i$ denote conditional expectation given all bands except $i$. Put $D_i=1-P_i$, $L=\sum_i D_i$ and $S_t=e^{-tL}$. Write $\mathcal A,\mathcal B$ for the two parity records and set
$$
    R(h)=\mathbb E\operatorname{Var}(h\mid\mathcal A)
               +\mathbb E\operatorname{Var}(h\mid\mathcal B).
$$
Use a parameter $u\ge1$ with
$$
                   k\ge 16u,\qquad \epsilon\le k^{-8} e^{-12u}.
$$
For all real $h$ with values in $[-1,1]$ suppose
$$
            R(h)\ge \gamma(\operatorname{Var}h-\eta),\qquad
                        \gamma\ge 256 u^2/k^2,\qquad\eta\ge0.      \tag{1}
$$
For two real tests $f,g$ with values in $[-1,1]$ supported on sets of band indices at circular distance at least $k/4$, we then have
$$
              \boxed{\quad|\operatorname{Cov}(f,g)|
                                      \le 10 e^{-u}+\eta .\quad}   \tag{2}
$$
In particular the sets may be $\{0,k/4\}$ and $\{k/2,3k/4\}$. The proof only needs (1) on the heat evolutions of the two tests. If all conditional expectations preserve a symmetry subspace containing the tests, one may restrict (1) to that subspace. We do not require a spectral gap for each pinned conditional law.

## 2. Robustness of the projection estimates

For $|h|\le M$ and any probability law $\nu$, the mean conditional variance given a sublist is the infimum of $\mathbb E_\nu(h-a)^2$ over functions $a$ of that sublist with $|a|\le M$. Thus it changes by at most $4M^2\,{\rm TV}(\nu,\nu')$ on replacing the law, since the integrand ranges from zero to $4M^2$.

Condition on the even list. Its conditional odd law differs in mean TV by at most $(k/2-1)\epsilon$ from the product of its conditional marginals, by splitting off one odd variable at a time. In that product law the total variance is at most the sum of the individual mean conditional variances given all other odd coordinates. For example this follows by the orthogonal expansion of commuting coordinate expectations and their complements, since a nonconstant component is counted at least once. Change each of the $k/2+1$ quantities back and integrate. Do the same for the other parity. Therefore
$$
    \mathcal E(h)=\sum_i\|D_i h\|^2
          \ge R(h)-2 M^2 k^2\epsilon.                              \tag{3}
$$

We also need the following inequality for nonneighbors $i\ne j$:
$$
                   \langle D_i h,D_j h\rangle
                                  \ge -16 M^2\epsilon .            \tag{4}
$$
Condition on all other bands and write $\mu$ for the conditional two-band law, $\pi$ for its product of marginals, $v={\rm TV}(\mu,\pi)$. For either coordinate conditional expectation the $L^1(\mu)$ cost of replacing it by that for $\pi$ is at most $2Mv$. Indeed the conditioning marginals coincide, and $v$ is the mean distance between the conditional laws. In the product of the two residuals this replacement costs at most $8M^2 v$, using the bound $2M$ on each residual. Changing the integrating measure to $\pi$ costs at most another $8M^2 v$. In the product law the residual projections commute so their cross term is nonnegative. This proves (4) after averaging. The comparison allows large maximal correlation at exceptional conditioning values.

## 3. Propagation and relaxation at one time

Take
$$
        \theta=8u/k,\qquad t=u/(4\theta^2)=k^2/(256u).
$$
The heat semigroup preserves constants and the interval $[-1,1]$, by the Poisson series with transition matrix $k^{-1}\sum_i P_i$. For $h=S_v(f-\mathbb Ef)$ use $M=2$ and weights $w_i=\sinh(\theta d(i,\operatorname{supp} f))$, with $d$ the index circle distance. As in [the propagation identity](WILSON_HEAT_PROPAGATION.md#1-only-the-norms-of-the-observations-enter),
$$
 \begin{aligned}
 W&=\sum_i w_i^2\|D_i h\|^2,\\
 W'&=-2\Big\|\sum_i w_i D_i h\Big\|^2-
              \sum_{i,j}(w_i-w_j)^2\langle D_i h,D_j h\rangle\\
   &\le 8\theta^2(W+\mathcal E(h))+64 k^2 e^{\theta k}\epsilon.
 \end{aligned}
$$
The two neighbors cost at most $2(e^\theta-1)^2\le8\theta^2$ since $\theta\le1$. All other ordered pairs use (4) and $|w_i-w_j|^2\le e^{\theta k}$. The initial weighted quantity is zero. The source $B=64 k^2 e^{8u}\epsilon$ satisfies $B(t/2)^2\le1$ from the assumed error. The same holds for $g$. The [inhomogeneous propagation bound](WILSON_HEAT_PROPAGATION.md#3-averaged-errors) thus yields
$$
     |\langle f-\mathbb Ef,(1-S_t)(g-\mathbb Eg)\rangle|
           \le 8\exp(-\theta k/4+4\theta^2t)=8 e^{-u}.             \tag{5}
$$

For $V(v)=\operatorname{Var}(S_v f)$ use the **uncentered** evolution in (1) and (3) with $M=1$. Then
$$
              V'=-2\mathcal E(S_v f)
                       \le-2\gamma(V-\eta)+4 k^2\epsilon .
$$
Since $V(0)\le1$, at $v=t/2$ we get
$$
        V(t/2)\le e^{-\gamma t}+\eta+2k^2\epsilon/\gamma
                           \le 2e^{-u}+\eta .
$$
The same bound for $g$ and Cauchy–Schwarz control the missing $S_t$ term in (5). This proves (2). When one has (1) directly for the single-band form $\mathcal E$ instead of $R$, the proof omits (3). No parity independence hypothesis beyond the individual nonneighbor comparisons is needed in that variant.

The power $k^{-2}$ in (1) refers to individual rate-one band updates. The $u^2$ factor permits the absolute covariance to be of order $e^{-u}$. The application to physical cubes will take $u=O(\log\log P)$ at late sizes.
