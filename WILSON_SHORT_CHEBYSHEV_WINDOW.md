# Recovering the spectral edge from a fixed short time window

27 December 2026 (New York) · Proof for review · [Three probabilities](WILSON_THREE_PROBABILITIES.md) · [Finite matrix version](WILSON_WORD_PROBABILITY_DEFECT.md) · [Exact controls](scripts/wilson_quadratic_moment_check.py)

## 1. One scalar per resolution

In the setting of the [local result](WILSON_THREE_PROBABILITIES.md) fix one nonempty ordered primary word $A$ in an arbitrarily small positive-time open box. Write
$$
      C(s)=S((\Theta A)\tau_s A)
              =\int_{[0,\infty)}e^{-sE}\,d\mu(E),\qquad
      g=\inf\operatorname{supp}\big(\mu|_{(0,\infty)}\big),
$$
with $g=+\infty$ for the zero restriction. The values are **uncentered**. Fix $\delta,a>0$ and let $T_n$ be the first-kind Chebyshev polynomial. For each $n\ge1$ compute
$$
 \begin{split}
  \sum_{j=0}^{2n} c_{nj} x^j &= T_n\big(2(1+a/n)x-1\big)^2,\\
  S_n &= \sum_{j=0}^{2n} c_{nj}
        \big[C(\delta j/n)-C(\delta j/n+\delta)\big].
 \end{split}                                                       \tag{1}
$$
All delays belong to $[0,3\delta]$. All coefficients are rational for rational $a$. Then $S_n\ge0$ and
$$
     \boxed{\displaystyle
     \lim_{n\to\infty}\frac{\log(1+S_n)}{\sqrt n}
                         =4\sqrt{(a-\delta g)_+}.}                 \tag{2}
$$
In particular, if for every such word the liminf is at most the **same** $\eta<4\sqrt a$, the selected Wightman mass gap is at least
$$
                         \frac{a-\eta^2/16}{\delta}.               \tag{3}
$$
An arbitrarily small strict improvement suffices, provided it holds uniformly in the limiting exponent. Onsets and prefactors can depend arbitrarily on the individual words. By [the local result §§4–5](WILSON_THREE_PROBABILITIES.md#4-arbitrarily-short-intervals-of-time-translations) it suffices to have absence of the specified open energies for those words in the unselected hierarchy. There is no uniform improvement proved here for the Wilson law.

## 2. Proof and a finite inequality

Put $x=e^{-\delta E/n}$ and $y_n(E)=2(1+a/n)x-1$. By (1)
$$
             S_n=\int (1-e^{-\delta E})\,T_n(y_n(E))^2\,d\mu(E).
                                                                    \tag{4}
$$
The zero mode vanishes exactly. For $E\ge a/\delta$ we have $-1<y_n(E)\le1$ by $1+a/n\le e^{a/n}$, so the square is at most one. If $E<a/\delta$, then
$$
        y_n(E)=1+\frac{2(a-\delta E)}n+O(n^{-2}),\qquad
        \sqrt n\operatorname{arcosh} y_n(E)
                                \longrightarrow 2\sqrt{a-\delta E}.
$$
Here $E$ is fixed and $y_n(E)>1$ eventually. Above one use $T_n(y)=\cosh(n\operatorname{arcosh}y)$. Since $y_n$ decreases, the square on $E\ge g$ is bounded by $\max(1,T_n(\max(1,y_n(g)))^2)$ for finite $g$. This gives the upper limit in (2) and the trivial empty case is immediate.

For the reverse estimate when $g<a/\delta$, take $g<b<a/\delta$. The weight $w_b=\int_{(0,b]}(1-e^{-\delta E})\,d\mu(E)$ is strictly positive, also when $g=0$ and the atom at zero is large. For each $n$ with $y_n(b)>1$,
$$
              w_b\le \frac{S_n}{\cosh^2(n\operatorname{arcosh}y_n(b))}. \tag{5}
$$
Taking the lower limit and then $b\downarrow g$ proves (2). This argument covers singular measures and arbitrarily small residues. A finite upper bound in (5) is a bound on weight. It does not exclude a state of smaller weight.

If *any* gap is the goal one may take $\delta=a=1$. The exponent four itself is obtained for every gapless spectrum with nonzero measure arbitrarily close to zero. In particular neither the order of vanishing of a continuous density nor its overall normalization changes that exponent.

## 3. Which data and how much precision

For data using just generic convergence, at each **fixed** $n$ approximate the two copies of $A$ by independent slightly perturbed placements with all spatial projections distinct across both copies, as in [the matrix argument](WILSON_WORD_PROBABILITY_DEFECT.md). Round each delay to that same intermediate grid before embedding in the finer grids. No two times meet in a pairing. Compute the true primary cross pairings, take the mesh and period limits along the extraction, then refine the intermediate grid. By the generic limits and continuity these recover the finitely many $C$ in (1). This argument neither needs nor asserts convergence of the original diagonal at tied coordinates. In particular the large-$n$ limit comes **after** these operations.

The coefficient cost before combining repeated delays is
$$
           \sum_j |c_{nj}| = T_n(3+2a/n)^2 .
$$
Indeed the degree-$n$ polynomial before squaring has positive roots and alternating signs. Evaluate the square at $-1$ and use parity. A uniform absolute error $e_n$ on the correlations can cost $2e_n T_n(3+2a/n)^2$. This can be exponentially large in $n$ even though the end result has only root-exponential growth. The point of (1) is an analytical test. A stable implementation with ordinary noisy measurements is not claimed.

For an equivalent single scalar over words, enumerate the rational words with a countable spanning or dense list of labels as in [the matrix test](WILSON_WORD_PROBABILITY_DEFECT.md). Sum their $S_n$ with weights $2^{-j}/(1+C_j(0))$, retaining just the first $n$ words. The upper estimate in §2 now has total mass at most one and uses $g=\inf_j g_j$. For every $b>g$ at least one fixed retained word eventually supplies a strictly positive weight in (5). This proves the same limit formula. Extension to all placements uses continuity of the moments of $e^{-E}$, including the total mass, and uniform polynomial approximation as in the phase argument.

## 4. Controls on measures with known support

The [checker](scripts/wilson_quadratic_moment_check.py) uses $a=\delta=1$. For the probability laws $E^k e^{-E}dE/k!$, the exact samples are $C(j/n)=(n/(n+j))^{k+1}$. It evaluates (1) over integers with a common denominator, including **all** cancellations. It also adds $10^{-30}$ times the $k=7$ law to the unit atom at $\log 4$. For that atom the test is bounded above by $3/4$. Here are the first sampled powers of two at which $S_n>1$.

| Spectral measure | First such sampled $n$ | $\log(1+S_{1024})/\sqrt{1024}$, rounded down |
|---|---:|---:|
| $k=1$ | 4 | 3.584175 |
| $k=7$ | 64 | 2.834158 |
| atom plus small $k=7$ component | 1024 | 0.675484 |

The limiting exponent is four in all three cases. At $n=1024$ even the coefficient sum has decimal logarithm between 1567 and 1568. The [record](data/wilson_quadratic_moment_check.json) includes the tests through that point. The nonrational arithmetic is checked at 160 and 256 bits.

For [the three-delay criterion](WILSON_THREE_PROBABILITIES.md), take $q=1/2$, $t=0$ and the half-time multipliers $x=1/2,9/10$ with weights $1-\epsilon,\epsilon$, $0<\epsilon\le 1/2$. The scalar test is positive since $(1-x^2)(q-x^2)$ averages to a positive number. The linear combination of the half-time translate with $-1/2$ times the original word inserts $(x-1/2)^2$. The fast atom disappears and the sign is strictly negative. The script checks the matrix determinant and that direction through $\epsilon=10^{-200}$, the private-randomization identity on 15,360 discrete outcomes, and the multiplicity identities in 1,839 cases. These are controls, with **no** measured or assumed value for a Wilson spectral edge.

