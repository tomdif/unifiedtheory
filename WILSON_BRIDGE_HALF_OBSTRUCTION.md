# A strictly positive semigroup can lose almost all the midpoint variance

29 December 2026 · Counterexamples for the [middle-cut approach](WILSON_MIDDLE_CUT_PAIRS.md) · [Weighted identity](WILSON_FOUR_BRIDGE_WEIGHTS.md) · [Checks](scripts/wilson_middle_cut_checks.py) · [Scalar deductions](UnifiedTheory/Audit/WilsonMiddleCutBounds.lean)

## 1. The limitation

Let $X_t$ be a finite reversible stationary continuous-time Markov chain with uniform invariant law, symmetric unit rates on the edges of a connected graph and positive transition kernels at every positive time. For a real reading $f$ use
$$
  D_h(f)=\mathbb E\operatorname{Var}(f(X_0)\mid X_{-h},X_h),\qquad
  B_h(f)=\tfrac12\mathbb E|f(X_{-h})-f(X_h)|^2 .
$$
For every fixed $h>0$ there is a sequence of these chains and bounded **first nonconstant eigenfunctions** $u$ with variance tending to one such that
$$
                          \boxed{D_h(u)/B_h(u)\to0.}               \tag{1}
$$
In particular no positive fraction follows from strict kernel positivity, positive transfer spectrum, reversibility, existence of all positive fractional times and the absence of small individual nonzero transition rates. The example has no claim to be a Wilson transfer. Its purpose is to identify what a proof using only those properties would miss.

Even in three states the critical fraction can fail for a positive definite symmetric stochastic matrix. Take
$$
       P=\frac1{10000}\begin{pmatrix}
        6900&3000&100\\3000&6999&1\\100&1&9899
       \end{pmatrix}.
$$
The matrix is positive definite by strict diagonal dominance. For the one-step prediction $f=P1_{\{3\}}$, the ratio for one step on either side is between $426/1000$ and $427/1000$. In fact with $a_y=P_{xy}P_{yz}$ and $A=\sum_y a_y$, the two numbers are
$$
 D=\tfrac13\sum_{x,z}\left(\sum_y a_y f_y^2-\frac{(\sum_y a_y f_y)^2}A\right),
       \qquad B=\tfrac16\sum_{x,z} A(f_x-f_z)^2.
$$
Direct rational substitution proves the inequalities. We use a separate family to get (1), with the continuous-time property included.

## 2. Two hypercubes connected at the origin

Use $\{\pm1\}\times\{0,1\}^d$. Each of the $d$ bits flips independently at unit rate. The sign flips at unit rate only at the zero bit vector. There is a single edge connecting the two cubes. The equilibrium sign $s$ takes its two values with equal probability, independently of the bits. Use the stationary process on $[-h,h]$, write $N$ for the number of sign changes there, and put
$$
      \mu=\mathbb EN=2h\,2^{-d},\qquad
      A_d=\int_0^{2h}\left(\frac{1+e^{-2t}}2\right)^d dt
                  \le e^{4h}/d .                                   \tag{2}
$$
For the bound, the one-bit probability of a one at $t$ starting from zero is $p(t)=(1-e^{-2t})/2\ge e^{-4h}t$ on this interval. Conditional on the bit path the sign changes are a Poisson process with intensity one at its zero times and zero elsewhere. The probability of a return to the origin at lag $t$ gives
$$
             \mathbb E[N(N-1)]\le 2\mu A_d,\quad
       \Pr(N=1)\ge \mu(1-2A_d),\quad
       \Pr(N\ge2)\le\mu A_d .
$$
The bound on $\Pr(N=1)$ uses $N\le N(N-1)$ on $N\ge2$. Hence
$$
                    B_h(s)\ge2\mu(1-2A_d).                         \tag{3}
$$

Use the following predictor of the middle sign. For equal endpoint signs return that sign. Otherwise count the fraction of ones in the **left** endpoint. If below $p(h)$, return the right sign, and if above or equal return the left sign. For a single sign change at time $-h+t$ this estimates whether $t<h$.

Bound the error from paths with one change by the expected count of change times for which this classifier misreads the side of $h$, **without** requiring that change to be unique. For a time $t$ the intensity restricts the bit process to zero there. Under this restriction the bits at the left endpoint are independent Bernoulli variables of parameter $p(t)$ by reversibility. Conditioning also on no other changes could destroy this product law. The derivative $p'(t)\ge e^{-4h}$ and the variance bound for the fraction of ones give by Chebyshev an error probability at most
$$
                \min\left(1,\frac{e^{8h}}{4d(t-h)^2}\right)
$$
at each counted time, using one at the midpoint. Averaging this bound over $0\le t\le2h$ gives at most $e^{4h}/(h\sqrt d)$ by splitting at $|t-h|=e^{4h}/(2\sqrt d)$ or extending the integral to the line. Including multiple changes and using the squared loss of four for a wrong sign yields
$$
              D_h(s)\le4\mu\left(A_d+\frac{e^{4h}}{h\sqrt d}\right).
                                                                    \tag{4}
$$
Thus already $D_h(s)/B_h(s)=O_h(d^{-1/2})$. The visible sign changes rarely, but the bits record when the change could have occurred.

## 3. The first eigenfunction

The nonnegative generator on sign-even functions is the hypercube Laplacian $L$, with Walsh eigenvalues $2|A|$ on the characters indexed by subsets $A$. On sign-odd functions it is $L+2\,1_{\{0\}}$, with the second term multiplication. Its first eigenvalue $\lambda$ lies in $(0,2^{1-d}]$ by connectedness and the constant trial. Its second is at least two by the variational principle on the mean-zero subspace. Thus for $d\ge2$ the first nonconstant eigenfunction of the full chain is $u(s,x)=s g(x)$ where $\mathbb E_x g=1$ can be imposed since this energy lies below two.

Use normalized Walsh coefficients. Averaging the eigenvalue equation gives $\lambda=2^{1-d}g(0)$. All nonconstant coefficients satisfy
$$
                    \widehat g(A)=-\lambda/(2|A|-\lambda).
$$
For $k=|A|>0$, $2k-\lambda\ge k$. Using $1/k\le2/(k+1)$ and $1/k^2\le6/((k+1)(k+2))$, the binomial sums give
$$
   \|g-1\|_\infty\le\frac{8}{d+1},\qquad
   \|g-1\|_2^2\le\frac{96\,2^{-d}}{(d+1)(d+2)}.                     \tag{5}
$$
Indeed the sums with denominators $k+1$ and $(k+1)(k+2)$ are bounded by $2^{d+1}/(d+1)$ and $2^{d+2}/((d+1)(d+2))$. Consequently $\lambda\sim2^{1-d}$ and
$$
       B_h(u)=(1-e^{-2h\lambda})\|u\|^2\sim2\mu,\qquad
          \sqrt{D_h(u)}\le\sqrt{D_h(s)}+\|g-1\|_2 .
$$
The last inequality is the contraction of the orthogonal residual about the endpoints. This proves (1) and the stated variance assertion. If a bound of one is desired, divide $u$ by $1+8/(d+1)$.

One can also use a prediction of an event. Put $f=e^{-a L_{\rm full}}s$ at any fixed $a>0$. Then $\|f-e^{-a\lambda}u\|_2\le \|g-1\|_2$ by contraction. The square roots of $D_h$ and $B_h$ are seminorms bounded by $\|\cdot\|_2$ and $\sqrt2\|\cdot\|_2$, respectively. The same ratio therefore tends to zero for $(1+f)/2$, the conditional probability of a positive sign at time $a$. The denominator with $kh$ for any fixed integer $k$ also gives a vanishing ratio.

## 4. Effect on the additive comparison

In a stationary reversible chain with a true transfer semigroup, $u$ has best additive predictor $y(u(X_{-h})+u(X_h))/(1+y^2)$ with $y=e^{-h\lambda}$. Its residual is orthogonal to either endpoint space since the conditional predictions of the middle and opposite endpoint from one endpoint are respectively $yu$ and $y^2u$. This predictor meets the [norm cap](WILSON_BRIDGE_COEFFICIENT_LIMIT.md). The additive cost is $(1-y^2)\|u\|^2/(1+y^2)$ and its ratio to $B_h$ tends to $1/2$. The nonlinear improvement is therefore asymptotic to $B_h(u)/2$, of first order in $\lambda$. This explains why controlling only the additive predictor cannot justify a comparable lower bound for the actual resampling variance.

These examples do not violate an ordered inequality with an absolute error vanishing with the mesh simply by taking $d\to\infty$, since $B_h$ itself then vanishes. They rule out a uniform **relative** lower estimate from the listed properties alone. For a counterexample to a proposed universal vanishing-error assertion one can first fix $d$ large enough for a strict violation, and sample the same continuous-time chain at arbitrarily fine time spacing on longer and longer periodic rings. The extra antipodal cut becomes independent in the large-period limit, by the positive spectral gap at that fixed $d$. The corresponding pair coordinates then have the same costs for the local sign prediction. See the finite-ring detail below.

For that last assertion use $T=\exp(-L_{\rm full}/D)$ at mesh $D$ and take integer $h,a$. Between prescribed times the products depend exactly on the physical lengths. In (1) of the [four-kernel calculation](WILSON_FOUR_BRIDGE_WEIGHTS.md#1-the-periodic-density-including-the-interchange-of-the-two-copies) the long kernels tend entrywise to the constant stationary kernel. The probability of the future sign given the pair at zero is the ordinary bridge prediction to the antipodal value, and converges uniformly on the finite space to the stated one-endpoint prediction. The pair law and its conditional resampling converge by finite summation with strictly positive denominators. This justifies the assertion for those auxiliary models only.
