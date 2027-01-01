# Moving the earlier cut back lowers the required fraction to one over the window length

27 December 2026 (New York) · Conditional proof for review · [One-step argument](WILSON_PINNED_PREDICTION.md) · [Examples](WILSON_PREDICTION_THRESHOLD.md) · [Binary test](WILSON_PREDICTION_DYNAMICS.md)

## 1. A sufficient inequality linear in the four-cut law

Use the ordinary isotropic Wilson four-cubes of [the one-step proof](WILSON_PINNED_PREDICTION.md) at their actual bare parameters. Take fixed integers $\ell\ge1,\ a\ge2$. Put $d=\ell D$, $s=PD$ even as there. For each fixed $j\ge0$ record only
$$
          W=X_{s/2},\quad U=X_{(j-a)d},\quad
          X=X_{jd},\quad Y=X_{(j+1)d}.
$$
For every pair of real tests with $|A|,|B|\le1$, consider
$$
 \boxed{\qquad
     \mathbb E\big(A(X,W)-B(U,Y,W)\big)^2
          \ \ge\ c\,\mathbb E\big(A(X,W)-A(U,W)\big)^2-e_j .
              \qquad}                                             \tag{1}
$$
The same $A$ is applied at both cuts on the right. Each side is an ordinary expectation in the **same** four-cut distribution. No simulated bridges, conditional ratios or test-dependent partition functions enter. The functions can be required to be separately gauge invariant on each cut. The hypothesis is uniform over the allowed tests at each mesh.

Under the [reconstruction hypotheses](WILSON_LOCAL_TO_SELECTED.md#1-statement) the following **open input** suffices for a positive selected gap:
$$
       \frac1{a+1}<c<1,\qquad
          \limsup_{P\to\infty}\limsup_{D\to\infty} e_j=0
                                 \quad\text{for each fixed }j\ge0. \tag{2}
$$
The errors are nonnegative. These are ordered limits along the selected construction. In particular there is no observation on a new aspect ratio. The constant $c$ can be small. For instance one could use $a=100$, $c=1/64$.

For the rate let $z>1$ be the unique root
$$
          \sum_{k=1}^a z^{-k}=(1-c)/c .
$$
Then the positive energy threshold satisfies
$$
                        \boxed{\quad m\ge\frac{\log z}{2\ell}.\quad}         \tag{3}
$$
The left side of the root equation decreases from $a$ to zero. Both $a$ and $\ell$ are fixed before the limits.

The following weaker version of (1) is enough. Replace the right squared error there by the best prediction error using $(U,W)$:
$$
       \mathbb E\operatorname{Var}(A(X,W)\mid U,Y,W)
           \ge c\,\mathbb E\operatorname{Var}(A(X,W)\mid U,W)-e_j. \tag{4}
$$
This follows from (1) by taking the true conditional mean for $B$. For gauge-invariant $A$ that mean has an invariant version, by the gauge symmetry on the different slices. An even weaker hypothesis needs (4) only on the prediction functions appearing in §2. The advantage of (1) is the absence of optimization inside an individual integrand, at the price of using the particular early prediction $A(U,W)$.

## 2. A many-step inequality for nonnegative increments

Take a real reading $F$ as in [the finite difference argument](WILSON_PINNED_PREDICTION.md#2-a-finite-bound-for-a-difference-of-reflected-correlations). Fix $n\ge1$ and set $F_n=\tau_{nd}F$. Start the reveals at $-a$ instead of $-1$. Use
$$
       M_i=\mathbb E[F_n\mid W,X_{id}],\qquad
          b_i=\|M_i-M_{i-1}\|_2^2\quad(-a<i\le n).
$$
The same arc factorization gives a bounded martingale. For $j=0,\ldots,n-1$, use $A=M_j$ and put
$$
               x=\sum_{i=j-a+1}^{j} b_i,\qquad y=b_{j+1}.
$$
The one-sided error in (4) equals $x$ by orthogonality. Conditioning also on $Y$ leaves error at most $xy/(x+y)$ as before: the inner product of $M_j-M_{j-a}$ with $M_{j+1}-M_{j-a}$ is $x$, and the latter difference is measurable on $(U,Y,W)$ with squared norm $x+y$. This includes $x+y=0$ by taking the bound zero. The scalar tangent inequality in [that argument](WILSON_PINNED_PREDICTION.md#2-a-finite-bound-for-a-difference-of-reflected-correlations) therefore gives
$$
                 b_{j+1}\ge \frac{c}{1-c}
                        \sum_{i=j-a+1}^{j} b_i
                            -\frac{e_j}{(1-c)^2}.                  \tag{5}
$$
Double the error for complex $F$. The recurrence adds the **whole** preceding window of increments. Taking only the largest one would lose the small threshold in (2).

Let $r=c/(1-c)$ and use the nonnegative sequence
$$
       h_0=1,\qquad h_i=0\quad(i<0),\qquad
       h_k=r\sum_{v=1}^a h_{k-v}\quad(k>0).
$$
Dropping the initial negative-index $b_i$ and iterating (5) proves
$$
         b_n\ge h_n b_0-\frac{2}{(1-c)^2}\sum_{j=0}^{n-1}h_{n-1-j}e_j .
$$
Each negative error here propagates linearly by the same recurrence. In particular no small error has been multiplied by an uncontrolled number of spatial sites. The anchor and reflection comparison in [§3](WILSON_PINNED_PREDICTION.md#3-why-this-controls-energy-differences) gives $C(2nd)-C(2(n+1)d)\le b_0$ and $b_n\le1$.

Now $h_k/z^k$ is a weighted mean of the preceding $a$ values with weights $r z^{-v}$ summing to one. For $1\le k\le a$, $h_k=r(1+r)^{k-1}$, so $h_k/z^k\ge c$ since $z<1+r$. Also $h_0=1$. Thus $c z^k\le h_k\le z^k$ for all $k\ge0$. We have proved the finite inequality
$$
   C(2nd)-C(2(n+1)d)\le
         c^{-1}z^{-n}+\frac{2}{c(1-c)^2}
                            \sum_{j=0}^{n-1}z^{-1-j} e_j .        \tag{6}
$$
Taking the ordered limits at fixed $n$ and then using the positive measure test in that same §3 proves (3). In particular one need not bound errors at offsets growing with the period. A uniform error that vanishes only in the thermodynamic limit is admissible.

## 3. A numerical threshold and a different formulation

For $a=100$, $c=1/64$ one has $\sum_{k=1}^{100}(1.009)^{-k}>63$ by the geometric series, so (3) gives at least $\log(1.009)/(2\ell)$. For $a=2$, $c=2/5$ the root is $(1+\sqrt7)/3$. The latter choice also indicates why a delayed early predictor in (1) can be useful. For independent cuts the best error on the left is exactly **half** the right squared error before multiplication by $c$. Taking $a=1$ in (1) would make the threshold too large even for that example. Formula (4) works also for $a=1$.

There is a version of (4) using only conditional maximal correlation. Given $U,W$ suppose that the conditional correlation of $X,Y$ on centered square-integrable tests is at most $\rho$ except on a set of pin pairs of probability $\delta_j$. Then (4) holds with $c=1-\rho^2$, $e_j=c\delta_j$ by the identity for conditional mean-square prediction and $|A|\le1$. Thus $\rho<\sqrt{a/(a+1)}$ and vanishing pin exceptions suffice. For $a=100$, the critical correlation is above $.995$. The typical-pair condition alone with a larger correlation ceiling gives no such implication by this argument.

Importantly, an additive error tending to zero in (1) or (4) need not imply a uniform conditional maximal correlation bound. Rare events at the observed cuts as well as rare pins are allowed by the additive-error formulation. The argument tests the information in a fresh observation over what has already been predicted, so an exactly repeated stationary label incurs no cost.
