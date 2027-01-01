# Mean-square recovery of a whole time-slice state

28 December 2026 · Proof for review given the trace hypotheses · [Timed observation](WILSON_TIMED_VISIBILITY.md) · [Geometry](WILSON_DIAGONAL_SAMPLING.md) · [Uses](WILSON_PROGRESSION_TEST.md)

## 1. No amplitude restriction on the predictor

Use the assumptions of (1) of the first link. In its stationary chain write $X=X_0$, $Y=X_{2/m}$ and $W$ for the whole observed record $\mathcal A_m$. Fix an $x$ index $p$, and a unit vector $f$ in the vacuum probability space at this index through energy $E\le m^4$, not necessarily an eigenvector. At each mesh set
$$
           R(f,W)=\|\mathbb E[f(X)\mid W]\|_2 .
$$
Then
$$
 \boxed{\displaystyle
 \limsup_n\sup_f R(f,W)\le
       1/m+4\sqrt{E/m}+5m\exp\{C m^4-|p|/(20000m)\}.}              \tag{1}
$$
In particular there are constants $C_1,C_2$ such that at $|p|\ge C_1m^5$ the predictable fraction of the variance for $p\ne0$ is at most $C_2(1+E)/m$ in upper mesh limit. This applies to predictors unbounded in amplitude and allows the state to concentrate on rare configurations. For fixed $E,p,m$ all the estimates are uniform on the spectral subspace in question.

Two points allow the use of the earlier bounded-reading theorem.

* For **any finite collection** of complex readings $F_s$ of the record with $\sum_s|F_s|^2\le1$ pointwise, the left side of (1) of the first link can also include a sum over $s$ outside the squared matrix elements, with no change on the right. In the torus pairing take the sum over the reflected pairs with matching $s$. In the two diagonal continuations the single joint insertion has modulus at most one by Cauchy–Schwarz, at every choice of the band paths. The axial coefficients are sums of squares. In the energy-tail bound use $\sum_s|(J_{F_s})_{ij}|^2\le1$, by testing unit linear combinations of the $F_s$. This proves the assertion uniformly including when the number of readings grows with the mesh. Denote by $D_n$ the square root of the corresponding supremum at $L=m^4$, momentum difference at least $|p|$.
* The moduli of translates of $f$ are identical as functions, since translation acts by a character. Functions of $|f|$ have zero $x$ index. Radial truncations with a common Lipschitz bound in sequence norm cost only the one-step energy of $f$ times the squared bound.

## 2. Dyadic truncation at the opposite endpoint

Let $H=H(W)$ be an arbitrary predictor with $\|H\|_2=1$, first bounded above and away from zero on its nonzero set. For $s\in\mathbb Z$ put
$$
 F_s=2^{-s-1}H\,\mathbf1_{\{2^s\le|H|<2^{s+1}\}},\qquad
 g_s(a)=2^{s+1}\min(1,(2|f(a)|/(\epsilon 2^s)-1)_+)
$$
with $\epsilon>0$. Retain just the finitely many bins needed. Then $\sum_s |F_s|^2\le1$ and
$$
  \sum_s |g_s(a)|^2\le25|f(a)|^2/\epsilon^2,\qquad
  \sum_s |g_s(a)-g_s(b)|^2\le16 |f(a)-f(b)|^2/\epsilon^2 .         \tag{2}
$$
For the first use the geometric sum for $2^s<2|f(a)|/\epsilon$. For the second the radial piecewise linear map into the sequence space has only one changing coordinate away from its breakpoints and derivative norm $4/\epsilon$ there.

On the active bin the product $F_s g_s(Y)$ equals $H$ unless $|f(Y)|<\epsilon 2^s$, in which case $|f(X)|\le|f(X)-f(Y)|+\epsilon|H|$. Therefore
$$
 \left|\mathbb E\overline{f(X)}
           \left(H-\sum_s F_s g_s(Y)\right)\right|
               \le 2\sqrt{E/m}+\epsilon .                          \tag{3}
$$
Here Cauchy–Schwarz and the spectral formula give $\mathbb E|f(X)-f(Y)|^2\le4E/m$. Placing the radial factor directly at $Y$ avoids multiplying this error by $1/\epsilon$.

Let $P$ denote the one-tick vacuum Markov operator. Applying (2) to two consecutive slices gives
$$
 \sum_s\langle g_s,(1-P)g_s\rangle\le16E/(n\epsilon^2).
$$
Decompose each $g_s$ into its components through energy $m^4$ and above, including any nullspace in the latter. For $n\ge m^4$ the omitted components have total squared norm at most $32E/(m^4\epsilon^2)$ since $1-e^{-m^4/n}\ge m^4/(2n)$. Thus their contribution in (3) costs at most $6\sqrt E/(m^2\epsilon)$ by Cauchy–Schwarz and stationarity. The retained components have zero $x$ index. The sum of their matrix elements is at most $5D_n/\epsilon$ by the first point of §1, (2), and Cauchy–Schwarz over the bins. Conjugation by the Perron vector is an isometry between the stationary and Haar spaces. Altogether
$$
   |\mathbb E[\overline{f(X)}H]|
    \le\epsilon+2\sqrt{E/m}+6\sqrt E/(m^2\epsilon)+5D_n/\epsilon .
$$
By truncation and density this holds for every unit $H$. Take $\epsilon=1/m$, use $6/\sqrt m\le2$ and take the upper limit. This gives (1).

## 3. A single conditional inequality sufficient for a polynomial bound

Here is one way to formulate a missing estimate without naming an individual momentum, eigenbasis or hidden amplitude. Use just the unit spatial box in its stationary cylinder. For every sufficiently large odd $m$, consider all electric-neutral, gauge-invariant $f$ with zero average under translations in $x$ and unit second moment. It would suffice to have constants $C_3<\infty$, $0<\alpha\le1$ and $0<\rho<1$ with
$$
 \limsup_n\sup_f
 \left(\mathbb E\operatorname{Var}(f(X)\mid W)
                 - C_3 m^{1-\alpha}\mathbb E|f(X)-f(Y)|^2\right)
                      \le1-\rho.                                  \tag{4}
$$
Use mean squared modulus for complex variance. One may equivalently use real functions, by separating the two parts and homogeneity. The error $1-\rho$ may be close to one. Even a sequence of tested $m$ of bounded successive ratios suffices.

Indeed for a neutral eigenvector of nonzero $x$ index through energy $E$, choose $m$ comparable to $K_0(1+E)^{1/\alpha}$ with a sufficiently large fixed $K_0$. Equation (4) forces $\liminf R^2\ge\rho/2$, since the endpoint term costs at most $4 C_3 E/m^\alpha$. But (1) gives $\limsup R^2<\rho/2$ if $|p|\ge C_1m^5$ by increasing $K_0$. Use an arbitrarily small enlargement of $E$ for a limiting level. Consequently
$$
       |p|\le C_4(1+E)^{5/\alpha}
$$
on the neutral reference list, as needed for [the polynomial-length argument](WILSON_PROGRESSION_TEST.md#1-one-cube-one-necessary-consequence-of-failure). This only requires the short-axis test, with a permutation if necessary.

An alternative sufficient estimate for (4) is a residual correlation bound. Write $u=f(X)-\mathbb E[f(X)\mid W]$, $v=f(Y)-\mathbb E[f(Y)\mid W]$. If $\Re\langle u,v\rangle\le(1-c_0m^{-1+\alpha})\|u\|_2\|v\|_2$ with $c_0>0$ for the indicated tests, then
$$
 \mathbb E|f(X)-f(Y)|^2\ge\|u-v\|_2^2
         \ge c_0m^{-1+\alpha}(\|u\|_2^2+\|v\|_2^2)
$$
for $c_0m^{-1+\alpha}\le1$. No independence of spatial columns at their unobserved ends was used. In particular one must account for the Perron weights at both ends before trying to tensorize such an inequality.

These are **open** estimates for the interacting Wilson law. They are short-time inequalities, with times tending to zero on a fixed physical volume. They would only remove the moving test. The remaining rectangular gap tests and the construction and identification of the continuum theory have separate hypotheses.

