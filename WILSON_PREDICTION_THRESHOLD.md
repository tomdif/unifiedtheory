# The strict prediction threshold is necessary

27 December 2026 (New York) · Sharpness examples for review · [Four-cut test](WILSON_SECOND_READING.md) · [Check calculations](WILSON_PREDICTION_CHECKS.md)

## 1. Positive transfer rings with many channels

The threshold $1/(a+1)$ in both [prediction inequalities](WILSON_SECOND_READING.md#1-a-sufficient-inequality-linear-in-the-four-cut-law) cannot be lowered using just positive transfer, reflection, bounded tests and the circular Markov property. This includes the stronger inequality **linear in the law**, for arbitrary joint tests. Moreover the rate from the weaker, conditional inequality is sharp.

Use $\ell=1$ and even periods $S$ growing to infinity. Take $K=K(S)$ independent two-state rings. Component $i$ has transfer kernel
$$
       T_i(x,y)=(1+t_i x y)/2,\qquad x,y=\pm1,\quad 0<t_i<1
$$
with weight the periodic product divided by $1+t_i^S$. The eigenvalues are $1,t_i$. Use the vector of all $K$ signs as a cut. If finer ticks are wanted take $T_i$ with parameter $t_i^{1/D}$ and period $SD$. The cuts at integer times have exactly the displayed marginal. One can also tensor with a random static label, copied identically to every cut. All proofs condition on that label, revealed by the anchor.

Use $U,X,Y,W$ at $j-a,j,j+1,S/2$ as in the four-cut test. Condition on $U,W$. For one component write $p=t^a,\ h=t^{S/2-j-1}$. Then $(X,Y)$ has weights proportional to
$$
                   (1+p u x)(1+t x y)(1+h w y).
$$
With $d=1+pthuw$, its variances and covariance are
$$
       \frac{(1-p^2)(1-t^2h^2)}{d^2},\qquad
       \frac{(1-p^2t^2)(1-h^2)}{d^2},\qquad
       \frac{t(1-p^2)(1-h^2)}{d^2}
$$
in that order. Its squared correlation is thus at most $t^2(1-p^2)/(1-p^2t^2)$. This controls all centered tests of one sign since the centered space has dimension one.

For fixed pins the conditional joint law remains a product. Form the orthonormal bases consisting of products of standardized single signs, including the empty product. Cross pairings vanish for different subsets and equal the products of the single correlations for equal subsets. On the centered spaces their operator norm is at most the largest single correlation. It follows that **at every such period** and on every bounded reading $A(X,W)$,
$$
 \begin{aligned}
    R&=\mathbb E\operatorname{Var}(A\mid U,Y,W)
         \ge \min_{i\le K} c_*(t_i)\,
                     \mathbb E\operatorname{Var}(A\mid U,W),\\
    c_*(t)&=\frac{1-t^2}{1-t^{2(a+1)}}
              = \frac1{1+t^2+\cdots+t^{2a}}.                        \tag{1}
 \end{aligned}
$$
For a single fixed $t$, using $A=X$ and sending $S\to\infty$ shows the constant is sharp. In the geometric equation of [the rate proof](WILSON_SECOND_READING.md#2-a-many-step-inequality-for-nonnegative-increments) $z=t^{-2}$, so its energy threshold is exactly $-\log t$.

## 2. Even the linear test holds at the borderline

First take independent **stationary chains** on the arc from $U$ to $Y$, with $W$ independently sampled from the stationary law. The variables at $X$ are unbiased. Fix $W$ and expand the real test as
$$
             A(X,W)=\sum_I A_I(W)\prod_{i\in I} X_i .
$$
By symmetry the optimal predictor given $U,Y,W$ uses the product of individual means $\mathbb E[X_i\mid U_i,Y_i]$ for each monomial. These products are orthogonal for different index sets, since each mean is centered and the coordinates are independent. Put $p_I=\prod_{i\in I}t_i^a$ and
$$
               d_i=\frac{(1-t_i^{2a})(1-t_i^2)}{1-t_i^{2(a+1)}} .
$$
The latter is the residual variance of one sign, by the computation above with $h=0$. At fixed $W$ the minimum possible left side and the unscaled right side of the linear test therefore have coefficients on $A_I(W)^2$ equal respectively to
$$
                    1-\prod_{i\in I}(1-d_i),\qquad 2(1-p_I).
$$

We have $1-d_i\le t_i^{2a/(a+1)}$. In fact writing $x=-2\log t_i>0$,
$$
    \frac1{d_i}=1+\frac1{e^x-1}+\frac1{e^{ax}-1}
                             \le 1+\frac1{e^{ax/(a+1)}-1}.
$$
The function $g(y)=1/(e^{1/y}-1)$ on $y>0$ is superadditive because $g(y)/y$ is increasing, by the exponential secant inequality. Apply this to $1/x$ and $1/(ax)$. Thus with $\gamma=2/(a+1)\le1$,
$$
       1-\prod_{i\in I}(1-d_i)\ \ge\ 1-p_I^\gamma
                               \ \ge\ \gamma(1-p_I) .              \tag{2}
$$
The last inequality is the tangent at one. This proves the linear test with $c=1/(a+1)$ without a dimension factor. For a single sign the exact best constant in this test in the stationary limit is
$$
                  \tfrac12(1+t^a)c_*(t).
$$
It exceeds $1/(a+1)$ for $a\ge2$ and $0<t<1$ by strict concavity in (2). For $a=1$ the stronger test can fail to clear the threshold even though (1) gives a gap.

## 3. A gapless sequence satisfying both tests at equality

Take $K(S)=\lfloor S^{1/3}\rfloor$ and $t_i=\exp(-1/i)$ for $1\le i\le K$. At fixed $j,a$ the true four-cut law of component $i$ has density relative to the stationary comparison of §2 given by
$$
     \frac{(1+t_i^{S/2-j-1} y_i w_i)
                 (1+t_i^{S/2+j-a}w_i u_i)}{1+t_i^S}.
$$
For large $S$ the component TV error is at most $4 e^{-S/(3K)}$. Summing over the components suffices by telescoping. Returning to the ring therefore preserves (2) for tests bounded by one with additive error at most $32K e^{-S/(3K)}$, tending to zero even **after** taking the supremum over all tests at that period. Inequality (1) needs no such error.

But for every fixed $i$, the time correlation at integer distance $n$ is $(t_i^n+t_i^{S-n})/(1+t_i^S)\to t_i^n$. Every energy $1/i$ survives on a fixed bounded reading. The limiting positive spectrum comes arbitrarily close to zero. Conversely for any $c>1/(a+1)$ choose a single fixed $i$ with $c_*(t_i)<c$. Its one-sided variance tends to $1-t_i^{2a}>0$, giving a strictly positive limiting deficit. It is important to keep that index fixed while taking the limits. A test moving to ever slower modes could have vanishing one-sided variance.

These examples are transfer models, with no claim that they are four-dimensional gauge theories. They isolate the obstruction at the critical fraction even when approximate errors on arbitrary bounded readings are allowed.

