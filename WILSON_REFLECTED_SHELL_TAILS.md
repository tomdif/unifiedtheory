# A bounded reflection argument for curvature tails

29 December 2026 · Proof for review · [Six-vector algebra](WILSON_COLOR_GRAM_REFLECTION.md) · [Use on charts](WILSON_STRETCHED_WILSON_CHARTS.md)

## 1. An estimate with an additive exceptional probability

Let $X(z)$ be the six-vector of three-component readings of [the Gram argument](WILSON_COLOR_GRAM_REFLECTION.md#2-an-oscillation-inequality), with the translation law, reflection positivity and transformation rule specified there. Write $R=|X(z)|$. For each of the finite list of quadratic polynomials $P$ there, choose a reflected point $z_P$ so that the reflected test uses the opposite sign. Use
$$
             d_P=\inf_{O\in O(3)}|X(z)-O X(z_P)|,\qquad
             F(v)=\mathbb P(R\ge v).
$$
For some absolute $0<\epsilon<1/2$ and $C$, every $v\ge l>0$ satisfies
$$
              \boxed{\displaystyle
       F(v+l)\le\tfrac12 F(v)+ C\max_P\mathbb P(d_P>\epsilon l).}    \tag{1}
$$
In particular if, for $1\le t\le t_*$ with $t_*\ge1$,
$$
                   \mathbb P(d_P> t)\le C_0 e^{-c_0 t^2}+q_* ,
$$
then for $1\le z\le t_*^3$,
$$
                \boxed{\displaystyle
             F(z)\le C'e^{-c' z^{2/3}}+C' q_* .}                    \tag{2}
$$
The constants in (2) can depend on $C_0,c_0$. A bound with $q_*>1$ is interpreted as a trivial inequality.

## 2. Proof

Take $\psi(t)=\min(1,(t-v)_+/l)$ and use the bounded real reflection test
$$
          W_P(X)=\psi(|X|)\frac{P(X)}{|X|^2}
$$
with value zero at zero. By the rank bound $|X|^4\le12\sum_P P(X)^2$ we have $\mathbf1_{R\ge v+l}\le 12\sum_P W_P(X(z))^2$. The radial cutoff does not alter the odd transformation of $P$. Reflection positivity and translation invariance give
$$
           \mathbb E W_P(X(z))^2
              \le \tfrac12\mathbb E|W_P(X(z))-W_P(X(z_P))|^2 .
$$
The function $W_P$ is invariant under common orthogonal changes of color and is Lipschitz with constant $C/l$. Indeed on the region $|X|>v$ the angular factor has derivative bounded by $C/v$ by homogeneity and smoothness on the unit sphere. Across the threshold use vanishing of the cutoff and its Lipschitz bound. Thus the difference in the last display is at most $C\epsilon$ on $d_P\le\epsilon l$ and is zero if both norms are below $v$. Otherwise the difference is at most an absolute constant. These facts bound its second moment by
$$
                C\epsilon^2 F(v)+C\mathbb P(d_P>\epsilon l).
$$
Summing the finite list and choosing $\epsilon$ small proves (1).

For (2) take $l=z^{1/3}$ and iterate from $v=l$ to $\lfloor z/l\rfloor l$ using monotonicity at the end. This uses $z^{2/3}+O(1)$ steps. The successive $\tfrac12$ factors sum to at most two on the additive terms. Use $\epsilon l\le t_*$ and absorb bounded $z$ below $\epsilon^{-3}$ into the front constant. The two exponential bounds both have exponent proportional to $z^{2/3}$. This proves the result.

For the Wilson application the reading used by the reflection must be defined by the links of its own half-space, including the cutoff. Only the bound on $d_P$ can use a common larger chart. Since these tests are bounded, only the probability of a failure of that comparison enters the right-hand side.

