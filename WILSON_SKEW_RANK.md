# How many channels can carry an antisymmetric phase?

28 December 2026 · Probability lemma for review · [Two independent halves](WILSON_WALL_CONDITIONING.md) · [Application to the odd gap](WILSON_ODD_CHANNEL_GAP.md)

## 1. A rank bound on a probability space

Let $\mu$ be a probability measure and let $u(a,b)$ be measurable, complex, $|u|\le1$. Let $S$ be a square-integrable skew kernel of rank at most $d$ over $\mathbb C$, so $S(a,b)=-S(b,a)$ almost everywhere. Then
$$
 \boxed{\displaystyle
  \epsilon=1-\|u\|_2^2+\|u-S\|_2^2
         \ \ge\ \frac{1}{24(1+d^2)} .}                            \tag{1}
$$
Here $u$ is also required to be skew, and the norms use $\mu\otimes\mu$. The assertion is uniform on nonatomic spaces. The diagonal of $u$ plays no role.

Choose a factorization $S(a,b)=\sum_{j=1}^r e_j(a)g_j(b)$ of minimal rank $r\le d$. The case $r=0$ is immediate. The $e_j$ are linearly independent, and the $g_j$ span the same space since the kernel is skew. Thus one can write
$$
             S(a,b)=\sum_{i,j\le r} c_{ij} e_i(a)e_j(b),
                         \qquad c_{ij}=-c_{ji}.
$$
This is a finite-dimensional identity in $L^2(\mu\otimes\mu)$. Use this version throughout, with finite measurable representatives. In particular its **factorized** diagonal vanishes even on a nonatomic space.

Set $R=u-S$ and $D(a,b)=1-|u(a,b)|^2+|R(a,b)|^2$. The latter is symmetric, nonnegative and has integral $\epsilon$. Restrict to $G$ where its row integral is at most $2\epsilon$. This has mass at least $1/2$, also when $\epsilon=0$. Use the restriction of $\mu$ without renormalizing. On $G$ every row of $S$ has $L^2$ norm at most $1+\sqrt{2\epsilon}$ almost everywhere. Hence the $e_j$ are essentially bounded on $G$: the Gram matrix of the $g_j$ on the **original** space is invertible. This justifies the products of functions below, without any bound uniform in the factors.

Let $\Pi$ be the orthogonal projection on $L^2(G)$ onto the span of 1 and the restrictions of $e_i\bar e_j$. Its rank is at most $k=1+d^2$. The kernel $M(a,b)=1-|S(a,b)|^2$ on $G\times G$ has range there. The finite factorization and its zero diagonal give
$$
      \mu(G)=\operatorname{Tr} M=\operatorname{Tr}(\Pi M)
           \le\int_{G\times G}|\Pi(a,b)|(D(a,b)+2|R(a,b)|).
$$
Indeed $|M|\le D+2|R|$, and the trace of each rank-one summand is its integrated factorized diagonal. One cannot assign diagonal values freely to compute this trace.

For an orthonormal basis $v_i$ of the range of $\Pi$, $|\Pi(a,b)|\le\sum_i(|v_i(a)|^2+|v_i(b)|^2)/2$. The $D$ term therefore costs at most $2k\epsilon$ using the row bound in both arguments. Cauchy–Schwarz bounds the second term by $2\sqrt{k\epsilon}$. We obtain
$$
                 1/2\le2k\epsilon+2\sqrt{k\epsilon}.
$$
It follows that $k\epsilon\ge(\sqrt2-1)^2/4>1/24$. The use of the row bound avoids requiring any fourth moment of the original approximation or any density lower bound.

## 2. Two independent copies of a channel

Let $(A,C)$ have a joint probability law with marginals $\mu,\nu$. Let $(B,D)$ be an independent copy, and
$$
                K:L^2(\nu)\to L^2(\mu),\qquad
                     Kh(a)=\mathbb E[h(C)\mid A=a] .
$$
Assume $K$ is compact and let $d_\rho$ count singular values **strictly larger** than $0<\rho<1$, including the constant mode. For any skew $u$ as above, and any complex $v$ of $L^2(\nu\otimes\nu)$ norm at most one,
$$
 \boxed{\displaystyle
  1-\Re\mathbb E[\overline{u(A,B)}v(C,D)]
                   \ \ge\ \frac{1-\rho^2}{48(1+d_\rho^2)} .}       \tag{2}
$$
Indeed let $P$ project onto the left singular space for the indicated values. For $S=(P\otimes P)u$ its kernel rank is at most $d_\rho$ and it is skew since the two projections coincide. The correlation has modulus at most $\|(K^*\otimes K^*)u\|_2$. In its square the orthogonal remainder costs at most $\rho^2\|u-S\|_2^2$, since at least one factor is outside the selected space and $K$ is a contraction. Thus
$$
 1-\|(K^*\otimes K^*)u\|_2^2
    \ge 1-\|u\|_2^2+(1-\rho^2)\|u-S\|_2^2
    \ge (1-\rho^2)/(24(1+d_\rho^2)).
$$
Use $1-x\ge (1-x^2)/2$. This argument concerns simultaneous prediction through both independent copies. It does not assume either individual arm predicts the skew phase.

The count can be large even when all one-copy nonconstant correlations are strictly below one. For example with $N$ equally probable input letters copied exactly, a skew sign of their ordering, zero at equal letters, has self-correlation $1-1/N$ and $d_\rho=N$. Mixing each copy with a small independent refresh makes all nonconstant singular values strictly less than one and tends to this example. No fixed positive loss independent of the channel is possible.

