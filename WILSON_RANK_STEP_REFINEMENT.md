# Why the discrete example cannot be used as a refining Wilson transfer

28 December 2026 · Scope and obstruction · [The thermal ring](WILSON_RANK_STEP_RING.md) · [Bounded observations](WILSON_RANK_STEP_COVARIANCE.md)

## 1. A negative half-step

The ordinary Wilson transfer survives subdivision of a long interval into identical shorter **nonnegative** kernels at integer ticks, and permits arbitrarily fine meshes in a physical limit. The rank-one example has a concrete obstruction already at one subdivision of its basic step.

Let $Q$ be [the matrix walk](WILSON_RANK_STEP_RING.md), with $d\ge2$. At a real spectral power $t>0$ let $p_t$ be the row of $Q^t$ starting from zero. It has sum one, possibly signed. Put $u=q^{-t}$ and let $\mathcal E$ be the event that the leading two-by-two minor of the matrix has rank two. Then
$$
       \boxed{\displaystyle
             p_t(\mathcal E)=
                (1-q^{-1})(1-q^{-2})(1-u)(1-qu).}                \tag{1}
$$
Indeed only frequencies supported on the leading two-by-two block enter this marginal. They have rank $0,1,2$, so its mass on the event is a polynomial in $u$ of degree at most two. For integer $t\ge2$ the block is the product of a uniform two-by-$t$ matrix and an independent uniform $t$-by-two matrix. The first has full row rank with probability $(1-q^{-t})(1-q^{1-t})$. Given this rank the product is uniform on all two-by-two matrices. This proves (1) on infinitely many arguments and hence identically.

For $0<t<1$ (1) is negative. For the entrywise strictly positive version $Q_\theta=(1-\theta)Q+\theta J$, its power has event mass
$$
     (1-q^{-1})(1-q^{-2})\big[1+(1-\theta)^t((1-u)(1-qu)-1)\big]
$$
by spectral decomposition. At $t=1/2$, this is negative for $q\ge5$ and $0<\theta\le1/(2mq)$. Indeed $\sqrt{1-\theta}\ge 19/20$ and $\sqrt q+1/\sqrt q-1>3/2$. A positive semidefinite square root is unique, so neither example admits an entrywise nonnegative positive semidefinite square root on its state space. Also a compression of a positive semidefinite transfer giving this kernel at two steps on an **invariant** subspace by a positivity-preserving isometry with positive adjoint would give such a square root and is excluded.

## 2. A scale comparison

For example keep $m=8$, take $d=m+1$, and assign physical length $P=\log q$ to the entire ring. Then $Y(2m)=\log q+O(1/q)$, the earlier log traces at fixed fractions are $O(P)$ by the fixed dimension, and all bounded covariances on two half-arcs are $O(e^{-P})$. The step powers with positive integer length act by strictly positive entries after the perturbation. Even this rate of covariance decay, together with a rough earlier trace bound, does not imply small trace by a dimension-free comparison using only these discrete observations.

An example with more basic steps takes $m$ growing like $\sqrt{\log q}$, rounded to a multiple of eight, $d=m+1$. With the same physical $P$, $Y(m)\le d^2\log q=O(P^2)$ and (1) of the [ring calculation](WILSON_RANK_STEP_RING.md) is unchanged. Here the tick length in physical units grows like $\sqrt P$. Neither assignment is an approximation at a fixed period with vanishing tick length. No spatial locality, interchange of axes, continuum geometry, or Wilson plaquette structure is claimed for these examples.

The obstruction also explains why successful tests on a family of lengths or a bound on the full opposite-cut information have more input than this shortcut. Formula (1) identifies an extra inequality available to a proof using positive subdivision. It does not establish that the inequality is sufficient.
