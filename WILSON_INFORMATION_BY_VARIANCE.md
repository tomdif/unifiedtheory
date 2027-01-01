# From a weak variance inequality to loss of information in a stationary chain

28 December 2026 · Probability lemma · [Reordering](WILSON_CUT_UPDATE_SWAPS.md) · [Application](WILSON_FOUR_CUT_COERCIVITY.md)

## 1. Bounded tests suffice

Let $\mu$ be a law of a state $W$ on a standard Borel space, $P_i$, $1\le i\le d$, conditional expectation kernels redrawing blocks given observations, and
$$
                 S=d^{-1}\sum_i P_i,\qquad
                 V_i(f)=\|f-P_i f\|_2^2.
$$
Here $P_i$ is a stationary orthogonal projection for each $i$. Suppose for all real $|f|\le1$,
$$
       \operatorname{Var}_\mu(f)\le C\sum_i V_i(f)+\epsilon.         \tag{1}
$$
Start a chain $W_0,W_1,\ldots$ at stationarity with transition $S$. Let $Z$ be any earlier record, conditionally independent of its future given $W_0$, with $I(Z;W_0)\le B<\infty$. For every integer $T\ge1$,
$$
 \boxed{\displaystyle
    \|\mathcal L(Z,W_T)-\mathcal L(Z)\otimes\mu\|_{\rm TV}^2
                      \le \frac{4 C d B}{T}+8\epsilon.}             \tag{2}
$$
In particular the additive error is paid **once**. The dependence on the starting information is linear inside the squared bound. No bound on a likelihood ratio or number of states is required.

## 2. Extending to square roots of densities

Let $\rho$ be the law of $Z$. Given $W_t=w$, let $r_t(w,z)$ be the conditional density of $Z$ against $\rho$. It exists by the finite information and data processing. Set $F_t(w)=\sqrt{r_t(w,\cdot)}$, a nonnegative unit vector in the real Hilbert space $L^2(\rho)$. The following estimates apply to any such measurable vector $F$.

For the variance or $V_i$ the Hilbert-valued energy is half the mean squared difference for two independent states or for two conditionally independent states given the $i$th observation, respectively. Let $G$ be an isonormal Gaussian process on $L^2(\rho)$ and use the two real tests
$$
                       \cos G(F(w)),\qquad \sin G(F(w)).
$$
Take finite orthonormal truncations first, using independent standard normal coefficients. The two squared differences, summed and averaged over the coefficients, tend to
$$
          2(1-e^{-\|F(w)-F(w')\|^2/2}).
$$
This lies between $\tfrac12\|F(w)-F(w')\|^2$ and $\|F(w)-F(w')\|^2$ because the vectors have nonnegative inner product and $1-e^{-x}\ge x/2$ for $0\le x\le1$. Apply (1) to both readings, average, and use bounded convergence. Thus
$$
          \operatorname{Var}_\mu(F)\le 2C\sum_i V_i(F)+4\epsilon .
                                                                    \tag{3}
$$
This avoids multiplying the error by the dimension.

For $F=F_t$, put $a(z)=\mathbb E_\mu F(w)(z)$. Jensen gives $0\le a\le1$ almost everywhere because $\int r_t(w,z)\,d\mu(w)=1$. Then the affinity of the joint law with the product is $\int a\,d\rho\ge\int a^2d\rho=1-\operatorname{Var}_\mu(F)$. By the square-root TV inequality the squared TV is at most twice this variance.

## 3. Paying by the information drop

Write $I_t=I(Z;W_t)$. Retaining also the next independent index can only increase the information at $t+1$. For a fixed choice $i$, the output keeps the conditioning observation and resamples from $\mu$ given it, so the conditional density of $Z$ after this step is $P_i r_t$. Equivalently this follows from reversibility of $P_i$. By the chain rule
$$
 \begin{aligned}
    I_t-I_{t+1}
     &\ge d^{-1}\sum_i\int
       D_{\rm KL}\big(r_t(w,\cdot)\rho\,\Vert\,(P_i r_t)(w,\cdot)\rho\big)
                                                 \,d\mu(w)\\
     &\ge d^{-1}\sum_i\|F_t-\sqrt{P_i r_t}\|_{L^2(\mu\otimes\rho)}^2
        \ \ge d^{-1}\sum_i V_i(F_t).
 \end{aligned}
$$
The middle inequality follows from the order-$1/2$ affinity bound or Jensen on the square-root likelihood ratio. The final one uses optimality of the conditional mean in squared loss. The square root of the conditional mean of the density need not equal the conditional mean of its square root.

For some $0\le t<T$ the drop is at most $B/T$ by telescoping. Apply (3) at that time. The TV distance to independence is nonincreasing under continued stationary evolution by data processing, proving (2).

If the joint starting law was approximated within TV $\zeta$ by one with the required information and exactly the stationary state marginal, add $2\zeta$ to the **unsquared** right-hand bound. One error transports the joint law, the other its earlier-record marginal. No entropy continuity of the original variables is needed.
