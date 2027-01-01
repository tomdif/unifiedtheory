# Reflection at twice the lag from the affinity of two assignments

28 December 2026 · Finite Wilson inequality and conditional application · [Single closing](WILSON_SINGLE_KLEIN_CLOSING.md) · [Wall conditioning](WILSON_WALL_CONDITIONING.md) · [Earlier information test](WILSON_SUBLINEAR_CHANNEL_TEST.md)

## 1. An ordinary stationary kernel

Use a fixed Wilson regulator, positive symmetric Perron-normalized transfer $T$, and $R=R_y$ the site reflection of the long spatial axis. Write $P$ for the ground-state Markov transform and $\pi$ for its stationary law. Write $p_l(X,Y)$ for the continuous density of $P^l$ relative to $\pi$, $l\ge1$. It is symmetric, nonnegative and invariant under simultaneous reflection of the two cuts. For the ordinary pair at lag $l$ and the pair with just its second cut reflected the affinity is
$$
     F_l=\int\sqrt{p_l(X,Y)p_l(X,RY)}\,d\pi(X)d\pi(Y).
$$
It is between zero and one, and **nondecreasing** in $l$. Indeed both laws evolve by the same additional Markov transition on the second argument since reflection commutes with the transition. Conditional Cauchy–Schwarz under this common evolution gives the claim. The trace identity and ordinary Cauchy–Schwarz give
$$
        \operatorname{Tr} R T^{2l}
         =\int p_l(X,Y)p_l(X,RY)\,d\pi(X)d\pi(Y)\ge F_l^2.          \tag{1}
$$
Ground-state conjugation is unitary between the two Hilbert spaces and commutes with reflection. In the neutral trace $J(2l/n,B)$ an immediate bound is $F_l^2/8$ by keeping the identity bit.

In fact the factor eight can be removed. Replace $P^l$ in the pairing by $P^l\Pi_{\rm neutral}$, with the electric projection realized on physical kernels by averaging the eight flips of the output. This is another probability kernel with a symmetric density. The pairing with reflection still gives the neutral trace by idempotence on physical functions. Reflection carries each bit to the same bit up to a gauge change. Hence the two new laws are the old pair of laws processed by the **same** random output flip, and their affinity is at least $F_l$. Thus for any $k\ge l$,
$$
                      \boxed{\displaystyle J(2k/n,B)\ge F_l^2.}    \tag{2}
$$
Only the affinity is asserted monotone.

## 2. Conditioning on the complete walls

Use the free temporal ends and fixed walls $W$ with padding $h$ of [the wall construction](WILSON_WALL_CONDITIONING.md). Denote by $q_W(a,c)$ the density of the one-arm joint law with respect to its two marginal laws $\mu,\nu$ in product. Set
$$
     H_W(a,c)=\sqrt{q_W(a,c)},\qquad
     C_W=\sum_i s_i(H_W)^4 ,
$$
where $s_i$ are singular values of the integral operator from $L^2(\nu)$ to $L^2(\mu)$. Its squared Hilbert–Schmidt norm is one. This is the **square root of a density**, different from the conditional expectation operator used for the singular counts in the third link. Equivalently take the square root of the joint density relative to product Haar and work in the unweighted spaces, by the two marginal unitaries.

The conditional pair experiment uses independent pairs $(a,c),(b,d)$ of that law versus the interchanged final records. The affinity equals
$$
       \int H_W(a,c)H_W(b,d)H_W(a,d)H_W(b,c)
                    \,d\mu(a)d\mu(b)d\nu(c)d\nu(d)
                 =\operatorname{Tr}[(H_W H_W^*)^2]=C_W ,
$$
where the trace here is of the squared operator. Averaging over the common record $W$ and then forgetting it can only increase this affinity. On the two cuts with padding $h$ the density relative to Haar has the product of $T^h1$ at the ends times the $T^l$ kernel divided by its total mass. It converges in $L^1$ to the stationary pair density by norm convergence of the two vectors and boundedness of this fixed $l$ kernel. Reflection does the same to the second law. The square roots converge in $L^2$ by $|\sqrt x-\sqrt y|^2\le|x-y|$. Consequently
$$
     F_l\ge\limsup_{h\to\infty}\mathbb E_h C_W .                     \tag{3}
$$
No convergence of a conditional singular value as $h$ tends to infinity has been used.

## 3. Exponential tolerance

Pointwise one has the following independent lower estimates:
$$
 \begin{aligned}
   C_W&\ge\Omega_W,\qquad
   C_W\ge e^{-2I_W},\\
   C_W&\ge\frac{(\sum_{i=1}^D s_i(H_W)^2)^2}{D}
                                  \quad (D=1,2,\ldots).
 \end{aligned}                                                     \tag{4}
$$
The first follows from the scalar comparison of the geometric mean to the minimum for the two assignment densities. For the second, test $H_W$ against constants. Its largest singular value is at least $\int\sqrt{q_W}\,d\mu d\nu\ge e^{-I_W/2}$ by Jensen for the joint probability applied to $-\tfrac12\log q_W$. The last is Cauchy–Schwarz. The [affine-line examples](WILSON_HALF_RANK_INFORMATION.md#3-why-the-exponent-cannot-generally-be-decreased) have $C_W=\Omega_W$ since the assignment densities agree on their common support. They also show that two is the best general exponent on this information term.

Take $T,M,B$ of [the single-closing proof](WILSON_SINGLE_KLEIN_CLOSING.md), or $T=T_1$, $M=\delta T_1$ and $B$ in [the smaller-width comparison](WILSON_KLEIN_CONTINUATION.md). At the fixed parameters choose compatible meshes with $3nT$ even. It now suffices for the reflected test in either proof to have for **any** choice $1\le l\le3nT/2$ at each mesh
$$
    \boxed{\displaystyle
       \liminf_{\rm mesh}\limsup_{h\to\infty}\mathbb E_h C_W
                          \ge \exp(-5\cdot10^{-13} M).}             \tag{5}
$$
In particular on an event of probability at least $e^{-a}$, a bound $I_W\le b$ suffices when $a+2b\le5\cdot10^{-13}M$. Alternatively a squared singular mass at least $e^{-b}$ through $D$ on that event suffices when $a+2b+\log D\le5\cdot10^{-13}M$. Use the same order of lower and upper limits. An upper bound $o(M)$ on the mean conditional information in the appropriate limits also works by Jensen. No independence over repeated time intervals is required.

For example, in the first criterion $M\asymp QB$, so a bound $O(B)$ in nats, uniform with the width parameter and the refinement, on events of probability $e^{-O(B)}$ would suffice. This is a substantially larger budget than the logarithmic one used to prove an odd energy bound directly. Here the weak **all-parity** zero-momentum test is required separately. Neither a measurement on a coarse observation nor an upper bound for the unconditional mutual information establishes (5). The actual conditional lower estimate is open.
