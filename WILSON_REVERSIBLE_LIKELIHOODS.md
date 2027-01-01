# A reversible kernel close to its second power

27 December 2026 (New York) · Proof for review · [Application to four time slices](WILSON_FOLDED_PREDICTIONS.md)

## 1. Statement

Let $P$ be a reversible Markov operator with stationary law $\pi$, nonnegative spectrum and a strictly positive symmetric transition density $k(x,y)$ relative to $\pi(dy)$. Work on a standard Borel space. Under stationarity put
$$
 \delta=\|\pi(dx)P(x,dz)-\pi(dx)P^2(x,dz)\|_{\rm TV},\qquad
 D=\sup_{|f|\le1}\operatorname{Cov}(f(X_0),f(X_1)).
$$
Take real tests, and take total variation to be the supremum over events. Then
$$
 \boxed{\displaystyle
 1-\int \sqrt{k(x,y)}\,d\pi(x)d\pi(y)
       \ \le\ 2\sqrt{3D+181\delta}+\frac{\pi_{\rm circ}}2 D .}     \tag{1}
$$
Here $\pi_{\rm circ}=3.14159\ldots$. The integral is the affinity of the actual pair with the product of its marginals. In particular the left side controls half the squared total variation to this product.

Small covariance of arbitrary bounded decisions does not by itself usually control the information in a complete pair of high-dimensional records. What helps here is that one step can be replaced by two at a small average variation cost. The proof has no factor depending on the number of states, the mean log likelihood, or a lower bound on the measure of an atom.

## 2. The likelihood of a transition

Let $X,Y,Z$ be three successive observations at stationarity. Write
$$
               a=k(X,Y),\qquad b=k(Y,Z),\qquad c=k(X,Z).
$$
Choose a median $m$ of $\log a$. Define
$$
       L(v)=\max(-1,\min(1,\log v-m)),\qquad U=L(a).
$$
The triple density is $ab$ relative to $\pi^{\otimes3}$. Interchange $Y,Z$. The new density is $cb$ and the two arguments $a,c$ are interchanged. Hence
$$
 2\delta\ \ge\ \mathbb E[L(a)-L(c)]
       =\frac12\mathbb E[(1-c/a)(L(a)-L(c))]
       \ \ge\ \frac15\mathbb E(L(a)-L(c))^2 .                     \tag{2}
$$
The first inequality just uses the two endpoint laws. For the last one, the two factors have the same sign, $|\log(a/c)|\ge |L(a)-L(c)|$, and $1-e^{-t}\ge .4t$ on $0\le t\le2$. Interchanging $X,Z$ gives the same bound with $b$ replacing $a$. In particular
$$
       \mathbb E(L(a)-L(b))^2\le40\delta .
$$
Given $Y$ these two readings are independent and identically distributed. Put $f(y)=\int L(k(x,y))P(y,dx)$. It follows that $\mathbb E\operatorname{Var}(U\mid Y)\le20\delta$. The same estimate holds given $X$, with the same function $f$. Therefore
$$
 \begin{aligned}
    \mathbb E(f(X)-f(Y))^2&\le 80\delta,\\
    \operatorname{Var} f&\le D+40\delta,\qquad
    \operatorname{Var} U\le D+60\delta.
 \end{aligned}
$$
For the second line use $\operatorname{Var}f=\operatorname{Cov}(f(X),f(Y))+\mathbb E(f(X)-f(Y))^2/2$. Since $U$ has median zero, on at least half the probability space its distance from the mean is at least the absolute mean. Thus
$$
       \mathbb E L(a)^2\le3D+180\delta,\qquad
       \mathbb E L(c)^2\le3D+181\delta .                            \tag{3}
$$
The second comparison costs just $\delta$ since the squared reading lies in $[0,1]$.

## 3. Closeness of consecutive rows

Use the swap again, now in variation instead of mean log likelihood:
$$
 \begin{aligned}
     \mathbb E\|P(Y,\cdot)-P(Z,\cdot)\|_{\rm TV}
       &=\mathbb E (1-c/a)_+\\
       &\le\mathbb E\big(|L(a)|+|L(c)|\big)
                         \le 2\sqrt{3D+181\delta}.
 \end{aligned}                                                     \tag{4}
$$
Indeed the first integral cancels the density $a$ and integrates the positive part of $a-c$ in $X$. If either log is clipped the sum of the absolute values is at least one. Otherwise one can use $1-e^{-t}\le t$ for $t\ge0$.

In $L^2(\pi)$ use unit vectors $v_y(x)=\sqrt{k(y,x)}$. Their inner products are nonnegative. The covariance with inner products between $v_Y$ and $v_Z$ is at most $\pi_{\rm circ}D/2$. For completeness take the sign of the same standard Gaussian linear process on the vectors. The mean sign product is $2\arcsin\langle v_y,v_z\rangle/\pi_{\rm circ}$ by the uniform angle in their span. Expand the arcsine in odd powers. Each power gives a nonnegative covariance after subtracting the product-law expectation, since it uses the tensor powers of the vectors and $P$ is nonnegative on centered functions. The first coefficient is one and the series is absolutely summable at one. The Gaussian process can be taken by an orthonormal basis expansion, with convergence for almost all Gaussian draws and $\pi$-almost all rows. Its bounded sign tests are covered by $D$.

The affinity of two rows is at least one minus their total variation. Thus (4) implies
$$
        1-\|\mathbb E v_Y\|^2
               \le 2\sqrt{3D+181\delta}+\pi_{\rm circ}D/2 .
$$
Finally $0\le\mathbb E v_Y\le1$ pointwise almost everywhere by Jensen and stationarity, so its squared norm is at most the integral in (1). This proves the claim.

Only one clipped scalar correlation and the Gaussian sign correlations enter this proof. The variation input in (2)–(3) can itself be weakened to the two tests $L$ and $L^2$ on the joint laws, with respective error tolerances $2\delta$ and $\delta$. A bound on their errors does require control of tests depending jointly on both endpoints.
