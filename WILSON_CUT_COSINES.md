# A sign bound that stays effective at large thermal multiplicity

27 December 2026 (New York) · Finite proof for review · [Earlier sign comparison](WILSON_ONE_BIT_PRESSURE.md) · [Opposite information](WILSON_ANTIPODAL_INFORMATION.md) · [Application](WILSON_SIX_SHAPES.md)

## 1. The ratio test

Use the actual periodic law at a clock $s$ divisible by four and let $X,X'$ denote opposite complete cuts. Use $Q$ in Perron units, real, positive semidefinite and self-adjoint with strictly positive continuous kernels at positive integer times on a compact probability space. Write $z(v)=\operatorname{Tr}Q^v$ and $Y(v)=\log z(v)$. Then
$$
   \boxed{\displaystyle
    \frac{z(s)}{z(s/2)}\le \frac1{z(s)}+\frac\pi2\,
        \sup_{f=\pm1}\operatorname{Cov}\big(f(X),f(X')\big).}       \tag{1}
$$
For Wilson one can use gauge-invariant signs. If $D$ is the opposite-pair covariance supremum at lag $s/4$ allowing all spatial dependences as in [the one-lag bound](WILSON_LAG_VARIANCE.md), the last term in (1) is at most $\pi D$ by testing $(f(x)+f(y))/2$. The cross terms are nonnegative by expanding the two point trace in a real eigenbasis.

Thus if $Y(s/2)-Y(s)\le a$,
$$
                 1-e^{-Y(s)}\le 1-e^{-a}+\pi D\le a+\pi D.        \tag{2}
$$
This works even when the *a priori* earlier log trace is very large. A nearly constant trace from an enormous flat cluster cannot have small opposite covariance. No hypothesis is made about the angular momentum or translation sector of an individual excited state.

## 2. The Gram vectors of a positive square root

Put $K=Q^{s/2}$, $d(x)=K(x,x)$, $e(x)=K^2(x,x)$ and $z=z(s)$. The joint density of $X,X'$ is $K(x,y)^2/z$, and their common marginal has density $e/z$. We have $0<e\le d$ from $0\le K^2\le K$ or the diagonal spectral series. The latter diagonal comparisons also follow by testing the form on localized functions, using continuity on the support of the reference. Define the unit vectors
$$
     v_x=Q^{s/4}(x,\cdot)/\sqrt{d(x)},\qquad
     R(x,y)=\langle v_x,v_y\rangle=K(x,y)/\sqrt{d(x)d(y)}.
$$
For the actual pair law $\nu$ and product of marginals $\nu_0$ we have
$$
 \begin{aligned}
 \mathbb E_\nu R^{-1}
      &= z^{-1}\langle\sqrt d,K\sqrt d\rangle
            \le z(s/2)/z,\\
 \mathbb E_{\nu_0}R
      &= z^{-2}\langle e/\sqrt d,K(e/\sqrt d)\rangle
            \le z^{-2}\int e^2/d\le1/z .
 \end{aligned}
$$
Jensen gives $\mathbb E_\nu R\ge z/z(s/2)$.

For any bounded real reading $b$, the quadratic form $\int b(x)b(y)(d\nu-d\nu_0)$ is nonnegative. Indeed the opposite trace is a sum of nonnegative squares for the centered multiplication operator. The same holds for a Hilbert-valued reading with the inner product in place of multiplication by summing the scalar inequalities. In particular for every positive integer $k$,
$$
                   \int R^k\,(d\nu-d\nu_0)\ge0
$$
by taking tensor powers of the unit vectors.

Finally take signs of the same standard real Gaussian linear process on $v_x,v_y$. The sign correlation is $2\arcsin(R)/\pi$ by the uniform angle in their plane. One can construct the process using a countable orthonormal basis and independent standard Gaussian coefficients in the series of scalar products. It converges in the product $L^2$ space and almost surely at almost every record. The kernel range is separable for the cut spaces in use. In the Wilson case the series can be taken on invariant representatives. Since $\arcsin R=R+\sum_{j\ge1} c_j R^{2j+1}$ with $c_j\ge0$ and finite sum at 1, the averaged sign covariance is at least
$$
        \frac2\pi\int R\,(d\nu-d\nu_0)
              \ge\frac2\pi\{z/z(s/2)-1/z\}.
$$
This proves (1). The Gaussian coefficients just exhibit the existence of a sign. The covariance used in (1) is that of the original cuts.

## 3. Limits and scope

The comparison passes to a common rectangular extraction at fixed physical lengths with finite earlier traces. For example, if the thermal trace decrement tends to zero along a sequence of sizes, small opposite covariance at those times forces the vacuum probability to tend to one. An isolated control of the thermal variance at the later clock does not bound this decrement. The [clock interval argument](WILSON_CLOCK_VARIANCE.md) is one way to estimate changes of the thermal slope.
